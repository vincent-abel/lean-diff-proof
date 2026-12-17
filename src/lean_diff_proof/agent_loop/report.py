"""The summary of a results directory: one row per task, then the totals."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from lean_diff_proof.agent_loop import check
from lean_diff_proof.agent_loop.loop import LOG_NAME


def read_log(path: Path) -> list[dict[str, Any]]:
    if path.is_dir():
        path = path / LOG_NAME
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def summarize(records: list[dict[str, Any]]) -> dict[str, Any]:
    """Per task and aggregate numbers. A task that appears in several runs of the same log counts once, its last run."""
    tasks: dict[str, dict[str, Any]] = {}
    agents: list[dict[str, Any]] = []
    for record in records:
        kind = record.get("type")
        if kind == "run" and record.get("agent") not in agents:
            agents.append(record.get("agent"))
        elif kind == "task":
            tasks[record["task_id"]] = {
                "task_id": record["task_id"], "instruction": record["instruction"], "seeded": record.get("seeded"),
                "rounds": [], "end": None,
            }  # fmt: skip
        elif kind == "round" and record["task_id"] in tasks:
            tasks[record["task_id"]]["rounds"].append(record)
        elif kind == "task_end" and record["task_id"] in tasks:
            tasks[record["task_id"]]["end"] = record["end"]
    rows = [_row(t) for t in tasks.values()]
    return {"agents": agents, "tasks": rows, "aggregate": _aggregate(rows)}


def _row(task: dict[str, Any]) -> dict[str, Any]:
    verdicts = [r.get("verdict") for r in task["rounds"]]
    certified_round = verdicts.index(check.CERTIFIED) + 1 if check.CERTIFIED in verdicts else None
    cexs = [r.get("counterexample") or {} for r in task["rounds"] if r.get("counterexample")]
    row = {
        "task_id": task["task_id"],
        "instruction": task["instruction"],
        "rounds": len(verdicts),
        "verdicts": verdicts,
        "certified_round": certified_round,
        "counterexamples": len(cexs),
        "confirmed": sum(1 for c in cexs if c.get("confirmed")),
        "checker_bugs": verdicts.count(check.CHECKER_BUG),
        "checked_rounds": sum(1 for v in verdicts if v in check.CHECKED),
        "unsupported_rounds": sum(1 for v in verdicts if v in (check.UNSUPPORTED, check.OUT_OF_FRAGMENT)),
        "ineffective_rounds": verdicts.count(check.INEFFECTIVE),
        "constraint_rounds": verdicts.count(check.CONSTRAINT),
        "parse_failures": verdicts.count(check.PARSE_FAILURE),
        "agent_errors": verdicts.count("agent_error"),
        "end": task["end"],
    }
    if task["instruction"] == "fix_bug":
        row["bug_caught"] = row["confirmed"] > 0
        row["bug_fixed"] = certified_round is not None
    if task["instruction"] == "evolve":
        # Caught: an answer was refuted, by a confirmed counterexample or as ineffective; fixed: certified after that.
        caught = [i for i, r in enumerate(task["rounds"]) if r.get("verdict") == check.INEFFECTIVE or
                  (r.get("counterexample") or {}).get("confirmed")]  # fmt: skip
        row["evolve_caught"] = bool(caught)
        row["evolve_fixed"] = bool(caught) and certified_round is not None and certified_round - 1 > caught[0]
    return row


def _aggregate(rows: list[dict[str, Any]]) -> dict[str, Any]:
    checked = sum(r["checked_rounds"] for r in rows)
    unsupported = sum(r["unsupported_rounds"] for r in rows)
    seeded = [r for r in rows if r["instruction"] == "fix_bug"]
    evolved = [r for r in rows if r["instruction"] == "evolve"]
    by_instruction: dict[str, dict[str, int]] = {}
    for r in rows:
        entry = by_instruction.setdefault(r["instruction"], {"tasks": 0, "round_1": 0, "after_feedback": 0, "never": 0})
        entry["tasks"] += 1
        entry[_outcome(r)] += 1
    return {
        "tasks": len(rows),
        "certified_round_1": sum(1 for r in rows if _outcome(r) == "round_1"),
        "certified_after_feedback": sum(1 for r in rows if _outcome(r) == "after_feedback"),
        "never_certified": sum(1 for r in rows if _outcome(r) == "never"),
        "rounds": sum(r["rounds"] for r in rows),
        "checked_rounds": checked,
        "counterexamples": sum(r["counterexamples"] for r in rows),
        "counterexamples_confirmed": sum(r["confirmed"] for r in rows),
        "checker_bugs": sum(r["checker_bugs"] for r in rows),
        "unsupported_rounds": unsupported,
        "unsupported_rate": round(unsupported / checked, 4) if checked else None,
        "ineffective_rounds": sum(r["ineffective_rounds"] for r in rows),
        "constraint_rounds": sum(r["constraint_rounds"] for r in rows),
        "parse_failures": sum(r["parse_failures"] for r in rows),
        "agent_errors": sum(r["agent_errors"] for r in rows),
        "seeded_tasks": len(seeded),
        "seeded_caught": sum(1 for r in seeded if r["bug_caught"]),
        "seeded_fixed": sum(1 for r in seeded if r["bug_fixed"]),
        "evolve_tasks": len(evolved),
        "evolve_caught": sum(1 for r in evolved if r["evolve_caught"]),
        "evolve_fixed": sum(1 for r in evolved if r["evolve_fixed"]),
        "by_instruction": by_instruction,
    }


def _outcome(row: dict[str, Any]) -> str:
    if row["certified_round"] is None:
        return "never"
    return "round_1" if row["certified_round"] == 1 else "after_feedback"


def render(summary: dict[str, Any]) -> str:
    lines = [f"agent: {a.get('model')} at {a.get('base_url')}, reasoning effort {a.get('reasoning_effort') or 'unset'}"
             for a in summary.get("agents", []) if isinstance(a, dict)]  # fmt: skip
    lines += ["| task | rounds | verdicts | certified at | counterexamples (confirmed) | caught | fixed |",
              "|---|---|---|---|---|---|---|"]  # fmt: skip
    for r in summary["tasks"]:
        caught = fixed = ""
        if r["instruction"] == "fix_bug":
            caught, fixed = ("yes" if r["bug_caught"] else "no"), ("yes" if r["bug_fixed"] else "no")
        if r["instruction"] == "evolve":
            caught, fixed = ("yes" if r["evolve_caught"] else "no"), ("yes" if r["evolve_fixed"] else "no")
        lines.append(
            f"| {r['task_id']} | {r['rounds']} | {' > '.join(map(str, r['verdicts']))} | "
            f"{r['certified_round'] or 'never'} | {r['counterexamples']} ({r['confirmed']}) | {caught} | {fixed} |"
        )
    a = summary["aggregate"]
    rate = "n/a" if a["unsupported_rate"] is None else f"{100 * a['unsupported_rate']:.1f}%"
    lines += [
        "",
        f"tasks: {a['tasks']}",
        f"certified at round 1: {a['certified_round_1']}",
        f"certified after feedback: {a['certified_after_feedback']}",
        f"never certified: {a['never_certified']}",
        f"counterexamples: {a['counterexamples']}, confirmed by CPython: {a['counterexamples_confirmed']}, "
        f"checker bugs (not confirmed): {a['checker_bugs']}",
        f"checker unsupported rate: {rate} ({a['unsupported_rounds']} of {a['checked_rounds']} checked rounds)",
        f"parse failures: {a['parse_failures']}, agent errors: {a['agent_errors']}",
        f"ineffective rounds: {a['ineffective_rounds']}, rounds against the instruction's constraint: "
        f"{a['constraint_rounds']}",
        f"seeded bugs: {a['seeded_tasks']} tasks, caught by a counterexample: {a['seeded_caught']}, "
        f"fixed: {a['seeded_fixed']}",
        f"evolutions: {a['evolve_tasks']} tasks, an answer refuted (counterexample or ineffective): "
        f"{a['evolve_caught']}, certified after that: {a['evolve_fixed']}",
    ]
    for name, e in sorted(a["by_instruction"].items()):
        lines.append(f"  {name}: {e['tasks']} tasks, round 1: {e['round_1']}, after feedback: "
                     f"{e['after_feedback']}, never: {e['never']}")  # fmt: skip
    return "\n".join(lines)

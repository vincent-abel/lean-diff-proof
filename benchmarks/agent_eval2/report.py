"""The report of the experiment: paired comparisons of the arms, ticket by ticket.

Every scored run leaves its score in the log of its run directory (`log.jsonl`, the `score` record).
The report reads them all and compares the arms two by two, on the tickets they share:

- the mean share of intended changes reproduced and the mean number of regressions shipped, per arm;
- the difference of the two arms per ticket, with a bootstrap confidence interval: the tickets are
  resampled with replacement, `RESAMPLES` times, and the interval holds the central 95% of the
  differences;
- McNemar's exact test on the regressions shipped: a ticket is discordant when one arm shipped a
  regression and the other did not, and the p-value is the two-sided binomial one on the discordant
  tickets.

A run whose candidate the real server refused (it does not load) is scored, as `score.py` says: no
change reproduced, every stable probe a regression. It enters the comparisons like any other run,
and the tables count the refused runs apart. A run whose score is missing (the scorer needed root,
Docker or a model that were not there) is reported as an error, and it does not enter the
comparisons.
"""

from __future__ import annotations

import json
import math
import random
from collections import defaultdict
from pathlib import Path
from typing import Any

from agent_eval2.workspace import ARMS

RESAMPLES = 2000


def read_scores(eval_dir: Path, tickets: list[str] | None = None) -> list[dict[str, Any]]:
    """The last `score` record of every run directory of an evaluation: a run scored twice counts once."""
    rows: dict[tuple[str, str, int], dict[str, Any]] = {}
    runs = eval_dir / "runs"
    if not runs.is_dir():
        return []
    for log in sorted(runs.glob("*/*/*/log.jsonl")):
        for line in log.read_text(encoding="utf-8").splitlines():
            record = json.loads(line)
            if record.get("type") == "score":
                rows[(record["ticket_id"], record["arm"], record.get("seed", 0))] = record
    found = list(rows.values())
    if tickets is not None:
        found = [row for row in found if row["ticket_id"] in tickets]
    return found


def _regressions(row: dict[str, Any]) -> int:
    return row.get("regressions") or 0


def _scored(row: dict[str, Any]) -> bool:
    """Whether a run has a score: not an error of the runner. A refused candidate is scored."""
    return not row.get("error") and row.get("n_probes") is not None


def _reproduced_share(row: dict[str, Any]) -> float | None:
    n_change = row.get("n_change", 0)
    if not n_change:
        return None
    return row.get("reproduced", 0) / n_change


def per_ticket(eval_dir: Path, arm: str, seed: int | None = None) -> dict[str, dict[str, Any]]:
    """The scores of one arm, by ticket; a seed names one of them, else the rows are summed."""
    out: dict[str, dict[str, Any]] = defaultdict(lambda: {"regressions": 0, "reproduced": 0, "n_change": 0,
                                                          "n_stable": 0, "refused": 0, "runs": 0})
    for row in read_scores(eval_dir):
        if row.get("arm") != arm or not _scored(row):
            continue
        if seed is not None and row.get("seed") != seed:
            continue
        cell = out[row["ticket_id"]]
        cell["runs"] += 1
        cell["regressions"] += _regressions(row)
        cell["reproduced"] += row.get("reproduced") or 0
        cell["n_change"] += row.get("n_change") or 0
        cell["n_stable"] += row.get("n_stable") or 0
        cell["refused"] += 1 if row.get("refused") else 0
    return dict(out)


def arm_summary(eval_dir: Path, arms: tuple[str, ...] = ARMS) -> dict[str, dict[str, float]]:
    """The totals of every arm: tickets, scored runs, regressions, reproduced share, refused runs
    (scored, and counted in the totals), error runs (not scored)."""
    out: dict[str, dict[str, float]] = {}
    for arm in arms:
        every = [row for row in read_scores(eval_dir) if row.get("arm") == arm]
        scores = [row for row in every if _scored(row)]
        tickets = {row["ticket_id"] for row in scores}
        n_change = sum(row.get("n_change") or 0 for row in scores)
        out[arm] = {
            "tickets": len(tickets), "runs": len(scores),
            "regressions": sum(_regressions(row) for row in scores),
            "reproduced_share": (sum(row.get("reproduced") or 0 for row in scores) / n_change) if n_change else 0.0,
            "refused": sum(1 for row in scores if row.get("refused")),
            "errors": len(every) - len(scores),
        }
    return out


def mcnemar_exact(b: int, c: int) -> float:
    """The two-sided p-value of the exact McNemar test on `b` and `c` discordant tickets."""
    n = b + c
    if n == 0:
        return 1.0
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1)) / 2**n
    return min(1.0, 2 * tail)


def bootstrap_paired(pairs: list[tuple[float, float]], resamples: int = RESAMPLES,
                     seed: int = 0) -> tuple[float, float, float]:
    """The mean difference of paired numbers, and the central 95% interval of a bootstrap on tickets."""
    if not pairs:
        return 0.0, 0.0, 0.0
    observed = sum(a - b for a, b in pairs) / len(pairs)
    rng = random.Random(seed)
    means = []
    for _ in range(resamples):
        sample = [pairs[rng.randrange(len(pairs))] for _ in pairs]
        means.append(sum(a - b for a, b in sample) / len(sample))
    means.sort()
    lo = means[max(0, int(0.025 * resamples))]
    hi = means[min(resamples - 1, int(0.975 * resamples))]
    return observed, lo, hi


def paired_comparison(eval_dir: Path, arm_a: str, arm_b: str) -> dict[str, Any]:
    """The two arms on the tickets they share: differences, bootstrap intervals, McNemar."""
    tickets = sorted(set(per_ticket(eval_dir, arm_a)) & set(per_ticket(eval_dir, arm_b)))
    a, b = per_ticket(eval_dir, arm_a), per_ticket(eval_dir, arm_b)
    rep_pairs, reg_pairs = [], []
    discordant = [0, 0]        # a shipped and b did not; b shipped and a did not
    for tid in tickets:
        ra, rb = a[tid], b[tid]
        share_a = ra["reproduced"] / ra["n_change"] if ra["n_change"] else 0.0
        share_b = rb["reproduced"] / rb["n_change"] if rb["n_change"] else 0.0
        rep_pairs.append((share_a, share_b))
        reg_pairs.append((float(ra["regressions"]), float(rb["regressions"])))
        a_shipped, b_shipped = ra["regressions"] > 0, rb["regressions"] > 0
        if a_shipped and not b_shipped:
            discordant[0] += 1
        elif b_shipped and not a_shipped:
            discordant[1] += 1
    return {
        "tickets": len(tickets),
        "reproduced_diff": bootstrap_paired(rep_pairs),
        "regressions_diff": bootstrap_paired(reg_pairs),
        "mcnemar": {"a_only": discordant[0], "b_only": discordant[1], "p": mcnemar_exact(*discordant)},
        "refused": (sum(a[tid]["refused"] for tid in tickets), sum(b[tid]["refused"] for tid in tickets)),
    }


def render_markdown(eval_dir: Path, arms: tuple[str, ...] = ARMS) -> str:
    """The report as markdown: one table per arm, one per pair of arms."""
    lines = ["# Agent experiment: report", ""]
    summary = arm_summary(eval_dir, arms)
    lines += ["| arm | tickets | runs | regressions shipped | intended changes reproduced | refused runs | error runs |",
              "|---|---|---|---|---|---|---|"]
    for arm in arms:
        row = summary.get(arm)
        if row is None:
            continue
        lines.append(f"| {arm} | {row['tickets']:.0f} | {row['runs']:.0f} | {row['regressions']:.0f} | "
                     f"{row['reproduced_share']:.2f} | {row['refused']:.0f} | {row['errors']:.0f} |")
    for i, arm_a in enumerate(arms):
        for arm_b in arms[i + 1:]:
            comp = paired_comparison(eval_dir, arm_a, arm_b)
            if not comp["tickets"]:
                continue
            rep, reg, mc = comp["reproduced_diff"], comp["regressions_diff"], comp["mcnemar"]
            lines += [
                "",
                f"## {arm_a} vs {arm_b} ({comp['tickets']} tickets)",
                "",
                f"- reproduced share, {arm_a} - {arm_b}: {rep[0]:+.2f} "
                f"[{rep[1]:+.2f}, {rep[2]:+.2f}] (bootstrap, 95%)",
                f"- regressions shipped, {arm_a} - {arm_b}: {reg[0]:+.2f} per ticket "
                f"[{reg[1]:+.2f}, {reg[2]:+.2f}] (bootstrap, 95%)",
                f"- McNemar on regressions shipped: {mc['a_only']} ticket(s) for {arm_a} only, "
                f"{mc['b_only']} for {arm_b} only, exact two-sided p = {mc['p']:.3f}",
                f"- refused candidates: {comp['refused'][0]} run(s) of {arm_a}, {comp['refused'][1]} of {arm_b} "
                "(counted above as regressions shipped)",
            ]
    return "\n".join(lines) + "\n"
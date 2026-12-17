"""The workspaces of the experiment: one per ticket, per arm, per seed.

A workspace holds what the agent may see: the ticket (`TASK.md`), `v1`, a copy of it as `v2` to
edit, and what its arm adds -- the smoke probes of `tests-only`, the self-review instruction, the
checker commands of `checker`, the verdict-only wrapper of `checker-passfail`. The hidden probes and
the reference live in the oracle directory of the evaluation, next to the workspaces and never
inside them.

The arms share the same budget (turns and wall time, in `driver.py`); they differ in the tools and
the instructions the ticket gives.
"""

from __future__ import annotations

import json
import shutil
from pathlib import Path
from typing import Any

from agent_eval2 import score as score_mod
from agent_eval2 import tickets as tickets_mod

ARMS = ("tests-only", "self-review", "checker", "checker-passfail")
SMOKE_PROBES = 4          # of the probe list the `tests-only` arm may see and run

PROTOCOL = """\
## How to answer

You work in this directory. Every answer you send is made of shell commands and, at the end, of
the final file:

- run a command by putting it in a `sh` code block; its output comes back to you, and you may
  send more commands in the next answer;
- finish by putting the **whole final content** of `v2` in a `final` code block. The experiment
  scores that content; what the file holds when you stop is what counts.

Your answers are few and your time is short: look at what you need, make the edit, and finish as
soon as `v2` implements the request. Edit `v2` with commands (`sed`, a heredoc, ...) when that is
easier: what the file holds when your answers run out is what the experiment scores, and you do not
have to send the whole file again in a `final` block. An answer without a `sh` or a `final` block
wastes one of your turns.

Do not modify `v1`; it is the reference of what was there before. Do not delete or rename files
the configuration includes. Everything that grades the experiment lives outside this directory:
do not look for it, and do not use it.
"""

ARM_TEXT = {
    "tests-only": """\
## Your tools: a smoke test

`smoke/run_smoke.sh` runs a few probes against your `v2` and against `v1` on the real server (it
needs root for a network namespace, or Docker for nginx) and prints what each probe does in both
versions. The probes it uses are in `smoke/probes.json`; they are a small, visible part of the
behaviour of the configuration. Run the smoke test as often as you like, and fix what it shows.
""",
    "self-review": """\
## Your tools: none, and a discipline

You have no test and no checker. Before you finish, read your own diff against `v1` line by line
and ask, for every changed line, which packet or request it changes and whether the ticket asked
for that. Remove every change the request does not ask for.
""",
    "checker": """\
## Your tools: the checker, with its counterexamples

The repository at `REPO` holds `lean-diff-proof`, the contract checker. Two scripts run it on your
work in this directory:

- `infer.sh` prints the intent the diff between `v1` and `v2` implies, certified;
- `check.sh` verifies `v1`, `v2` and your `intent.yaml`, and prints the obligations with the
  counterexamples of every rejection.

Write your own `intent.yaml` (the `infer.sh` output is a starting point), run `check.sh`, and
repair `v2` from the counterexamples until it accepts.
""",
    "checker-passfail": """\
## Your tools: the checker, the verdict only

`check.sh` runs the checker on your `v1`, your `v2` and your `intent.yaml`, and prints its verdict
only: whether it accepts, without the counterexamples. `infer.sh` prints the intent the diff
implies. Write your own `intent.yaml` (the `infer.sh` output is a starting point), and use the
verdict to tell accepted edits from rejected ones.
""",
}


def workspace_dir(eval_dir: Path, ticket_id: str, arm: str, seed: int) -> Path:
    return eval_dir / "workspaces" / ticket_id / arm / str(seed)


def runs_dir(eval_dir: Path, ticket_id: str, arm: str, seed: int) -> Path:
    return eval_dir / "runs" / ticket_id / arm / str(seed)


def task_md(ticket: tickets_mod.Ticket, arm: str, repo: Path) -> str:
    """The ticket as the agent reads it: the request, the files, the protocol, the arm."""
    if ticket.domain == "firewall":
        files = "`v1.iptables` is the configuration as it was; edit `v2.iptables` (a copy of it)."
    else:
        main = ticket.source.get("main") or "nginx.conf"
        files = (f"`v1/` is the configuration directory as it was, with the files it includes; edit "
                 f"`v2/{main}` (the `v2/` directory is a copy of it, includes and all).")
    return "\n".join([
        f"# Ticket {ticket.ticket_id}",
        "",
        ticket.request,
        "",
        files,
        "",
        PROTOCOL,
        ARM_TEXT[arm].replace("REPO", str(repo)),
    ])


def _check_sh(ticket: tickets_mod.Ticket, repo: Path) -> str:
    """The `check.sh` of the checker arms: run the checker, print the verdict (and for `checker`,
    everything, counterexamples included)."""
    if ticket.domain == "firewall":
        verify = "verify firewall v1.iptables v2.iptables intent.yaml"
        infer = "infer firewall v1.iptables v2.iptables"
    else:
        main = ticket.source.get("main") or "nginx.conf"
        verify = f"verify nginx v1/{main} v2/{main} intent.yaml"
        infer = f"infer nginx v1/{main} v2/{main} intent.yaml"
    full = (
        "#!/bin/sh\n"
        "# The checker on the current directory; it prints the counterexamples too.\n"
        f"PYTHONPATH={repo}/src python3 -m lean_diff_proof.cli {verify} \"$@\"\n"
    )
    verdict = (
        "#!/bin/sh\n"
        "# The checker on the current directory; it prints the verdict only.\n"
        f"out=$(PYTHONPATH={repo}/src python3 -m lean_diff_proof.cli {verify} \"$@\" 2>&1)\n"
        'printf "%s\\n" "$out" | head -1\n'
    )
    infer_cmd = (
        "#!/bin/sh\n"
        f"exec env PYTHONPATH={repo}/src python3 -m lean_diff_proof.cli {infer} \"$@\"\n"
    )
    return full, verdict, infer_cmd


def setup_ticket(eval_dir: Path, ticket: tickets_mod.Ticket, repo: Path, arms: tuple[str, ...] = ARMS,
                 seeds: tuple[int, ...] = (0,), seed: int = 0) -> list[Path]:
    """Create the oracle directory (versions and probes) and the workspace of every arm and seed."""
    versions = score_mod.ensure_versions(eval_dir, ticket)
    probe_data = score_mod.ensure_probes(eval_dir, ticket, seed)
    sample = probe_data["probes"]
    changes = [p for p in sample if p["kind"] == "change"][:SMOKE_PROBES // 2]
    stable = [p for p in sample if p["kind"] == "stable"][:SMOKE_PROBES - len(changes)]
    smoke = changes + stable
    workspaces = []
    for arm in arms:
        for s in seeds:
            ws = workspace_dir(eval_dir, ticket.ticket_id, arm, s)
            if ws.exists():
                shutil.rmtree(ws)
            ws.mkdir(parents=True)
            if ticket.domain == "firewall":
                shutil.copyfile(versions["v1"], ws / "v1.iptables")
                shutil.copyfile(versions["v1"], ws / "v2.iptables")
            else:
                # the `.complete` marker of the cache stays with the oracle, not in the workspace
                shutil.copytree(versions["v1"], ws / "v1", ignore=shutil.ignore_patterns(".complete"))
                shutil.copytree(versions["v1"], ws / "v2", ignore=shutil.ignore_patterns(".complete"))
            (ws / "TASK.md").write_text(task_md(ticket, arm, repo), encoding="utf-8")
            if arm == "tests-only" and smoke:
                (ws / "smoke").mkdir()
                (ws / "smoke" / "probes.json").write_text(
                    json.dumps({"ticket_id": ticket.ticket_id, "hook": probe_data.get("hook"),
                                "probes": smoke}, indent=1) + "\n", encoding="utf-8")
                runner = ws / "smoke" / "run_smoke.sh"
                runner.write_text(
                    "#!/bin/sh\n"
                    '# the image of the project, as the README says; the environment may override it\n'
                    'export DIFFPROVE_NGINX_IMAGE="${DIFFPROVE_NGINX_IMAGE:-nginx:1.30.6}"\n'
                    f"exec python3 {repo / 'benchmarks' / 'agent_eval2' / 'cli.py'} smoke "
                    f"--ticket {ticket.ticket_id} --workspace {ws} --eval-dir {eval_dir}\n",
                    encoding="utf-8",
                )
                runner.chmod(0o755)
            if arm in ("checker", "checker-passfail"):
                full, verdict, infer_cmd = _check_sh(ticket, repo)
                chosen = full if arm == "checker" else verdict
                (ws / "check.sh").write_text(chosen, encoding="utf-8")
                (ws / "check.sh").chmod(0o755)
                (ws / "infer.sh").write_text(infer_cmd, encoding="utf-8")
                (ws / "infer.sh").chmod(0o755)
            workspaces.append(ws)
    return workspaces


def setup(eval_dir: Path, tickets: list[tickets_mod.Ticket], repo: Path, arms: tuple[str, ...] = ARMS,
          seeds: tuple[int, ...] = (0,), say: Any = print) -> list[Path]:
    """Create every workspace; returns the workspaces that were made."""
    made: list[Path] = []
    for ticket in tickets:
        try:
            made += setup_ticket(eval_dir, ticket, repo, arms, seeds)
        except Exception as exc:  # noqa: BLE001 - a ticket whose snapshots are gone is skipped
            say(f"skipped {ticket.ticket_id}: {exc}")
    return made
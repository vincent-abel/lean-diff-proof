"""Command lines of `scripts/agent_loop.py` (a run) and `scripts/agent_loop_report.py` (its summary)."""

from __future__ import annotations

import argparse
import itertools
import json
import os
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

from lean_diff_proof.agent_loop import report, tasks
from lean_diff_proof.agent_loop.agent import ChatClient, load_config
from lean_diff_proof.agent_loop.loop import DEFAULT_MAX_ROUNDS, run


def default_results_root() -> Path:
    cache = os.environ.get("XDG_CACHE_HOME") or str(Path.home() / ".cache")
    return Path(cache) / "lean-diff-proof" / "agent-loop"


def run_main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run the loop between an agent and the verified Python checker.")
    parser.add_argument("--results", type=Path, help="results directory (default: a new one under "
                        "~/.cache/lean-diff-proof/agent-loop)")  # fmt: skip
    parser.add_argument("--config", type=Path, help="configuration file (default: agent_loop.local.json, "
                        "else agent_loop.json)")  # fmt: skip
    parser.add_argument("--source", default="fixtures", help="task source: fixtures (default), corpus, loops, "
                        "evolve, files:A.py,B.py or package.module:name, or several joined by +")  # fmt: skip
    parser.add_argument("--instructions", default=",".join(tasks.DEFAULT_INSTRUCTIONS),
                        help=f"comma-separated, among {', '.join(tasks.INSTRUCTIONS)} "
                        f"(default: {','.join(tasks.DEFAULT_INSTRUCTIONS)})")  # fmt: skip
    parser.add_argument("--max-rounds", type=int, default=DEFAULT_MAX_ROUNDS, help="agent calls per task (default 3)")
    parser.add_argument("--limit", type=int, help="run at most this many tasks")
    parser.add_argument("--match", help="only the tasks whose id matches this regular expression")
    parser.add_argument("--checker-timeout", type=float, default=60.0, help="seconds per checker call (default 60)")
    parser.add_argument("--list", action="store_true", help="print the tasks and stop, without calling the agent")
    args = parser.parse_args(argv)

    instructions = [i for i in args.instructions.split(",") if i]
    unknown = set(instructions) - set(tasks.INSTRUCTIONS)
    if unknown or args.max_rounds < 1:
        parser.error(f"unknown instructions: {', '.join(sorted(unknown))}" if unknown else "--max-rounds must be >= 1")
    config = load_config(args.config)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    results = args.results or default_results_root() / f"{stamp}-{re.sub(r'[^A-Za-z0-9._-]', '_', config.model)}"
    results.mkdir(parents=True, exist_ok=True)

    pattern = re.compile(args.match) if args.match else None
    selected = tasks.build_tasks(tasks.load_source(args.source), instructions, results / "work" / "seed",
                                 args.checker_timeout, pattern.search if pattern else None)  # fmt: skip
    task_list = list(itertools.islice(selected, args.limit))
    if args.list:
        for t in task_list:
            print(t.task_id)
        print(f"{len(task_list)} tasks", file=sys.stderr)
        return 0
    print(f"agent: {config.model} at {config.base_url} ({config.source}); {len(task_list)} tasks; "
          f"results: {results}", file=sys.stderr)  # fmt: skip
    log = run(task_list, ChatClient(config), results, config.public(), args.max_rounds, args.checker_timeout,
              progress=sys.stderr)  # fmt: skip
    print(report.render(report.summarize(report.read_log(log))))
    return 0


def report_main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Summarize a results directory of scripts/agent_loop.py.")
    parser.add_argument("results", type=Path, help="results directory, or its agent_loop.jsonl")
    parser.add_argument("--json", action="store_true", help="print the summary as JSON")
    args = parser.parse_args(argv)
    summary = report.summarize(report.read_log(args.results))
    print(json.dumps(summary, indent=2) if args.json else report.render(summary))
    return 0

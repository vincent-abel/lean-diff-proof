"""The command line of the agent experiment.

    python3 benchmarks/agent_eval2/cli.py mine [--domain fw|ng|both|none] [--results PATH] [--cap SERIES=N]
    python3 benchmarks/agent_eval2/cli.py setup [--dir EVAL] [--arms ...] [--seeds ...]
    python3 benchmarks/agent_eval2/cli.py oracle [--dir EVAL] [--filter SUB] [--recompute]
    python3 benchmarks/agent_eval2/cli.py run [--dir EVAL] [--arms ...] [--seeds ...] [--filter SUB]
    python3 benchmarks/agent_eval2/cli.py score [--dir EVAL] [--filter SUB] [--recompute]
    python3 benchmarks/agent_eval2/cli.py smoke --ticket TID --workspace WS [--eval-dir EVAL]
    python3 benchmarks/agent_eval2/cli.py report [--dir EVAL] [--out FILE]

`mine` writes `tickets.json` (see `tickets.py`); `setup` materializes the oracle of every ticket
and creates the workspaces; `oracle` runs v1 and the reference on the real servers and lists the
tickets that no probe shows changed; `run` plays the workspaces with the model of `models.json`; `score`
runs the candidates on the real servers and writes the score into the log of every run; `smoke`
is what `tests-only` runs; `report` compares the arms. `EVAL` is the evaluation directory,
`~/.cache/ldp-tmp/agent-eval2` by default: workspaces, oracle and logs live there, never in the
repository.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

BENCH = Path(__file__).resolve().parent.parent
if str(BENCH) not in sys.path:
    sys.path.insert(0, str(BENCH))

from agent_eval2 import ROOT  # noqa: E402  (puts src and tests on the path)
from agent_eval2 import driver, report, score, tickets, workspace  # noqa: E402

DEFAULT_EVAL = Path.home() / ".cache" / "ldp-tmp" / "agent-eval2"


def _tickets(args: argparse.Namespace) -> list[tickets.Ticket]:
    path = Path(args.tickets) if getattr(args, "tickets", None) else tickets.TICKETS_FILE
    if not path.is_file():
        raise SystemExit(f"no tickets in {path}; run `mine` first")
    found = tickets.load_tickets(path)
    if getattr(args, "filter", None):
        found = [t for t in found if args.filter in t.ticket_id]
    if not found:
        raise SystemExit("no ticket matches")
    return found


def cmd_mine(args: argparse.Namespace) -> int:
    out = Path(args.out) if args.out else tickets.TICKETS_FILE
    found: list[tickets.Ticket] = []
    kept: list[tickets.Ticket] = []
    if out.is_file() and args.domain != "both":
        # mining one domain keeps the tickets of the others
        wanted = {"fw": "firewall", "ng": "nginx"}.get(args.domain)
        kept = [t for t in tickets.load_tickets(out) if t.domain != wanted]
    if args.domain in ("fw", "both"):
        from agent_eval2.corpus import corpus_hint, corpus_root

        if not corpus_root().is_dir():
            raise SystemExit(f"firewall mining needs the corpus: {corpus_hint()}")
        found += tickets.mine_firewall(corpus_root(), time_limit_s=args.time_limit)
    if args.domain in ("ng", "both"):
        results = Path(args.results) if args.results else None
        if results is None:
            import importlib.util

            spec = importlib.util.spec_from_file_location(
                "nginx_history_mod", ROOT / "tests" / "baselines" / "nginx_history.py")
            assert spec and spec.loader
            nh = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(nh)
            results = Path(nh.results_path(False))
        if not results.is_file():
            raise SystemExit(f"no nginx results in {results}; run `tests/baselines/nginx_history.py run`")
        found += tickets.mine_nginx(results)
    if args.max_nginx:
        nginx_tickets = [t for t in found if t.domain == "nginx"]
        drop = {t.ticket_id for t in nginx_tickets[args.max_nginx:]}
        found = [t for t in found if t.ticket_id not in drop]
    every = tickets.drop_unobservable([*kept, *found])
    for cap in args.cap or ():
        series, _, count = cap.partition("=")
        before = len(every)
        every = tickets.cap_series(every, series, int(count))
        print(f"kept {int(count)} of the {before - len(every) + int(count)} tickets of {series}")
    tickets.write_tickets(every, out)
    print(f"{len(every)} tickets in {out} "
          f"({sum(t.domain == 'firewall' for t in every)} firewall, "
          f"{sum(t.domain == 'nginx' for t in every)} nginx)")
    return 0


def cmd_setup(args: argparse.Namespace) -> int:
    eval_dir = Path(args.dir)
    made = workspace.setup(eval_dir, _tickets(args), ROOT, tuple(args.arms.split(",")),
                           tuple(int(s) for s in args.seeds.split(",")))
    print(f"{len(made)} workspaces under {eval_dir / 'workspaces'}")
    return 0


def cmd_run(args: argparse.Namespace) -> int:
    eval_dir = Path(args.dir)
    config = driver.load_models_config(Path(args.config) if args.config else None,
                                       say=lambda m: print(m, file=sys.stderr))
    done = 0
    for ticket in _tickets(args):
        for arm in args.arms.split(","):
            for seed in (int(s) for s in args.seeds.split(",")):
                ws = workspace.workspace_dir(eval_dir, ticket.ticket_id, arm, seed)
                if not (ws / "TASK.md").is_file():
                    print(f"skipped {ticket.ticket_id} [{arm}/{seed}]: no workspace; run `setup`")
                    continue
                if args.limit and done >= args.limit:
                    print(f"stopped at {args.limit} run(s)")
                    return 0
                run_dir = workspace.runs_dir(eval_dir, ticket.ticket_id, arm, seed)
                run_dir.mkdir(parents=True, exist_ok=True)
                driver.run_workspace(ticket, ws, config, run_dir / driver.LOG_NAME, arm, seed,
                                     max_turns=args.turns, wall_s=args.wall, say=print)
                done += 1
    return 0


def cmd_score(args: argparse.Namespace) -> int:
    eval_dir = Path(args.dir)
    for ticket in _tickets(args):
        for arm in args.arms.split(","):
            for seed in (int(s) for s in args.seeds.split(",")):
                run_dir = workspace.runs_dir(eval_dir, ticket.ticket_id, arm, seed)
                log = run_dir / driver.LOG_NAME
                if not log.is_file():
                    continue
                v2 = driver.v2_path(ticket, workspace.workspace_dir(eval_dir, ticket.ticket_id, arm, seed))
                if not v2.is_file():
                    print(f"{ticket.ticket_id} [{arm}/{seed}]: no v2 to score")
                    continue
                try:
                    result = score.score(eval_dir, ticket, v2, seed, recompute=args.recompute)
                except Exception as exc:  # noqa: BLE001 - no root, no docker: the run stays unscored
                    print(f"{ticket.ticket_id} [{arm}/{seed}]: the scorer failed: {exc}")
                    result = {"error": str(exc)}
                record = {"type": "score", "ticket_id": ticket.ticket_id, "arm": arm, "seed": seed,
                          "n_probes": result.get("n_probes"), "n_change": result.get("n_change"),
                          "n_stable": result.get("n_stable"), "reproduced": result.get("reproduced"),
                          "regressions": result.get("regressions"),
                          "regression_probes": result.get("regression_probes"),
                          "counts": result.get("counts"), "v2_sha256": result.get("v2_sha256"),
                          "refused": result.get("refused", False), "refusal": result.get("refusal"),
                          "error": result.get("error")}
                rows = result.get("rows")
                if rows:
                    detail = run_dir / "score.json"
                    detail.write_text(json.dumps(result, indent=1) + "\n", encoding="utf-8")
                with log.open("a", encoding="utf-8") as stream:
                    stream.write(json.dumps(record, ensure_ascii=False) + "\n")
                shown = result.get("counts", result.get("error"))
                print(f"{ticket.ticket_id} [{arm}/{seed}]: {'refused, ' if result.get('refused') else ''}{shown}")
    return 0


def cmd_oracle(args: argparse.Namespace) -> int:
    """The oracle of every ticket on the real servers, and the tickets it shows no change for."""
    eval_dir = Path(args.dir)
    without = []
    for ticket in _tickets(args):
        try:
            oracle = score.expected(eval_dir, ticket, recompute=args.recompute)
        except Exception as exc:  # noqa: BLE001 - no root, no docker, or a ticket without oracle
            print(f"{ticket.ticket_id}: the oracle failed: {exc}")
            without.append(ticket.ticket_id)
            continue
        found = score.change_probes(oracle)
        print(f"{ticket.ticket_id}: {len(oracle['kinds'])} probes, {len(found)} change probe(s)")
        if not found:
            without.append(ticket.ticket_id)
    if without:
        print(f"{len(without)} ticket(s) without a change probe: {', '.join(without)}")
        return 1
    return 0


def cmd_smoke(args: argparse.Namespace) -> int:
    """What `tests-only` runs: the visible probes on v1 and on the workspace's v2."""
    eval_dir = Path(args.eval_dir)
    ticket = next((t for t in tickets.load_tickets() if t.ticket_id == args.ticket), None)
    if ticket is None:
        raise SystemExit(f"no ticket {args.ticket}")
    ws = Path(args.workspace)
    smoke = json.loads((ws / "smoke" / "probes.json").read_text(encoding="utf-8"))["probes"]
    if ticket.domain == "firewall":
        from agent_eval2 import kernel
        from agent_eval2 import probes as probes_mod

        hook = smoke[0]["hook"] if smoke else ticket.chain
        networks = probes_mod.job_networks(smoke, hook, ticket.data.get("ifaces"))
        answers = {}
        for name, path in (("v1", ws / "v1.iptables"), ("v2", ws / "v2.iptables")):
            try:
                answers[name] = kernel.run_version(path.read_text(encoding="utf-8"), hook, smoke, networks)
            except (RuntimeError, OSError) as exc:
                answers[name] = None
                print(f"{name}: the kernel run failed: {exc}")
        for i, probe in enumerate(smoke):
            line = f"{probe['id']} [{probe['kind']}] {probe.get('why', '')}: "
            outs = []
            for name in ("v1", "v2"):
                if answers[name] is None:
                    outs.append("error")
                else:
                    outs.append(",".join(str(x) for x in kernel.outcome(answers[name][i], hook)))
            print(line + "v1=(" + outs[0] + ") v2=(" + outs[1] + ")")
    else:
        import tempfile

        from differential import nginx_real

        main = ticket.source.get("main") or "nginx.conf"
        try:
            with tempfile.TemporaryDirectory() as tmp:
                runs = score.run_nginx(ticket, {"probes": smoke},
                                       {"v1": ws / "v1" / main, "reference": ws / "v2" / main},
                                       Path(tmp).resolve())
        except nginx_real.NginxUnavailable as exc:
            raise SystemExit(f"no real nginx for the smoke test: {exc}")
        for i, probe in enumerate(smoke):
            print(f"{probe['id']} [{probe['kind']}] {probe.get('why', '')}: "
                  f"v1={runs['v1'][i]!r} v2={runs['reference'][i]!r}")
    return 0


def cmd_report(args: argparse.Namespace) -> int:
    text = report.render_markdown(Path(args.dir), tuple(args.arms.split(",")))
    if args.out:
        Path(args.out).write_text(text, encoding="utf-8")
        print(f"report written to {args.out}")
    else:
        print(text)
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.strip().splitlines()[0])
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("mine", help="mine the tickets of the real histories")
    p.add_argument("--domain", choices=("fw", "ng", "both", "none"), default="both",
                   help="the domain to mine again; `none` keeps the tickets and applies --cap")
    p.add_argument("--results", help="the nginx results JSONL of `nginx_history.py run`")
    p.add_argument("--out", help=f"where to write the tickets (default: {tickets.TICKETS_FILE.name})")
    p.add_argument("--max-nginx", type=int, default=0, help="keep at most this many nginx tickets")
    p.add_argument("--cap", action="append", metavar="SERIES=N",
                   help="keep at most N tickets of one Nginx series, covering its traps (repeatable)")
    p.add_argument("--time-limit", type=float, default=240.0,
                   help="seconds `infer` may take per firewall pair and chain (default: %(default)s)")
    p.set_defaults(func=cmd_mine)
    for name, help_text in (("setup", "create the workspaces"), ("run", "play the workspaces with the model"),
                            ("score", "score the final v2 of every run on the real servers")):
        p = sub.add_parser(name, help=help_text)
        p.add_argument("--dir", type=Path, default=DEFAULT_EVAL)
        p.add_argument("--tickets", help="a tickets.json file (default: the one of the package)")
        p.add_argument("--filter", help="only the tickets whose id contains this")
        p.add_argument("--arms", default=",".join(workspace.ARMS))
        p.add_argument("--seeds", default="0")
        if name == "run":
            p.add_argument("--config", help="the models config (default: models.local.json, else models.json)")
            p.add_argument("--turns", type=int, default=driver.MAX_TURNS)
            p.add_argument("--wall", type=float, default=driver.WALL_S)
            p.add_argument("--limit", type=int, default=0)
        if name == "score":
            p.add_argument("--recompute", action="store_true", help="run the oracle again")
        p.set_defaults(func={"setup": cmd_setup, "run": cmd_run, "score": cmd_score}[name])
    p = sub.add_parser("oracle", help="run v1 and the reference of every ticket on the real servers")
    p.add_argument("--dir", type=Path, default=DEFAULT_EVAL)
    p.add_argument("--tickets", help="a tickets.json file (default: the one of the package)")
    p.add_argument("--filter", help="only the tickets whose id contains this")
    p.add_argument("--recompute", action="store_true", help="run the oracle again")
    p.set_defaults(func=cmd_oracle)
    p = sub.add_parser("smoke", help="run the visible probes of one workspace")
    p.add_argument("--ticket", required=True)
    p.add_argument("--workspace", required=True, type=Path)
    p.add_argument("--eval-dir", type=Path, default=DEFAULT_EVAL)
    p.set_defaults(func=cmd_smoke)
    p = sub.add_parser("report", help="compare the arms")
    p.add_argument("--dir", type=Path, default=DEFAULT_EVAL)
    p.add_argument("--arms", default=",".join(workspace.ARMS))
    p.add_argument("--out", type=Path)
    p.set_defaults(func=cmd_report)
    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
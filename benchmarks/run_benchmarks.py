"""
Scalability benchmark: naive and compositional Lean 4 proofs, with a Z3 baseline for firewalls.

Every (domain, family, size, mode) is run several times. The script writes one row per run
(`results.csv`), one row per configuration (`summary.csv`), a LaTeX table (`table.tex`) and a
description of the machine (`environment.txt`). See `benchmarks/README.md`.
"""

from __future__ import annotations

import argparse
import csv
import math
import os
import platform
import statistics
import subprocess
import tempfile
import time
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

import yaml

from lean_diff_proof import symbolic
from lean_diff_proof.frontends import firewall, nginx
from lean_diff_proof.runner import find_lean_core_dir, run_lean_verification

try:
    import z3
except ImportError:
    z3 = None

DEFAULT_SIZES = "10,50,100,200,500"
MIN_SIZE = 3    # the generators need room for their fixed rules or routes
OUTCOMES = ("proved", "failed", "timeout")
MODE_TITLES = {
    "naive": "Naive",
    "compositional": "Compositional",
    "compiled": "Compiled",
    "z3": "Z3",
}

FIREWALL_INTENT = (
    "delta:\n"
    "  source_cidr: '10.200.0.0/16'\n"
    "  dst_port: 443\n"
    "  proto: tcp\n"
    "  expected_action: accept\n"
)
FIREWALL_NEW_RULE = "-A INPUT -p tcp -s 10.200.0.0/16 --dport 443 -j ACCEPT"
NGINX_INTENT = (
    "delta:\n"
    "  path: '/api/upload'\n"
    "  old_max_body: '4g'\n"
    "  new_max_body: '16g'\n"
    "  expected_upstream: 'http://upload_service'\n"
)

CONN_STATES = ("new", "established", "related")
OVERLAP_PORTS = (443, 22, 80, 8080)


@dataclass(frozen=True)
class Case:
    """The three input files of one verification problem."""

    v1: Path
    v2: Path
    intent: Path


@dataclass(frozen=True)
class Run:
    domain: str
    family: str
    size: int
    mode: str
    run: int
    wall_ms: float
    outcome: str
    failed_obligations: str


@dataclass(frozen=True)
class Summary:
    domain: str
    family: str
    size: int
    mode: str
    runs: int
    outcome: str        # one of OUTCOMES, or "mixed" when the runs disagree
    proved: int
    failed: int
    timeout: int
    median_ms: float
    min_ms: float
    max_ms: float


# --- Synthetic inputs -------------------------------------------------------------------------


def disjoint_firewall(n: int) -> tuple[str, str]:
    """`n` rules with distinct non-overlapping /24 sources; the new rule comes after all of them."""
    base_lines = ["-P INPUT DROP"]
    for i in range(n - 1):
        oct2 = (i // 250) + 1
        oct3 = (i % 250) + 1
        port = 8000 + (i % 1000)
        base_lines.append(f"-A INPUT -p tcp -s 10.{oct2}.{oct3}.0/24 --dport {port} -j ACCEPT")
    v1_lines = base_lines + ["-A INPUT -j DROP"]
    v2_lines = base_lines + [FIREWALL_NEW_RULE, "-A INPUT -j DROP"]
    return "\n".join(v1_lines) + "\n", "\n".join(v2_lines) + "\n"


def overlap_firewall(n: int) -> tuple[str, str]:
    """
    `n` rules in groups of three /24 sources followed by the /16 that contains them, on the same
    port, with ACCEPT and DROP mixed. Ports are shared between groups. The new rule goes in the
    middle: the rules before it are disjoint from the delta, and a DROP after it covers the delta.
    """
    fillers = []
    for i in range(n - 2):
        group, pos = divmod(i, 4)
        # The second octet stays below 200, so no group touches the delta 10.200.0.0/16
        net = f"{10 + group // 199}.{group % 199 + 1}"
        if pos < 3:
            source = f"{net}.{pos}.0/24"
            action = "ACCEPT" if pos % 2 == 0 else "DROP"
        else:
            source = f"{net}.0.0/16"
            action = "DROP" if group % 2 == 0 else "ACCEPT"
        port = OVERLAP_PORTS[group % len(OVERLAP_PORTS)]
        fillers.append(f"-A INPUT -p tcp -s {source} --dport {port} -j {action}")
    middle = len(fillers) // 2
    before = ["-P INPUT DROP"] + fillers[:middle]
    after = fillers[middle:] + ["-A INPUT -s 10.200.0.0/16 -j DROP", "-A INPUT -j DROP"]
    return "\n".join(before + after) + "\n", "\n".join(before + [FIREWALL_NEW_RULE] + after) + "\n"


def nginx_routes(n: int) -> tuple[str, str]:
    """`n` routes, one of which gets a larger body limit."""
    prefix_blocks = []
    for i in range(n - 2):
        prefix_blocks.append(
            f"    location = /svc/route_{i} {{\n"
            f"        proxy_pass http://svc_{i};\n"
            f"    }}"
        )
    v1_conf = (
        "server {\n"
        + "\n".join(prefix_blocks)
        + "\n    location = /api/upload {\n"
        + "        client_max_body_size 4g;\n"
        + "        proxy_pass http://upload_service;\n"
        + "    }\n"
        + "    location / {\n"
        + "        proxy_pass http://web_backend;\n"
        + "    }\n"
        + "}\n"
    )
    return v1_conf, v1_conf.replace("client_max_body_size 4g;", "client_max_body_size 16g;")


def nginx_mixed(n: int) -> tuple[str, str]:
    """`nginx_routes` with a quarter each of exact, prefix, `^~` and regular-expression locations."""
    kinds = (
        "    location = /svc/route_{0} {{\n        proxy_pass http://svc_{0};\n    }}",
        "    location /pre/p_{0}/ {{\n        proxy_pass http://pre_{0};\n    }}",
        "    location ^~ /fix/f_{0}/ {{\n        proxy_pass http://fix_{0};\n    }}",
        "    location ~ ^/re/r_{0}/[0-9]+$ {{\n        proxy_pass http://re_{0};\n    }}",
    )
    v1, v2 = nginx_routes(n)
    first = "\n".join(f"    location = /svc/route_{i} {{\n        proxy_pass http://svc_{i};\n    }}" for i in range(n - 2))
    mixed = "\n".join(kinds[i % len(kinds)].format(i) for i in range(n - 2))
    return v1.replace(first, mixed), v2.replace(first, mixed)


# Families outside the paper's table, run only when `--families` names them
EXTRA_FAMILIES: dict[str, dict[str, Callable[[int], tuple[str, str]]]] = {"nginx": {"mixed": nginx_mixed}}
MODES = ("naive", "compositional", "compiled", "z3")
# Former names of the modes, still accepted by `--modes`
MODE_ALIASES = {"symbolic": "compiled"}

# domain -> (intent, {family: generator})
WORKLOADS: dict[str, tuple[str, dict[str, Callable[[int], tuple[str, str]]]]] = {
    "firewall": (FIREWALL_INTENT, {"disjoint": disjoint_firewall, "overlap": overlap_firewall}),
    "nginx": (NGINX_INTENT, {"routes": nginx_routes}),
}


def write_case(directory: Path, v1_text: str, v2_text: str, intent_text: str) -> Case:
    case = Case(directory / "v1.conf", directory / "v2.conf", directory / "intent.yaml")
    case.v1.write_text(v1_text, encoding="utf-8")
    case.v2.write_text(v2_text, encoding="utf-8")
    case.intent.write_text(intent_text, encoding="utf-8")
    return case


# --- Verification modes -----------------------------------------------------------------------


def verify_lean(domain: str, case: Case, compositional: bool, timeout_s: float) -> tuple[str, list[str]]:
    """
    The generated proofs of the kernel engine, with one of two strategies. Return the outcome and the
    names of the obligations that were not proved.
    """
    frontend = {"firewall": firewall, "nginx": nginx}[domain]
    source, obligations = frontend.generate_lean_proof(
        case.v1, case.v2, case.intent, compositional=compositional
    )
    report = run_lean_verification(domain, source, obligations, timeout_s=timeout_s)
    if report.passed:
        return "proved", []
    # The runner reports exactly "timeout" when it stopped Lean at the wall-clock limit
    timed_out = all(o.error_detail == "timeout" for o in report.obligations)
    return "timeout" if timed_out else "failed", [o.name for o in report.obligations if not o.passed]


def verify_z3(case: Case, timeout_s: float) -> tuple[str, list[str]]:
    """
    Check the three firewall obligations with Z3, each by unsatisfiability of its negation.

    A packet is a tuple of bit-vectors: source and destination address (32 bits), destination
    port (16 bits), protocol and connection state (2 bits each, restricted to 3 codes). These are
    the only fields that the synthetic families read; a rule that reads another one raises.
    The encoding covers one flat chain: a jump to a user-defined chain raises too.
    `timeout_s` covers the encoding and the three checks together.
    """
    deadline = time.perf_counter() + timeout_s
    intent = yaml.safe_load(case.intent.read_text(encoding="utf-8"))
    ir1, ir2 = (firewall.parse_iptables(path, chain=intent.get("chain", "INPUT")) for path in (case.v1, case.v2))
    delta = intent["delta"]
    if delta.get("preserve_earlier_rules"):
        raise NotImplementedError("the Z3 baseline does not encode `preserve_earlier_rules`")
    lo, hi = firewall.cidr_to_range(delta["source_cidr"])
    port, proto = delta["dst_port"], delta["proto"]

    ctx = z3.Context()      # a fresh context, so that repeated runs share no cached terms
    src, dst = z3.BitVec("src", 32, ctx), z3.BitVec("dst", 32, ctx)
    dport = z3.BitVec("dport", 16, ctx)
    pr, state = z3.BitVec("proto", 2, ctx), z3.BitVec("state", 2, ctx)
    proto_codes = {firewall.PROTO_NUMBERS[name]: code for code, name in enumerate(firewall.PROTOCOLS)}

    def in_range(var: z3.BitVecRef, low: int, high: int) -> z3.BoolRef:
        return z3.And(z3.UGE(var, low), z3.ULE(var, high))

    def action(name: str) -> z3.BitVecRef:
        return z3.BitVecVal(firewall.ACTIONS.index(name), 2, ctx)

    def encode(cond: firewall.Condition) -> z3.BoolRef:
        """Encode one condition. The packet above has no field for the other kinds: fail on them."""
        args = cond.args
        if cond.kind in ("src", "dst"):
            test = in_range(src if cond.kind == "src" else dst, *args)
        elif cond.kind == "dport":
            test = z3.Or([in_range(dport, low, high) for low, high in args[0]])
        elif cond.kind == "proto" and args[0] in proto_codes:
            test = pr == proto_codes[args[0]]
        elif cond.kind == "state" and set(args[0]) <= set(CONN_STATES):
            test = z3.Or([state == CONN_STATES.index(name) for name in args[0]])
        else:
            raise NotImplementedError(f"the Z3 baseline does not encode the condition {cond}")
        return z3.Not(test) if cond.negated else test

    def evaluate(ir: firewall.FirewallIR) -> z3.BitVecRef:
        """First match wins: build the nested conditional from the last rule to the first."""
        result = action(ir.default_policy)
        for rule in reversed(ir.rules):
            if rule.action not in firewall.ACTIONS:
                raise NotImplementedError(f"the Z3 baseline does not encode the target {rule.target}")
            matches = z3.And([z3.BoolVal(True, ctx), *map(encode, rule.conditions)])
            result = z3.If(matches, action(rule.action), result)
        return result

    v1, v2 = evaluate(ir1), evaluate(ir2)
    valid = z3.And(z3.ULE(pr, len(firewall.PROTOCOLS) - 1), z3.ULE(state, len(CONN_STATES) - 1))
    in_delta = z3.And(in_range(src, lo, hi), dport == port, pr == firewall.PROTOCOLS.index(proto))

    # Same choice of witness as the Lean frontend: the first changed address near the start
    first = min(lo + 1, hi)
    witness_ip = next(
        (
            ip
            for ip in range(first, min(lo + 64, hi + 1))
            if ir1.eval_packet(ip, port, proto) != ir2.eval_packet(ip, port, proto)
        ),
        first,
    )
    witness = z3.And(
        src == witness_ip,
        dst == 0,
        dport == port,
        pr == firewall.PROTOCOLS.index(proto),
        state == CONN_STATES.index("new"),
    )

    negations = {
        "safety": z3.And(valid, in_delta, v2 != action(delta["expected_action"])),
        "effectiveness": z3.And(witness, z3.Not(z3.And(valid, in_delta, v1 != v2))),
        "non_regression": z3.And(valid, z3.Not(in_delta), v1 != v2),
    }
    not_proved = []
    timed_out = False
    for name, negation in negations.items():
        remaining_ms = int((deadline - time.perf_counter()) * 1000)
        if remaining_ms <= 0:
            timed_out = True
            not_proved.append(name)
            continue
        solver = z3.Solver(ctx=ctx)
        solver.set("timeout", remaining_ms)
        solver.add(negation)
        result = solver.check()
        if result != z3.unsat:
            not_proved.append(name)
        if result == z3.unknown and solver.reason_unknown() in ("timeout", "canceled"):
            timed_out = True
    if not not_proved:
        return "proved", []
    return "timeout" if timed_out else "failed", not_proved


def verify_compiled(domain: str, case: Case, timeout_s: float) -> tuple[str, list[str]]:
    """The compiled checker, as `--engine compiled` runs it."""
    problem = symbolic.load(domain, case.v1, case.v2, case.intent)
    try:
        report = symbolic.check(problem, timeout_s=timeout_s)
    except subprocess.TimeoutExpired:
        return "timeout", ["timeout"]
    if report.passed:
        return "proved", []
    timed_out = any(o.error_detail == "timeout" for o in report.obligations)
    return "timeout" if timed_out else "failed", [o.name for o in report.obligations if not o.passed]


def verify(domain: str, mode: str, case: Case, timeout_s: float) -> tuple[str, list[str]]:
    if mode == "z3":
        return verify_z3(case, timeout_s)
    if mode == "compiled":
        return verify_compiled(domain, case, timeout_s)
    return verify_lean(domain, case, mode == "compositional", timeout_s)


# --- Reports ----------------------------------------------------------------------------------


def summarize(runs: list[Run]) -> Summary:
    """Aggregate the runs of one configuration. A timeout counts with its elapsed time."""
    times = [r.wall_ms for r in runs]
    counts = {outcome: sum(r.outcome == outcome for r in runs) for outcome in OUTCOMES}
    head = runs[0]
    return Summary(
        domain=head.domain,
        family=head.family,
        size=head.size,
        mode=head.mode,
        runs=len(runs),
        outcome=next((o for o in OUTCOMES if counts[o] == len(runs)), "mixed"),
        **counts,
        median_ms=statistics.median(times),
        min_ms=min(times),
        max_ms=max(times),
    )


def _csv_row(record: Run | Summary) -> dict[str, object]:
    return {k: f"{v:.1f}" if isinstance(v, float) else v for k, v in vars(record).items()}


def _csv_writer(handle, record_type: type) -> csv.DictWriter:
    writer = csv.DictWriter(handle, fieldnames=list(record_type.__dataclass_fields__), lineterminator="\n")
    writer.writeheader()
    return writer


def _table_cell(summary: Summary | None, timeout_s: float) -> str:
    if summary is None:
        return "--"
    if summary.outcome == "timeout":
        return rf"$>${timeout_s:g}\,s (timeout)"
    outcome = summary.outcome
    if outcome == "mixed":
        outcome = ", ".join(f"{getattr(summary, o)} {o}" for o in OUTCOMES if getattr(summary, o))
    return f"{summary.median_ms:,.0f} [{summary.min_ms:,.0f}--{summary.max_ms:,.0f}] ({outcome})"


def render_table(summaries: list[Summary], timeout_s: float) -> str:
    """Render a booktabs tabular: one row per (domain, family, size), one column per mode."""
    modes = [m for m in MODE_TITLES if any(s.mode == m for s in summaries)]
    cells = {(s.domain, s.family, s.size, s.mode): s for s in summaries}
    lines = [
        "% Wall-clock time in ms: median [min--max] (outcome)",
        rf"\begin{{tabular}}{{@{{}}llr{'r' * len(modes)}@{{}}}}",
        r"\toprule",
        " & ".join(["Domain", "Family", "$N$", *(MODE_TITLES[m] for m in modes)]) + r" \\",
    ]
    previous = None
    for domain, family, size in dict.fromkeys((s.domain, s.family, s.size) for s in summaries):
        if (domain, family) != previous:
            lines.append(r"\midrule")
            previous = (domain, family)
        row = [domain.capitalize(), family, str(size)]
        row += [_table_cell(cells.get((domain, family, size, mode)), timeout_s) for mode in modes]
        lines.append(" & ".join(row) + r" \\")
    return "\n".join([*lines, r"\bottomrule", r"\end{tabular}"]) + "\n"


def _lean_version() -> str:
    path = os.pathsep.join([str(Path.home() / ".elan" / "bin"), os.environ.get("PATH", "")])
    result = subprocess.run(
        ["lake", "env", "lean", "--version"],
        cwd=find_lean_core_dir(),
        env={**os.environ, "PATH": path},
        capture_output=True,
        text=True,
        check=True,
    )
    return result.stdout.strip()


def _cpu_model() -> str:
    try:
        for line in Path("/proc/cpuinfo").read_text(encoding="utf-8").splitlines():
            key, _, value = line.partition(":")
            if key.strip() == "model name":
                return value.strip()
    except OSError:
        pass    # not Linux
    return platform.processor() or platform.machine() or "unknown"


def describe_environment(repeats: int, timeout_s: float) -> str:
    return (
        f"Lean: {_lean_version()}\n"
        f"Python: {platform.python_version()}\n"
        f"Z3: {z3.get_version_string() if z3 is not None else 'not installed'}\n"
        f"CPU model: {_cpu_model()}\n"
        f"CPU cores (logical): {os.cpu_count() or 'unknown'}\n"
        f"Repeats: {repeats}\n"
        f"Timeout: {timeout_s:g} s\n"
    )


# --- Command line -----------------------------------------------------------------------------


def _sizes(text: str) -> list[int]:
    try:
        sizes = [int(part) for part in text.split(",")]
    except ValueError:
        raise argparse.ArgumentTypeError(f"expected comma-separated integers, got {text!r}") from None
    if min(sizes) < MIN_SIZE:
        raise argparse.ArgumentTypeError(f"sizes must be at least {MIN_SIZE}")
    return list(dict.fromkeys(sizes))


def _repeats(text: str) -> int:
    if not (text.isascii() and text.isdigit() and int(text) > 0):
        raise argparse.ArgumentTypeError(f"expected a positive integer, got {text!r}")
    return int(text)


def _timeout(text: str) -> float:
    try:
        value = float(text)
    except ValueError:
        value = math.nan
    if not (math.isfinite(value) and value > 0):
        raise argparse.ArgumentTypeError(f"expected a positive number of seconds, got {text!r}")
    return value


def _names(choices: tuple[str, ...], aliases: dict[str, str] | None = None) -> Callable[[str], list[str]]:
    def parse(text: str) -> list[str]:
        names = list(dict.fromkeys((aliases or {}).get(name, name) for name in (p.strip() for p in text.split(","))))
        if unknown := [name for name in names if name not in choices]:
            raise argparse.ArgumentTypeError(f"unknown {', '.join(unknown)}; expected some of {', '.join(choices)}")
        return names

    return parse


def parse_args(argv: list[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Scalability benchmark for lean-diff-proof.")
    parser.add_argument("--domain", choices=(*WORKLOADS, "all"), default="all")
    parser.add_argument("--sizes", type=_sizes, default=DEFAULT_SIZES, help="default: %(default)s")
    parser.add_argument("--repeats", type=_repeats, default=5, help="runs per configuration (default: %(default)s)")
    parser.add_argument("--timeout", type=_timeout, default=60.0, help="seconds per run (default: %(default)s)")
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parent / "results",
        help="output directory (default: `results` next to this script)",
    )
    parser.add_argument("--baseline", choices=("z3", "none"), help="default: z3 when the module is installed")
    parser.add_argument(
        "--modes", type=_names(MODES, MODE_ALIASES), help="comma-separated subset of the modes (default: all of them)"
    )
    parser.add_argument(
        "--families",
        type=_names(tuple({f for table in (*(w[1] for w in WORKLOADS.values()), *EXTRA_FAMILIES.values()) for f in table})),
        help="comma-separated families to run (default: those of the paper's table)",
    )
    args = parser.parse_args(argv)
    if args.baseline == "z3" and z3 is None:
        parser.error("--baseline z3 needs the `z3` Python module")
    if args.baseline is None:
        args.baseline = "z3" if z3 is not None else "none"
        if z3 is None:
            print("Notice: the `z3` module is not installed; running without the Z3 baseline.")
    return args


def check_lean_ready() -> None:
    """Fail early if the Lean library is not built: every run would otherwise count as `failed`."""
    source = "import DiffProve.Core\nimport DiffProve.Network\nimport DiffProve.Http\n"
    report = run_lean_verification("preflight", source, [])
    if not report.passed:
        raise SystemExit(f"Lean cannot load the DiffProve library (run `lake build` in lean_core):\n{report.raw_output}")


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    check_lean_ready()
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "environment.txt").write_text(
        describe_environment(args.repeats, args.timeout), encoding="utf-8"
    )

    summaries: list[Summary] = []
    with (
        tempfile.TemporaryDirectory() as tmp,
        open(args.out / "results.csv", "w", encoding="utf-8", newline="") as results_file,
    ):
        results = _csv_writer(results_file, Run)
        for domain in WORKLOADS if args.domain == "all" else (args.domain,):
            intent, families = WORKLOADS[domain]
            if args.families is not None:
                every = {**families, **EXTRA_FAMILIES.get(domain, {})}
                families = {name: every[name] for name in args.families if name in every}
            modes = ["naive", "compositional", "compiled"]
            if domain == "firewall" and args.baseline == "z3":
                modes.append("z3")
            if args.modes is not None:
                modes = [mode for mode in modes if mode in args.modes]
            for family, generate in families.items():
                for size in args.sizes:
                    case = write_case(Path(tmp), *generate(size), intent)
                    for mode in modes:
                        runs = []
                        for index in range(1, args.repeats + 1):
                            start = time.perf_counter()
                            outcome, not_proved = verify(domain, mode, case, args.timeout)
                            wall_ms = (time.perf_counter() - start) * 1000.0
                            runs.append(
                                Run(domain, family, size, mode, index, wall_ms, outcome, ";".join(not_proved))
                            )
                            results.writerow(_csv_row(runs[-1]))
                            results_file.flush()    # keep finished runs if a long benchmark is interrupted
                        summary = summarize(runs)
                        summaries.append(summary)
                        print(
                            f"{domain:<8} {family:<8} N={size:<4} {mode:<13} {summary.median_ms:8.0f} ms "
                            f"[{summary.min_ms:.0f}-{summary.max_ms:.0f}] {summary.outcome}",
                            flush=True,
                        )

    with open(args.out / "summary.csv", "w", encoding="utf-8", newline="") as summary_file:
        _csv_writer(summary_file, Summary).writerows(map(_csv_row, summaries))
    (args.out / "table.tex").write_text(render_table(summaries, args.timeout), encoding="utf-8")
    print(f"Results written to {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

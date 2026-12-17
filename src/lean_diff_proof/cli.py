"""Command-line interface for lean-diff-proof."""

from __future__ import annotations

import argparse
import sys
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import Any, TextIO

import yaml

from lean_diff_proof import coverage, firewall_changes, symbolic
from lean_diff_proof.frontends import firewall, nginx, python_api, python_check
from lean_diff_proof.runner import VerificationReport, format_report, run_lean_verification

FRONTENDS = {
    "python_api": python_api,
    "firewall": firewall,
    "nginx": nginx,
}

# Domains whose intents may hold `changes`, which only the compiled checker verifies
CHANGES_DOMAINS = ("firewall", "nginx")

# `verify` returns 0 when the evolution is proved and 1 when it is rejected.
EXIT_ERROR = 2


def _frontend_options(args: argparse.Namespace) -> dict[str, bool]:
    """Options that only some frontends accept."""
    return {"allow_skip": args.allow_skip} if args.domain == "firewall" else {}


def _print_skipped(subject: str, files: list[tuple[str, str]], stream: TextIO) -> None:
    """List the firewall rules left out of the model, then state the resulting limit."""
    skipped = [(label, rule) for label, path in files for rule in firewall.list_skipped_rules(Path(path))]
    if not skipped:
        return
    for label, rule in skipped:
        print(f"Skipped rule ({label}): {rule}", file=stream)
    count = f"{len(skipped)} rule{'s' if len(skipped) != 1 else ''} skipped"
    print(f"The {subject} holds only for the modeled subset ({count}).", file=stream)


def cmd_extract(args: argparse.Namespace) -> int:
    fe = FRONTENDS[args.domain]
    chain = {"chain": args.chain} if args.chain else {}
    spec = fe.extract_human_spec(Path(args.source), **_frontend_options(args), **chain)
    rendered = yaml.safe_dump(spec, sort_keys=False, allow_unicode=True)
    if args.output:
        Path(args.output).write_text(rendered, encoding="utf-8")
        print(f"Wrote human-readable spec to {args.output}")
    else:
        print(rendered, end="")
    if args.allow_skip:
        # stderr, so that the YAML on stdout stays parseable
        sys.stdout.flush()
        _print_skipped("spec", [(Path(args.source).name, args.source)], sys.stderr)
    return 0


def _verify(
    domain: str,
    v1: Path,
    v2: Path,
    intent: Path,
    options: dict[str, bool],
    keep_lean: Path | None = None,
    engine: str = symbolic.AUTO,
    before_kernel: Callable[[], None] | None = None,
) -> symbolic.SymbolicReport:
    """
    Check an evolution against an intent file, with counterexamples for what is rejected. `auto` with
    `keep_lean` is `kernel`, since only the kernel engine writes a Lean file. `before_kernel` is called
    before the kernel engine runs, for example to check that Lean is usable.
    """
    if engine == symbolic.KERNEL or (engine == symbolic.AUTO and keep_lean is not None):
        if before_kernel:
            before_kernel()
        return _verify_in_kernel(domain, v1, v2, intent, options, keep_lean)
    if keep_lean is not None:
        raise ValueError("--keep-lean needs an engine that writes a Lean file, and --engine compiled does not")
    result = symbolic.check(symbolic.load(domain, v1, v2, intent, **options))
    # For `changes`, the kernel engine evaluates the same checker: it has the same fragment, and is slower
    changes = domain in CHANGES_DOMAINS and firewall_changes.has_changes(intent)
    if engine == symbolic.COMPILED or not result.unsupported or changes:
        return result
    if before_kernel:
        before_kernel()
    report = _verify_in_kernel(domain, v1, v2, intent, options, None)
    if result.fragment:      # Python: the line says that the checker gave no verdict
        report.fragment = result.fragment
    return symbolic.after_fallback(report, result.unsupported)


def _verify_in_kernel(
    domain: str, v1: Path, v2: Path, intent: Path, options: dict[str, bool], keep_lean: Path | None
) -> symbolic.SymbolicReport:
    """
    The kernel engine: generated proofs, or the checker evaluated by the kernel when no proof can be
    generated. The compiled checker is never run.
    """
    if domain in CHANGES_DOMAINS and firewall_changes.has_changes(intent):
        # No proof is generated for `changes`; the problem says whether the kernel can evaluate the checker
        return symbolic.check_in_kernel(symbolic.load(domain, v1, v2, intent, **options), keep_lean)
    fe = FRONTENDS[domain]
    try:
        lean_src, obligations = fe.generate_lean_proof(v1, v2, intent, **options)
        if not obligations:
            raise ValueError("the intent and the file give no obligation to prove")
    except (firewall.UnsupportedFirewallRuleError, nginx.UnsupportedNginxConfigError, python_api.UnsupportedPythonError) as exc:
        try:
            problem = symbolic.load(domain, v1, v2, intent, **options)
        except ValueError:
            raise exc from None
        report = symbolic.check_in_kernel(problem, keep_lean)
        if report.unsupported:
            raise exc from None
        report.note = "; ".join(filter(None, [f"no proof can be generated ({' '.join(str(exc).split())})", report.note]))
        return report
    if domain == "firewall":
        # The proofs compare decisions: the persistent state is decided in the same file
        problem = symbolic.FirewallProblem(v1, v2, intent, allow_skip=bool(options.get("allow_skip")))
        report = symbolic.firewall_proofs_with_state(problem, lean_src, obligations, keep_lean)
        if report.unsupported:
            return report
    else:
        report = symbolic.from_proofs(run_lean_verification(
            domain=domain,
            lean_source=lean_src,
            obligation_meta=obligations,
            keep_lean_path=keep_lean,
        ))  # fmt: skip
    if not report.passed and hasattr(fe, "find_counterexamples"):
        failed = {o.name for o in report.obligations if not o.passed}
        try:
            cexs = fe.find_counterexamples(v1, v2, intent, failed)
        except Exception as exc:    # the search only illustrates a rejection that stands without it
            cexs, report.note = {}, f"the search for counterexamples failed: {' '.join(str(exc).split())}"
        for o in report.obligations:
            if o.name in cexs:
                o.counterexample = cexs[o.name]
    if domain == "python_api":
        report.fragment = python_api.diff_fragment(v1, v2, intent).report_line()
    return report


def _report_text(report: VerificationReport) -> str:
    is_symbolic = isinstance(report, symbolic.SymbolicReport)
    return symbolic.format_symbolic_report(report) if is_symbolic else format_report(report)


def cmd_verify(args: argparse.Namespace) -> int:
    keep_path = Path(args.keep_lean) if args.keep_lean else None
    args.engine, notice = symbolic.resolve_engine(args.engine)
    if notice:
        print(f"warning: {notice}", file=sys.stderr)
    report = _verify(
        args.domain, Path(args.v1), Path(args.v2), Path(args.intent), _frontend_options(args), keep_path, args.engine
    )
    print(_report_text(report))
    if args.allow_skip:
        _print_skipped("verdict", [("V1", args.v1), ("V2", args.v2)], sys.stdout)
    return 0 if report.passed else 1


class _IntentDumper(yaml.SafeDumper):
    """Writes lists such as `output_range` on one line, as in a hand-written intent."""


_IntentDumper.add_representer(
    list, lambda dumper, data: dumper.represent_sequence("tag:yaml.org,2002:seq", data, flow_style=True)
)


def _render_intent(intent: dict[str, Any], v1: Path, v2: Path) -> str:
    """Render an inferred intent as YAML, under comments that ask for a review."""
    header = [
        f"Inferred from {v1.name} and {v2.name}. This file must be reviewed:",
        "it describes what the change does, which may not be what was intended.",
        *getattr(intent, "notes", []),
    ]
    # Each remark stays on one line, so that none of its text can leave the comment.
    comments = "".join(f"# {' '.join(line.split())}\n" for line in header)
    if body := getattr(intent, "body", ""):     # already rendered, with its own comments
        return comments + "\n" + body
    return comments + "\n" + yaml.dump(
        dict(intent), Dumper=_IntentDumper, sort_keys=False, allow_unicode=True, width=float("inf")
    )


def cmd_infer(args: argparse.Namespace) -> int:
    fe = FRONTENDS[args.domain]
    v1, v2 = Path(args.v1), Path(args.v2)
    options = {"chain": args.chain, "max_changes": args.max_changes, "time_limit_s": args.time_limit}
    intent = fe.infer_intent(v1, v2, **{name: value for name, value in options.items() if value is not None})
    # Without `-o`, stdout carries only the YAML, so that it stays parseable.
    messages = sys.stdout if args.output else sys.stderr
    if not any(intent.values()):
        nothing = getattr(intent, "nothing", "No changed endpoint")
        print(f"{nothing} between {v1.name} and {v2.name}: no intent to write.", file=messages)
        for note in getattr(intent, "notes", []):
            print(note, file=messages)
        return 0

    rendered = _render_intent(intent, v1, v2)
    if args.output:
        Path(args.output).write_text(rendered, encoding="utf-8")
        print(f"Wrote inferred intent to {args.output}")
    else:
        print(rendered, end="", flush=True)
    if args.no_check:
        return 0
    with tempfile.TemporaryDirectory() as tmp:
        checked = Path(args.output) if args.output else Path(tmp) / "intent.yaml"
        if not args.output:
            checked.write_text(rendered, encoding="utf-8")
        report = _verify(args.domain, v1, v2, checked, {})
    print(_report_text(report), file=messages)
    return 0 if report.passed else 1


def cmd_coverage(args: argparse.Namespace) -> int:
    print(coverage.render(), end="")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="lean-diff-proof",
        description="Contract-Guided Differential Verification in Lean 4",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_ext = sub.add_parser("extract", help="Extract human-readable YAML spec from code or config")
    p_ext.add_argument("domain", choices=list(FRONTENDS.keys()))
    p_ext.add_argument("source", help="Path to source file (Python, iptables, or nginx.conf)")
    p_ext.add_argument("-o", "--output", help="Optional output YAML path")
    p_ext.set_defaults(func=cmd_extract)

    p_ver = sub.add_parser("verify", help="Formally verify V1 -> V2 evolution against intent.yaml in Lean 4")
    p_ver.add_argument("domain", choices=list(FRONTENDS.keys()))
    p_ver.add_argument("v1", help="Path to baseline (V1) source/config")
    p_ver.add_argument("v2", help="Path to modified (V2) source/config")
    p_ver.add_argument("intent", help="Path to human-readable intent.yaml")
    p_ver.add_argument("--keep-lean", help="Save generated Lean 4 proof file to this path")
    p_ver.add_argument(
        "--engine",
        choices=[*symbolic.ENGINES, *symbolic.ALIASES],
        default=symbolic.AUTO,
        help="kernel: every verdict goes through the Lean kernel (generated proofs, or the verified checker evaluated "
        "by the kernel when no proof can be generated); compiled: the verified checker, compiled; auto (default): "
        "compiled, then kernel when the compiled checker does not support the input. The former names proof, "
        "symbolic and symbolic-kernel are deprecated aliases of auto, compiled and kernel",
    )
    p_ver.set_defaults(func=cmd_verify)

    p_inf = sub.add_parser("infer", help="Propose an intent.yaml from V1 and V2, to be reviewed by a developer")
    p_inf.add_argument("domain", choices=list(FRONTENDS.keys()))
    p_inf.add_argument("v1", help="Path to baseline (V1) source/config")
    p_inf.add_argument("v2", help="Path to modified (V2) source/config")
    p_inf.add_argument("-o", "--output", help="Optional output YAML path")
    p_inf.add_argument("--no-check", action="store_true", help="Do not print the report of the inferred intent")
    p_inf.add_argument(
        "--max-changes",
        type=int,
        help="Firewall and nginx only: largest number of changes to write "
        f"(default: {firewall_changes.DEFAULT_MAX_CHANGES})",
    )
    p_inf.add_argument(
        "--time-limit",
        type=float,
        metavar="SECONDS",
        help="Firewall only: longest time for the inference, before the verification of its result "
        f"(default: {firewall_changes.DEFAULT_TIME_LIMIT_S:g})",
    )
    p_inf.set_defaults(func=cmd_infer, allow_skip=False)

    p_cov = sub.add_parser("coverage", help="List the modules and directives that the models cover, and how")
    p_cov.set_defaults(func=cmd_coverage, allow_skip=False)

    for p in (p_ext, p_inf):
        p.add_argument(
            "--chain", choices=firewall.BUILTIN_CHAINS, help="Firewall only: the analysed chain (default: INPUT)"
        )

    for p in (p_ext, p_ver):
        p.add_argument(
            "--allow-skip",
            action="store_true",
            help="Firewall only: leave unmodeled rules out of the model and list them, instead of failing",
        )

    args = parser.parse_args(argv)
    if args.allow_skip and args.domain != "firewall":
        parser.error("--allow-skip applies only to the firewall domain")
    if getattr(args, "chain", None) is not None and args.domain != "firewall":
        parser.error("--chain applies only to the firewall domain")
    if getattr(args, "time_limit", None) is not None and args.domain != "firewall":
        parser.error("--time-limit applies only to the firewall domain")
    if getattr(args, "max_changes", None) is not None and args.domain not in CHANGES_DOMAINS:
        parser.error("--max-changes applies only to the firewall and nginx domains")
    if args.command == "verify" and args.keep_lean and symbolic.resolve_engine(args.engine)[0] == symbolic.COMPILED:
        parser.error("--keep-lean needs an engine that writes a Lean file, and --engine compiled does not")
    try:
        return args.func(args)
    except KeyError as exc:
        message = f"missing intent key {exc}"
    except (
        # The three `Unsupported*Error` classes are subclasses of ValueError.
        firewall.UnsupportedFirewallRuleError,
        nginx.UnsupportedNginxConfigError,
        python_api.UnsupportedPythonError,
        ValueError,
        FileNotFoundError,
        symbolic.SymbolicEngineError,
        # Malformed Python source or intent file, neither of which is a ValueError.
        SyntaxError,
        yaml.YAMLError,
    ) as exc:
        message = str(exc)
    print(f"error: {' '.join(message.split())}", file=sys.stderr)
    return EXIT_ERROR


if __name__ == "__main__":
    sys.exit(main())

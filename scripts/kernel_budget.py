#!/usr/bin/env python3
"""
The budget of the engine `kernel` on Nginx: what it costs, and what it decides.

    python3 scripts/kernel_budget.py                          # examples/nginx and the fixtures
    python3 scripts/kernel_budget.py --targets examples       # examples/nginx only
    python3 scripts/kernel_budget.py --history 30             # 30 pairs of the real histories
    python3 scripts/kernel_budget.py --timeout 60 --memory 4096 --workers 2

One line per target: the name, the verdict of the kernel engine (or why it gave none), the number of
seconds, the peak memory of its Lean runs in MB, and whether it gives the verdict of the compiled
checker on every obligation. The run ends with the distribution of the times and of the memory of
what the kernel decided, against the bounds given on the command line.

Each target runs in a child process of this one, so that the memory reported is the peak of its Lean
runs alone: `resource.getrusage(RUSAGE_CHILDREN)` is a high-water mark over every child ever waited
for, which one process cannot separate per target. A target that the size limit of the kernel engine
refuses (`product_cert.MAX_KERNEL_CERT_ENTRIES` and `MAX_KERNEL_CERT_PAIRS`, and for the configurations
that the certificate checker does not read, `nginx_changes.MAX_KERNEL_CHANGES_SIZE`, `symbolic.MAX_KERNEL_SIZE`) says so, and is not
measured: raise the limit or pass `--lift-limit` to measure what the kernel would do anyway.

The targets of the real histories need the snapshots of `tests/baselines/nginx_history.py fetch`
(`$NGINX_HIST_DIR`, else the cache directory of that script); the script skips them without them.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import resource
import statistics
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "tests"))

# The default bounds of the comparison, as in `tests/test_kernel_changes.py`
DEFAULT_TIMEOUT_S = 60.0
DEFAULT_MEMORY_MB = 4096
# The targets of the default run
PRESETS = ("examples", "fixtures")
# How many pairs of the real histories to measure when `--history` is given without a number
HISTORY_AT_MOST = 30


def peak_mb() -> float:
    """The peak memory of the children of this process, in MB."""
    return resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0


# --- The targets ----------------------------------------------------------------------------------


def example_targets() -> list[tuple[str, Path, Path, Path]]:
    """`examples/nginx`, with each of its two modified configurations."""
    base = ROOT / "examples" / "nginx"
    return [
        (f"examples/{name}", base / "nginx_v1.conf", base / name, base / "intent.yaml")
        for name in ("nginx_v2_good.conf", "nginx_v2_broken_auth.conf")
    ]


def fixture_targets(directory: Path) -> list[tuple[str, Path, Path, Path]]:
    """
    Every Nginx intent with `changes` that `tests/test_infer_nginx.py` verifies, each configuration
    once. The tests run with `symbolic.load` recorded, which gives the files of each intent.
    """
    import unittest

    import test_infer_nginx
    from lean_diff_proof import firewall_changes, symbolic

    found: dict[str, tuple[str, tuple[Path, Path, Path]]] = {}
    real = symbolic.load

    def load(domain: str, v1: Path, v2: Path, intent: Path, *args: Any, **options: Any) -> Any:
        if domain == "nginx" and firewall_changes.has_changes(intent) and not args and not options:
            texts = [Path(path).read_bytes() for path in (v1, v2, intent)]
            key = hashlib.sha256(b"\0".join(texts)).hexdigest()
            if key not in found:
                case = directory / f"case{len(found)}"
                case.mkdir()
                copies = tuple(case / name for name in ("v1.conf", "v2.conf", "intent.yaml"))
                for copy, text in zip(copies, texts):
                    copy.write_bytes(text)
                found[key] = (domain, copies)  # type: ignore[assignment]
        return real(domain, v1, v2, intent, *args, **options)

    suite = unittest.TestSuite()
    suite.addTests(unittest.TestLoader().loadTestsFromModule(test_infer_nginx))
    with mock.patch.object(symbolic, "load", load):
        suite.run(unittest.TestResult())
    return [(f"fixture{number}", *files) for number, (_, files) in enumerate(found.values())]


def history_targets(count: int, directory: Path) -> list[tuple[str, Path, Path, Path]]:
    """
    Up to `count` pairs of class (c) of the real Nginx histories, evenly spread, each with the intent
    that `infer` certifies for it. Empty when the snapshots are not in the cache.
    """
    sys.path.insert(0, str(ROOT / "tests" / "baselines"))
    import nginx_history

    results = nginx_history.results_path(stock=False)
    if not results.exists() or not nginx_history.cache_dir().is_dir():
        return []
    pairs = [json.loads(line) for line in results.read_text(encoding="utf-8").splitlines() if line.strip()]
    chosen = [entry for entry in pairs
              if nginx_history.answer_class(entry.get("infer", {})) == nginx_history.OUTCOME_CHANGE]
    if not chosen:
        return []
    step = max(1, len(chosen) // count)
    chosen = chosen[::step][:count]
    manifest = {series["name"]: series for series in nginx_history.load_manifest()["series"]}
    out: list[tuple[str, Path, Path, Path]] = []
    for entry in chosen:
        series = manifest.get(entry["series"])
        if series is None:
            continue
        versions = [
            nginx_history.materialize(series, entry[key], stock=False) for key in ("v1_sha", "v2_sha")
        ]
        if not all(versions):
            continue
        name = f"history/{entry['series']}/{entry['v1_sha'][:8]}..{entry['v2_sha'][:8]}"
        directory.joinpath("intents").mkdir(parents=True, exist_ok=True)
        intent = directory / "intents" / f"{hashlib.sha256(name.encode()).hexdigest()[:12]}.yaml"
        body = entry["infer"].get("body")
        if body is None:
            continue
        intent.write_text(body, encoding="utf-8")
        out.append((name, Path(versions[0]), Path(versions[1]), intent))  # type: ignore[arg-type]
    return out


# --- One target ----------------------------------------------------------------------------------


def measure(
    name: str, v1: Path, v2: Path, intent: Path,
    timeout_s: float, memory_mb: int, lift_limit: bool,
) -> dict[str, Any]:
    """The kernel engine and the compiled checker on one target, with the time and the peak memory."""
    from lean_diff_proof import nginx_changes, product_cert, symbolic

    saved = (symbolic.MAX_KERNEL_SIZE, nginx_changes.MAX_KERNEL_CHANGES_SIZE, symbolic.KERNEL_MEMORY_MB,
             product_cert.MAX_KERNEL_CERT_ENTRIES, product_cert.MAX_KERNEL_CERT_PAIRS)
    if lift_limit:
        symbolic.MAX_KERNEL_SIZE = 10 ** 6
        nginx_changes.MAX_KERNEL_CHANGES_SIZE = 10 ** 6
        product_cert.MAX_KERNEL_CERT_ENTRIES = product_cert.MAX_KERNEL_CERT_PAIRS = 10 ** 18
    symbolic.KERNEL_MEMORY_MB = memory_mb
    started = time.perf_counter()
    before = peak_mb()
    try:
        report = symbolic.check_in_kernel(symbolic.load("nginx", v1, v2, intent), None, timeout_s)
        kernel: dict[str, Any] = {
            "unsupported": report.unsupported,
            "passed": report.passed,
            "verdicts": {o.name: o.passed for o in report.obligations},
        }
    except (ValueError, symbolic.SymbolicEngineError) as exc:
        kernel = {"error": f"{type(exc).__name__}: {exc}", "verdicts": {}}
    elapsed_s = round(time.perf_counter() - started, 1)
    symbolic.KERNEL_MEMORY_MB, symbolic.MAX_KERNEL_SIZE = saved[2], saved[0]
    nginx_changes.MAX_KERNEL_CHANGES_SIZE = saved[1]
    product_cert.MAX_KERNEL_CERT_ENTRIES, product_cert.MAX_KERNEL_CERT_PAIRS = saved[3], saved[4]
    try:
        compiled = symbolic.check(symbolic.load("nginx", v1, v2, intent))
        outcome = {"unsupported": compiled.unsupported, "verdicts": {o.name: o.passed for o in compiled.obligations}}
    except (ValueError, symbolic.SymbolicEngineError) as exc:
        outcome = {"error": f"{type(exc).__name__}: {exc}", "verdicts": {}}
    agreed = (
        None if kernel.get("error") or kernel.get("unsupported")
        else outcome["verdicts"] == kernel["verdicts"] and not outcome.get("error")
    )
    return {
        "name": name,
        "seconds": elapsed_s,
        "peak_mb": round(peak_mb() - before, 1),
        "kernel": kernel,
        "compiled": outcome,
        "agreed": agreed if not kernel.get("error") and not kernel.get("unsupported") else None,
        "work": product_cert.LAST_WORK[-1] if product_cert.LAST_WORK else None,
    }


def run_child(argv: list[str], timeout_s: float) -> dict[str, Any]:
    """One target in a child process of this one, so that its peak memory is its own."""
    done = subprocess.run(  # noqa: S603
        [sys.executable, str(Path(__file__).resolve()), *argv, "--child"],
        capture_output=True, text=True, timeout=timeout_s + 600,
    )
    if done.returncode != 0:
        return {"name": argv[0], "error": done.stderr.strip().splitlines()[-1] if done.stderr else "no answer"}
    return json.loads(done.stdout.strip().splitlines()[-1])


# --- The run ------------------------------------------------------------------------------------


def summary(rows: list[dict[str, Any]], timeout_s: float, memory_mb: int) -> str:
    """The distribution of the times and of the memory of what the kernel decided."""
    decided = [row for row in rows if "seconds" in row and not row["kernel"].get("unsupported")
                and not row["kernel"].get("error")]
    within = [row for row in decided if row["seconds"] <= timeout_s and row["peak_mb"] <= memory_mb]
    lines = [
        f"{len(decided)} of {len(rows)} targets decided by the kernel, {len(within)} of them within "
        f"{timeout_s:g} s and {memory_mb} MB"
    ]
    if decided:
        seconds = sorted(row["seconds"] for row in decided)
        memory = sorted(row["peak_mb"] for row in decided)
        lines.append(
            f"time: median {statistics.median(seconds):.1f} s, at most {seconds[-1]:.1f} s; "
            f"memory: median {statistics.median(memory):.0f} MB, at most {memory[-1]:.0f} MB"
        )
    reasons: dict[str, int] = {}
    for row in rows:
        text = row["kernel"].get("unsupported") or row["kernel"].get("error") or ""
        key = (
            "size limit" if "too large for an evaluation in the kernel" in text
            else "time or memory" if "did not evaluate the checker" in text or "gave no answer" in text
            else "outside the fragment" if text
            else "decided"
        )
        reasons[key] = reasons.get(key, 0) + 1
    lines.append("verdicts: " + ", ".join(f"{key} {value}" for key, value in sorted(reasons.items())))
    agreed = sum(1 for row in rows if row.get("agreed") is True)
    disagreed = [row["name"] for row in rows if row.get("agreed") is False]
    lines.append(f"same verdict as the compiled checker on every obligation: {agreed}"
                 + (f", not on {', '.join(disagreed)}" if disagreed else ""))
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[1])
    parser.add_argument("--targets", default=",".join(PRESETS),
                        help=f"which targets: {', '.join([*PRESETS, 'history'])}, or `all`")
    parser.add_argument("--history", type=int, default=0, metavar="N",
                        help=f"also measure up to N pairs of class (c) of the real histories")
    parser.add_argument("--limit", type=int, default=0, help="measure at most this many targets")
    parser.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT_S, help="seconds per kernel run")
    parser.add_argument("--memory", type=int, default=DEFAULT_MEMORY_MB, help="MB per kernel run (`lean -M`)")
    parser.add_argument("--workers", type=int, default=1, help="targets at a time (Lean runs at most 2)")
    parser.add_argument("--lift-limit", action="store_true",
                        help="measure the targets that the size limit of the kernel engine refuses")
    parser.add_argument("--json", action="store_true", help="one JSON object per target")
    parser.add_argument("--child", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("files", nargs="*", help=argparse.SUPPRESS)
    args = parser.parse_args(argv)

    if args.child:
        name, v1, v2, intent = args.files[:4]
        print(json.dumps(measure(name, Path(v1), Path(v2), Path(intent),
                                 args.timeout, args.memory, args.lift_limit)))
        return 0

    with tempfile.TemporaryDirectory(prefix="kernel_budget_") as tmp:
        work = Path(tmp)
        targets: list[tuple[str, Path, Path, Path]] = []
        wanted = {name.strip() for name in args.targets.split(",")}
        if "all" in wanted:
            wanted = {*PRESETS, "history"}
        if "examples" in wanted:
            targets += example_targets()
        if "fixtures" in wanted:
            targets += fixture_targets(work)
        if "history" in wanted or args.history:
            targets += history_targets(args.history or HISTORY_AT_MOST, work)
        if args.limit:
            targets = targets[:args.limit]

        rows: list[dict[str, Any]] = []

        def one(target: tuple[str, Path, Path, Path]) -> dict[str, Any]:
            name, v1, v2, intent = target
            row = run_child([name, str(v1), str(v2), str(intent),
                             "--timeout", repr(args.timeout), "--memory", str(args.memory)]
                            + (["--lift-limit"] if args.lift_limit else []), args.timeout)
            row.setdefault("name", name)
            return row

        with ThreadPoolExecutor(args.workers) as pool:
            for row in pool.map(one, targets):
                rows.append(row)
                if not args.json:
                    kernel = row["kernel"]
                    text = kernel.get("error") or kernel.get("unsupported") or (
                        "certified" if kernel.get("passed") else "counterexample"
                    )
                    print(f"{row['name']}: {text[:90]} — {row.get('seconds')} s, {row.get('peak_mb')} MB, "
                          f"agreed with compiled: {row.get('agreed')}, work {row.get('work')}", flush=True)
        if args.json:
            for row in rows:
                print(json.dumps(row))
        print(summary(rows, args.timeout, args.memory))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
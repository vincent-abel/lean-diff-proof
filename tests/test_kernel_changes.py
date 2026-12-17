"""
The engine `kernel` on intents with `changes`: the checker of `Intent.lean`, evaluated by the Lean kernel
(`symbolic.kernel_answer`), against the compiled checker, on every intent that `test_infer_firewall.py`
and `test_infer_nginx.py` verify.
"""

from __future__ import annotations

import hashlib
import tempfile
import time
import unittest
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any
from unittest import mock

import test_infer_firewall
import test_infer_nginx

from lean_diff_proof import firewall_changes, symbolic

# A kernel run that takes longer, or more memory, is reported as out of time or memory: the bounds of
# the comparison
KERNEL_TIMEOUT_S = 180.0
KERNEL_MEMORY_MB = 4096
# Lean runs at the same time
WORKERS = 2


def _verdicts(report: symbolic.SymbolicReport) -> dict[str, bool]:
    return {o.name: o.passed for o in report.obligations}


def _outcome(run: Any) -> tuple[str, Any]:
    """The report of a verification, or the error that it raised."""
    try:
        return "report", run()
    except (ValueError, symbolic.SymbolicEngineError) as exc:
        return "error", f"{type(exc).__name__}: {exc}"


class TestKernelOnChanges(unittest.TestCase):
    def collect(self, directory: Path) -> list[tuple[str, tuple[Path, Path, Path]]]:
        """
        Copies of the files of every intent with `changes` that the tests of both modules verify, each
        once, by domain.
        """
        found: dict[str, tuple[str, tuple[Path, Path, Path]]] = {}
        real = symbolic.load

        def load(domain: str, v1: Path, v2: Path, intent: Path, *args: Any, **options: Any) -> symbolic.Problem:
            if domain in ("firewall", "nginx") and firewall_changes.has_changes(intent) and not args and not options:
                texts = [Path(path).read_bytes() for path in (v1, v2, intent)]
                key = hashlib.sha256(b"\0".join([domain.encode(), *texts])).hexdigest()
                if key not in found:
                    case = directory / f"case{len(found)}"
                    case.mkdir()
                    copies = tuple(case / name for name in ("v1", "v2", "intent.yaml"))
                    for copy, text in zip(copies, texts):
                        copy.write_bytes(text)
                    found[key] = (domain, copies)  # type: ignore[assignment]
            return real(domain, v1, v2, intent, *args, **options)

        suite = unittest.TestSuite()
        for module in (test_infer_firewall, test_infer_nginx):
            suite.addTests(unittest.TestLoader().loadTestsFromModule(module))
        with mock.patch.object(symbolic, "load", load):
            result = unittest.TestResult()
            suite.run(result)
        self.assertEqual(result.failures + result.errors, [])
        return list(found.values())

    def test_kernel_agrees_with_compiled(self) -> None:
        """
        On each intent with `changes` of the tests, the kernel engine gives the verdict of the compiled
        checker on each obligation, or no verdict with its reason: out of the size limit of the Nginx
        checker in the kernel, out of time or memory, or outside the fragment, as the compiled one.
        """
        started = time.perf_counter()
        with tempfile.TemporaryDirectory() as tmp:
            cases = self.collect(Path(tmp))

            def compiled(domain: str, files: tuple[Path, Path, Path]) -> tuple[str, Any]:
                return _outcome(lambda: symbolic.check(symbolic.load(domain, *files)))

            def kernel(domain: str, files: tuple[Path, Path, Path]) -> tuple[str, Any]:
                return _outcome(lambda: symbolic.check_in_kernel(symbolic.load(domain, *files), None, KERNEL_TIMEOUT_S))

            with ThreadPoolExecutor(WORKERS) as pool, mock.patch.object(symbolic, "KERNEL_MEMORY_MB", KERNEL_MEMORY_MB):
                expected = [compiled(domain, files) for domain, files in cases]
                found = list(pool.map(lambda case: kernel(*case), cases))
        counts: Counter = Counter()
        reasons: Counter = Counter()
        checked = Counter()
        for (domain, files), (kind1, first), (kind2, second) in zip(cases, expected, found, strict=True):
            with self.subTest(domain=domain, case=files[0].parent.name):
                if kind2 == "report" and second.unsupported:
                    reason = second.unsupported
                    key = (
                        "size limit" if "too large for an evaluation in the kernel" in reason
                        else "time or memory" if "did not evaluate the checker" in reason or "gave no answer" in reason
                        else "outside the fragment"
                    )
                    if key == "outside the fragment":
                        self.assertEqual(kind1, "report")
                        self.assertTrue(first.unsupported, reason)
                    reasons[domain, key] += 1
                    continue
                if kind1 == "error" or kind2 == "error":
                    # An intent that is not valid, for example with two changes that overlap
                    self.assertEqual((kind1, str(first).split(":")[0]), (kind2, str(second).split(":")[0]))
                    counts[domain, "invalid intent"] += 1
                    continue
                self.assertEqual(first.unsupported, "")
                self.assertEqual(second.engine, symbolic.KERNEL)
                self.assertEqual(_verdicts(second), _verdicts(first))
                self.assertEqual(second.passed, first.passed)
                counts[domain, "certified" if second.passed else "rejected"] += 1
                for result in second.obligations:
                    if result.counterexample and not result.passed:
                        checked[domain, symbolic.KERNEL_CHECKED in result.counterexample] += 1
        print(
            f"\nchanges intents, kernel engine against compiled: agreed {dict(counts)}, no verdict {dict(reasons)}, "
            f"counterexamples checked by the kernel {dict(checked)}, in {time.perf_counter() - started:.0f} s"
        )
        self.assertGreater(counts["firewall", "certified"], 0)
        self.assertGreater(counts["firewall", "rejected"], 0)
        self.assertGreater(counts["nginx", "certified"] + counts["nginx", "rejected"], 0)
        # Every counterexample of a rejection is checked by the kernel
        self.assertEqual(checked["firewall", False] + checked["nginx", False], 0)


EXAMPLES = Path(__file__).resolve().parent.parent / "examples"


class TestKernelCounterexamples(unittest.TestCase):
    """The counterexamples of a rejection by the kernel engine, checked by the kernel."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def write(self, name: str, text: str) -> Path:
        path = self.dir / name
        path.write_text(text + "\n", encoding="utf-8")
        return path

    def test_firewall(self) -> None:
        base = EXAMPLES / "firewall"
        intent = self.write("intent.yaml", "changes:\n- {source_cidr: 10.20.0.0/16, proto: tcp, dst_port: 443, from: drop, to: accept}")
        lean = self.dir / "proof.lean"
        problem = symbolic.load("firewall", base / "rules_v1.iptables", base / "rules_v2_leak.iptables", intent)
        report = symbolic.check_in_kernel(problem, lean)
        self.assertFalse(report.passed)
        (failed,) = [o for o in report.obligations if not o.passed]
        self.assertEqual(failed.name, "firewall_non_regression")
        self.assertIn(f"({symbolic.KERNEL_CHECKED}: firewall_non_regression_counterexample)", failed.counterexample)
        self.assertEqual(report.note, "")
        text = lean.read_text(encoding="utf-8")
        self.assertIn("theorem request_refuted : ¬ Holds req", text)
        self.assertIn("FwCounterexample req .regression firewall_non_regression_counterexample_packet", text)
        self.assertNotIn("native_decide", text)
        # The same rulesets with a change of V1 and V2 that is wrong on both sides
        wrong = self.write("wrong.yaml", "changes:\n- {source_cidr: 10.20.0.0/16, proto: tcp, dst_port: 443, from: reject, to: drop}")
        report = symbolic.check_in_kernel(symbolic.load("firewall", base / "rules_v1.iptables", base / "rules_v2_leak.iptables", wrong))
        failed = {o.name: o.counterexample for o in report.obligations if not o.passed}
        for name in ("firewall_change_1_baseline", "firewall_change_1_safety", "firewall_non_regression"):
            self.assertIn(f"({symbolic.KERNEL_CHECKED}: {name}_counterexample)", failed[name])

    def test_firewall_state(self) -> None:
        """A packet that changes a token bucket where the intent keeps it, checked on the persistent state."""
        v1 = self.write("v1", "-P INPUT DROP")
        v2 = self.write("v2", "-P INPUT DROP\n-A INPUT -p tcp --dport 443 -m limit --limit 5/min -j ACCEPT")
        intent = self.write("intent.yaml", "changes:\n- {proto: tcp, dst_port: 443, from: drop, to: accept, partial: true}")
        report = symbolic.check_in_kernel(symbolic.load("firewall", v1, v2, intent))
        failed = {o.name: o.counterexample for o in report.obligations if not o.passed}
        self.assertEqual([*failed], ["firewall_non_regression"])
        self.assertIn("token bucket", failed["firewall_non_regression"])
        self.assertIn(f"({symbolic.KERNEL_CHECKED}: firewall_non_regression_counterexample)", failed["firewall_non_regression"])

    def test_nginx(self) -> None:
        v1 = self.write("v1.conf", "server { location / { proxy_pass http://a; } }")
        v2 = self.write("v2.conf", "server { location / { proxy_pass http://b; } }")
        intent = self.write("intent.yaml", "changes:\n- {path_prefix: /, from: proxy http://a, to: status 404}")
        lean = self.dir / "proof.lean"
        report = symbolic.check_in_kernel(symbolic.load("nginx", v1, v2, intent), lean)
        failed = {o.name: o.counterexample for o in report.obligations if not o.passed}
        # A body over the default limit of 1 MB gets 413 in both versions
        self.assertEqual([*failed], ["nginx_change_1_baseline", "nginx_change_1_safety"])
        self.assertIn("V1=HTTP 413", failed["nginx_change_1_baseline"])
        for name in failed:
            self.assertIn(f"({symbolic.KERNEL_CHECKED}: {name}_counterexample)", failed[name])
        self.assertIn("NgCounterexample req (.decides false 0 .after)", lean.read_text(encoding="utf-8"))

    def test_wrong_hint_is_not_checked(self) -> None:
        """A packet of the hint that does not show the rejection is not marked as checked by the kernel."""
        base = EXAMPLES / "firewall"
        intent = self.write("intent.yaml", "changes:\n- {source_cidr: 10.20.0.0/16, proto: tcp, dst_port: 443, from: drop, to: accept}")
        problem = symbolic.load("firewall", base / "rules_v1.iptables", base / "rules_v2_leak.iptables", intent)
        real = firewall_changes.ChangesProblem.counterexample_theorems

        def moved(self: Any, answer: symbolic.Answer) -> list[tuple[str, str, str]]:
            # The packet of the hint, on another port, where nothing changes
            theorems = real(self, answer)
            return [(name, text.replace("dstPort := 443", "dstPort := 444"), d) for name, text, d in theorems]

        with mock.patch.object(firewall_changes.ChangesProblem, "counterexample_theorems", moved):
            report = symbolic.check_in_kernel(problem)
        (failed,) = [o for o in report.obligations if not o.passed]
        self.assertNotIn(symbolic.KERNEL_CHECKED, failed.counterexample)
        self.assertIn("the kernel did not check them", report.note)
        # The verdict stands: the kernel proved it
        self.assertFalse(report.passed)


if __name__ == "__main__":
    unittest.main()

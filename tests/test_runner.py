"""Tests for the Lean runner: sorry, axiom audit, timeout, and per-obligation verdicts."""

from __future__ import annotations

import os
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from lean_diff_proof import runner
from lean_diff_proof.runner import (
    ObligationResult,
    VerificationReport,
    format_report,
    run_lean_verification,
)

# Checking this proof by kernel evaluation takes far longer than the timeouts used below.
SLOW_SOURCE = (
    "set_option maxRecDepth 1000000\n"
    "set_option maxHeartbeats 0\n"
    "theorem slow : ∀ a b c : Fin 200, a + b + c = c + b + a := by decide\n"
)


def verify(source: str, *names: str, **kwargs) -> VerificationReport:
    return run_lean_verification("test", source, [(n, "Stage", f"about {n}") for n in names], **kwargs)


def by_name(report: VerificationReport) -> dict[str, ObligationResult]:
    return {o.name: o for o in report.obligations}


class TestAxiomAudit(unittest.TestCase):
    def test_true_theorem_passes_and_reports_axioms(self) -> None:
        rep = verify(
            "import DiffProve.Core\n"
            "theorem plain : DiffProve.clampInt 5 0 3 = 3 := by decide\n"
            "theorem classical (p : Prop) : p ∨ ¬ p := Classical.em p\n",
            "plain",
            "classical",
        )
        self.assertTrue(rep.passed, rep.raw_output)
        self.assertEqual(rep.axioms["plain"], [])
        self.assertEqual(set(rep.axioms["classical"]), {"propext", "Classical.choice", "Quot.sound"})
        self.assertIn("Axioms used: Classical.choice, Quot.sound, propext", format_report(rep))

    def test_report_without_axioms_says_none(self) -> None:
        rep = verify("theorem t : True := trivial", "t")
        self.assertTrue(rep.passed, rep.raw_output)
        self.assertIn("Axioms used: none", format_report(rep))

    def test_native_decide_fails_audit(self) -> None:
        rep = verify(
            "theorem native : 12345 % 7 = 4 := by native_decide\ntheorem fine : True := trivial\n",
            "native",
            "fine",
        )
        self.assertFalse(rep.passed)
        obs = by_name(rep)
        self.assertFalse(obs["native"].passed)
        self.assertIn("disallowed axioms", obs["native"].error_detail, rep.raw_output)
        self.assertTrue(obs["fine"].passed, rep.raw_output)
        self.assertNotIn("Axioms used", format_report(rep))

    def test_custom_axiom_fails_audit(self) -> None:
        rep = verify("axiom cheat : 1 = 2\ntheorem t : 1 = 2 := cheat\n", "t")
        self.assertFalse(rep.passed)
        self.assertEqual(rep.axioms["t"], ["cheat"])
        self.assertIn("cheat", by_name(rep)["t"].error_detail)

    def test_certificate_is_audited_even_if_not_an_obligation(self) -> None:
        rep = verify(
            "axiom cheat : 1 = 2\n"
            "theorem ok : True := trivial\n"
            "theorem foo_evolution_certified : 1 = 2 := cheat\n",
            "ok",
        )
        self.assertFalse(rep.passed)
        obs = by_name(rep)
        self.assertTrue(obs["ok"].passed)
        self.assertIn("cheat", obs["foo_evolution_certified"].error_detail)

    def test_theorems_in_namespaces_are_audited(self) -> None:
        rep = verify(
            "namespace A.B\nsection\ntheorem inner : True := trivial\nend\n"
            "private theorem hidden : True := trivial\nend A.B\n"
            "theorem outer : True := trivial\n",
            "inner",
            "A.B.hidden",
            "outer",
        )
        self.assertTrue(rep.passed, rep.raw_output)
        self.assertEqual(rep.axioms, {"inner": [], "A.B.hidden": [], "outer": []})

    def test_missing_audit_result_fails(self) -> None:
        # `#exit` stops Lean before the audit commands, with a zero exit code.
        rep = verify("theorem t : True := trivial\n#exit\n", "t")
        self.assertFalse(rep.passed)
        self.assertIn("axiom audit gave no result", by_name(rep)["t"].error_detail)

    def test_kept_file_keeps_source_as_prefix(self) -> None:
        source = "theorem t : True := trivial"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "out" / "kept.lean"
            rep = verify(source, "t", keep_lean_path=path)
            self.assertTrue(rep.passed, rep.raw_output)
            text = path.read_text(encoding="utf-8")
        self.assertTrue(text.startswith(source + "\n"))
        self.assertIn("#print axioms", text)


class TestSorry(unittest.TestCase):
    def test_sorry_theorem_fails(self) -> None:
        rep = verify(
            "theorem fine : True := trivial\ntheorem lazy : 1 = 2 := by\n  sorry\n", "fine", "lazy"
        )
        self.assertFalse(rep.passed)
        obs = by_name(rep)
        self.assertTrue(obs["fine"].passed, rep.raw_output)
        self.assertFalse(obs["lazy"].passed)
        self.assertIn("sorry", obs["lazy"].error_detail)
        self.assertEqual(rep.axioms["lazy"], ["sorryAx"])

    def test_sorry_in_supporting_theorem_fails_the_run(self) -> None:
        rep = verify("theorem helper : 1 = 2 := sorry\ntheorem fine : True := trivial\n", "fine")
        self.assertFalse(rep.passed)
        obs = by_name(rep)
        self.assertTrue(obs["fine"].passed)
        self.assertFalse(obs["helper"].passed)

    def test_sorry_in_definition_fails_the_run(self) -> None:
        rep = verify("def hole : Nat := sorry\ntheorem fine : True := trivial\n", "fine")
        self.assertFalse(rep.passed)
        self.assertIn("sorry", by_name(rep)["fine"].error_detail)


class TestVerdicts(unittest.TestCase):
    def test_missing_theorem_fails(self) -> None:
        rep = verify("theorem present : True := trivial\n", "present", "absent")
        self.assertFalse(rep.passed)
        obs = by_name(rep)
        self.assertTrue(obs["present"].passed, rep.raw_output)
        self.assertEqual(obs["absent"].error_detail, "theorem not found in generated source")

    def test_syntax_error_fails_every_obligation(self) -> None:
        rep = verify(
            "def broken : Nat := := 3\ntheorem a : True := trivial\ntheorem b : True := trivial\n", "a", "b"
        )
        self.assertFalse(rep.passed)
        for ob in rep.obligations:
            self.assertFalse(ob.passed)
            self.assertIn("L1:", ob.error_detail)

    def test_unparsed_failure_fails_every_obligation(self) -> None:
        with mock.patch("lean_diff_proof.runner._run_lean", return_value=(134, "Stack overflow detected.")):
            rep = verify("theorem a : True := trivial\ntheorem b : True := trivial\n", "a", "b")
        self.assertFalse(rep.passed)
        self.assertEqual([o.passed for o in rep.obligations], [False, False])
        self.assertEqual(rep.obligations[0].error_detail, "Stack overflow detected.")

    def test_error_in_one_theorem_leaves_others_passing(self) -> None:
        rep = verify("theorem bad : 1 = 2 := by decide\ntheorem good : True := trivial\n", "bad", "good")
        self.assertFalse(rep.passed)
        obs = by_name(rep)
        self.assertFalse(obs["bad"].passed)
        self.assertTrue(obs["good"].passed, rep.raw_output)

    def test_error_in_later_definition_is_not_attributed_to_theorem(self) -> None:
        rep = verify("theorem a : True := trivial\n\ndef later : Nat := \"text\"\n", "a")
        self.assertFalse(rep.passed)
        # The "L<line>:" prefix marks an error located outside every theorem.
        self.assertTrue(by_name(rep)["a"].error_detail.startswith("L3:"), rep.raw_output)


class TestTimeout(unittest.TestCase):
    def assert_timed_out(self, rep: VerificationReport, started: float) -> None:
        self.assertLess(time.perf_counter() - started, 5.0)
        self.assertFalse(rep.passed)
        self.assertEqual([o.error_detail for o in rep.obligations], ["timeout"])

    def test_timeout_parameter(self) -> None:
        started = time.perf_counter()
        self.assert_timed_out(verify(SLOW_SOURCE, "slow", timeout_s=1.0), started)

    def test_timeout_from_environment(self) -> None:
        started = time.perf_counter()
        with mock.patch.dict(os.environ, {"LEAN_DIFF_PROOF_TIMEOUT": "0.5"}):
            self.assert_timed_out(verify(SLOW_SOURCE, "slow"), started)

    def test_invalid_timeout_is_rejected(self) -> None:
        for value in ("soon", "0", "-1", "nan"):
            with self.subTest(value=value), mock.patch.dict(os.environ, {"LEAN_DIFF_PROOF_TIMEOUT": value}):
                with self.assertRaises(ValueError):
                    verify("theorem t : True := trivial\n", "t")


if __name__ == "__main__":
    unittest.main()


class TestMemoryCap(unittest.TestCase):
    """Every Lean run is under a hard memory limit (`runner.capped_lean_command`)."""

    def setUp(self) -> None:
        runner._CAP.clear()
        self.addCleanup(runner._CAP.clear)

    def test_systemd_scope_when_available(self) -> None:
        with mock.patch.object(runner, "_probe_cap", return_value="systemd"), mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop(runner.MEMORY_CAP_ENV_VAR, None)
            command = runner.capped_lean_command(["--json", "f.lean"], 4096)
        self.assertIn("systemd-run", command)
        self.assertIn("MemoryMax=4096M", command)
        self.assertIn("MemorySwapMax=0", command)
        self.assertEqual(command[-3:], ["--memory=4096", "--json", "f.lean"])

    def test_prlimit_otherwise(self) -> None:
        with mock.patch.object(runner, "_probe_cap", return_value="prlimit"), mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop(runner.MEMORY_CAP_ENV_VAR, None)
            command = runner.capped_lean_command(["f.lean"], 4096)
        self.assertEqual(command[:3], ["lake", "env", "prlimit"])
        self.assertEqual(command[3], f"--as={(4096 + runner.ADDRESS_SPACE_OVERHEAD_MB) * 1024 * 1024}")

    def test_refused_without_a_hard_limit(self) -> None:
        """Lean is not started, and every obligation fails with the reason."""
        with mock.patch.object(runner, "_probe_cap", return_value="none"), \
                mock.patch.dict(os.environ, {}, clear=False), \
                mock.patch.object(runner.subprocess, "Popen", side_effect=AssertionError("Lean was started")):
            os.environ.pop(runner.MEMORY_CAP_ENV_VAR, None)
            with self.assertRaises(runner.MemoryCapUnavailable):
                runner.capped_lean_command(["f.lean"])
            rep = verify("theorem a : True := trivial\n", "a")
        self.assertFalse(rep.passed)
        self.assertTrue(rep.obligations[0].error_detail.startswith("no hard limit"), rep.obligations[0].error_detail)

    def test_default_and_environment_limit(self) -> None:
        with mock.patch.dict(os.environ, {runner.MEMORY_ENV_VAR: ""}):
            self.assertEqual(runner.resolve_memory(None), runner.DEFAULT_MEMORY_MB)
        with mock.patch.dict(os.environ, {runner.MEMORY_ENV_VAR: "1234"}):
            self.assertEqual(runner.resolve_memory(None), 1234)
            self.assertEqual(runner.resolve_memory(99), 99)
        with mock.patch.dict(os.environ, {runner.MEMORY_ENV_VAR: "lots"}):
            with self.assertRaises(ValueError):
                runner.resolve_memory(None)

    def test_stopped_by_cap(self) -> None:
        self.assertTrue(runner.stopped_by_cap(137, ""))
        self.assertTrue(runner.stopped_by_cap(-9, ""))
        self.assertTrue(runner.stopped_by_cap(143, ""))
        self.assertTrue(runner.stopped_by_cap(134, "lean::exception: failed to create thread"))
        self.assertFalse(runner.stopped_by_cap(134, "Stack overflow detected."))
        self.assertFalse(runner.stopped_by_cap(None, ""))
        self.assertFalse(runner.stopped_by_cap(0, "out of memory"))

    def test_a_run_past_the_limit_is_stopped(self) -> None:
        """A real run: a list of 50 million numbers needs about 1.2 GB; under 600 MB the limit stops
        Lean (`lean -M` does not: the interpreter allocates it), and every obligation says why."""
        source = "theorem a : True := trivial\n#eval (List.replicate 50000000 (7 : Nat)).length\n"
        rep = verify(source, "a", memory_mb=600)
        self.assertFalse(rep.passed)
        self.assertTrue(rep.obligations[0].error_detail.startswith("memory: "), rep.obligations[0].error_detail)
        self.assertIn("600 MB", rep.obligations[0].error_detail)
        self.assertTrue(verify(source, "a", memory_mb=6000).passed)

    def test_the_kernel_engine_answers_unsupported(self) -> None:
        """A kernel run stopped by the limit gives `unsupported` with the reason."""
        from lean_diff_proof import symbolic

        stopped = runner.LeanStoppedByMemory("memory: Lean was stopped at its hard memory limit of 200 MB (systemd)")
        with mock.patch.object(symbolic, "_run_lean", side_effect=stopped):
            with self.assertRaises(symbolic.KernelTimeout) as caught:
                symbolic.interpreted_answer({"kind": "nginx_intent"}, 30)
        self.assertIn("hard memory limit of 200 MB", str(caught.exception))
        report = VerificationReport("nginx", False, 0.0, [
            ObligationResult("checker_answer", "Kernel", "", False, error_detail=str(stopped)),
            ObligationResult("request_certified", "Kernel", "", False, error_detail=str(stopped)),
        ])
        with mock.patch.object(symbolic, "interpreted_answer", return_value={"status": "certified", "obligations": []}), \
                mock.patch.object(symbolic, "run_lean_verification", return_value=report), \
                mock.patch.object(symbolic, "_verdicts", return_value=[]), \
                mock.patch.object(symbolic, "_lean_verdicts", return_value="[]"):
            with self.assertRaises(symbolic.KernelTimeout) as caught:
                symbolic.kernel_answer("nginx", {"kind": "nginx_intent"}, 30)
        self.assertIn("hard memory limit of 200 MB", str(caught.exception))

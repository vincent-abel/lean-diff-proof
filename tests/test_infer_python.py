"""Tests of intent inference on the Python domain, through the frontend and through the `infer` command."""

from __future__ import annotations

import itertools
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

import yaml

from lean_diff_proof.frontends import python_api
from lean_diff_proof.frontends.python_api import InferredIntent
from lean_diff_proof.runner import VerificationReport, run_lean_verification

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ROOT / "examples" / "python_api"
V1 = EXAMPLES / "api_v1.py"
HAND_WRITTEN = "tier == 0 or requested_bytes <= 4000000000"
REQUESTS = (-1, 0, 1, 999_999_999, 4_000_000_000, 4_000_000_001, 4_294_967_296, 16_000_000_000, 16_000_000_001)

PRELUDE = "def api_endpoint(fn):\n    return fn\n\n"
CLAMP = "def clamp(x: int, lo: int, hi: int) -> int:\n    return max(lo, min(x, hi))\n\n"


class InferTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def write(self, name: str, text: str) -> Path:
        path = self.dir / name
        path.write_text(text, encoding="utf-8")
        return path

    def endpoint(self, name: str, signature: str, body: str, helpers: str = "") -> Path:
        """Write a module with the single endpoint `f`."""
        return self.write(name, f"{PRELUDE}{helpers}@api_endpoint\ndef f{signature}:\n    {body}\n")

    def infer_endpoint(self, signature: str, body1: str, body2: str, helpers: str = "") -> dict[str, Any]:
        """Infer the change of the single endpoint `f`, check that `verify` proves it, and return its entry."""
        v1 = self.endpoint("v1.py", signature, body1, helpers)
        v2 = self.endpoint("v2.py", signature, body2, helpers)
        intent = python_api.infer_intent(v1, v2)
        report = self.verify(v1, v2, intent)
        self.assertTrue(report.passed, report.raw_output)
        self.notes = intent.notes
        return intent["changed_endpoints"]["f"]

    def verify(self, v1: Path, v2: Path, intent: dict[str, Any]) -> VerificationReport:
        path = self.write("checked.yaml", yaml.safe_dump(dict(intent)))
        return run_lean_verification("python_api", *python_api.generate_lean_proof(v1, v2, path))

    def assert_equivalent(self, left: str, right: str, grid: dict[str, Any]) -> None:
        for values in itertools.product(*grid.values()):
            env = dict(zip(grid, values))
            self.assertEqual(bool(eval(left, {}, env)), bool(eval(right, {}, env)), f"{left} / {right} at {env}")


class TestExamples(InferTestCase):
    def test_round_trip(self) -> None:
        v2 = EXAMPLES / "api_v2_good.py"
        intent = python_api.infer_intent(V1, v2)
        self.assertEqual(list(intent), ["changed_endpoints"])
        self.assertEqual(list(intent["changed_endpoints"]), ["compute_quota"])
        entry = intent["changed_endpoints"]["compute_quota"]
        self.assert_equivalent(
            entry["unchanged_when"], HAND_WRITTEN, {"tier": range(-2, 4), "requested_bytes": REQUESTS}
        )
        self.assertEqual(entry["changed_from"], [0, 4_000_000_000])
        self.assertEqual(entry["output_range"], [0, 16_000_000_000])
        self.assertEqual(entry["delta_output"], "min(requested_bytes, 16000000000)")
        self.assertNotIn("valid_input", entry)
        self.assertTrue(any("valid_input" in note for note in intent.notes))
        self.assertFalse(any("fallback" in note for note in intent.notes), intent.notes)
        report = self.verify(V1, v2, intent)
        self.assertTrue(report.passed, report.raw_output)

    def test_overflow_shows_the_wrapped_output(self) -> None:
        v2 = EXAMPLES / "api_v2_overflow.py"
        intent = python_api.infer_intent(V1, v2)
        # The wrapped leaf is not a clamp, so the delta is the whole branch and no range is claimed.
        self.assertEqual(
            intent["changed_endpoints"],
            {
                "compute_quota": {
                    "unchanged_when": "tier == 0",
                    "delta_output": "max(0, min(requested_bytes, 16000000000)) % 4294967296",
                }
            },
        )
        report = self.verify(V1, v2, intent)
        self.assertTrue(report.passed, report.raw_output)
        claims = {o.name: o.description for o in report.obligations}
        self.assertNotIn("compute_quota_safety", claims)
        self.assertIn("% 4294967296", claims["compute_quota_delta_exact"])
        self.assertRegex(
            claims["compute_quota_effectiveness"],
            r"differs from V1 somewhere in the delta \(witness: compute_quota\(requested_bytes=\d+, tier=-?\d+\)\)",
        )


class TestPredicates(InferTestCase):
    def test_helper_change_affects_two_endpoints(self) -> None:
        def module(rate: int) -> str:
            return (
                f"{PRELUDE}def rate(tier: int) -> int:\n    if tier == 0:\n        return 100\n"
                f"    else:\n        return {rate}\n\n"
                "@api_endpoint\ndef per_minute(tier: int) -> int:\n    return rate(tier)\n\n"
                "@api_endpoint\ndef per_hour(level: int) -> int:\n    return 60 * rate(level)\n\n"
                "@api_endpoint\ndef version(x: int) -> int:\n    return 1\n"
            )

        v1, v2 = self.write("v1.py", module(1000)), self.write("v2.py", module(500))
        intent = python_api.infer_intent(v1, v2)
        self.assertEqual(
            intent["changed_endpoints"],
            {
                "per_minute": {"unchanged_when": "tier == 0", "delta_output": "500"},
                "per_hour": {"unchanged_when": "level == 0", "delta_output": "60 * 500"},
            },
        )
        self.assertTrue(self.verify(v1, v2, intent).passed)

    def test_moved_threshold(self) -> None:
        entry = self.infer_endpoint(
            "(x: int) -> int", "return 1 if x > 10 else 0", "return 1 if x > 20 else 0"
        )
        self.assert_equivalent(entry["unchanged_when"], "not 10 < x <= 20", {"x": range(0, 31)})
        self.assertEqual(entry["delta_output"], "0")

    def test_both_bounds_change(self) -> None:
        entry = self.infer_endpoint("(x: int) -> int", "return clamp(x, 0, 10)", "return clamp(x, 5, 20)", CLAMP)
        self.assert_equivalent(entry["unchanged_when"], "5 <= x <= 10", {"x": range(-5, 31)})
        self.assertEqual((entry["changed_from"], entry["output_range"]), ([0, 10], [5, 20]))

    def test_single_bounds(self) -> None:
        for before, after, unchanged in (
            ("min(x + 1, 8)", "min(x + 1, 5)", "x + 1 <= 5"),
            ("max(3, x)", "max(x, 6)", "x >= 6"),
            ("2 * min(x, 8)", "2 * min(x, 9)", "x <= 8"),
        ):
            with self.subTest(before=before, after=after):
                entry = self.infer_endpoint("(x: int) -> int", f"return {before}", f"return {after}")
                self.assert_equivalent(entry["unchanged_when"], unchanged, {"x": range(-5, 15)})

    def test_locals_strings_and_booleans(self) -> None:
        body = (
            "base: int = 10\n    if plan == 'pro' and not suspended:\n        base = {}\n"
            "    if x > 3:\n        return base + x\n    return base"
        )
        entry = self.infer_endpoint("(x: int, plan: str, suspended: bool) -> int", body.format(50), body.format(60))
        self.assert_equivalent(
            entry["unchanged_when"],
            "plan != 'pro' or suspended",
            {"x": range(0, 6), "plan": ["", "pro", "free"], "suspended": [False, True]},
        )

    def test_boolean_endpoint(self) -> None:
        entry = self.infer_endpoint("(age: int) -> bool", "return age >= 18", "return age >= 21")
        self.assertNotIn("output_range", entry)
        self.assertEqual(entry["delta_output"], "age >= 21")

    def test_endpoint_without_parameters(self) -> None:
        entry = self.infer_endpoint("() -> int", "return 1", "return 2")
        self.assertEqual(entry, {"unchanged_when": "False", "delta_output": "2"})


class TestWeakening(InferTestCase):
    TIERED = "if tier == 0:\n        return clamp(x, 0, {})\n    else:\n        return clamp(x, 0, 100)"

    def test_range_is_waived_when_the_delta_does_not_reach_its_bound(self) -> None:
        entry = self.infer_endpoint(
            "(x: int, tier: int) -> int", self.TIERED.format(10), self.TIERED.format(20), CLAMP
        )
        self.assertIn("output_range", entry)
        self.assertIsNone(entry["output_range"])
        self.assertNotIn("changed_from", entry)
        self.assert_equivalent(
            entry["unchanged_when"], "tier != 0 or x <= 10", {"x": range(-2, 30), "tier": range(-1, 3)}
        )
        self.assertTrue(any("`output_range` is null" in note for note in self.notes), self.notes)

    def test_rejected_refinement_falls_back_to_the_path_conditions(self) -> None:
        wrong = python_api._dnf(python_api.ast.parse("x > 15", mode="eval").body)
        with mock.patch.object(python_api, "_value_delta", return_value=wrong):
            entry = self.infer_endpoint(
                "(x: int, tier: int) -> int", self.TIERED.format(10), self.TIERED.format(20), CLAMP
            )
        self.assertEqual(entry["unchanged_when"], "tier != 0")
        self.assertTrue(any("fallback: Lean did not prove" in note for note in self.notes), self.notes)

    def test_too_many_branches_fall_back_to_the_whole_input_space(self) -> None:
        with mock.patch.object(python_api, "MAX_TREE_NODES", 0):
            entry = self.infer_endpoint(
                "(x: int) -> int", "return 1 if x > 10 else 0", "return 1 if x > 20 else 0"
            )
        self.assertEqual(entry["unchanged_when"], "False")
        self.assertTrue(any("too many branches" in note for note in self.notes), self.notes)

    def test_equivalent_code_is_not_a_change(self) -> None:
        v1 = self.endpoint("v1.py", "(x: int) -> int", "return 1 if x > 10 else 0")
        v2 = self.endpoint("v2.py", "(y: int) -> int", "return 0 if y <= 10 else 1")
        intent = python_api.infer_intent(v1, v2)
        self.assertEqual(intent, {"changed_endpoints": {}})
        self.assertTrue(any("same output on every input" in note for note in intent.notes), intent.notes)

    def test_unproved_change_is_an_error(self) -> None:
        v1 = self.endpoint("v1.py", "(x: int) -> int", "return 0")
        v2 = self.endpoint("v2.py", "(x: int) -> int", "return 1 if x * x == 1522756 else 0")
        with self.assertRaisesRegex(ValueError, "Cannot infer an intent for 'f'"):
            python_api.infer_intent(v1, v2)

    def test_removed_endpoint_and_changed_signature_are_errors(self) -> None:
        v1 = self.endpoint("v1.py", "(x: int) -> int", "return 0")
        with self.assertRaisesRegex(ValueError, "'f' was removed in V2"):
            python_api.infer_intent(v1, self.write("v2.py", PRELUDE))
        with self.assertRaisesRegex(ValueError, "'f' has another signature in V2"):
            python_api.infer_intent(v1, self.endpoint("v2.py", "(x: bool) -> int", "return 0"))


class TestOptionalRange(InferTestCase):
    def test_known_range_cannot_be_left_out_silently(self) -> None:
        v2 = EXAMPLES / "api_v2_good.py"
        cfg: dict[str, Any] = {"unchanged_when": HAND_WRITTEN}
        with self.assertRaisesRegex(KeyError, "output_range"):
            self.verify(V1, v2, {"changed_endpoints": {"compute_quota": cfg}})
        report = self.verify(V1, v2, {"changed_endpoints": {"compute_quota": {**cfg, "output_range": None}}})
        self.assertTrue(report.passed, report.raw_output)

    def test_no_op_is_rejected_without_a_range(self) -> None:
        v2 = EXAMPLES / "api_v2_noop.py"
        cfg = {"unchanged_when": HAND_WRITTEN, "output_range": None}
        report = self.verify(V1, v2, {"changed_endpoints": {"compute_quota": cfg}})
        failed = {o.name for o in report.obligations if not o.passed}
        self.assertEqual(failed, {"compute_quota_effectiveness"})
        cexs = python_api.find_counterexamples(V1, v2, self.dir / "checked.yaml", failed)
        self.assertIn("found no valid input in the delta", cexs["compute_quota_effectiveness"])

    def test_wrong_predicate_has_a_counterexample_without_a_range(self) -> None:
        v2 = EXAMPLES / "api_v2_overflow.py"
        report = self.verify(V1, v2, {"changed_endpoints": {"compute_quota": {"unchanged_when": "tier == 1"}}})
        failed = {o.name for o in report.obligations if not o.passed}
        self.assertEqual(failed, {"compute_quota_non_regression"})
        cexs = python_api.find_counterexamples(V1, v2, self.dir / "checked.yaml", failed)
        self.assertIn("tier=1) -> V1=", cexs["compute_quota_non_regression"])


class TestNotes(unittest.TestCase):
    def test_intent_is_a_plain_mapping_with_notes(self) -> None:
        intent = InferredIntent({"changed_endpoints": {}})
        self.assertEqual((intent, intent.notes), ({"changed_endpoints": {}}, []))


class TestCommand(InferTestCase):
    def run_cli(self, *args: str | Path) -> subprocess.CompletedProcess[str]:
        env = {**os.environ, "PYTHONPATH": str(ROOT / "src"), "PYTHONIOENCODING": "utf-8"}
        return subprocess.run(
            [sys.executable, "-m", "lean_diff_proof.cli", *map(str, args)],
            capture_output=True,
            encoding="utf-8",
            env=env,
        )

    def test_output_file_is_accepted_by_verify(self) -> None:
        v2, out = EXAMPLES / "api_v2_good.py", self.dir / "intent.yaml"
        proc = self.run_cli("infer", "python_api", V1, v2, "-o", out)
        self.assertEqual((proc.returncode, proc.stderr), (0, ""), proc.stdout)
        self.assertIn("CERTIFIED (verified checker, compiled)", proc.stdout)
        text = out.read_text(encoding="utf-8")
        self.assertTrue(text.startswith("# Inferred from api_v1.py and api_v2_good.py."), text)
        self.assertIn("must be reviewed", text)
        self.assertIn("# `valid_input` cannot be inferred", text)
        self.assertIn("    output_range: [0, 16000000000]\n", text)
        self.assertEqual(self.run_cli("verify", "python_api", V1, v2, out).returncode, 0)

    def test_yaml_on_stdout_and_report_on_stderr(self) -> None:
        v2 = EXAMPLES / "api_v2_overflow.py"
        proc = self.run_cli("infer", "python_api", V1, v2)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(list(yaml.safe_load(proc.stdout)["changed_endpoints"]), ["compute_quota"])
        self.assertIn("CERTIFIED (verified checker, compiled)", proc.stderr)
        unchecked = self.run_cli("infer", "python_api", V1, v2, "--no-check")
        self.assertEqual((unchecked.returncode, unchecked.stdout, unchecked.stderr), (0, proc.stdout, ""))

    def test_no_op_writes_nothing(self) -> None:
        out = self.dir / "intent.yaml"
        proc = self.run_cli("infer", "python_api", V1, EXAMPLES / "api_v2_noop.py", "-o", out)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("No changed endpoint between api_v1.py and api_v2_noop.py", proc.stdout)
        self.assertFalse(out.exists())

    def test_added_endpoint(self) -> None:
        added = "\n\n@api_endpoint\ndef ping(x: int) -> int:\n    return x\n"
        v2 = self.write("v2.py", V1.read_text(encoding="utf-8") + added)
        out = self.dir / "intent.yaml"
        proc = self.run_cli("infer", "python_api", V1, v2, "-o", out)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(
            yaml.safe_load(out.read_text(encoding="utf-8")), {"changed_endpoints": {}, "added_endpoints": ["ping"]}
        )


if __name__ == "__main__":
    unittest.main()

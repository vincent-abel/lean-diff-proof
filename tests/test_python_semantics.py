"""Tests of the Python frontend semantics: division, single-witness tightness, exact delta output."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from lean_diff_proof.frontends import python_api
from lean_diff_proof.frontends.python_api import UnsupportedPythonError
from lean_diff_proof.runner import VerificationReport, run_lean_verification

EXAMPLES = Path(__file__).resolve().parent.parent / "examples" / "python_api"
GOOD_V2 = (EXAMPLES / "api_v2_good.py").read_text(encoding="utf-8")
INTENT = (EXAMPLES / "intent.yaml").read_text(encoding="utf-8")
DELTA_OUTPUT = '    delta_output: "min(requested_bytes, 16000000000)"\n'


class PythonSemanticsTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def write(self, name: str, text: str) -> Path:
        path = self.dir / name
        path.write_text(text, encoding="utf-8")
        return path


class TestDivision(PythonSemanticsTestCase):
    def test_negative_divisors_match_cpython(self) -> None:
        code = (
            "def quotient(x: int) -> int:\n    return x // -2\n"
            "def remainder(x: int) -> int:\n    return x % -2\n"
        )
        path = self.write("div.py", code)
        src, obs = python_api.generate_lean_proof(path, path, self.write("intent.yaml", "changed_endpoints: {}\n"))
        self.assertEqual((7 // -2, 7 % -2, -7 // -2, -7 % -2), (-4, -1, 3, -1))
        for i, x in enumerate((7, -7)):
            for name, value in (("quotient", x // -2), ("remainder", x % -2)):
                thm = f"{name}_check_{i}"
                src += f"\ntheorem {thm} : V1.{name} ({x}) = ({value} : Int) := by decide\n"
                obs.append((thm, "Semantics", f"{name}({x}) = {value}"))
        rep = run_lean_verification("python_api", src, obs)
        self.assertEqual(len(rep.obligations), 4)
        self.assertTrue(rep.passed, rep.raw_output)

    def test_possibly_zero_divisor_is_rejected(self) -> None:
        for op in ("//", "%"):
            for divisor in ("y", "0", "-0", "(1 - 1)", "-y", "True"):
                with self.subTest(op=op, divisor=divisor):
                    path = self.write("div.py", f"def f(x: int, y: int) -> int:\n    return x {op} {divisor}\n")
                    with self.assertRaisesRegex(UnsupportedPythonError, "possibly-zero value is not modeled"):
                        python_api.parse_python_module(path)


class TestQuotaDelta(PythonSemanticsTestCase):
    def paths(self, v2: str, intent: str) -> tuple[Path, Path, Path]:
        return EXAMPLES / "api_v1.py", self.write("v2.py", v2), self.write("intent.yaml", intent)

    def verify(self, v2: str, intent: str) -> VerificationReport:
        return run_lean_verification("python_api", *python_api.generate_lean_proof(*self.paths(v2, intent)))

    def zero_inside_delta(self) -> str:
        """A V2 that returns 0 strictly between the old and the new bound, and is otherwise correct."""
        body = "        return clamp_int(requested_bytes, 0, 16_000_000_000)\n"
        self.assertIn(body, GOOD_V2)
        return GOOD_V2.replace(
            body,
            "        if requested_bytes > 4_000_000_000 and requested_bytes < 16_000_000_000:\n"
            "            return 0\n"
            "        else:\n"
            "            return clamp_int(requested_bytes, 0, 16_000_000_000)\n",
        )

    def test_tightness_uses_a_single_witness(self) -> None:
        src, obs = python_api.generate_lean_proof(*self.paths(GOOD_V2, INTENT))
        c = "compute_quota_contract"
        self.assertIn(
            f"(∃ x : compute_quota_Input, {c}.validInput x ∧ {c}.inDelta x ∧ "
            f"{c}.v2 x = 16000000000 ∧ {c}.v1 x ≠ {c}.v2 x)",
            " ".join(src.split()),
        )
        self.assertNotIn("delta_exact", src)
        rep = run_lean_verification("python_api", src, obs)
        self.assertTrue(rep.passed, rep.raw_output)

    def test_good_v2_satisfies_delta_output(self) -> None:
        rep = self.verify(GOOD_V2, INTENT + DELTA_OUTPUT)
        self.assertTrue(rep.passed, rep.raw_output)
        stages = {o.name: o.stage for o in rep.obligations}
        self.assertEqual(stages["compute_quota_delta_exact"], "Stage 1a (Safety)")

    def test_zero_inside_delta_fails_delta_exact_only(self) -> None:
        v2 = self.zero_inside_delta()
        # Without `delta_output`, nothing constrains this V2 inside the delta beyond the range.
        self.assertTrue(self.verify(v2, INTENT).passed)

        rep = self.verify(v2, INTENT + DELTA_OUTPUT)
        failed = {o.name for o in rep.obligations if not o.passed}
        self.assertFalse(rep.passed)
        self.assertEqual(failed, {"compute_quota_delta_exact"}, rep.raw_output)
        cex = python_api.find_counterexamples(*self.paths(v2, INTENT + DELTA_OUTPUT), failed)
        self.assertIn(
            "compute_quota(requested_bytes=4000000001, tier=1) -> V2=0, expected 4000000001",
            cex["compute_quota_delta_exact"],
        )

    def test_delta_output_is_restricted_to_the_parameters(self) -> None:
        for expr, message in (
            ("other + 1", "Unknown name"),
            ("clamp_int(requested_bytes, 0, 1)", "Unsupported function call"),
            ("requested_bytes // tier", "possibly-zero"),
        ):
            with self.subTest(expr=expr):
                with self.assertRaisesRegex(UnsupportedPythonError, message):
                    python_api.generate_lean_proof(*self.paths(GOOD_V2, INTENT + f"    delta_output: '{expr}'\n"))

    def test_predicates_reject_module_functions(self) -> None:
        for key, predicate in (
            ("valid_input", "requested_bytes >= 0 and tier >= 0"),
            ("unchanged_when", "tier == 0 or requested_bytes <= 4000000000"),
        ):
            with self.subTest(key=key):
                self.assertIn(predicate, INTENT)
                intent = INTENT.replace(predicate, predicate + " and u32_wrap(tier) == tier")
                with self.assertRaisesRegex(ValueError, f"`{key}` of compute_quota: u32_wrap"):
                    python_api.generate_lean_proof(*self.paths(GOOD_V2, intent))

    def test_predicates_allow_min_and_max(self) -> None:
        intent = INTENT.replace("requested_bytes >= 0 and tier >= 0", "min(requested_bytes, tier) >= 0").replace(
            "requested_bytes <= 4000000000", "max(requested_bytes, 0) <= 4000000000"
        )
        self.assertIn("min(", intent)
        self.assertIn("max(", intent)
        rep = self.verify(GOOD_V2, intent)
        self.assertTrue(rep.passed, rep.raw_output)

    def test_declared_baseline_range_is_proved(self) -> None:
        rep = self.verify(GOOD_V2, INTENT)
        self.assertTrue(rep.passed, rep.raw_output)
        baseline = {o.name: o for o in rep.obligations}["compute_quota_baseline_range"]
        self.assertEqual(baseline.stage, "Stage 1a (Safety)")
        self.assertIn("baseline range of V1", baseline.description)

    def test_v1_outside_changed_from_fails_baseline_range_only(self) -> None:
        for declared, outside in (
            ("[0, 3000000000]", "V1=3000000001, outside [0, 3000000000]"),
            ("[1, 4000000000]", "V1=0, outside [1, 4000000000]"),
        ):
            with self.subTest(declared=declared):
                intent = INTENT.replace("changed_from: [0, 4000000000]", f"changed_from: {declared}")
                self.assertIn(declared, intent)
                rep = self.verify(GOOD_V2, intent)
                failed = {o.name for o in rep.obligations if not o.passed}
                self.assertFalse(rep.passed)
                self.assertEqual(failed, {"compute_quota_baseline_range"}, rep.raw_output)
                cex = python_api.find_counterexamples(*self.paths(GOOD_V2, intent), failed)
                self.assertIn(outside, cex["compute_quota_baseline_range"])

    def test_changed_from_is_optional(self) -> None:
        intent = INTENT.replace("    changed_from: [0, 4000000000]\n", "")
        self.assertNotIn("changed_from", intent)
        rep = self.verify(GOOD_V2, intent)
        self.assertTrue(rep.passed, rep.raw_output)
        self.assertNotIn("compute_quota_baseline_range", {o.name for o in rep.obligations})

    def test_descriptions_are_sober(self) -> None:
        _, obs = python_api.generate_lean_proof(*self.paths(GOOD_V2, INTENT + DELTA_OUTPUT))
        for name, _, description in obs:
            with self.subTest(name=name):
                self.assertNotRegex(description, r"100%|\bALL\b|!")


class TestInferredRange(PythonSemanticsTestCase):
    def output_spec(self, body: str) -> dict[str, object]:
        path = self.write(
            "module.py",
            "def api_endpoint(fn):\n    return fn\n\n"
            "def clamp_int(x: int, lo: int, hi: int) -> int:\n    return max(lo, min(x, hi))\n\n"
            "@api_endpoint\ndef f(x: int, y: int) -> int:\n" + body,
        )
        return python_api.extract_human_spec(path)["endpoints"]["f"]["output"]

    def test_range_covers_every_return(self) -> None:
        for body, expected in (
            ("    return clamp_int(x, -5, 10)\n", [-5, 10]),
            ("    if y == 0:\n        return clamp_int(x, 2, 90)\n    return clamp_int(x, 0, 10)\n", [0, 90]),
            (
                "    if y == 0:\n        return clamp_int(x, 0, 10)\n"
                "    elif y == 1:\n        return clamp_int(x, -3, 5)\n"
                "    else:\n        return clamp_int(x, 1, 20)\n",
                [-3, 20],
            ),
            ("    return clamp_int(x, 0, 10)\n    return x\n", [0, 10]),
            (
                "    if y == 0:\n        return clamp_int(x, 0, 10)\n"
                "    else:\n        return clamp_int(x, 0, 20)\n    return x\n",
                [0, 20],
            ),
        ):
            with self.subTest(body=body):
                self.assertEqual(self.output_spec(body).get("range"), expected)

    def test_no_range_when_a_return_is_not_bounded(self) -> None:
        for body in (
            "    if y == 0:\n        return x\n    return clamp_int(x, 0, 10)\n",
            "    if y == 0:\n        return clamp_int(x, 0, 10)\n    else:\n        return x\n",
            "    if y == 0:\n        if x == 0:\n            return 99\n        else:\n"
            "            return clamp_int(x, 0, 5)\n    return clamp_int(x, 0, 10)\n",
            "    return clamp_int(x, 0, y)\n",
            "    return clamp_int(x, 10, 0)\n",
        ):
            with self.subTest(body=body):
                self.assertNotIn("range", self.output_spec(body))


if __name__ == "__main__":
    unittest.main()

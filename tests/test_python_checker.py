"""The verified checker of Python evolutions (DiffProve.PyCheck): axioms, verdicts and the CLI."""

from __future__ import annotations

import contextlib
import io
import os
import re
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from lean_diff_proof.runner import capped_lean_command
from lean_diff_proof import cli, symbolic
from lean_diff_proof.frontends import python_check
from lean_diff_proof.frontends.python_fragment import COMPLETE_TEXT

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_CORE = REPO_ROOT / "lean_core"
EXAMPLES = REPO_ROOT / "examples" / "python_api"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

AUDITED_THEOREMS = [
    "DiffProve.PyLia.solve_sat",
    "DiffProve.PyLia.solve_unsat",
    "DiffProve.PyLia.solve_decides",
    "DiffProve.PySym.symCall_sound",
    "DiffProve.PyCheck.search_found",
    "DiffProve.PyCheck.search_absent",
    "DiffProve.PyCheck.check_certified",
    "DiffProve.PyCheck.check_refuted",
    "DiffProve.PyCheck.check_certified_iff",
]

ENDPOINT = "def api_endpoint(fn):\n    return fn\n\n"


def module(*functions: str) -> str:
    return ENDPOINT + "\n\n".join(functions) + "\n"


def endpoint(signature: str, *body: str) -> str:
    return "@api_endpoint\n" + helper(signature, *body)


def helper(signature: str, *body: str) -> str:
    return f"def {signature}:\n" + "".join(f"    {line}\n" for line in body)


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = os.pathsep.join([str(Path.home() / ".elan" / "bin"), env.get("PATH", "")])
    return env


class TestAxioms(unittest.TestCase):
    def test_axiom_audit(self) -> None:
        source = "import DiffProve.PyCheck\n" + "".join(f"#print axioms {t}\n" for t in AUDITED_THEOREMS)
        proc = subprocess.run(
            capped_lean_command(["--stdin"]), cwd=LEAN_CORE, env=_lean_env(), input=source, text=True,
            capture_output=True, timeout=300,
        )  # fmt: skip
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        text = " ".join(proc.stdout.split())
        for theorem in AUDITED_THEOREMS:
            match = re.search(rf"'{re.escape(theorem)}' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
            self.assertIsNotNone(match, f"no axiom line for {theorem} in:\n{proc.stdout}")
            assert match is not None
            used = {a.strip() for a in (match.group(2) or "").split(",") if a.strip()}
            self.assertEqual(used - ALLOWED_AXIOMS, set(), theorem)

    def test_no_sorry_in_the_python_files(self) -> None:
        for name in ("Python", "PySym", "PyLia", "PyCheck"):
            text = (LEAN_CORE / "DiffProve" / f"{name}.lean").read_text(encoding="utf-8")
            for word in ("sorry", "native_decide", "partial def", "axiom "):
                self.assertNotIn(word, text, f"{name}.lean")


class CheckerTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def files(self, v1: str, v2: str, intent: str) -> list[Path]:
        paths = [self.dir / "v1.py", self.dir / "v2.py", self.dir / "intent.yaml"]
        for path, text in zip(paths, (v1, v2, intent)):
            path.write_text(text, encoding="utf-8")
        return paths

    def verify(self, files: list[Path], engine: str = symbolic.COMPILED) -> symbolic.SymbolicReport:
        report = cli._verify("python_api", *files, {}, None, engine)
        assert isinstance(report, symbolic.SymbolicReport)
        return report

    def results(self, report: symbolic.SymbolicReport) -> dict[str, bool]:
        return {o.name: o.passed for o in report.obligations}

    def detail(self, report: symbolic.SymbolicReport, name: str) -> str:
        return next(o.counterexample or o.description for o in report.obligations if o.name == name)


class TestExamples(CheckerTestCase):
    def example(self, v2: str) -> list[Path]:
        return [EXAMPLES / "api_v1.py", EXAMPLES / f"api_v2_{v2}.py", EXAMPLES / "intent.yaml"]

    def test_good_is_certified(self) -> None:
        report = self.verify(self.example("good"))
        self.assertTrue(report.passed)
        self.assertEqual(report.engine, symbolic.COMPILED)
        self.assertEqual(report.fragment, f"Fragment: {COMPLETE_TEXT}, decided by the verified checker")
        self.assertIn("V2=16000000000", self.detail(report, "compute_quota_effectiveness"))

    def test_noop_is_ineffective(self) -> None:
        report = self.verify(self.example("noop"))
        self.assertFalse(report.passed)
        self.assertEqual([n for n, ok in self.results(report).items() if not ok], ["compute_quota_effectiveness"])

    def test_overflow_does_not_reach_the_bound(self) -> None:
        report = self.verify(self.example("overflow"))
        self.assertFalse(self.results(report)["compute_quota_effectiveness"])

    def test_regression_has_a_counterexample(self) -> None:
        report = self.verify(self.example("regression"))
        self.assertFalse(self.results(report)["compute_rate_limit_untouched_equiv"])
        self.assertIn("compute_rate_limit(tier=1) -> V1=1000, V2=500", self.detail(report, "compute_rate_limit_untouched_equiv"))


class TestVerdicts(CheckerTestCase):
    INTENT = (
        "changed_endpoints:\n"
        "  f:\n"
        "    valid_input: 'x >= 0'\n"
        "    unchanged_when: 'x <= 10'\n"
        "    output_range: [0, 20]\n"
    )

    def test_widened_clamp(self) -> None:
        files = self.files(
            module(endpoint("f(x: int) -> int", "return min(x, 10)")),
            module(endpoint("f(x: int) -> int", "return min(x, 20)")),
            self.INTENT,
        )
        report = self.verify(files)
        self.assertTrue(report.passed, report.obligations)
        self.assertRegex(self.detail(report, "f_effectiveness"), r"witness: f\(x=\d+\) -> V1=10, V2=20\)")

    def test_out_of_range(self) -> None:
        files = self.files(
            module(endpoint("f(x: int) -> int", "return min(x, 10)")),
            module(endpoint("f(x: int) -> int", "return min(x, 21)")),
            self.INTENT,
        )
        report = self.verify(files)
        self.assertFalse(self.results(report)["f_safety"])
        self.assertRegex(self.detail(report, "f_safety"), r"^f\(x=\d+\) -> V2=21, outside \[0, 20\]$")

    def test_division_and_modulo(self) -> None:
        # `x - x % 4` and `4 * (x // 4)` are equal on every integer, negative ones included.
        v1 = module(endpoint("g(x: int) -> int", "return x - x % 4"))
        v2 = module(endpoint("g(x: int) -> int", "return 4 * (x // 4)"))
        report = self.verify(self.files(v1, v2, "changed_endpoints: {}\n"))
        self.assertTrue(report.passed, report.obligations)
        v2 = module(endpoint("g(x: int) -> int", "return 4 * (x // 4) + (1 if x == -7 else 0)"))
        report = self.verify(self.files(v1, v2, "changed_endpoints: {}\n"))
        self.assertIn("g(x=-7) -> V1=-8, V2=-7", self.detail(report, "g_untouched_equiv"))

    def test_helpers_strings_and_bools(self) -> None:
        v1 = module(
            helper("cap(t: str) -> int", "if t == 'pro':", "    return 100", "return 10"),
            endpoint("h(t: str, on: bool, n: int) -> int", "return min(n, cap(t)) if on else 0"),
        )
        v2 = module(
            helper("cap(t: str) -> int", "if t != 'pro':", "    return 10", "return 100"),
            endpoint("h(t: str, on: bool, n: int) -> int", "if not on:", "    return 0", "return min(cap(t), n)"),
        )
        report = self.verify(self.files(v1, v2, "changed_endpoints: {}\n"))
        self.assertTrue(report.passed, report.obligations)
        v2 = v2.replace("'pro'", "'team'")
        report = self.verify(self.files(v1, v2, "changed_endpoints: {}\n"))
        self.assertRegex(self.detail(report, "h_untouched_equiv"), r"t='(pro|team)', on=True")

    def test_equality_without_a_unit_coefficient(self) -> None:
        # `6x + 10y + 15z == 1` forces an odd `z`: the solver reduces the equality by changes of
        # variables before it eliminates, where plain Fourier-Motzkin would be inexact.
        v1 = module(endpoint("f(x: int, y: int, z: int) -> bool", "return 6 * x + 10 * y + 15 * z == 1"))
        v2 = module(endpoint("f(x: int, y: int, z: int) -> bool", "return 6 * x + 10 * y + 15 * z == 1 and z % 2 != 0"))
        report = self.verify(self.files(v1, v2, "changed_endpoints: {}\n"))
        self.assertTrue(report.passed, report.obligations)
        v2 = module(endpoint("f(x: int, y: int, z: int) -> bool", "return 6 * x + 10 * y + 15 * z == 1 and z != 1"))
        report = self.verify(self.files(v1, v2, "changed_endpoints: {}\n"))
        self.assertRegex(self.detail(report, "f_untouched_equiv"), r"z=1\) -> V1=True, V2=False")

    def test_the_product_of_the_two_versions_is_pruned(self) -> None:
        # Each version has 2^10 paths; their product had 2^20 before the paths were pruned by their
        # literals, and took about 26 s. It now has one path per path of V1.
        body = ["y = x"] + [f"y = min(y, {1000 - 10 * k})" if k % 2 else f"y = max(y, {10 * k - 1000})" for k in range(1, 11)]
        v1 = module(endpoint("f(x: int) -> int", *body, "return y"))
        v2 = module(endpoint("f(x: int) -> int", *body, "return y + 0"))
        files = self.files(v1, v2, "changed_endpoints: {}\n")
        answer = symbolic.run_checker(python_check.PythonProblem(*files).request(), 5)
        self.assertEqual(answer["status"], "certified", answer)

    def test_a_product_of_variables_is_unsupported(self) -> None:
        v1 = module(endpoint("p(x: int, y: int) -> int", "return x * y"))
        report = self.verify(self.files(v1, v1, "changed_endpoints: {}\n"))
        self.assertTrue(report.unsupported)

    def test_cpython_must_confirm(self) -> None:
        files = self.files(
            module(endpoint("f(x: int) -> int", "return min(x, 10)")),
            module(endpoint("f(x: int) -> int", "return min(x, 20)")),
            self.INTENT,
        )
        wrong = {"status": "counterexample", "obligations": [
            {"endpoint": "f", "obligation": ob, "result": {"status": "proved"}}
            for ob in ("range", "exact", "baseline")
        ] + [
            {"endpoint": "f", "obligation": "effectiveness", "result": {"status": "proved", "input": [20]}},
            {"endpoint": "f", "obligation": "non_regression", "result": {"status": "counterexample", "input": [3]}},
        ]}  # fmt: skip
        with mock.patch.object(symbolic, "run_checker", return_value=wrong):
            with self.assertRaises(symbolic.SymbolicEngineError):
                self.verify(files)


class TestCli(CheckerTestCase):
    def run_cli(self, files: list[Path], *options: str) -> str:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            cli.main(["verify", "python_api", *map(str, files), *options])
        return out.getvalue()

    def test_default_engine_falls_back_when_undecided(self) -> None:
        files = [EXAMPLES / "api_v1.py", EXAMPLES / "api_v2_good.py", EXAMPLES / "intent.yaml"]
        undecided = {"status": "unsupported", "reason": "an elimination step was not exact"}
        with mock.patch.object(symbolic, "run_checker", return_value=undecided):
            out = self.run_cli(files)
        self.assertIn("PROVED (Lean 4 kernel certified)", out)
        self.assertIn(
            f"  Fragment: {COMPLETE_TEXT}, but the verified checker gave no verdict (an elimination step was not exact)",
            out.splitlines(),
        )

    def test_keep_lean_uses_the_kernel_engine(self) -> None:
        files = [EXAMPLES / "api_v1.py", EXAMPLES / "api_v2_good.py", EXAMPLES / "intent.yaml"]
        with mock.patch.object(symbolic, "run_checker", side_effect=AssertionError("the checker was started")):
            out = self.run_cli(files, "--keep-lean", str(self.dir / "proof.lean"))
        self.assertIn("PROVED (Lean 4 kernel certified)", out)

    def test_request_translation(self) -> None:
        v1 = module(endpoint("f(x: int, b: bool) -> int", "y = x // -3", "if b and 0 < y <= 5:", "    y = -y", "return y"))
        files = self.files(v1, v1, "changed_endpoints: {}\n")
        request = python_check.PythonProblem(*files).request()
        self.assertEqual(request["old"][0]["body"], [
            "assign", "y", ["floordiv", ["var", "x"], -3],
            ["assign", "y", ["ite", ["and", ["var", "b"], ["and", ["cmp", "<", ["lit", 0], ["var", "y"]],
                                                         ["cmp", "<=", ["var", "y"], ["lit", 5]]]],
                             ["neg", ["var", "y"]], ["var", "y"]],
             ["return", ["var", "y"]]],
        ])  # fmt: skip
        self.assertEqual(request["untouched"], [{"name": "f", "params": [["x", "int"], ["b", "bool"]],
                                                 "old_index": 0, "new_index": 0}])  # fmt: skip


if __name__ == "__main__":
    unittest.main()

"""The classifier of the decidable fragment F ("Presburger Python") and where it is reported."""

from __future__ import annotations

import ast
import contextlib
import io
import tempfile
import unittest
from pathlib import Path

from lean_diff_proof import cli
from lean_diff_proof.frontends import python_api
from lean_diff_proof.frontends.python_fragment import (
    COMPLETE_TEXT,
    UNKNOWN,
    Fragment,
    expression_in_complete_fragment,
    in_complete_fragment,
)
from lean_diff_proof.runner import VerificationReport, format_report

ENDPOINT = "def api_endpoint(fn):\n    return fn\n\n"


def endpoint(signature: str, *body: str) -> str:
    return ENDPOINT + "@api_endpoint\n" + f"def {signature}:\n" + "".join(f"    {line}\n" for line in body)


class FragmentTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def write(self, name: str, text: str) -> Path:
        path = self.dir / name
        path.write_text(text, encoding="utf-8")
        return path

    def fragment(self, code: str, name: str = "f") -> str:
        fn = python_api.parse_python_module(self.write("module.py", code)).by_name(name)
        assert fn is not None
        return fn.fragment

    def assert_complete(self, code: str, name: str = "f") -> None:
        self.assertEqual(self.fragment(code, name), "complete")

    def assert_outside(self, code: str, reason: str, name: str = "f") -> None:
        self.assertRegex(self.fragment(code, name), "^outside: " + reason)


class TestMembers(FragmentTestCase):
    def test_linear_arithmetic(self) -> None:
        self.assert_complete(endpoint("f(x: int, y: int) -> int", "return -x + 2 * y - y * 3 + (x - y)"))

    def test_division_and_modulo_by_literals(self) -> None:
        self.assert_complete(endpoint("f(x: int) -> int", "return x // 4 + x % -3"))

    def test_product_with_a_folded_constant(self) -> None:
        self.assert_complete(endpoint("f(x: int) -> int", "return x * (2 + 3) + (10 // 3) * x"))

    def test_product_with_a_constant_let(self) -> None:
        self.assert_complete(endpoint("f(x: int) -> int", "k = 4", "m: int = k * 2", "return m * x"))

    def test_product_with_a_constant_after_an_if_join(self) -> None:
        self.assert_complete(endpoint(
            "f(x: int, b: bool) -> int", "if b:", "    k = 3", "else:", "    k = 3", "return k * x"
        ))

    def test_product_with_a_constant_helper_argument(self) -> None:
        helper = "def scale(v: int, k: int) -> int:\n    return v * k\n\n"
        self.assert_complete(helper + endpoint("f(x: int) -> int", "return scale(x, 3) + scale(-2, x)"))

    def test_product_with_a_constant_helper_result(self) -> None:
        helper = "def factor() -> int:\n    return 1 + 1\n\n"
        self.assert_complete(helper + endpoint("f(x: int) -> int", "return factor() * x"))

    def test_min_max_conditionals_and_booleans(self) -> None:
        self.assert_complete(endpoint(
            "f(x: int, b: bool) -> int",
            "y = max(0, min(x, 10))",
            "if b and not (x < 0 or 3 <= x < 7):",
            "    return y if x != 5 else -y",
            "return y",
        ))

    def test_bool_result(self) -> None:
        self.assert_complete(endpoint("f(x: int, y: int) -> bool", "return x + y >= 2 * x"))

    def test_string_equality_with_constants(self) -> None:
        self.assert_complete(endpoint(
            "f(plan: str, other: str) -> int",
            "if plan == 'pro' or plan != other:",
            "    return 2",
            "return 1",
        ))

    def test_helper_alone_is_classified_with_unknown_parameters(self) -> None:
        helper = "def scale(v: int, k: int) -> int:\n    return v * k\n\n"
        code = helper + endpoint("f(x: int) -> int", "return scale(x, 3)")
        self.assert_complete(code)
        self.assert_outside(code, "product of two variables `v \\* k` at line 2", name="scale")


class TestExcludedConstructs(FragmentTestCase):
    def test_product_of_two_variables(self) -> None:
        self.assert_outside(
            endpoint("f(x: int, y: int) -> int", "return x * y"), "product of two variables `x \\* y` at line 6"
        )

    def test_product_reached_through_a_helper_argument(self) -> None:
        helper = "def scale(v: int, k: int) -> int:\n    return v * k\n\n"
        self.assert_outside(
            helper + endpoint("f(x: int, y: int) -> int", "return scale(x, y)"), "product of two variables `v \\* k`"
        )

    def test_product_of_a_variable_and_a_non_constant_let(self) -> None:
        self.assert_outside(endpoint("f(x: int) -> int", "k = x + 1", "return k * 2 * x"), "product of two variables")

    def test_product_in_a_branch_that_depends_on_a_variable(self) -> None:
        self.assert_outside(
            endpoint("f(x: int, y: int) -> int", "if x > 0:", "    return x * y", "return 0"), "product of two variables"
        )

    def test_join_of_two_different_constants_is_not_a_constant(self) -> None:
        self.assert_outside(
            endpoint("f(x: int, b: bool) -> int", "k = 2 if b else 3", "return k * x"), "product of two variables"
        )

    def test_string_ordering(self) -> None:
        self.assert_outside(
            endpoint("f(plan: str) -> int", "return 1 if plan < 'pro' else 0"), "string ordering `plan < 'pro'`"
        )

    def test_string_min(self) -> None:
        self.assert_outside(endpoint("f(a: str, b: str) -> str", "return min(a, b)"), "string ordering `min\\(a, b\\)`")

    def test_string_arithmetic(self) -> None:
        self.assert_outside(endpoint("f(a: str) -> str", "return a + 'x'"), "arithmetic on a string")


class TestIntentExpressions(unittest.TestCase):
    def classify(self, text: str, **types: str) -> Fragment:
        return expression_in_complete_fragment(ast.parse(text, mode="eval").body, types)

    def test_linear_intent(self) -> None:
        self.assertTrue(self.classify("x >= 0 and 2 * x <= min(y, 10)", x="int", y="int").complete)

    def test_nonlinear_intent(self) -> None:
        self.assertEqual(self.classify("x * y >= 0", x="int", y="int").reason, "product of two variables `x * y`")

    def test_string_ordering_intent(self) -> None:
        self.assertFalse(self.classify("p >= 'm'", p="str").complete)


class TestApi(unittest.TestCase):
    def test_constant_arguments(self) -> None:
        fn = ast.parse("def scale(v: int, k: int) -> int:\n    return v * k\n").body[0]
        assert isinstance(fn, ast.FunctionDef)
        self.assertFalse(in_complete_fragment({"scale": fn}, "scale").complete)
        self.assertTrue(in_complete_fragment({"scale": fn}, "scale", [UNKNOWN, 7]).complete)

    def test_report_lines(self) -> None:
        self.assertEqual(Fragment().report_line(), f"Fragment: {COMPLETE_TEXT}")
        outside = Fragment("product of two variables `x * y`", 7).located("v2.py")
        self.assertEqual(
            outside.report_line(),
            "Fragment: outside the complete fragment: product of two variables `x * y` at v2.py line 7",
        )
        self.assertEqual(str(outside), "outside: product of two variables `x * y` at v2.py line 7")

    def test_format_report_shows_the_line(self) -> None:
        report = VerificationReport(domain="python_api", passed=False, elapsed_ms=0.0, fragment="Fragment: x")
        self.assertIn("  Fragment: x", format_report(report).splitlines())
        report.fragment = ""
        self.assertNotIn("Fragment", format_report(report))


class TestDiffFragment(FragmentTestCase):
    INTENT = (
        "changed_endpoints:\n"
        "  f:\n"
        "    valid_input: 'x >= 0'\n"
        "    unchanged_when: 'x <= 10'\n"
    )

    def diff(self, v1: str, v2: str, intent: str = INTENT) -> Fragment:
        return python_api.diff_fragment(
            self.write("v1.py", v1), self.write("v2.py", v2), self.write("intent.yaml", intent)
        )

    def test_linear_diff(self) -> None:
        v1 = endpoint("f(x: int) -> int", "return min(x, 10)")
        v2 = endpoint("f(x: int) -> int", "return min(x, 20)")
        self.assertTrue(self.diff(v1, v2).complete)

    def test_product_in_v2_is_located_in_v2(self) -> None:
        v1 = endpoint("f(x: int) -> int", "return min(x, 10)")
        v2 = endpoint("f(x: int) -> int", "return min(x * x, 20)")
        self.assertEqual(str(self.diff(v1, v2)), "outside: product of two variables `x * x` at v2.py line 6")

    def test_untouched_endpoint_is_classified(self) -> None:
        other = "\n@api_endpoint\ndef g(a: int, b: int) -> int:\n    return a * b\n"
        v1 = endpoint("f(x: int) -> int", "return min(x, 10)") + other
        v2 = endpoint("f(x: int) -> int", "return min(x, 20)") + other
        self.assertEqual(str(self.diff(v1, v2)), "outside: product of two variables `a * b` at v1.py line 10")

    def test_unused_function_is_not_classified(self) -> None:
        unused = "\ndef g(a: int, b: int) -> int:\n    return a * b\n"
        v1 = endpoint("f(x: int) -> int", "return min(x, 10)") + unused
        v2 = endpoint("f(x: int) -> int", "return min(x, 20)") + unused
        self.assertTrue(self.diff(v1, v2).complete)

    def test_intent_expression_is_classified(self) -> None:
        v1 = endpoint("f(x: int) -> int", "return min(x, 10)")
        v2 = endpoint("f(x: int) -> int", "return min(x, 20)")
        intent = self.INTENT.replace("'x <= 10'", "'x * x <= 100'")
        self.assertEqual(
            str(self.diff(v1, v2, intent)), "outside: product of two variables `x * x` at `unchanged_when` of f"
        )

    def test_extract_reports_the_fragment(self) -> None:
        path = self.write("v.py", endpoint("f(x: int, y: int) -> int", "return x * y"))
        spec = python_api.extract_human_spec(path)
        self.assertEqual(spec["endpoints"]["f"]["fragment"], "outside: product of two variables `x * y` at line 6")


class TestCliLine(FragmentTestCase):
    """In the fragment the compiled checker gives the verdict, otherwise the kernel engine; the line says which."""

    def run_cli(self, v2_body: str) -> str:
        v1 = self.write("v1.py", endpoint("f(x: int, y: int) -> int", "return min(x, 10)"))
        v2 = self.write("v2.py", endpoint("f(x: int, y: int) -> int", v2_body))
        intent = self.write("intent.yaml", TestDiffFragment.INTENT)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            cli.main(["verify", "python_api", str(v1), str(v2), str(intent)])
        return out.getvalue()

    def test_complete_line(self) -> None:
        output = self.run_cli("return min(x, 20)")
        self.assertIn("CERTIFIED (verified checker, compiled)", output)
        self.assertIn(f"  Fragment: {COMPLETE_TEXT}, decided by the verified checker", output.splitlines())

    def test_outside_line_does_not_change_the_verdict(self) -> None:
        # `(y - y) * x` is linear (it is 0), but the classifier folds constants only, not terms.
        output = self.run_cli("return min(x, 20) + (y - y) * x")
        self.assertIn("CERTIFIED (verified checker, compiled)", output)
        self.assertIn(
            "  Fragment: outside the complete fragment: product of two variables `(y - y) * x` at v2.py line 6",
            output.splitlines(),
        )


if __name__ == "__main__":
    unittest.main()

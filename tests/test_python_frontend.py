"""Tests of the Python frontend: real helper bodies are compiled, unmodeled constructs are rejected."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from lean_diff_proof.frontends import python_api
from lean_diff_proof.frontends.python_api import UnsupportedPythonError
from lean_diff_proof.runner import VerificationReport, run_lean_verification

ENDPOINT = "def api_endpoint(fn):\n    return fn\n\n"
CLAMP = "def clamp_int(x: int, lo: int, hi: int) -> int:\n    return max(lo, min(x, hi))\n\n"
QUOTA = (
    "@api_endpoint\n"
    "def compute_quota(requested_bytes: int, tier: int) -> int:\n"
    "    if tier == 0:\n"
    "        return clamp_int(requested_bytes, 0, 1_000_000_000)\n"
    "    else:\n"
    "        return clamp_int(requested_bytes, 0, 4_000_000_000)\n\n"
)
QUOTA_V2 = QUOTA.replace("4_000_000_000", "16_000_000_000")
QUOTA_INTENT = (
    "changed_endpoints:\n"
    "  compute_quota:\n"
    "    valid_input: 'requested_bytes >= 0 and tier >= 0'\n"
    "    changed_from: [0, 4000000000]\n"
    "    output_range: [0, 16000000000]\n"
    "    unchanged_when: 'tier == 0 or requested_bytes <= 4000000000'\n"
)


class PythonFrontendTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def write(self, name: str, text: str) -> Path:
        path = self.dir / name
        path.write_text(text, encoding="utf-8")
        return path

    def parse(self, code: str) -> python_api.PyModuleIR:
        return python_api.parse_python_module(self.write("module.py", code))

    def assert_rejected(self, code: str, message: str) -> None:
        with self.assertRaisesRegex(UnsupportedPythonError, message):
            self.parse(code)

    def generate(self, v1: str, v2: str, intent: str) -> tuple[str, list[tuple[str, str, str]]]:
        return python_api.generate_lean_proof(
            self.write("v1.py", v1), self.write("v2.py", v2), self.write("intent.yaml", intent)
        )

    def verify(self, v1: str, v2: str, intent: str) -> VerificationReport:
        return run_lean_verification("python_api", *self.generate(v1, v2, intent))


class TestRejectedConstructs(PythonFrontendTestCase):
    def test_unknown_decorator(self) -> None:
        self.assert_rejected("@cache\ndef f(x: int) -> int:\n    return x\n", "decorator")

    def test_unknown_decorator_next_to_api_endpoint(self) -> None:
        self.assert_rejected(
            ENDPOINT + "@api_endpoint\n@cache\ndef f(x: int) -> int:\n    return x\n", "decorator"
        )

    def test_called_api_endpoint_decorator(self) -> None:
        self.assert_rejected(
            ENDPOINT + "@api_endpoint()\ndef f(x: int) -> int:\n    return x\n", "decorator"
        )

    def test_parameter_without_annotation(self) -> None:
        self.assert_rejected("def f(x) -> int:\n    return x\n", "Missing type annotation in f.x")

    def test_return_without_annotation(self) -> None:
        self.assert_rejected("def f(x: int):\n    return x\n", "Missing type annotation in f return")

    def test_var_positional(self) -> None:
        self.assert_rejected("def f(x: int, *args: int) -> int:\n    return x\n", r"\*args")

    def test_var_keyword(self) -> None:
        self.assert_rejected("def f(x: int, **kwargs: int) -> int:\n    return x\n", r"\*\*kwargs")

    def test_keyword_only(self) -> None:
        self.assert_rejected("def f(x: int, *, y: int) -> int:\n    return x\n", "keyword-only")

    def test_positional_only(self) -> None:
        self.assert_rejected("def f(x: int, /) -> int:\n    return x\n", "positional-only")

    def test_default_value(self) -> None:
        # Literal defaults are filled in by `python_desugar`; any other default is refused.
        self.assert_rejected("def f(x: int = 1 + 1) -> int:\n    return x\n", "default value of `x` is not")
        self.assert_rejected("def f(x: int = None) -> int:\n    return x\n", "default value of `x` is not")

    def test_keyword_argument_in_call(self) -> None:
        self.assert_rejected(
            "def g(a: int, b: int) -> int:\n    return a - b\n"
            "def f(x: int) -> int:\n    return g(b=x, c=1)\n",
            "Unknown or repeated keyword argument `c`",
        )
        self.assert_rejected("def f(x: int) -> int:\n    return min(x, 1, key=abs)\n", "Keyword or unpacked arguments")

    def test_imports(self) -> None:
        for stmt in (
            "import os",
            "import typing",
            "from math import floor",
            "from .typing import Any",
            "from __future__ import division",
            "from typing import *",
        ):
            with self.subTest(stmt=stmt):
                self.assert_rejected(stmt + "\ndef f(x: int) -> int:\n    return x\n", "Unsupported import")

    def test_import_shadowing_a_callable(self) -> None:
        for name in ("min", "g", "api_endpoint"):
            with self.subTest(name=name):
                self.assert_rejected(
                    f"def g(x: int) -> int:\n    return x\nfrom typing import cast as {name}\n",
                    "Import shadows",
                )

    def test_unknown_call(self) -> None:
        self.assert_rejected("def f(x: int) -> int:\n    return clamp_int(x, 0, 1)\n", "clamp_int")
        self.assert_rejected("def f(x: int) -> int:\n    return u32_wrap(x)\n", "u32_wrap")
        self.assert_rejected("def f(x: str) -> int:\n    return abs(x)\n", "abs")

    def test_builtin_min_with_other_arity(self) -> None:
        self.assert_rejected("def f(x: int) -> int:\n    return min(x)\n", "min")

    def test_non_identity_api_endpoint(self) -> None:
        for definition in (
            "def api_endpoint(fn):\n    return other\n",
            "def api_endpoint(fn):\n    return lambda x: 0\n",
            "def api_endpoint(fn, other):\n    return fn\n",
            "def api_endpoint(fn):\n    fn = None\n    return fn\n",
            "@cache\ndef api_endpoint(fn):\n    return fn\n",
        ):
            with self.subTest(definition=definition):
                self.assert_rejected(definition, "identity")

    def test_shadowed_builtin(self) -> None:
        for name in ("min", "max"):
            with self.subTest(name=name):
                self.assert_rejected(f"def {name}(a: int, b: int) -> int:\n    return a\n", "shadows the builtin")

    def test_local_name_shadowing_a_function(self) -> None:
        self.assert_rejected("def f(min: int) -> int:\n    return min\n", "shadows a function")
        self.assert_rejected(
            "def g() -> int:\n    return 1\ndef f(x: int) -> int:\n    g = x\n    return g()\n",
            "shadows a function",
        )

    def test_function_used_as_value(self) -> None:
        self.assert_rejected(
            "def g() -> int:\n    return 1\ndef f(x: int) -> int:\n    return x + g\n", "used as a value"
        )

    def test_duplicate_definition(self) -> None:
        self.assert_rejected(CLAMP + CLAMP, "more than once")

    def test_recursion(self) -> None:
        self.assert_rejected("def f(x: int) -> int:\n    return f(x - 1)\n", "Recursive")

    def test_mutual_recursion(self) -> None:
        self.assert_rejected(
            "def f(x: int) -> int:\n    return g(x)\ndef g(x: int) -> int:\n    return f(x)\n",
            "f -> g -> f",
        )

    def test_unsupported_comparison_operators_fail_closed(self) -> None:
        self.assert_rejected("def f(x: int, y: int) -> bool:\n    return x is y\n", "Unsupported comparison: Is")
        self.assert_rejected("def f(x: str, y: str) -> bool:\n    return x in y\n", "Unsupported comparison: In")

    def test_augmented_assignment_verifies(self) -> None:
        v1 = ENDPOINT + "@api_endpoint\ndef f(x: int) -> int:\n    x -= 1\n    x += 2\n    return x\n"
        v2 = ENDPOINT + "@api_endpoint\ndef f(x: int) -> int:\n    return x + 1\n"
        rep = self.verify(v1, v2, "changed_endpoints: {}\n")
        self.assertTrue(rep.passed, rep.raw_output)


class TestAcceptedModules(PythonFrontendTestCase):
    def test_allowed_imports_verify(self) -> None:
        header = "from __future__ import annotations\nfrom typing import Any\n\n" + ENDPOINT + CLAMP
        rep = self.verify(header + QUOTA, header + QUOTA_V2, QUOTA_INTENT)
        self.assertTrue(rep.passed, rep.raw_output)

    def test_forward_reference_verifies(self) -> None:
        # The endpoint comes first and its helper last, which Python accepts.
        rep = self.verify(ENDPOINT + QUOTA + CLAMP, ENDPOINT + QUOTA_V2 + CLAMP, QUOTA_INTENT)
        self.assertTrue(rep.passed, rep.raw_output)

    def test_inferred_range_depends_on_helper_body(self) -> None:
        endpoint = "@api_endpoint\ndef f(x: int) -> int:\n    return clamp_int(x, 0, 10)\n"
        self.assertEqual(self.parse(ENDPOINT + CLAMP + endpoint).by_name("f").inferred_bounds, (0, 10))
        other = CLAMP.replace("max(lo, min(x, hi))", "x")
        self.assertIsNone(self.parse(ENDPOINT + other + endpoint).by_name("f").inferred_bounds)

    def test_string_witness_is_escaped(self) -> None:
        v1 = ENDPOINT + "@api_endpoint\ndef f(s: str) -> int:\n    return 1\n"
        v2 = ENDPOINT + (
            "@api_endpoint\ndef f(s: str) -> int:\n"
            "    if s == 'a\"b\\\\c\\nd':\n        return 2\n    else:\n        return 1\n"
        )
        src, obs = self.generate(
            v1,
            v2,
            "changed_endpoints:\n"
            "  f:\n"
            "    changed_from: [0, 1]\n"
            "    output_range: [0, 2]\n"
            "    unchanged_when: \"s == ''\"\n"
            '    witness_input: {s: "a\\"b\\\\c\\nd"}\n',
        )
        self.assertIn(r'⟨"a\"b\\c\nd"⟩', src)
        rep = run_lean_verification("python_api", src, obs)
        self.assertTrue(rep.passed, rep.raw_output)


class TestHelperBodies(PythonFrontendTestCase):
    def test_broken_clamp_int_is_not_certified(self) -> None:
        broken = CLAMP.replace("max(lo, min(x, hi))", "hi")
        intent = QUOTA_INTENT + "    witness_input: {requested_bytes: 16000000000, tier: 1}\n"
        rep = self.verify(ENDPOINT + CLAMP + QUOTA, ENDPOINT + broken + QUOTA_V2, intent)
        self.assertFalse(rep.passed)
        by_name = {o.name: o.passed for o in rep.obligations}
        self.assertFalse(by_name["compute_quota_non_regression"])
        # The generated file itself is well formed: the other obligations are proved.
        self.assertTrue(by_name["compute_quota_safety"], rep.raw_output)
        self.assertTrue(by_name["compute_quota_effectiveness"], rep.raw_output)


if __name__ == "__main__":
    unittest.main()

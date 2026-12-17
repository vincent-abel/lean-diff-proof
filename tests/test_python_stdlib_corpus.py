"""Public-corpus evaluation for Frontend A (Python APIs) using real functions
extracted live from CPython's standard library (`Lib/calendar.py`,
`Lib/_pydatetime.py`, `Lib/token.py`, `Lib/operator.py`, and a 20-module AST census)."""

from __future__ import annotations

import _pydatetime  # type: ignore[import-not-found]
import argparse
import ast
import bisect
import calendar
import colorsys
import dataclasses
import difflib
import email.encoders
import fractions
import ipaddress
import locale
import operator
import platform
import stat
import stringprep
import tarfile
import tempfile
import token
import tokenize
import typing
import unittest
import urllib.parse
from collections import Counter
from pathlib import Path
from types import ModuleType

from lean_diff_proof import symbolic
from lean_diff_proof.frontends import python_api, python_fragment
from lean_diff_proof.runner import run_lean_verification

CORPUS_MODULES: tuple[ModuleType, ...] = (
    calendar,
    _pydatetime,
    token,
    operator,
    stat,
    colorsys,
    bisect,
    difflib,
    fractions,
    ipaddress,
    locale,
    platform,
    stringprep,
    tokenize,
    typing,
    argparse,
    dataclasses,
    tarfile,
    urllib.parse,
    email.encoders,
)

PRELUDE = "def api_endpoint(fn):\n    return fn\n\n"


def _classify_stdlib_fn(fn: ast.FunctionDef, module_fns: set[str], module_ints: set[str]) -> str:
    """Classify a real stdlib top-level function against the pure `{int, bool, str}` subset."""
    if not fn.args.args or fn.args.vararg or fn.args.kwarg or fn.args.kwonlyargs or fn.args.posonlyargs:
        return "signature"
    if fn.args.defaults:
        return "signature"
    for node in ast.walk(fn):
        if isinstance(node, (ast.For, ast.While, ast.AsyncFor, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            return "loops_or_comprehensions"
        if isinstance(node, (ast.Yield, ast.YieldFrom, ast.Await)):
            return "generators_or_async"
        if isinstance(node, (ast.Try, ast.Raise, ast.With, ast.AsyncWith, ast.Assert)):
            return "exceptions_or_context"
        if isinstance(node, (ast.Import, ast.ImportFrom, ast.Global, ast.Nonlocal, ast.ClassDef, ast.Lambda)):
            return "imports_globals_or_closures"
        if isinstance(node, ast.Attribute):
            return "attributes_or_methods"
        if isinstance(node, (ast.Subscript, ast.List, ast.Tuple, ast.Dict, ast.Set)):
            return "containers_or_subscripts"
        if isinstance(node, (ast.Div, ast.Pow, ast.MatMult, ast.BitOr, ast.BitAnd, ast.BitXor, ast.LShift, ast.RShift, ast.Invert)):
            return "floats_or_bitwise"
        if isinstance(node, (ast.Is, ast.IsNot, ast.In, ast.NotIn)):
            return "identity_or_membership"
        if isinstance(node, ast.JoinedStr):
            return "fstrings"
        if isinstance(node, ast.Constant) and not isinstance(node.value, (int, bool, str)):
            return "non_primitive_constants"
        if isinstance(node, ast.Call):
            if node.keywords or not isinstance(node.func, ast.Name):
                return "unmodeled_calls"
            if node.func.id not in ({"min", "max"} | module_fns):
                return "unmodeled_calls"
    # Check free variable references (allow parameters, local targets, module functions, integer constants)
    bound = {a.arg for a in fn.args.args}
    for node in ast.walk(fn):
        if isinstance(node, ast.Assign):
            for t in node.targets:
                if isinstance(t, ast.Name):
                    bound.add(t.id)
        elif isinstance(node, (ast.AnnAssign, ast.AugAssign)) and isinstance(node.target, ast.Name):
            bound.add(node.target.id)
    for node in ast.walk(fn):
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            if node.id not in (bound | module_fns | module_ints | {"min", "max", "int", "bool", "str", "True", "False"}):
                return "external_globals"
    return "in_subset"


def _extract_stdlib_fn(
    mod: ModuleType,
    name: str,
    arg_types: dict[str, str],
    ret_type: str,
    *,
    endpoint: bool = True,
    inline_consts: dict[str, int] | None = None,
) -> str:
    """Extract a function AST live from `mod.__file__`, add primitive type annotations,
    optionally inline module-level integer constants, and unparse without editing its logic."""
    assert mod.__file__ is not None
    tree = ast.parse(Path(mod.__file__).read_text(encoding="utf-8"))
    target = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name)
    fn = ast.parse(ast.unparse(target)).body[0]
    assert isinstance(fn, ast.FunctionDef)
    fn.decorator_list = [ast.Name(id="api_endpoint", ctx=ast.Load())] if endpoint else []
    for arg in fn.args.args:
        arg.annotation = ast.Name(id=arg_types[arg.arg], ctx=ast.Load())
    fn.returns = ast.Name(id=ret_type, ctx=ast.Load())
    if inline_consts:

        class _InlineConsts(ast.NodeTransformer):
            def visit_Name(self, node: ast.Name) -> ast.AST:
                if isinstance(node.ctx, ast.Load) and node.id in inline_consts:
                    return ast.Constant(value=inline_consts[node.id])
                return node

        fn = _InlineConsts().visit(fn)  # type: ignore[assignment]
    ast.fix_missing_locations(fn)
    return ast.unparse(fn) + "\n\n"


class TestPythonStdlibCorpus(unittest.TestCase):
    def _verify_both(self, v1_code: str, v2_code: str, intent_yaml: str, *, expect_symbolic: bool) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            v1, v2, intent = d / "v1.py", d / "v2.py", d / "intent.yaml"
            v1.write_text(v1_code, encoding="utf-8")
            v2.write_text(v2_code, encoding="utf-8")
            intent.write_text(intent_yaml, encoding="utf-8")

            sym = symbolic.check(symbolic.load("python_api", v1, v2, intent))
            self.assertFalse(sym.unsupported, f"unexpected unsupported: {sym.unsupported}")
            self.assertEqual(sym.passed, expect_symbolic, sym.raw_output)

            lean_src, obligations = python_api.generate_lean_proof(v1, v2, intent)
            prf = run_lean_verification("python_api", lean_src, obligations)
            self.assertEqual(prf.passed, expect_symbolic, prf.raw_output)

    def test_stdlib_census(self) -> None:
        """Fail-closed AST census across 20 CPython standard-library modules."""
        counts: Counter[str] = Counter()
        in_subset_names: list[str] = []
        for mod in CORPUS_MODULES:
            assert mod.__file__ is not None
            tree = ast.parse(Path(mod.__file__).read_text(encoding="utf-8"))
            fns = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
            fn_names = {n.name for n in fns}
            int_consts: set[str] = set()
            for n in tree.body:
                if isinstance(n, ast.Assign) and isinstance(n.value, ast.Constant) and isinstance(n.value.value, int):
                    for t in n.targets:
                        if isinstance(t, ast.Name):
                            int_consts.add(t.id)
                elif (
                    isinstance(n, ast.AnnAssign)
                    and isinstance(n.target, ast.Name)
                    and isinstance(n.value, ast.Constant)
                    and isinstance(n.value.value, int)
                ):
                    int_consts.add(n.target.id)
            mod_label = Path(mod.__file__).stem
            for fn in fns:
                cat = _classify_stdlib_fn(fn, fn_names, int_consts)
                counts[cat] += 1
                if cat == "in_subset":
                    in_subset_names.append(f"{mod_label}.{fn.name}")

        total = sum(counts.values())
        self.assertGreaterEqual(total, 200)
        self.assertGreaterEqual(counts["in_subset"], 30, f"found only {in_subset_names}")
        for expected in (
            "calendar.leapdays",
            "_pydatetime._is_leap",
            "_pydatetime._days_before_year",
            "_pydatetime._cmp",
            "token.ISTERMINAL",
            "token.ISNONTERMINAL",
            "token.ISEOF",
            "operator.add",
            "operator.iadd",
            "operator.mul",
        ):
            self.assertIn(expected, in_subset_names)

    def test_calendar_leapdays_and_isleap(self) -> None:
        """Real `calendar.leapdays` (with `y1 -= 1; y2 -= 1` and divisors 4, 100, 400) and `calendar.isleap`."""
        isleap_src = _extract_stdlib_fn(calendar, "isleap", {"year": "int"}, "bool")
        leapdays_src = _extract_stdlib_fn(calendar, "leapdays", {"y1": "int", "y2": "int"}, "int")
        v1 = PRELUDE + isleap_src + leapdays_src

        # 1. Pure refactoring equivalence over all Z x Z (factoring Gregorian prefix count into a helper)
        v2_refactor = (
            PRELUDE
            + isleap_src
            + "def _leap_before(y: int) -> int:\n"
            + "    p = y - 1\n"
            + "    return p // 4 - p // 100 + p // 400\n\n"
            + "@api_endpoint\n"
            + "def leapdays(y1: int, y2: int) -> int:\n"
            + "    return _leap_before(y2) - _leap_before(y1)\n"
        )
        # Contract evolution: clamp inverted ranges (y2 < y1) to 0 while preserving y1 <= y2 and `isleap`
        v2_clamped = (
            PRELUDE
            + isleap_src
            + "@api_endpoint\n"
            + "def leapdays(y1: int, y2: int) -> int:\n"
            + "    if y2 < y1:\n"
            + "        return 0\n"
            + "    y1 -= 1\n"
            + "    y2 -= 1\n"
            + "    return y2 // 4 - y1 // 4 - (y2 // 100 - y1 // 100) + (y2 // 400 - y1 // 400)\n"
        )
        intent = (
            "changed_endpoints:\n"
            "  leapdays:\n"
            "    valid_input: 'y1 >= 1 and y2 >= 1'\n"
            "    unchanged_when: 'y1 <= y2'\n"
            "    delta_output: '0'\n"
        )
        self._verify_both(v1, v2_clamped, intent, expect_symbolic=True)

        # Also check full equivalence of the refactored Gregorian helper via PyCheck
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            p1, p2, pi = d / "v1.py", d / "v2.py", d / "intent.yaml"
            p1.write_text(v1, encoding="utf-8")
            p2.write_text(v2_refactor, encoding="utf-8")
            pi.write_text("changed_endpoints: {}\n", encoding="utf-8")
            rep = symbolic.check(symbolic.load("python_api", p1, p2, pi))
            self.assertFalse(rep.unsupported)
            self.assertTrue(rep.passed, rep.raw_output)

        # 2. Classic Gregorian century bug (dropping the 400-year correction) is rejected
        v2_century_bug = v2_clamped.replace(" + (y2 // 400 - y1 // 400)", "")
        self._verify_both(v1, v2_century_bug, intent, expect_symbolic=False)

    def test_pydatetime_days_before_year_and_cmp(self) -> None:
        """Real `_pydatetime._days_before_year`, `_is_leap`, and `_cmp`."""
        cmp_src = _extract_stdlib_fn(_pydatetime, "_cmp", {"x": "int", "y": "int"}, "int")
        isleap_src = _extract_stdlib_fn(_pydatetime, "_is_leap", {"year": "int"}, "bool")
        dby_src = _extract_stdlib_fn(_pydatetime, "_days_before_year", {"year": "int"}, "int")
        v1 = PRELUDE + cmp_src + isleap_src + dby_src

        # Guard non-positive years (`year < 1 -> 0`) while refactoring `_cmp` branch order and preserving `_is_leap`
        v2_good = (
            PRELUDE
            + "@api_endpoint\n"
            + "def _cmp(x: int, y: int) -> int:\n"
            + "    if x < y:\n"
            + "        return -1\n"
            + "    return 0 if x == y else 1\n\n"
            + isleap_src
            + "@api_endpoint\n"
            + "def _days_before_year(year: int) -> int:\n"
            + "    if year < 1:\n"
            + "        return 0\n"
            + "    y = year - 1\n"
            + "    return y * 365 + y // 4 - y // 100 + y // 400\n"
        )
        intent = (
            "changed_endpoints:\n"
            "  _days_before_year:\n"
            "    valid_input: 'year >= -10000'\n"
            "    unchanged_when: 'year >= 1'\n"
            "    delta_output: '0'\n"
        )
        self._verify_both(v1, v2_good, intent, expect_symbolic=True)

        # Off-by-one bug (`y = year` instead of `y = year - 1`) is rejected
        v2_off_by_one = v2_good.replace("y = year - 1", "y = year")
        self._verify_both(v1, v2_off_by_one, intent, expect_symbolic=False)

    def test_token_predicates_evolution(self) -> None:
        """Real `token.ISTERMINAL`, `ISNONTERMINAL`, `ISEOF` (already PEP-484 typed in CPython)."""
        consts = {"NT_OFFSET": token.NT_OFFSET, "ENDMARKER": token.ENDMARKER}
        v1 = (
            PRELUDE
            + _extract_stdlib_fn(token, "ISTERMINAL", {"x": "int"}, "bool", inline_consts=consts)
            + _extract_stdlib_fn(token, "ISNONTERMINAL", {"x": "int"}, "bool", inline_consts=consts)
            + _extract_stdlib_fn(token, "ISEOF", {"x": "int"}, "bool", inline_consts=consts)
        )
        consts_v2 = {"NT_OFFSET": 512, "ENDMARKER": token.ENDMARKER}
        v2_good = (
            PRELUDE
            + _extract_stdlib_fn(token, "ISTERMINAL", {"x": "int"}, "bool", inline_consts=consts_v2)
            + _extract_stdlib_fn(token, "ISNONTERMINAL", {"x": "int"}, "bool", inline_consts=consts)
            + _extract_stdlib_fn(token, "ISEOF", {"x": "int"}, "bool", inline_consts=consts)
        )
        intent = (
            "changed_endpoints:\n"
            "  ISTERMINAL:\n"
            "    valid_input: 'x >= 0'\n"
            "    unchanged_when: 'x < 256 or x >= 512'\n"
            "    delta_output: 'True'\n"
        )
        self._verify_both(v1, v2_good, intent, expect_symbolic=True)

        # Accidental regression on `ISNONTERMINAL` (updating its threshold without declaring it) is rejected
        v2_regressed = (
            PRELUDE
            + _extract_stdlib_fn(token, "ISTERMINAL", {"x": "int"}, "bool", inline_consts=consts_v2)
            + _extract_stdlib_fn(token, "ISNONTERMINAL", {"x": "int"}, "bool", inline_consts=consts_v2)
            + _extract_stdlib_fn(token, "ISEOF", {"x": "int"}, "bool", inline_consts=consts)
        )
        self._verify_both(v1, v2_regressed, intent, expect_symbolic=False)

    def test_operator_linear_vs_nonlinear_fragment_classification(self) -> None:
        """Real `operator.py` functions: 13 linear functions decided by PyCheck with 0 unsupported,
        6 non-linear two-variable functions accurately classified outside F and certified by Lean `proof`."""
        linear_specs = [
            ("add", {"a": "int", "b": "int"}, "int"),
            ("sub", {"a": "int", "b": "int"}, "int"),
            ("iadd", {"a": "int", "b": "int"}, "int"),
            ("isub", {"a": "int", "b": "int"}, "int"),
            ("neg", {"a": "int"}, "int"),
            ("lt", {"a": "int", "b": "int"}, "bool"),
            ("le", {"a": "int", "b": "int"}, "bool"),
            ("eq", {"a": "int", "b": "int"}, "bool"),
            ("ne", {"a": "int", "b": "int"}, "bool"),
            ("gt", {"a": "int", "b": "int"}, "bool"),
            ("ge", {"a": "int", "b": "int"}, "bool"),
            ("not_", {"a": "bool"}, "bool"),
        ]
        nonlinear_specs = [
            ("mul", {"a": "int", "b": "int"}, "int"),
            ("imul", {"a": "int", "b": "int"}, "int"),
        ]
        vardiv_specs = [
            ("floordiv", {"a": "int", "b": "int"}, "int"),
            ("mod", {"a": "int", "b": "int"}, "int"),
            ("ifloordiv", {"a": "int", "b": "int"}, "int"),
            ("imod", {"a": "int", "b": "int"}, "int"),
        ]

        linear_mod = PRELUDE + "".join(_extract_stdlib_fn(operator, n, a, r) for n, a, r in linear_specs)
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            p_lin = d / "lin.py"
            p_lin.write_text(linear_mod, encoding="utf-8")
            ir_lin = python_api.parse_python_module(p_lin)
            fns_lin = {f.name: f.ast_node for f in ir_lin.functions if f.ast_node is not None}
            cls_lin = {n: python_fragment.in_complete_fragment(fns_lin, n) for n in fns_lin}
            self.assertTrue(all(c.complete for c in cls_lin.values()), cls_lin)

            pi = d / "intent.yaml"
            pi.write_text("changed_endpoints: {}\n", encoding="utf-8")
            rep = symbolic.check(symbolic.load("python_api", p_lin, p_lin, pi))
            self.assertFalse(rep.unsupported)
            self.assertTrue(rep.passed, rep.raw_output)

            # Variable-divisor functions (`a // b`, `a % b`) fail closed because `b == 0` raises ZeroDivisionError
            for n, a, r in vardiv_specs:
                p_vd = d / f"vd_{n}.py"
                p_vd.write_text(PRELUDE + _extract_stdlib_fn(operator, n, a, r), encoding="utf-8")
                with self.assertRaisesRegex(python_api.UnsupportedPythonError, "possibly-zero"):
                    python_api.parse_python_module(p_vd)

            # Non-linear `mul`/`imul` are classified outside F, and the Lean kernel fallback certifies equivalence
            nonlin_mod = PRELUDE + "".join(_extract_stdlib_fn(operator, n, a, r) for n, a, r in nonlinear_specs)
            p_nl = d / "nonlin.py"
            p_nl.write_text(nonlin_mod, encoding="utf-8")
            ir_nl = python_api.parse_python_module(p_nl)
            fns_nl = {f.name: f.ast_node for f in ir_nl.functions if f.ast_node is not None}
            cls_nl = {n: python_fragment.in_complete_fragment(fns_nl, n) for n in fns_nl}
            self.assertTrue(all(not c.complete for c in cls_nl.values()), cls_nl)

            # Widen a linear endpoint alongside untouched non-linear endpoints via the Lean `proof` fallback
            mixed_v1 = nonlin_mod + "@api_endpoint\ndef cap(x: int) -> int:\n    return min(x, 100)\n"
            mixed_v2 = nonlin_mod + "@api_endpoint\ndef cap(x: int) -> int:\n    return min(x, 200)\n"
            p_m1, p_m2, p_mi = d / "m1.py", d / "m2.py", d / "mi.yaml"
            p_m1.write_text(mixed_v1, encoding="utf-8")
            p_m2.write_text(mixed_v2, encoding="utf-8")
            p_mi.write_text(
                "changed_endpoints:\n"
                "  cap:\n"
                "    valid_input: 'x >= 0'\n"
                "    changed_from: [0, 100]\n"
                "    output_range: [0, 200]\n"
                "    unchanged_when: 'x <= 100'\n",
                encoding="utf-8",
            )
            lean_src, obligations = python_api.generate_lean_proof(p_m1, p_m2, p_mi)
            prf = run_lean_verification("python_api", lean_src, obligations)
            self.assertTrue(prf.passed, prf.raw_output)

    def test_thealgorithms_pinned_corpus_if_present(self) -> None:
        """Verify exact counts on TheAlgorithms/Python @ 9059f70e when fetched locally."""
        from baselines import python_corpus

        root = python_corpus.corpus_dir()
        if not root.exists():
            self.skipTest(f"{root} not fetched (run `python3 tests/baselines/python_corpus.py fetch`)")
        res = python_corpus.evaluate_corpus(root)
        self.assertEqual(res["files"], 1602)
        self.assertEqual(res["functions"], 2789)
        self.assertEqual(len(res["in_f"]), 18)
        self.assertEqual(res["pycheck_certified"], 16)
        # `nand_gate` (`and` of two ints) and `score_function` (two string parameters compared)
        self.assertEqual(res["pycheck_unsupported"], 2)
        self.assertEqual(res["unsupported_proof_certified"], 0)
        self.assertEqual(len(res["out_f"]), 5)
        self.assertEqual(res["proof_certified"], 5)
        self.assertEqual(res["refactor_pycheck"], 16)
        self.assertEqual(res["refactor_proof"], 5)
        self.assertEqual(res["reasons"]["Unsupported signature (defaults/varargs/0-arg)"], 142)


if __name__ == "__main__":
    unittest.main()

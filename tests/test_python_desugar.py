"""
The rewrites of `python_desugar.py`: accepted constructs, constructs refused with their reason, and
differential tests against CPython. CPython runs the source as written; the semantics of
`DiffProve/Python.lean` (the `python_eval` kind of `diffprove-check`) runs the desugared program, and
so does CPython on the desugared source. A wrong rewrite makes them disagree.
"""

from __future__ import annotations

import ast
import random
import tempfile
import unittest
from pathlib import Path
from typing import Any

from test_python_model_gap import BIG, evaluate, same

from lean_diff_proof import symbolic
from lean_diff_proof.frontends import python_api, python_check
from lean_diff_proof.frontends.python_api import UnsupportedPythonError
from lean_diff_proof.runner import run_lean_verification

ENDPOINT = "def api_endpoint(fn):\n    return fn\n\n"
PROGRAMS = 150
INPUTS = 30


def _desugared_source(ir: python_api.PyModuleIR) -> str:
    """The module as the frontend reads it, as Python source."""
    return ENDPOINT + "\n\n".join(ast.unparse(fn.ast_node) for fn in ir.functions if fn.ast_node is not None) + "\n"


class _Generator:
    """Random well-typed functions that use the desugared constructs and never raise in CPython."""

    def __init__(self, rng: random.Random) -> None:
        self.rng = rng

    def lit(self) -> str:
        return str(self.rng.choice([0, 1, 2, 3, 5, 7, 10, -1, -4, 100, 2**31, -(2**33)]))

    def int_expr(self, ints: list[str], depth: int) -> str:
        r = self.rng
        if depth <= 0 or r.random() < 0.25:
            return r.choice(ints * 3 + [self.lit()])
        sub = lambda: self.int_expr(ints, depth - 1)  # noqa: E731
        kind = r.choice(["add", "sub", "abs", "minmax", "pow", "shift", "mask", "int", "ite", "lit_pow", "div", "call"])
        if kind == "add":
            return f"({sub()} + {sub()})"
        if kind == "sub":
            return f"({sub()} - {sub()})"
        if kind == "abs":
            return f"abs({sub()})"
        if kind == "minmax":
            return f"{r.choice(['min', 'max'])}({', '.join(sub() for _ in range(r.randint(3, 4)))})"
        if kind == "pow":
            return f"({sub()} ** {r.randint(0, 3)})" if r.random() < 0.7 else f"pow({sub()}, {r.randint(0, 2)})"
        if kind == "shift":
            return f"({sub()} {r.choice(['<<', '>>'])} {r.randint(0, 40)})"
        if kind == "mask":
            mask = 2 ** r.randint(0, 33) - 1
            return f"({sub()} & {mask})" if r.random() < 0.5 else f"({mask} & {sub()})"
        if kind == "int":
            return f"int({self.bool_expr(ints, depth - 1)})" if r.random() < 0.5 else f"int({sub()})"
        if kind == "ite":
            return f"({sub()} if {self.bool_expr(ints, depth - 1)} else {sub()})"
        if kind == "lit_pow":
            return f"({r.randint(-3, 10)} ** {r.randint(0, 20)} + {r.randint(0, 9)} << {r.randint(0, 9)})"
        if kind == "div":
            return f"({sub()} {r.choice(['//', '%'])} {r.choice([2, 3, -7, 10])})"
        return f"h({sub()})" if r.random() < 0.5 else f"h(b={sub()}, a={sub()})"

    def bool_expr(self, ints: list[str], depth: int) -> str:
        r = self.rng
        sub_i = lambda: self.int_expr(ints, max(depth - 1, 0))  # noqa: E731
        kind = r.choice(["cmp", "in", "bool", "isinstance", "and"] if depth > 0 else ["cmp", "in"])
        if kind == "cmp":
            return f"({sub_i()} {r.choice(['<', '<=', '==', '!=', '>'])} {sub_i()})"
        if kind == "in":
            return f"({sub_i()} {r.choice(['in', 'not in'])} ({', '.join(self.lit() for _ in range(r.randint(1, 3)))},))"
        if kind == "bool":
            return f"bool({sub_i()})"
        if kind == "isinstance":
            cls = r.choice(["int", "bool", "str", "float", "(int, float)", "(bool, str)"])
            return f"(isinstance({r.choice(ints[:1])}, {cls}) {r.choice(['and', 'or'])} {self.bool_expr(ints, depth - 1)})"
        return f"({self.bool_expr(ints, depth - 1)} {r.choice(['and', 'or'])} not {self.bool_expr(ints, depth - 1)})"

    def module(self) -> tuple[str, int]:
        r = self.rng
        n = r.randint(1, 3)
        params = [f"p{i}" for i in range(n)]
        defaults = r.randint(0, n)
        sig = ", ".join(
            f"{p}: int" + (f" = {self.lit()}" if i >= n - defaults else "") for i, p in enumerate(params)
        )
        ints = list(params)
        lines = ["if not isinstance(p0, int) or isinstance(p0, bool):", "    raise TypeError('p0')"]
        lines.append("assert isinstance(p0 + 1, int), 'never evaluated'")
        lines.append("acc = 0")
        ints.append("acc")
        k = r.randint(0, 5)
        lo = r.randint(-3, 3)
        loop = [f"for i in range({lo}, {lo + k}{', ' + str(r.choice([1, 2, -1])) if r.random() < 0.3 else ''}):"]
        body = [f"    acc = acc + {self.int_expr(ints + ['i'], 1)}"]
        if r.random() < 0.5:
            body += [f"    if {self.bool_expr(ints + ['i'], 1)}:", f"        acc = {self.int_expr(ints + ['i'], 1)}",
                     "        acc -= i"]  # fmt: skip
        if r.random() < 0.3:
            body += [f"    if {self.bool_expr(ints + ['i'], 1)}:", f"        return {self.int_expr(ints + ['i'], 1)}"]
        lines += loop + body
        if r.random() < 0.5:
            lines.append(f"a, b = {self.int_expr(ints, 1)}, acc")
            lines.append(f"a, b = b, a - {self.int_expr(ints, 1)}")
            ints += ["a", "b"]
        if r.random() < 0.5:
            lines.append(f"q, rr = divmod({self.int_expr(ints, 1)}, {r.choice([3, -5, 10])})")
            ints += ["q", "rr"]
        if r.random() < 0.4:
            lines.append("x = y = acc + 1")
            ints += ["x", "y"]
        lines += [f"if {self.bool_expr(ints, 1)}:", f"    acc = {self.int_expr(ints, 2)}",
                  f"    acc = acc * {self.lit()}", "else:", f"    acc = {self.int_expr(ints, 1)}"]  # fmt: skip
        lines.append(f"return {self.int_expr(ints, 2)}")
        helper = "def h(a: int, b: int = 3) -> int:\n    return a - 2 * b\n\n"
        source = ENDPOINT + helper + "@api_endpoint\n" + f"def f({sig}) -> int:\n" + "".join(f"    {x}\n" for x in lines)
        return source, n

    def inputs(self, n: int) -> list[list[int]]:
        r = self.rng
        pool = lambda: r.choice([r.randint(-20, 20), r.choice(BIG), r.randint(-(10**12), 10**12)])  # noqa: E731
        return [[pool() for _ in range(n)] for _ in range(INPUTS)]


class DesugarTestCase(unittest.TestCase):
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

    def body(self, code: str, name: str = "f") -> str:
        fn = self.parse(code).by_name(name)
        assert fn is not None and fn.ast_node is not None
        return "\n".join(ast.unparse(s) for s in fn.ast_node.body)

    def compare(self, source: str, name: str, inputs: list[list[Any]]) -> None:
        """CPython on the source, the model on the desugared program and CPython on the desugared source agree."""
        path = self.write("module.py", source)
        ir = python_api.parse_python_module(path)
        fn = ir.by_name(name)
        assert fn is not None
        values = evaluate(python_check.program_json(ir), ir.functions.index(fn), inputs)
        original = python_api._load_pure_module(path)[name]
        desugared = python_api._load_pure_module(self.write("desugared.py", _desugared_source(ir)))[name]
        for args, value in zip(inputs, values):
            expected = original(*args)
            self.assertTrue(same(value, expected), f"{name}{tuple(args)}: model {value!r}, CPython {expected!r}\n{source}")
            self.assertTrue(same(desugared(*args), expected), f"{name}{tuple(args)}\n{source}")


class TestAccepted(DesugarTestCase):
    def test_default_and_keyword_arguments(self) -> None:
        code = "def g(a: int, b: int = 2, c: bool = True) -> int:\n    return a - b if c else b\n" \
               "def f(x: int) -> int:\n    return g(x) + g(c=False, a=x) + g(x, b=-1)\n"  # fmt: skip
        self.assertEqual(self.body(code), "return g(x, 2, True) + g(x, 2, False) + g(x, -1, True)")
        self.assertEqual(self.parse(code).by_name("g").params[1].name, "b")  # type: ignore[union-attr]

    def test_for_over_literal_range(self) -> None:
        code = "def f(x: int) -> int:\n    t = 0\n    for i in range(1, 4):\n        t += x % i\n    return t\n"
        self.assertEqual(
            self.body(code), "t = 0\ni = 1\nt = t + x % 1\ni = 2\nt = t + x % 2\ni = 3\nt = t + x % 3\nreturn t"
        )
        self.assertEqual(self.parse(code).by_name("f").fragment, "complete")  # type: ignore[union-attr]

    def test_loop_variable_assigned_in_the_body_is_not_substituted(self) -> None:
        code = "def f(x: int) -> int:\n    for i in range(2):\n        i = i + x\n    return i\n"
        self.assertEqual(self.body(code), "i = 0\ni = i + x\ni = 1\ni = i + x\nreturn i")

    def test_empty_range_binds_nothing(self) -> None:
        code = "def f(x: int) -> int:\n    for i in range(3, 3):\n        x = 0\n    return x\n"
        self.assertEqual(self.body(code), "return x")

    def test_tuple_assignments(self) -> None:
        self.assertEqual(
            self.body("def f(a: int, b: int) -> int:\n    a, b = b, a + b\n    return a - b\n"),
            "ldp_tmp0 = b\nldp_tmp1 = a + b\na = ldp_tmp0\nb = ldp_tmp1\nreturn a - b",
        )
        self.assertEqual(
            self.body("def f(x: int) -> int:\n    q, r = divmod(x, 10)\n    return q + r\n"),
            "q = x // 10\nr = x % 10\nreturn q + r",
        )
        self.assertEqual(self.body("def f(x: int) -> int:\n    a = b = x\n    return a + b\n"), "a = x\nb = a\nreturn a + b")

    def test_builtins_and_operators(self) -> None:
        cases = {
            "abs(x)": "x if x >= 0 else -x",
            "int(x)": "x",
            "int(x > 0)": "1 if x > 0 else 0",
            "min(x, 1, 2)": "min(min(x, 1), 2)",
            "x ** 3": "x * x * x",
            "pow(x, 0)": "1",
            "10 ** 9 + 7": "1000000000 + 7",
            "x << 3": "x * 8",
            "x >> 2": "x // 4",
            "x & 255": "x % 256",
            "1 << 4": "16",
            "int(x in (1, 2))": "1 if x == 1 or x == 2 else 0",
        }
        for expr, expected in cases.items():
            with self.subTest(expr=expr):
                self.assertEqual(self.body(f"def f(x: int) -> int:\n    return {expr}\n"), f"return {expected}")
        self.assertEqual(self.body("def f(x: int) -> bool:\n    return bool(x)\n"), "return x != 0")
        self.assertEqual(self.body("def f(s: str) -> bool:\n    return s not in ('a', 'b')\n"),
                         "return not (s == 'a' or s == 'b')")  # fmt: skip

    def test_isinstance_guards_and_asserts(self) -> None:
        code = (
            "def f(n: int) -> int:\n"
            "    if not isinstance(n, int) or isinstance(n, bool):\n"
            "        raise TypeError('n')\n"
            "    assert isinstance(n % 2 == 0, bool), 'never evaluated'\n"
            "    return n & 1\n"
        )
        self.assertEqual(self.body(code), "return n % 2")

    def test_branches_that_fall_through(self) -> None:
        code = "def f(x: int) -> int:\n    if x > 0:\n        x = x - 1\n        x = x * 2\n    return x + 1\n"
        self.assertEqual(self.body(code), "if x > 0:\n    x = x - 1\n    x = x * 2\n    return x + 1\nelse:\n    return x + 1")


class TestRejected(DesugarTestCase):
    def test_loops(self) -> None:
        loop = "def f(x: int) -> int:\n    t = 0\n    {}\n    return t\n"
        for header, reason in (
            ("for i in range(x):\n        t += i", "bounds of `range` must be integer literals"),
            ("for i in range(100):\n        t += i", "more than 64 iterations"),
            ("for i in range(10 ** 30):\n        t += i", "more than 64 iterations"),
            ("for i in range(3):\n        break", "`break` and `continue`"),
            ("for i in range(3):\n        t += i\n    else:\n        t = 1", "for ... else"),
            ("for i in 'abc':\n        t += 1", "only `range"),
            ("for i, j in range(3):\n        t += 1", "single name"),
            ("while t < 3:\n        t += 1", "Unsupported statement: While"),
        ):
            with self.subTest(header=header):
                self.assert_rejected(loop.format(header), reason)

    def test_builtins_outside_their_types(self) -> None:
        for sig, expr, reason in (
            ("s: str", "abs(s)", r"abs\(str\)"),
            ("s: str", "int(s)", r"int\(str\)"),
            ("x: int", "int(x, 2)", r"int\(int, int\)"),
            ("x: int", "x ** -1", "non-negative integer literal exponent"),
            ("x: int", "x ** x", "non-negative integer literal exponent"),
            ("x: int", "x ** 9", "exponent above 8"),
            ("x: int", "x & 6", "BitAnd with this literal"),
            ("x: int", "x | 1", "BitOr with this literal"),
            ("x: int", "x << x", "needs an int and an integer literal"),
            ("x: int", "divmod(x, 3)", r"divmod\(int, int\)"),
            ("x: int", "pow(x, 2, 5)", r"pow\(int, int, int\)"),
            ("x: int", "int(x in [x, 's'])", "elements of the type"),
            ("s: str", "int(s in 'abc')", "literal tuple, list or set"),
        ):
            with self.subTest(expr=expr):
                self.assert_rejected(f"def f({sig}) -> int:\n    return {expr}\n", reason)

    def test_isinstance_needs_known_type_and_total_expression(self) -> None:
        self.assert_rejected("def f(x: int) -> bool:\n    y = g\n    return isinstance(y, int)\n", "isinstance needs an expression")
        self.assert_rejected("def f(x: int) -> bool:\n    return isinstance(x // x, int)\n", "isinstance needs an expression")
        self.assert_rejected("def f(x: int) -> bool:\n    return isinstance(x, Number)\n", "builtin classes")

    def test_shadowed_builtin_is_not_rewritten(self) -> None:
        self.assert_rejected("def f(x: int) -> int:\n    abs = x\n    return abs(x)\n", "Unsupported function call: abs")
        self.assert_rejected("def f(x: int, range: int) -> int:\n    for i in range(3):\n        x += i\n    return x\n", "only `range")

    def test_calls_and_signatures(self) -> None:
        g = "def g(a: int, b: int = 1) -> int:\n    return a + b\n"
        self.assert_rejected(g + "def f(x: int) -> int:\n    return g()\n", "Missing argument `a`")
        self.assert_rejected(g + "def f(x: int) -> int:\n    return g(x, 1, 2)\n", "3 positional arguments")
        self.assert_rejected(g + "def f(x: int) -> int:\n    return g(x, a=1)\n", "repeated keyword argument `a`")
        self.assert_rejected(g + "def f(x: int) -> int:\n    return g(*x)\n", "Unpacked arguments")

    def test_helper_relying_on_parameter_types(self) -> None:
        # `int(x)` is `x` only for an int: CPython gives `h(True) == 1`, so the call must pass an int.
        h = "def h(x: int) -> int:\n    return int(x)\n"
        self.assert_rejected(h + "def f(b: bool) -> int:\n    return h(b)\n", "relies on the type of `x`")
        self.assert_rejected(h + "def g(y: int):\n    return y\ndef f(b: int) -> int:\n    return h(g(b))\n", "Missing type annotation")
        self.assertEqual(self.body(h + "def f(b: bool) -> int:\n    return h(int(b))\n"), "return h(1 if b else 0)")
        # A helper whose rewrites do not depend on types accepts any argument, as before.
        self.parse("def h(x: int) -> int:\n    return min(x, 1, 2)\ndef f(b: bool) -> int:\n    return h(b)\n")

    def test_assignments_and_asserts(self) -> None:
        self.assert_rejected("def f(x: int) -> int:\n    a, b = x, x, x\n    return a\n", "tuple lengths differ")
        self.assert_rejected("def f(x: int) -> int:\n    a, a = x, x\n    return a\n", "distinct names")
        self.assert_rejected("def f(x: int) -> int:\n    a, b = g(x)\n    return a\n", "tuple or `divmod` value")
        self.assert_rejected("def f(x: int) -> int:\n    assert x > 0\n    return x\n", "Unsupported statement: Assert")

    def test_size_limit(self) -> None:
        body = "".join(f"    if x > {i}:\n        x = x + 1\n        x = x - 1\n" for i in range(20))
        self.assert_rejected(f"def f(x: int) -> int:\n{body}    return x\n", "too large")


class TestDifferential(DesugarTestCase):
    def test_random_programs_against_cpython(self) -> None:
        rng = random.Random(20261214)
        compared = 0
        for _ in range(PROGRAMS):
            gen = _Generator(rng)
            source, n = gen.module()
            try:
                self.compare(source, "f", gen.inputs(n))
                compared += 1
            except UnsupportedPythonError as exc:
                self.assertIn("too large", str(exc), source)  # the only refusal the generator may hit
        self.assertGreaterEqual(compared, PROGRAMS * 9 // 10)

    def test_edge_cases_against_cpython(self) -> None:
        source = (
            "def f(x: int, y: int = -3) -> int:\n"
            "    q, r = divmod(x, -7)\n"
            "    t = 0\n"
            "    for i in range(10, -10, -3):\n"
            "        t += (x >> 3) - (x << 2) + (x & 15) + abs(x - i) + i ** 2\n"
            "    return min(q, r, t, y) + max(q, r, t) + int(x in (0, -1, 2**40))\n"
        )
        values = [-(2**40), -17, -8, -7, -1, 0, 1, 7, 15, 16, 2**40, 2**63 - 1]
        self.compare(source, "f", [[x, y] for x in values for y in (-3, 0, 5)])

    def test_rewritten_function_certified_against_itself_by_both_engines(self) -> None:
        source = ENDPOINT + (
            "@api_endpoint\n"
            "def f(n: int, k: int = 4) -> int:\n"
            "    if not isinstance(n, int):\n"
            "        raise TypeError('n')\n"
            "    total = 0\n"
            "    for i in range(1, 6):\n"
            "        if n % i == 0:\n"
            "            total += i\n"
            "    a, b = divmod(abs(n), 8)\n"
            "    return total + a - (b << 1) + min(k, 3, n)\n"
        )
        refactored = ENDPOINT + (
            "def g(n: int) -> int:\n"
            "    return 1 + (2 if n % 2 == 0 else 0) + (3 if n % 3 == 0 else 0) + (4 if n % 4 == 0 else 0)"
            " + (5 if n % 5 == 0 else 0)\n\n"
            "@api_endpoint\n"
            "def f(n: int, k: int) -> int:\n"
            "    m = n if n >= 0 else -n\n"
            "    return g(n=n) + m // 8 - 2 * (m % 8) + min(min(k, 3), n)\n"
        )
        v1, v2 = self.write("v1.py", source), self.write("v2.py", refactored)
        intent = self.write("intent.yaml", "changed_endpoints: {}\n")
        report = symbolic.check(symbolic.load("python_api", v1, v2, intent))
        self.assertTrue(report.passed, report.raw_output)
        self.assertFalse(report.unsupported)
        self.assertTrue(run_lean_verification("python_api", *python_api.generate_lean_proof(v1, v2, intent)).passed)
        bug = self.write("v3.py", refactored.replace("m // 8", "m // 9"))
        report = symbolic.check(symbolic.load("python_api", v1, bug, intent))
        self.assertFalse(report.passed)


if __name__ == "__main__":
    unittest.main()

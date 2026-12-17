"""
The model gap of the Python checker: the semantics of `DiffProve/Python.lean` (`Prog.call`, run by
the `python_eval` kind of `diffprove-check`) against CPython, on random programs of the fragment F
and on chosen edge cases (floor division and modulo of negative numbers by negative divisors, chained
comparisons, helpers, strings).
"""

from __future__ import annotations

import json
import os
import random
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Any

from lean_diff_proof.runner import capped_lean_command
from lean_diff_proof import symbolic
from lean_diff_proof.frontends import python_api, python_check

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_CORE = REPO_ROOT / "lean_core"

PROGRAMS = 120
INPUTS = 40
WORDS = ["", "pro", "team", "a b"]
BIG = [2**31 - 1, 2**31, 2**32, -(2**32) - 1, 4_000_000_000, 16_000_000_001, -(2**63)]


def same(a: Any, b: Any) -> bool:
    return type(a) is type(b) and a == b


class _Generator:
    """Random functions of F whose expressions are well typed, so that CPython raises nothing."""

    def __init__(self, rng: random.Random) -> None:
        self.rng = rng
        self.helpers: list[tuple[str, list[str], str]] = []

    def literal(self) -> int:
        return self.rng.choice([0, 1, 2, 3, 5, 7, 10, 100, -1, -3, -8, *BIG])

    def divisor(self) -> int:
        return self.rng.choice([1, 2, 3, 4, 7, 10, 2**32, -1, -2, -3, -7])

    def int_expr(self, ints: list[str], bools: list[str], strs: list[str], depth: int) -> str:
        r = self.rng
        leaf = [str(self.literal())] + ints * 3
        if depth <= 0:
            return r.choice(leaf)
        sub = lambda: self.int_expr(ints, bools, strs, depth - 1)  # noqa: E731
        kind = r.choice(["leaf", "neg", "add", "sub", "mul", "div", "mod", "min", "max", "ite", "call"])
        if kind == "neg":
            return f"(-{sub()})"
        if kind in ("add", "sub"):
            return f"({sub()} {'+' if kind == 'add' else '-'} {sub()})"
        if kind == "mul":
            k = self.literal()
            return f"({k} * {sub()})" if r.random() < 0.5 else f"({sub()} * {k})"
        if kind in ("div", "mod"):
            k = self.divisor()
            k_text = f"({k})" if k < 0 and r.random() < 0.5 else str(k)
            return f"({sub()} {'//' if kind == 'div' else '%'} {k_text})"
        if kind in ("min", "max"):
            return f"{kind}({sub()}, {sub()})"
        if kind == "ite":
            return f"({sub()} if {self.bool_expr(ints, bools, strs, depth - 1)} else {sub()})"
        if kind == "call":
            calls = [h for h in self.helpers if h[2] == "int"]
            if calls:
                return self.call(r.choice(calls), ints, bools, strs, depth - 1)
        return r.choice(leaf)

    def bool_expr(self, ints: list[str], bools: list[str], strs: list[str], depth: int) -> str:
        r = self.rng
        sub_i = lambda: self.int_expr(ints, bools, strs, max(depth - 1, 0))  # noqa: E731
        sub_b = lambda: self.bool_expr(ints, bools, strs, depth - 1)  # noqa: E731
        kinds = ["cmp", "cmp"] + (["var"] * 2 if bools else []) + (["str"] if strs else [])
        if depth > 0:
            kinds += ["not", "and", "or", "chain", "beq", "call"]
        kind = r.choice(kinds)
        ops = ["<", "<=", ">", ">=", "==", "!="]
        if kind == "var":
            return r.choice(bools)
        if kind == "str":
            return f"({r.choice(strs)} {r.choice(['==', '!='])} {json.dumps(r.choice(WORDS))})"
        if kind == "not":
            return f"(not {sub_b()})"
        if kind in ("and", "or"):
            return f"({sub_b()} {kind} {sub_b()})"
        if kind == "chain":
            return f"({sub_i()} {r.choice(ops)} {sub_i()} {r.choice(ops)} {sub_i()})"
        if kind == "beq":
            return f"({sub_b()} {r.choice(['==', '!='])} {sub_b()})"
        if kind == "call":
            calls = [h for h in self.helpers if h[2] == "bool"]
            if calls:
                return self.call(r.choice(calls), ints, bools, strs, depth - 1)
        return f"({sub_i()} {r.choice(ops)} {sub_i()})"

    def call(self, h: tuple[str, list[str], str], ints: list[str], bools: list[str], strs: list[str], depth: int) -> str:
        args = []
        for ty in h[1]:
            if ty == "int":
                args.append(self.int_expr(ints, bools, strs, depth))
            elif ty == "bool":
                args.append(self.bool_expr(ints, bools, strs, depth))
            else:
                args.append(self.rng.choice(strs) if strs else json.dumps(self.rng.choice(WORDS)))
        return f"{h[0]}({', '.join(args)})"

    def function(self, name: str, decorated: bool) -> str:
        r = self.rng
        types = [r.choice(["int", "int", "bool", "str"]) for _ in range(r.randint(1, 3))]
        params = [f"p{i}" for i in range(len(types))]
        ints = [p for p, t in zip(params, types) if t == "int"]
        bools = [p for p, t in zip(params, types) if t == "bool"]
        strs = [p for p, t in zip(params, types) if t == "str"]
        ret = r.choice(["int", "int", "bool"])
        lines: list[str] = []
        for i in range(r.randint(0, 3)):
            var = f"v{i}"
            value = self.int_expr(ints, bools, strs, 2)
            shape = r.random()
            if shape < 0.5:
                lines.append(f"{var} = {value}")
            elif shape < 0.75:
                lines += [f"if {self.bool_expr(ints, bools, strs, 1)}:", f"    {var} = {value}", "else:",
                          f"    {var} = {self.int_expr(ints, bools, strs, 1)}"]  # fmt: skip
            else:
                lines.append(f"{var}: int = {self.int_expr(ints, bools, strs, 1)}")
                lines += [f"if {self.bool_expr(ints + [var], bools, strs, 1)}:", f"    {var} = {value}"]
            ints = ints + [var]
        result = lambda: self.int_expr(ints, bools, strs, 2) if ret == "int" else self.bool_expr(ints, bools, strs, 2)  # noqa: E731
        if r.random() < 0.4:
            lines += [f"if {self.bool_expr(ints, bools, strs, 1)}:", f"    return {result()}"]
        lines.append(f"return {result()}")
        signature = f"def {name}({', '.join(f'{p}: {t}' for p, t in zip(params, types))}) -> {ret}:"
        text = ("@api_endpoint\n" if decorated else "") + signature + "\n" + "".join(f"    {line}\n" for line in lines)
        self.helpers.append((name, types, ret))
        return text

    def module(self) -> str:
        parts = ["def api_endpoint(fn):\n    return fn\n"]
        for i in range(self.rng.randint(0, 2)):
            parts.append(self.function(f"h{i}", False))
        parts.append(self.function("f", True))
        return "\n\n".join(parts)

    def inputs(self, types: list[str]) -> list[list[Any]]:
        r = self.rng
        pool = {
            "int": lambda: r.choice([r.randint(-12, 12), r.randint(-12, 12), r.choice(BIG), r.randint(-10**12, 10**12)]),
            "bool": lambda: r.random() < 0.5,
            "str": lambda: r.choice(WORDS + ["other"]),
        }
        return [[pool[t]() for t in types] for _ in range(INPUTS)]


def evaluate(program: list[dict[str, Any]], index: int, inputs: list[list[Any]]) -> list[Any]:
    """The values of the function `index` of `program`, by the semantics of `Python.lean`."""
    request = {"kind": "python_eval", "program": program, "index": index, "inputs": inputs}
    proc = subprocess.run(
        [str(symbolic.find_binary())], input=json.dumps(request), capture_output=True, encoding="utf-8", timeout=120
    )
    answer = json.loads(proc.stdout)
    assert answer["status"] == "values", answer
    return answer["values"]


def _lean_literal(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return f"({value} : Int)"
    if isinstance(value, str):
        return python_api._lean_string(value)
    raise TypeError(f"unsupported literal: {value!r}")


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


class TestModelGap(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def compare(self, source: str, name: str, inputs: list[list[Any]]) -> None:
        path = self.dir / "module.py"
        path.write_text(source, encoding="utf-8")
        ir = python_api.parse_python_module(path)
        fn = ir.by_name(name)
        assert fn is not None
        self.assertEqual(fn.fragment, "complete", source)
        index = ir.functions.index(fn)
        values = evaluate(python_check.program_json(ir), index, inputs)
        function = python_api._load_pure_module(path)[name]
        for args, value in zip(inputs, values):
            expected = function(*args)
            self.assertTrue(same(value, expected), f"{name}{tuple(args)}: model {value!r}, CPython {expected!r}\n{source}")

    def test_random_programs(self) -> None:
        rng = random.Random(20261213)
        for _ in range(PROGRAMS):
            gen = _Generator(rng)
            source = gen.module()
            self.compare(source, "f", gen.inputs(gen.helpers[-1][1]))

    def test_floor_division_and_modulo(self) -> None:
        source = "def f(x: int) -> int:\n    return x // -3 * 1000 + x % -3 * 100 + x // 3 * 10 + x % 3\n"
        self.compare(source, "f", [[x] for x in range(-10, 11)] + [[b] for b in BIG])

    def test_chained_comparisons_and_strings(self) -> None:
        source = (
            "def f(x: int, y: int, s: str) -> bool:\n"
            "    return 0 <= x < y != 5 and (s == 'pro' or s != '') == (x > -1)\n"
        )
        inputs = [[x, y, s] for x in (-1, 0, 4) for y in (0, 4, 5, 6) for s in WORDS]
        self.compare(source, "f", inputs)

    def test_helpers_and_branches(self) -> None:
        source = (
            "def cap(t: str, n: int) -> int:\n"
            "    if t == 'pro':\n"
            "        return min(n, 100)\n"
            "    return max(min(n, 10), -10)\n"
            "\n"
            "def f(t: str, n: int, on: bool) -> int:\n"
            "    y = cap(t, n)\n"
            "    if on:\n"
            "        y = y // 4\n"
            "    return -y if y < 0 else y\n"
        )
        inputs = [[t, n, on] for t in WORDS for n in (-200, -11, -5, 0, 7, 50, 200) for on in (False, True)]
        self.compare(source, "f", inputs)

    def _compare_deep_vs_shallow(self, cases: list[tuple[str, str, list[list[Any]]]]) -> None:
        """Compare the deep embedding (`DiffProve.Python`) against the shallow Lean definitions
        emitted by `python_api._emit_lean_namespace` on the same inputs."""
        parts = [
            "import DiffProve.Core",
            "open DiffProve",
            "set_option linter.unusedVariables false",
            "",
            "def checkEq [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do",
            '  if actual != expected then',
            '    throw <| IO.userError s!"{label}: shallow={repr actual}, deep={repr expected}"',
            "",
        ]
        for idx, (source, name, inputs) in enumerate(cases):
            path = self.dir / f"mod_{idx}.py"
            path.write_text(source, encoding="utf-8")
            ir = python_api.parse_python_module(path)
            fn = ir.by_name(name)
            assert fn is not None
            self.assertEqual(fn.fragment, "complete", source)
            fn_index = ir.functions.index(fn)
            deep_values = evaluate(python_check.program_json(ir), fn_index, inputs)
            parts.append(python_api._emit_lean_namespace(f"P{idx}", ir))
            parts.append("#eval do")
            for j, (args, deep_val) in enumerate(zip(inputs, deep_values)):
                call = " ".join([f"P{idx}.{name}", *(_lean_literal(a) for a in args)])
                parts.append(f'  checkEq "P{idx}[{j}]" ({call}) ({_lean_literal(deep_val)})')
            parts.append("")
        lean_file = self.dir / "deep_vs_shallow.lean"
        lean_file.write_text("\n".join(parts) + "\n", encoding="utf-8")
        proc = subprocess.run(
            capped_lean_command([str(lean_file)]),
            cwd=LEAN_CORE,
            env=_lean_env(),
            capture_output=True,
            encoding="utf-8",
            timeout=120,
        )
        self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")

    def test_deep_vs_shallow_random_programs(self) -> None:
        rng = random.Random(20261213)
        cases: list[tuple[str, str, list[list[Any]]]] = []
        for _ in range(PROGRAMS):
            gen = _Generator(rng)
            source = gen.module()
            cases.append((source, "f", gen.inputs(gen.helpers[-1][1])))
        self._compare_deep_vs_shallow(cases)


if __name__ == "__main__":
    unittest.main()

"""
The verified checker of Python evolutions (`lean_core/DiffProve/PyCheck.lean`), run by `diffprove-check`.

`problem_request` translates two versions and their intent into the deep embedding of
`DiffProve/Python.lean` (kind `python` of `docs/diffprove-check.md`). The checker executes each
obligation symbolically and decides the resulting linear integer constraints; its theorems
(`check_certified`, `check_refuted`, `check_certified_iff`) range over every typed input. Inside
the fragment F of `python_fragment.py` it answers `certified` or `counterexample`, unless an
elimination step of its solver is not exact, in which case it answers `unsupported`.

Each input that the checker gives (a counterexample, or the witness of the change) is evaluated
again with CPython: if CPython disagrees, `SymbolicEngineError` is raised and there is no verdict.

What is trusted here, and not proved: this translation, the decoding of the request by the
checker, and the compilation of the checker to native code.
"""

from __future__ import annotations

import ast
import time
from pathlib import Path
from typing import Any

import yaml

from lean_diff_proof.frontends import python_api
from lean_diff_proof.frontends.python_api import (
    MODELED_BUILTINS,
    PyFunction,
    PyModuleIR,
    UnsupportedPythonError,
    _compile_intent_expr,
    _eval_intent,
    _int_literal,
    _load_pure_module,
    parse_python_module,
)
from lean_diff_proof.runner import ObligationResult

SAFETY, EFFECTIVENESS, NON_REGRESSION = "Stage 1a (Safety)", "Stage 1b (Effectiveness)", "Stage 2 (Non-Regression)"

_COMPARISONS = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!="}
_ARITH = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul"}


# --- Translation to the deep embedding --------------------------------------------------------


def expr_json(expr: ast.expr, index: dict[str, int]) -> list[Any]:
    """An expression of the subset, as the checker reads it; `index` gives the helpers by name."""
    if isinstance(expr, ast.Constant) and type(expr.value) in (bool, int, str):
        return ["lit", expr.value]
    if isinstance(expr, ast.Name):
        if expr.id in index:
            raise UnsupportedPythonError(f"Function used as a value: {expr.id}")
        return ["var", expr.id]
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, (ast.USub, ast.Not)):
        return ["neg" if isinstance(expr.op, ast.USub) else "not", expr_json(expr.operand, index)]
    if isinstance(expr, ast.BinOp):
        if isinstance(expr.op, (ast.FloorDiv, ast.Mod)):
            k = _int_literal(expr.right)
            if not k:
                python_api._check_divisor(expr)
            return ["floordiv" if isinstance(expr.op, ast.FloorDiv) else "mod", expr_json(expr.left, index), k]
        if type(expr.op) in _ARITH:
            return [_ARITH[type(expr.op)], expr_json(expr.left, index), expr_json(expr.right, index)]
    if isinstance(expr, ast.BoolOp):
        tag = "and" if isinstance(expr.op, ast.And) else "or"
        parts = [expr_json(v, index) for v in expr.values]
        result = parts[-1]
        for part in reversed(parts[:-1]):
            result = [tag, part, result]
        return result
    if isinstance(expr, ast.Compare) and expr.ops:
        operands = [expr.left, *expr.comparators]
        tests = []
        for i, op in enumerate(expr.ops):
            if type(op) not in _COMPARISONS:
                raise UnsupportedPythonError(f"Unsupported comparison: {type(op).__name__}")
            tests.append(["cmp", _COMPARISONS[type(op)], expr_json(operands[i], index), expr_json(operands[i + 1], index)])
        result = tests[-1]
        for test in reversed(tests[:-1]):
            result = ["and", test, result]
        return result
    if isinstance(expr, ast.IfExp):
        return ["ite", expr_json(expr.test, index), expr_json(expr.body, index), expr_json(expr.orelse, index)]
    if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name) and not expr.keywords:
        args = [expr_json(a, index) for a in expr.args]
        if expr.func.id in MODELED_BUILTINS and expr.func.id not in index and len(args) == 2:
            return [expr.func.id, *args]
        if expr.func.id in index:
            return ["call", index[expr.func.id], args]
    raise UnsupportedPythonError(f"Unsupported expression: {ast.unparse(expr)}")


def _single_assign(stmts: list[ast.stmt]) -> tuple[str, ast.expr] | None:
    if len(stmts) == 1 and isinstance(stmts[0], ast.Assign):
        targets = stmts[0].targets
        if len(targets) == 1 and isinstance(targets[0], ast.Name):
            return targets[0].id, stmts[0].value
    return None


def stmts_json(stmts: list[ast.stmt], index: dict[str, int]) -> list[Any]:
    """Statements, as `python_api._compile_stmts` reads them."""
    if not stmts:
        raise UnsupportedPythonError("Function branch ends without a return statement")
    first, rest = stmts[0], stmts[1:]
    if isinstance(first, ast.Expr) and isinstance(first.value, ast.Constant) and isinstance(first.value.value, str):
        return stmts_json(rest, index)
    if isinstance(first, ast.Return) and first.value is not None:
        return ["return", expr_json(first.value, index)]
    if isinstance(first, ast.Assign) and len(first.targets) == 1 and isinstance(first.targets[0], ast.Name):
        return ["assign", first.targets[0].id, expr_json(first.value, index), stmts_json(rest, index)]
    if isinstance(first, ast.AnnAssign) and isinstance(first.target, ast.Name) and first.value is not None:
        return ["assign", first.target.id, expr_json(first.value, index), stmts_json(rest, index)]
    if isinstance(first, ast.If):
        test = expr_json(first.test, index)
        then_asgn = _single_assign(first.body)
        else_asgn = _single_assign(first.orelse) if first.orelse else None
        if rest and then_asgn is not None and else_asgn is not None and then_asgn[0] == else_asgn[0]:
            value = ["ite", test, expr_json(then_asgn[1], index), expr_json(else_asgn[1], index)]
            return ["assign", then_asgn[0], value, stmts_json(rest, index)]
        if rest and then_asgn is not None and not first.orelse:
            value = ["ite", test, expr_json(then_asgn[1], index), ["var", then_asgn[0]]]
            return ["assign", then_asgn[0], value, stmts_json(rest, index)]
        then_branch = stmts_json(first.body, index)
        if first.orelse:
            return ["if", test, then_branch, stmts_json(first.orelse, index)]
        if rest:
            return ["if", test, then_branch, stmts_json(rest, index)]
        raise UnsupportedPythonError("`if` statement without `else` or fallthrough return")
    raise UnsupportedPythonError(f"Unsupported statement: {type(first).__name__}")


def program_json(ir: PyModuleIR) -> list[dict[str, Any]]:
    """The functions of a module in dependency order: a call names its callee by its position."""
    index = {fn.name: i for i, fn in enumerate(ir.functions)}
    program = []
    for fn in ir.functions:
        assert fn.ast_node is not None
        program.append({
            "name": fn.name,
            "params": [[p.name, p.py_type] for p in fn.params],
            "ret": fn.return_type,
            "body": stmts_json(fn.ast_node.body, index),
        })  # fmt: skip
    return program


def intent_json(key: str, text: Any, fn: PyFunction, prop_mode: bool = True) -> list[Any]:
    """An intent expression: checked as the proof engine does, then translated without helpers."""
    _compile_intent_expr(key, text, fn, prop_mode=prop_mode)
    return expr_json(ast.parse(str(text).strip(), mode="eval").body, {})


def _int_pair(value: Any, key: str) -> list[int] | None:
    if value is None:
        return None
    if not (isinstance(value, (list, tuple)) and len(value) == 2 and all(type(v) is int for v in value)):
        raise ValueError(f"Intent key `{key}` must be a pair of integers, got {value!r}")
    return [value[0], value[1]]


class PythonProblem:
    """An evolution of a Python module, as the checker reads it, with what the report needs."""

    domain = "python_api"

    def __init__(self, v1: Path, v2: Path, intent: Path) -> None:
        self.v1, self.v2, self.intent = v1, v2, intent
        self.ir1, self.ir2 = parse_python_module(v1), parse_python_module(v2)
        loaded = yaml.safe_load(intent.read_text(encoding="utf-8")) or {}
        self.changed: dict[str, Any] = loaded.get("changed_endpoints") or {}
        self.changes: list[dict[str, Any]] = []
        self.untouched: list[dict[str, Any]] = []
        index1 = {fn.name: i for i, fn in enumerate(self.ir1.functions)}
        index2 = {fn.name: i for i, fn in enumerate(self.ir2.functions)}
        for name, cfg in self.changed.items():
            fn1, fn2 = self.ir1.by_name(name), self.ir2.by_name(name)
            if fn1 is None or fn2 is None:
                raise ValueError(f"Endpoint '{name}' not found in both V1 and V2")
            if not isinstance(cfg, dict):
                raise ValueError(f"Intent of `{name}` must be a mapping, got {cfg!r}")
            if not cfg.get("unchanged_when"):
                raise ValueError(
                    f"Missing required `unchanged_when` predicate for `{name}` in {intent.name} "
                    f"(Stage 2 Non-Regression cannot be silently skipped)"
                )
            if "output_range" not in cfg and fn1.inferred_bounds and fn2.inferred_bounds:
                raise KeyError("output_range")
            exact = cfg.get("delta_output")
            self.changes.append({
                "name": name,
                "params": [[p.name, p.py_type] for p in fn2.params],
                "old_index": index1[name],
                "new_index": index2[name],
                "valid": intent_json("valid_input", cfg.get("valid_input", "True"), fn2),
                "unchanged": intent_json("unchanged_when", cfg["unchanged_when"], fn2),
                "range": _int_pair(cfg.get("output_range"), "output_range"),
                "baseline": _int_pair(cfg.get("changed_from"), "changed_from"),
                "exact": None if exact is None else intent_json("delta_output", str(exact).strip(), fn2, False),
            })  # fmt: skip
        for fn1 in self.ir1.endpoints():
            if fn1.name in self.changed:
                continue
            if self.ir2.by_name(fn1.name) is None:
                raise ValueError(f"Endpoint '{fn1.name}' was removed in V2 without being declared in intent.yaml")
            self.untouched.append({
                "name": fn1.name,
                "params": [[p.name, p.py_type] for p in fn1.params],
                "old_index": index1[fn1.name],
                "new_index": index2[fn1.name],
            })  # fmt: skip

    def verify(self, engine: str, timeout_s: float | None = None) -> Any:
        return verify(self, engine, timeout_s)

    def request(self) -> dict[str, Any]:
        return {
            "kind": "python",
            "old": program_json(self.ir1),
            "new": program_json(self.ir2),
            "changes": self.changes,
            "untouched": self.untouched,
        }


# --- Report -----------------------------------------------------------------------------------


def _call_text(name: str, fn: PyFunction, args: list[Any]) -> str:
    return f"{name}({', '.join(f'{p.name}={v!r}' for p, v in zip(fn.params, args))})"


class _Replay:
    """CPython, to evaluate again what the checker found."""

    def __init__(self, problem: PythonProblem) -> None:
        self.problem = problem
        self.ns1, self.ns2 = _load_pure_module(problem.v1), _load_pure_module(problem.v2)

    def outputs(self, name: str, args: list[Any]) -> tuple[Any, Any]:
        return self.ns1[name](*args), self.ns2[name](*args)

    def intent(self, text: Any, fn: PyFunction, args: list[Any]) -> Any:
        return _eval_intent(str(text).strip(), {p.name: v for p, v in zip(fn.params, args)})


def _disagree(text: str) -> Exception:
    from lean_diff_proof.symbolic import SymbolicEngineError

    return SymbolicEngineError(f"internal error: CPython does not confirm the checker on {text}")


def _undecided(result: dict[str, Any]) -> str:
    return f"not decided by the checker: {result.get('reason', 'unsupported')}"


def _well_typed(fn: PyFunction, args: list[Any]) -> bool:
    types = {"int": int, "bool": bool, "str": str}
    return len(args) == len(fn.params) and all(type(v) is types[p.py_type] for p, v in zip(fn.params, args))


def report_obligations(problem: PythonProblem, answer: dict[str, Any]) -> list[ObligationResult]:
    """The obligations of an answer, each example confirmed by CPython, named as the proof engine names them."""
    replay = _Replay(problem)
    results: list[ObligationResult] = []
    entries = iter(answer["obligations"])
    for change in problem.changes:
        name = change["name"]
        fn = problem.ir2.by_name(name)
        assert fn is not None
        cfg = problem.changed[name]
        found = {}
        for _ in range(5):
            entry = next(entries)
            found[entry["obligation"]] = entry["result"]

        def example(result: dict[str, Any]) -> tuple[list[Any], Any, Any, str]:
            args = list(result["input"])
            if not _well_typed(fn, args):
                raise _disagree(f"{name}{tuple(args)}: the input does not have the types of the parameters")
            out1, out2 = replay.outputs(name, args)
            return args, out1, out2, _call_text(name, fn, args)

        def valid(args: list[Any]) -> bool:
            return bool(replay.intent(cfg.get("valid_input", "True"), fn, args))

        def unchanged(args: list[Any]) -> bool:
            return bool(replay.intent(cfg["unchanged_when"], fn, args))

        def forall(key: str, ob_name: str, stage: str, description: str, show: bool,
                   violated: Any) -> None:  # fmt: skip
            result = found[key]
            if result["status"] == "proved":
                if show:
                    results.append(ObligationResult(ob_name, stage, description, True))
                return
            if result["status"] == "unsupported":
                results.append(ObligationResult(ob_name, stage, description, False, _undecided(result)))
                return
            args, out1, out2, text = example(result)
            cex = violated(args, out1, out2, text)
            if cex is None:
                raise _disagree(text)
            results.append(ObligationResult(ob_name, stage, description, False, "violated", cex))

        rng = change["range"]
        if rng is not None:
            lo, hi = rng
            forall("range", f"{name}_safety", SAFETY, f"`{name}` output always stays within [{lo:,}, {hi:,}]", True,
                   lambda a, o1, o2, t: f"{t} -> V2={o2}, outside [{lo}, {hi}]"
                   if valid(a) and not (type(o2) is int and lo <= o2 <= hi) else None)  # fmt: skip
        if change["baseline"] is not None:
            blo, bhi = change["baseline"]
            forall("baseline", f"{name}_baseline_range", SAFETY,
                   f"Declared baseline range of V1: `{name}` output stays within [{blo:,}, {bhi:,}]", True,
                   lambda a, o1, o2, t: f"{t} -> V1={o1}, outside [{blo}, {bhi}]"
                   if valid(a) and not (type(o1) is int and blo <= o1 <= bhi) else None)  # fmt: skip
        if change["exact"] is not None:
            text_out = str(cfg["delta_output"]).strip()
            forall("exact", f"{name}_delta_exact", SAFETY,
                   f"`{name}` returns exactly `{text_out}` on every valid input in the delta", True,
                   lambda a, o1, o2, t: f"{t} -> V2={o2}, expected {replay.intent(text_out, fn, a)} (`{text_out}`)"
                   if valid(a) and not unchanged(a) and o2 != replay.intent(text_out, fn, a) else None)  # fmt: skip
        effect = found["effectiveness"]
        if effect["status"] == "unsupported":
            results.append(ObligationResult(
                f"{name}_effectiveness", EFFECTIVENESS, f"`{name}` differs from V1 somewhere in the delta", False,
                _undecided(effect),
            ))  # fmt: skip
        elif effect["status"] == "proved":
            args, out1, out2, text = example(effect)
            reaches = rng is None or out2 == rng[1]
            if not (valid(args) and not unchanged(args) and out1 != out2 and reaches):
                raise _disagree(text)
            claim = (f"`{name}` actually reaches new upper bound {rng[1]:,} (not a no-op or 32-bit overflow)"
                     if rng is not None else f"`{name}` differs from V1 somewhere in the delta")  # fmt: skip
            results.append(ObligationResult(
                f"{name}_effectiveness", EFFECTIVENESS, f"{claim} (witness: {text} -> V1={out1}, V2={out2})", True
            ))  # fmt: skip
        else:
            claim = (f"`{name}` actually reaches new upper bound {rng[1]:,} (not a no-op or 32-bit overflow)"
                     if rng is not None else f"`{name}` differs from V1 somewhere in the delta")  # fmt: skip
            reason = (f"no valid input in the delta reaches {rng[1]:,} and differs from V1" if rng is not None
                      else "no valid input in the delta on which V1 and V2 differ")  # fmt: skip
            results.append(ObligationResult(f"{name}_effectiveness", EFFECTIVENESS, claim, False, reason, reason))
        forall("non_regression", f"{name}_non_regression", NON_REGRESSION,
               f"`{name}` strictly unchanged whenever `{cfg['unchanged_when']}`", True,
               lambda a, o1, o2, t: f"{t} -> V1={o1}, V2={o2}"
               if valid(a) and unchanged(a) and o1 != o2 else None)  # fmt: skip
    for untouched in problem.untouched:
        entry = next(entries)
        name = untouched["name"]
        fn = problem.ir1.by_name(name)
        assert fn is not None
        result = entry["result"]
        description = f"Untouched endpoint `{name}` returns the same output in V1 and V2 on every input"
        if result["status"] == "proved":
            results.append(ObligationResult(f"{name}_untouched_equiv", NON_REGRESSION, description, True))
            continue
        if result["status"] == "unsupported":
            results.append(ObligationResult(f"{name}_untouched_equiv", NON_REGRESSION, description, False,
                                            _undecided(result)))  # fmt: skip
            continue
        args = list(result["input"])
        out1, out2 = replay.outputs(name, args)
        text = _call_text(name, fn, args)
        if not _well_typed(fn, args) or out1 == out2:
            raise _disagree(text)
        results.append(ObligationResult(
            f"{name}_untouched_equiv", NON_REGRESSION, description, False, "violated", f"{text} -> V1={out1}, V2={out2}"
        ))  # fmt: skip
    return results


def verify(problem: PythonProblem, engine: str, timeout_s: float | None = None) -> Any:
    """The verdict of the checker, as a `SymbolicReport`."""
    from lean_diff_proof import symbolic

    started = time.perf_counter()

    def unsupported(reason: str) -> symbolic.SymbolicReport:
        elapsed_ms = (time.perf_counter() - started) * 1000.0
        obligation = ObligationResult(
            "symbolic_check", "Symbolic engine", "Unsupported, so nothing is verified", passed=False, error_detail=reason
        )
        return symbolic.SymbolicReport(problem.domain, False, elapsed_ms, [obligation], engine=engine, unsupported=reason)

    fragment = python_api.diff_fragment(problem.v1, problem.v2, problem.intent)
    if engine == symbolic.KERNEL:
        report = unsupported("the Python checker is not evaluated by the kernel yet")
    else:
        answer = symbolic.run_checker(problem.request(), timeout_s)
        if answer["status"] == "unsupported":
            report = unsupported(answer["reason"])
        else:
            results = report_obligations(problem, answer)
            passed = answer["status"] == "certified"
            if passed != all(r.passed for r in results):
                raise symbolic.SymbolicEngineError(
                    "internal error: the verdict of the checker does not match its obligations"
                )
            elapsed_ms = (time.perf_counter() - started) * 1000.0
            report = symbolic.SymbolicReport(problem.domain, passed, elapsed_ms, results, engine=engine)
    report.fragment = fragment_line(fragment, report.unsupported)
    return report


def fragment_line(fragment: Any, unsupported: str = "") -> str:
    """The Fragment line of a verdict of the checker, or of the proof engine when the checker gave none."""
    if not fragment.complete:
        return fragment.report_line()
    if unsupported:
        return f"{fragment.report_line()}, but the verified checker gave no verdict ({unsupported})"
    return f"{fragment.report_line()}, decided by the verified checker"

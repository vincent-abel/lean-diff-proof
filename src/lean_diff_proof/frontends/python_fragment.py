"""
The decidable fragment F of the Python subset ("Presburger Python").

F holds the programs of the subset whose obligations are quantifier-free linear integer problems
(QF-LIA), which are decidable:

- `int` (unbounded) and `bool` values, string parameters and literals compared with `==` and `!=`;
- `+`, `-` and unary `-`; `*` when one operand is a constant after constant folding;
- `//` and `%` by a non-zero integer literal (floor convention, as in Python and `Int.fdiv`/`Int.fmod`);
- `min` and `max` of two integers, comparisons and chains, `and`, `or`, `not`;
- conditional expressions, `if`/`else` statements, assignments (SSA lets), and calls of non-recursive
  helper functions.

Constant folding goes through assignments and helper arguments: `scale(x, 3)` with
`def scale(v, k): return v * k` is in F, `scale(x, y)` is not.

Outside F: a product of two non-constant operands (with it the obligations encode Hilbert's tenth
problem, so they are undecidable even without loops), string ordering (`<`, `<=`, `>`, `>=`, and
`min`/`max` of strings), and arithmetic on strings.

The classification is reported next to the verdict. It changes neither the verdict nor the proofs.
"""

from __future__ import annotations

import ast
import operator
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from typing import Any

COMPLETE_TEXT = "complete (linear integer arithmetic)"


class _UnknownType:
    """The value of an expression that is not a constant."""

    def __repr__(self) -> str:
        return "UNKNOWN"


UNKNOWN: Any = _UnknownType()

_ARITH: dict[type[ast.operator], Callable[[Any, Any], Any]] = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.FloorDiv: operator.floordiv,
    ast.Mod: operator.mod,
}
_COMPARE: dict[type[ast.cmpop], Callable[[Any, Any], bool]] = {
    ast.Lt: operator.lt,
    ast.LtE: operator.le,
    ast.Gt: operator.gt,
    ast.GtE: operator.ge,
    ast.Eq: operator.eq,
    ast.NotEq: operator.ne,
}
_ORDERINGS = (ast.Lt, ast.LtE, ast.Gt, ast.GtE)


@dataclass(frozen=True)
class Fragment:
    """Whether a function, an intent expression or a diff is in F; if not, the first construct outside it."""

    reason: str = ""            # empty when in F
    line: int | None = None     # line of the construct in its source
    where: str = ""             # file or intent key of the construct, when known

    @property
    def complete(self) -> bool:
        return not self.reason

    def located(self, where: str) -> Fragment:
        return self if self.complete or self.where else Fragment(self.reason, self.line, where)

    def location(self) -> str:
        parts = [self.where] if self.where else []
        if self.line is not None:
            parts.append(f"line {self.line}")
        return f" at {' '.join(parts)}" if parts else ""

    def __str__(self) -> str:
        return "complete" if self.complete else f"outside: {self.reason}{self.location()}"

    def report_line(self) -> str:
        """The one line shown under a Python verdict."""
        if self.complete:
            return f"Fragment: {COMPLETE_TEXT}"
        return f"Fragment: outside the complete fragment: {self.reason}{self.location()}"


class _Outside(Exception):
    def __init__(self, reason: str, node: ast.AST) -> None:
        super().__init__(reason)
        self.reason = reason
        self.line = getattr(node, "lineno", None)


def _type_of_constant(value: Any) -> str | None:
    if isinstance(value, bool):
        return "bool"
    return {int: "int", str: "str"}.get(type(value))


def _annotation(ann: ast.expr | None) -> str | None:
    return ann.id if isinstance(ann, ast.Name) else None


def _join(a: Any, b: Any) -> Any:
    """The value after two branches: the common constant, or unknown."""
    return a if a is not UNKNOWN and b is not UNKNOWN and type(a) is type(b) and a == b else UNKNOWN


def _single_assign(stmts: list[ast.stmt]) -> tuple[str, ast.expr] | None:
    """`x = expr` alone in a branch: the SSA if-join that the compiler turns into a `let`."""
    if len(stmts) == 1 and isinstance(stmts[0], ast.Assign):
        targets = stmts[0].targets
        if len(targets) == 1 and isinstance(targets[0], ast.Name):
            return targets[0].id, stmts[0].value
    return None


Typed = tuple[Any, str | None]      # constant value or UNKNOWN, and Python type name when known


class _Classifier:
    """Walks the functions of a module with constant propagation; raises `_Outside` on the first construct outside F."""

    def __init__(self, functions: Mapping[str, ast.FunctionDef]) -> None:
        self.functions = functions
        self.cache: dict[tuple[str, tuple[Any, ...]], Any] = {}

    def call(self, name: str, args: list[Any]) -> Typed:
        fn = self.functions[name]
        ret_type = _annotation(fn.returns)
        key = (name, tuple((type(a), a) for a in args))
        if key not in self.cache:
            env = {
                arg.arg: (value, _annotation(arg.annotation)) for arg, value in zip(fn.args.args, args)
            }
            self.cache[key] = self.run(fn.body, env)
        return self.cache[key], ret_type

    def run(self, stmts: list[ast.stmt], env: dict[str, Typed]) -> Any:
        """Mirror of `_compile_stmts`: the returned constant, or UNKNOWN."""
        if not stmts:
            return UNKNOWN
        first, rest = stmts[0], stmts[1:]
        if isinstance(first, ast.Expr) and isinstance(first.value, ast.Constant):
            return self.run(rest, env)
        if isinstance(first, ast.Return):
            return self.expr(first.value, env)[0] if first.value is not None else UNKNOWN
        if isinstance(first, ast.Assign) and isinstance(first.targets[0], ast.Name):
            return self.run(rest, {**env, first.targets[0].id: self.expr(first.value, env)})
        if isinstance(first, ast.AnnAssign) and isinstance(first.target, ast.Name) and first.value is not None:
            value, inferred = self.expr(first.value, env)
            return self.run(rest, {**env, first.target.id: (value, _annotation(first.annotation) or inferred)})
        if isinstance(first, ast.If):
            test = self.expr(first.test, env)[0]
            then_asgn = _single_assign(first.body)
            else_asgn = _single_assign(first.orelse) if first.orelse else None
            if rest and then_asgn and (
                (else_asgn and else_asgn[0] == then_asgn[0]) or not first.orelse
            ):
                var = then_asgn[0]
                then_val = self.expr(then_asgn[1], env)
                else_val = self.expr(else_asgn[1], env) if else_asgn else env.get(var, (UNKNOWN, None))
                return self.run(rest, {**env, var: self._choose(test, then_val, else_val)})
            then_ret = self.run(first.body, env)
            else_ret = self.run(first.orelse if first.orelse else rest, env)
            return self._choose(test, (then_ret, None), (else_ret, None))[0]
        return UNKNOWN      # refused by the compiler before the classifier runs

    @staticmethod
    def _choose(test: Any, then_val: Typed, else_val: Typed) -> Typed:
        if test is not UNKNOWN:
            return then_val if test else else_val
        return _join(then_val[0], else_val[0]), then_val[1] or else_val[1]

    def expr(self, e: ast.expr, env: dict[str, Typed]) -> Typed:
        if isinstance(e, ast.Constant):
            return e.value, _type_of_constant(e.value)
        if isinstance(e, ast.Name):
            return env.get(e.id, (UNKNOWN, None))
        if isinstance(e, ast.UnaryOp):
            value, ty = self.expr(e.operand, env)
            if isinstance(e.op, ast.Not):
                return (UNKNOWN if value is UNKNOWN else not value), "bool"
            if ty == "str":
                raise _Outside(f"arithmetic on a string `{ast.unparse(e)}`", e)
            return (UNKNOWN if value is UNKNOWN else -value), "int"
        if isinstance(e, ast.BinOp):
            return self._binop(e, env)
        if isinstance(e, ast.BoolOp):
            values = [self.expr(v, env)[0] for v in e.values]
            if any(v is UNKNOWN for v in values):
                return UNKNOWN, "bool"
            return (all(values) if isinstance(e.op, ast.And) else any(values)), "bool"
        if isinstance(e, ast.Compare):
            return self._compare(e, env)
        if isinstance(e, ast.IfExp):
            test = self.expr(e.test, env)[0]
            return self._choose(test, self.expr(e.body, env), self.expr(e.orelse, env))
        if isinstance(e, ast.Call) and isinstance(e.func, ast.Name):
            args = [self.expr(a, env) for a in e.args]
            if e.func.id in ("min", "max") and e.func.id not in self.functions:
                if any(ty == "str" for _, ty in args):
                    raise _Outside(f"string ordering `{ast.unparse(e)}`", e)
                values = [v for v, _ in args]
                folded = UNKNOWN if UNKNOWN in values else (min if e.func.id == "min" else max)(values)
                return folded, args[0][1] if args else None
            if e.func.id in self.functions:
                return self.call(e.func.id, [v for v, _ in args])
        return UNKNOWN, None    # refused by the compiler before the classifier runs

    def _binop(self, e: ast.BinOp, env: dict[str, Typed]) -> Typed:
        (left, lty), (right, rty) = self.expr(e.left, env), self.expr(e.right, env)
        if "str" in (lty, rty):
            raise _Outside(f"arithmetic on a string `{ast.unparse(e)}`", e)
        op = _ARITH.get(type(e.op))
        if op is None:
            return UNKNOWN, None
        if isinstance(e.op, ast.Mult) and left is UNKNOWN and right is UNKNOWN:
            raise _Outside(f"product of two variables `{ast.unparse(e)}`", e)
        if isinstance(e.op, (ast.FloorDiv, ast.Mod)) and (right is UNKNOWN or right == 0):
            raise _Outside(f"division by a non-constant `{ast.unparse(e)}`", e)
        if left is UNKNOWN or right is UNKNOWN:
            return UNKNOWN, "int"
        return op(left, right), "int"

    def _compare(self, e: ast.Compare, env: dict[str, Typed]) -> Typed:
        operands = [self.expr(o, env) for o in [e.left, *e.comparators]]
        result: Any = True
        for i, op in enumerate(e.ops):
            (a, aty), (b, bty) = operands[i], operands[i + 1]
            if isinstance(op, _ORDERINGS) and "str" in (aty, bty):
                raise _Outside(f"string ordering `{ast.unparse(e)}`", e)
            fn = _COMPARE.get(type(op))
            if fn is None or a is UNKNOWN or b is UNKNOWN:
                result = UNKNOWN if result is not False else False
            elif not fn(a, b):
                result = False
        return result, "bool"


def in_complete_fragment(
    functions: Mapping[str, ast.FunctionDef],
    name: str,
    constant_args: list[Any] | None = None,
) -> Fragment:
    """
    Classify the function `name` of a module, whose functions are `functions`, against F.
    Its parameters are unknown, unless `constant_args` gives their values (UNKNOWN for an unknown one).
    """
    fn = functions[name]
    args = constant_args if constant_args is not None else [UNKNOWN] * len(fn.args.args)
    try:
        _Classifier(functions).call(name, args)
    except _Outside as exc:
        return Fragment(exc.reason, exc.line)
    return Fragment()


def expression_in_complete_fragment(expr: ast.expr, param_types: Mapping[str, str]) -> Fragment:
    """Classify an intent expression over parameters of the given Python types (no helper calls) against F."""
    env = {name: (UNKNOWN, ty) for name, ty in param_types.items()}
    try:
        _Classifier({}).expr(expr, env)
    except _Outside as exc:
        return Fragment(exc.reason)
    return Fragment()

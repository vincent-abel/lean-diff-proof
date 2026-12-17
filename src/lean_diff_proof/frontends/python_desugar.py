"""
Desugaring of the Python frontend: rewrites more of the language into the core subset that
`python_api._compile_stmts`, `python_check.stmts_json` and `python_fragment` read.

Trusted Computing Base: this file is part of the frontend, which is not verified. Each rewrite is
therefore an identity of CPython on well-typed inputs (an `int` parameter holds an `int`, never a
`bool`), small enough to be read, and tested differentially against CPython in
`tests/test_python_desugar.py`. A construct that matches no rewrite is either left for the core
compiler, which rejects it, or rejected here with the reason. The rewrites, in order:

  1. Parameters with literal default values: the default is filled in at each call between module
     functions, and keyword arguments are put in parameter order. A default is evaluated once, when
     `def` runs; a literal has no effect and always gives the same value.
  2. `for x in range(a[, b[, c]])` with integer literal bounds and at most `MAX_UNROLL` iterations,
     without `break`, `continue` or `else`: unrolled to `x = k` followed by a copy of the body, for
     each value `k` of the range. Python binds `x` the same way; an empty range binds nothing.
  3. `a, b = e1, e2` and `q, r = divmod(e, k)`: the values are computed first into fresh temporaries
     (when a target is read by a value), then assigned left to right. `x = y = e` becomes `x = e`
     then `y = x`.
  4. Builtins and operators, when the name is not shadowed: `abs(e)` and `int(e)` of an `int`,
     `bool(e)` of a `bool`, an `int` or a `str`, `min`/`max` of three or more arguments (nested, as
     CPython keeps the first extreme), `e ** k` and `pow(e, k)` with a literal exponent
     `0 <= k <= MAX_POW` (a product), `e << k` (`e * 2**k`), `e >> k` (`e // 2**k`) and
     `e & (2**k - 1)` (`e % 2**k`) on an `int` with a literal `k`, operators on literals folded,
     `x in (a, b)` on `int` or `str` values (`x == a or x == b`), and `isinstance(e, C)` with
     builtin classes `C`, on an expression `e` of a known type that cannot fail (a constant, `bool`
     being a subclass of `int`).
  5. `True and e` is `e`, `False or e` is `e` (and the other identities of `and`/`or` with a
     constant), `not True` is `False`, `if True:` / `if False:` keep only the branch that runs, and
     `assert True` is dropped (`assert` on anything else is refused).
  6. `if c: A else: B` followed by `R`, when `A` or `B` can end without `return`, becomes
     `if c: A; R else: B; R` (copies of `R`); the core compiler reads only branches that return.

The static type of an expression (`_type`) is known only for literals, typed parameters and locals
whose every assignment has the same known type (checked as a fixed point), and operators on them.
An endpoint receives arguments of the annotated types (the verification ranges over typed inputs), but
a helper may be called with others: when a rewrite of a function relied on types, each call of it
must pass arguments whose static types are the annotations of its parameters, or it is refused.
"""

from __future__ import annotations

import ast
import copy
import itertools
from collections.abc import Callable
from dataclasses import dataclass, field

# Iterations of one unrolled `for` loop.
MAX_UNROLL = 64
# Syntax tree nodes and statements of a desugared function body (the compilers recurse on statements).
MAX_NODES = 6_000
MAX_STATEMENTS = 400
# Exponent of `**` on a non-literal base.
MAX_POW = 8
# Bits of a folded integer literal, and shift of a non-literal operand.
MAX_LITERAL_BITS = 1_024
MAX_SHIFT = 64
_BITWISE = (ast.LShift, ast.RShift, ast.BitAnd, ast.BitOr, ast.BitXor)

# Builtins that this module rewrites away; the frontend refuses any other use of them.
DESUGARED_BUILTINS = ("abs", "int", "bool", "pow", "isinstance", "divmod", "range", "min", "max")
# Builtin classes `isinstance` may test, with the classes of the `int`, `bool` and `str` values.
_CLASSES = ("int", "bool", "str", "float", "complex", "list", "tuple", "dict", "set", "frozenset", "bytes", "object")
_MRO = {"int": {"int", "object"}, "bool": {"bool", "int", "object"}, "str": {"str", "object"}}
_PRIMITIVE = ("int", "bool", "str")

# One line each, for `docs/coverage.md`.
DESCRIPTIONS = (
    "parameters with literal default values, and keyword arguments in calls of module functions;",
    f"`for x in range(...)` with integer literal bounds, at most {MAX_UNROLL} iterations, no `break`, "
    "`continue` or `else` (unrolled);",
    "`a, b = e1, e2`, `q, r = divmod(e, k)` and `x = y = e`;",
    "`abs` and `int` of an `int`, `bool` of a `bool`, `int` or `str`, `min` and `max` of three or more "
    "arguments;",
    f"`e ** k` and `pow(e, k)` with a literal exponent `0 <= k <= {MAX_POW}` (a product), folded when "
    "both are literals;",
    "`e << k`, `e >> k`, `e & (2**k - 1)` on an `int` with a literal `k`, and `x in (a, b, ...)` on "
    "`int` or `str` values;",
    "`isinstance(e, C)` with builtin classes on an expression of a known type (a constant), and "
    "`and`, `or`, `not`, `if`, `assert` on a constant;",
    "`if` branches that do not return: the statements after the `if` are copied into both branches.",
)


class _Unsupported(ValueError):
    """Raised here; `python_api` turns it into `UnsupportedPythonError`."""


@dataclass
class Signature:
    """The positional parameters of a module function and their literal default values."""

    params: list[str]
    defaults: dict[str, ast.expr] = field(default_factory=dict)
    # A default value that is not a literal, refused when the function or a call needs it.
    bad_default: str | None = None
    # The annotations of the parameters (None when not `int`, `bool` or `str`).
    param_types: list[str | None] = field(default_factory=list)
    # The type of every value returned, once the function is desugared and each `return` checked,
    # provided each argument has the type of its parameter.
    returns: str | None = None
    # Whether a rewrite of the body relied on the types of the parameters: each call must then pass
    # arguments of these types.
    relies_on_types: bool = False


def _int_node(value: int) -> ast.expr:
    """An integer literal, negated as Python writes it."""
    if value < 0:
        return ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=-value))
    return ast.Constant(value=value)


def _is_literal(expr: ast.expr) -> bool:
    if isinstance(expr, ast.Constant) and type(expr.value) in (int, bool, str):
        return True
    return (
        isinstance(expr, ast.UnaryOp)
        and isinstance(expr.op, ast.USub)
        and isinstance(expr.operand, ast.Constant)
        and type(expr.operand.value) is int
    )


def signature(fn: ast.FunctionDef) -> Signature:
    """The signature of `fn`; other parameter kinds are left to `python_api._check_plain_parameters`."""
    params = [a.arg for a in fn.args.args]
    annotations = [a.annotation.id if isinstance(a.annotation, ast.Name) and a.annotation.id in _PRIMITIVE else None
                   for a in fn.args.args]  # fmt: skip
    sig = Signature(params, param_types=annotations)
    for name, value in zip(params[len(params) - len(fn.args.defaults):], fn.args.defaults):
        if _is_literal(value):
            sig.defaults[name] = value
        elif sig.bad_default is None:
            sig.bad_default = name
    return sig


def const_int(expr: ast.expr) -> int | None:
    """The value of an integer expression built from literals with `+ - * // % **`, or None."""
    if isinstance(expr, ast.Constant):
        return expr.value if type(expr.value) is int else None
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, (ast.USub, ast.UAdd)):
        v = const_int(expr.operand)
        return None if v is None else (-v if isinstance(expr.op, ast.USub) else v)
    if isinstance(expr, ast.BinOp):
        a, b = const_int(expr.left), const_int(expr.right)
        if a is None or b is None:
            return None
        if isinstance(expr.op, ast.Add):
            return a + b
        if isinstance(expr.op, ast.Sub):
            return a - b
        if isinstance(expr.op, ast.Mult):
            return a * b if (a.bit_length() + b.bit_length()) <= MAX_LITERAL_BITS else None
        if isinstance(expr.op, (ast.FloorDiv, ast.Mod)) and b != 0:
            return a // b if isinstance(expr.op, ast.FloorDiv) else a % b
        if isinstance(expr.op, ast.Pow) and 0 <= b and a.bit_length() * b <= MAX_LITERAL_BITS:
            return a**b
        if isinstance(expr.op, (ast.LShift, ast.RShift)) and 0 <= b <= MAX_LITERAL_BITS:
            return a << b if isinstance(expr.op, ast.LShift) else a >> b
        if isinstance(expr.op, (ast.BitAnd, ast.BitOr, ast.BitXor)):
            return a & b if isinstance(expr.op, ast.BitAnd) else (a | b if isinstance(expr.op, ast.BitOr) else a ^ b)
    return None


def _falls_through(stmts: list[ast.stmt]) -> bool:
    """Whether control can reach the end of `stmts` (statements other than `if` and `return` fall through)."""
    for stmt in stmts:
        if isinstance(stmt, ast.Return):
            return False
        if isinstance(stmt, ast.If) and not (_falls_through(stmt.body) or _falls_through(stmt.orelse)):
            return False
    return True


def _single_assign(stmts: list[ast.stmt]) -> str | None:
    """The variable of `x = e` alone: the if-join that the core compiler reads without copying what follows."""
    if len(stmts) == 1 and isinstance(stmts[0], ast.Assign) and len(stmts[0].targets) == 1:
        target = stmts[0].targets[0]
        return target.id if isinstance(target, ast.Name) else None
    return None


def _count(nodes: list[ast.stmt]) -> int:
    return sum(1 for stmt in nodes for _ in ast.walk(stmt))


def _statements(nodes: list[ast.stmt]) -> int:
    return sum(1 for stmt in nodes for n in ast.walk(stmt) if isinstance(n, ast.stmt))


class _Desugar:
    """The rewrites of one function. `shadowed` holds the module names that hide builtins."""

    def __init__(self, fn: ast.FunctionDef, signatures: dict[str, Signature], shadowed: set[str]) -> None:
        self.fn = fn
        self.signatures = signatures
        self.params = {a.arg: a.annotation.id for a in fn.args.args
                       if isinstance(a.annotation, ast.Name) and a.annotation.id in _PRIMITIVE}  # fmt: skip
        stored = {n.id for n in ast.walk(fn) if isinstance(n, ast.Name) and not isinstance(n.ctx, ast.Load)}
        self.shadowed = shadowed | stored | {a.arg for a in fn.args.args}
        self.taken = {n.id for n in ast.walk(fn) if isinstance(n, ast.Name)} | shadowed | self.fn_args()
        self.counter = itertools.count()
        self.types: dict[str, str] = {}
        self.relies_on_types = False

    def typed(self, e: ast.expr) -> str | None:
        """The static type of `e`, for a rewrite that relies on it (and so on the types of the parameters)."""
        self.relies_on_types = True
        return self._type(e, self.types)

    @staticmethod
    def call_args(node: ast.Call, sig: Signature) -> list[ast.expr] | None:
        """The arguments of a call of a module function, in parameter order and defaults filled in, or None."""
        if any(isinstance(a, ast.Starred) for a in node.args) or len(node.args) > len(sig.params):
            return None
        given: dict[str, ast.expr] = dict(zip(sig.params, node.args))
        for kw in node.keywords:
            if kw.arg is None or kw.arg not in sig.params or kw.arg in given:
                return None
            given[kw.arg] = kw.value
        if any(p not in given and p not in sig.defaults for p in sig.params):
            return None
        return [given[p] if p in given else copy.deepcopy(sig.defaults[p]) for p in sig.params]

    def fresh(self) -> str:
        """A variable name that the module does not use."""
        while (name := f"ldp_tmp{next(self.counter)}") in self.taken:
            pass
        return name

    def builtin(self, func: ast.expr, name: str) -> bool:
        return isinstance(func, ast.Name) and func.id == name and name not in self.shadowed

    def fail(self, node: ast.AST, reason: str) -> _Unsupported:
        line = getattr(node, "lineno", None)
        where = f" (line {line})" if line is not None else ""
        return _Unsupported(f"{reason} in {self.fn.name}{where}")

    # 2. Loops ---------------------------------------------------------------------------------

    def unroll(self, stmts: list[ast.stmt]) -> list[ast.stmt]:
        out: list[ast.stmt] = []
        for stmt in stmts:
            if isinstance(stmt, ast.If):
                stmt.body, stmt.orelse = self.unroll(stmt.body), self.unroll(stmt.orelse)
                out.append(stmt)
            elif isinstance(stmt, ast.For):
                out += self.unroll_for(stmt)
            else:
                out.append(stmt)
        return out

    def unroll_for(self, loop: ast.For) -> list[ast.stmt]:
        def refuse(why: str) -> _Unsupported:
            return _Unsupported(f"Unsupported statement: For ({why}) in {self.fn.name} (line {loop.lineno})")

        if loop.orelse:
            raise refuse("`for ... else` is not supported")
        if not isinstance(loop.target, ast.Name):
            raise refuse("the loop variable must be a single name")
        if any(isinstance(n, (ast.Break, ast.Continue)) for s in loop.body for n in ast.walk(s)):
            raise refuse("`break` and `continue` are not supported")
        it = loop.iter
        if not (isinstance(it, ast.Call) and self.builtin(it.func, "range")) or it.keywords:
            raise refuse("only `range(...)` with integer literal bounds is unrolled")
        bounds = [const_int(a) for a in it.args]
        if not 1 <= len(bounds) <= 3 or any(b is None for b in bounds) or (len(bounds) == 3 and bounds[2] == 0):
            raise refuse("the bounds of `range` must be integer literals")
        values = range(*bounds)  # type: ignore[arg-type]
        try:
            count = len(values)
        except OverflowError:
            count = MAX_UNROLL + 1
        if count > MAX_UNROLL:
            raise refuse(f"more than {MAX_UNROLL} iterations")
        body = self.unroll(loop.body)
        if len(values) * _count(body) > MAX_NODES:
            raise refuse("the unrolled loop is too large")
        var = loop.target.id
        # When the body never assigns the loop variable, it holds `k` throughout the iteration.
        constant = not any(isinstance(n, ast.Name) and n.id == var and not isinstance(n.ctx, ast.Load)
                           for s in body for n in ast.walk(s))  # fmt: skip
        out: list[ast.stmt] = []
        for k in values:
            target = ast.Name(id=var, ctx=ast.Store())
            out.append(ast.copy_location(ast.Assign(targets=[target], value=_int_node(k)), loop))
            iteration = copy.deepcopy(body)
            if constant:
                iteration = [_Substitute(var, k).visit(s) for s in iteration]
            out += iteration
        return out

    # 3. Assignments ---------------------------------------------------------------------------

    def split(self, stmts: list[ast.stmt]) -> list[ast.stmt]:
        out: list[ast.stmt] = []
        for stmt in stmts:
            if isinstance(stmt, ast.If):
                stmt.body, stmt.orelse = self.split(stmt.body), self.split(stmt.orelse)
                out.append(stmt)
            elif isinstance(stmt, ast.Assign):
                out += [ast.copy_location(s, stmt) for s in self.split_assign(stmt)]
            else:
                out.append(stmt)
        return out

    def split_assign(self, stmt: ast.Assign) -> list[ast.stmt]:
        targets = stmt.targets
        if len(targets) > 1:
            if not all(isinstance(t, ast.Name) for t in targets):
                return [stmt]
            first = targets[0].id  # type: ignore[attr-defined]
            return [ast.Assign(targets=[targets[0]], value=stmt.value)] + [
                ast.Assign(targets=[t], value=ast.Name(id=first, ctx=ast.Load())) for t in targets[1:]
            ]
        target = targets[0]
        if not isinstance(target, ast.Tuple):
            return [stmt]
        names = [t.id for t in target.elts if isinstance(t, ast.Name)]
        if len(names) != len(target.elts) or len(set(names)) != len(names):
            raise self.fail(stmt, "Only simple single-variable assignments are supported: tuple targets must be distinct names")
        value = stmt.value
        if isinstance(value, ast.Tuple) and not any(isinstance(e, ast.Starred) for e in value.elts):
            values = list(value.elts)
        elif (
            isinstance(value, ast.Call)
            and self.builtin(value.func, "divmod")
            and len(value.args) == 2
            and not value.keywords
            and not any(isinstance(a, ast.Starred) for a in value.args)
        ):
            num, den = value.args
            values = [ast.BinOp(left=num, op=ast.FloorDiv(), right=den),
                      ast.BinOp(left=copy.deepcopy(num), op=ast.Mod(), right=copy.deepcopy(den))]  # fmt: skip
        else:
            raise self.fail(stmt, "Only simple single-variable assignments are supported: a tuple target needs a tuple or `divmod` value")
        if len(values) != len(names):
            raise self.fail(stmt, "Only simple single-variable assignments are supported: tuple lengths differ")
        read = {n.id for v in values for n in ast.walk(v) if isinstance(n, ast.Name)}
        if not read & set(names):
            return [ast.Assign(targets=[ast.Name(id=x, ctx=ast.Store())], value=v) for x, v in zip(names, values)]
        temps = [self.fresh() for _ in names]
        return [ast.Assign(targets=[ast.Name(id=t, ctx=ast.Store())], value=v) for t, v in zip(temps, values)] + [
            ast.Assign(targets=[ast.Name(id=x, ctx=ast.Store())], value=ast.Name(id=t, ctx=ast.Load()))
            for x, t in zip(names, temps)
        ]

    # Static types -----------------------------------------------------------------------------

    def infer_types(self, body: list[ast.stmt]) -> None:
        """Types of the variables: every assignment of a typed variable has its type (greatest fixed point)."""
        # The values stored in each name; None for a binding of another kind (unknown value).
        stores: dict[str, list[ast.expr | None]] = {}
        simple: set[int] = set()
        for stmt in body:
            for n in ast.walk(stmt):
                if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name):
                    stores.setdefault(n.targets[0].id, []).append(n.value)
                    simple.add(id(n.targets[0]))
                elif isinstance(n, ast.AnnAssign) and isinstance(n.target, ast.Name):
                    if n.value is not None:
                        stores.setdefault(n.target.id, []).append(n.value)
                    simple.add(id(n.target))
        for stmt in body:
            for n in ast.walk(stmt):
                if isinstance(n, ast.Name) and not isinstance(n.ctx, ast.Load) and id(n) not in simple:
                    stores.setdefault(n.id, []).append(None)
        types = dict(self.params)
        for _ in range(len(stores) + 1):
            for name, values in stores.items():
                if name not in types and name not in self.fn_args():
                    found = next((t for v in values if v is not None and (t := self._type(v, types))), None)
                    if found:
                        types[name] = found
        changed = True
        while changed:
            changed = False
            for name in list(types):
                values = stores.get(name, [])
                if any(v is None or self._type(v, types) != types[name] for v in values):
                    del types[name]
                    changed = True
        self.types = types

    def fn_args(self) -> set[str]:
        return {a.arg for a in self.fn.args.args}

    def _type(self, e: ast.expr, env: dict[str, str]) -> str | None:
        """The Python type of every value of `e` when the variables have the types of `env`, or None."""
        if isinstance(e, ast.Constant):
            return {bool: "bool", int: "int", str: "str"}.get(type(e.value))
        if isinstance(e, ast.Name):
            return env.get(e.id)
        if isinstance(e, ast.UnaryOp):
            if isinstance(e.op, ast.Not):
                return "bool"
            return "int" if isinstance(e.op, ast.USub) and self._type(e.operand, env) == "int" else None
        if isinstance(e, ast.BinOp):
            left, right = self._type(e.left, env), self._type(e.right, env)
            if isinstance(e.op, ast.Pow):
                k = const_int(e.right)
                return "int" if left == "int" and k is not None and k >= 0 else None
            arith = (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod, *_BITWISE)
            return "int" if isinstance(e.op, arith) and left == right == "int" else None
        if isinstance(e, ast.Compare):
            return "bool"
        if isinstance(e, (ast.BoolOp, ast.IfExp)):
            parts = e.values if isinstance(e, ast.BoolOp) else [e.body, e.orelse]
            kinds = {self._type(v, env) for v in parts}
            return kinds.pop() if len(kinds) == 1 else None
        if isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and e.func.id in self.signatures:
            sig = self.signatures[e.func.id]
            args = self.call_args(e, sig)
            if args is None or [self._type(a, env) for a in args] != sig.param_types:
                return None
            return sig.returns
        if isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and not e.keywords:
            args = [self._type(a, env) for a in e.args]
            name = e.func.id
            if name in self.shadowed:
                return None
            if name in ("abs", "int") and args == ["int"]:
                return "int"
            if name == "int" and args == ["bool"]:
                return "int"
            if name in ("bool", "isinstance"):
                return "bool"
            if name in ("min", "max") and len(args) >= 2 and len(set(args)) == 1:
                return args[0]
            if name == "pow" and len(e.args) == 2:
                k = const_int(e.args[1])
                return "int" if args[0] == "int" and k is not None and k >= 0 else None
        return None

    # 1 and 4. Calls and operators -------------------------------------------------------------

    def rewrite(self, body: list[ast.stmt]) -> list[ast.stmt]:
        outer = self

        class Rewriter(ast.NodeTransformer):
            def visit_Call(self, node: ast.Call) -> ast.expr:
                self.generic_visit(node)
                return outer.call(node)

            def visit_BinOp(self, node: ast.BinOp) -> ast.expr:
                self.generic_visit(node)
                if isinstance(node.op, ast.Pow):
                    return outer.power(node, node.left, node.right)
                if isinstance(node.op, _BITWISE):
                    return outer.bitwise(node)
                return node

            def visit_Compare(self, node: ast.Compare) -> ast.expr:
                self.generic_visit(node)
                return outer.membership(node)

        rewriter = Rewriter()
        return [rewriter.visit(stmt) for stmt in body]

    def call(self, node: ast.Call) -> ast.expr:
        func = node.func
        if not isinstance(func, ast.Name):
            return node
        name = func.id
        if name in self.signatures:
            return self.module_call(node, self.signatures[name])
        if name in self.shadowed or name not in DESUGARED_BUILTINS:
            return node
        if node.keywords or any(isinstance(a, ast.Starred) for a in node.args):
            raise self.fail(node, f"Keyword or unpacked arguments are not supported in call to {name}")
        args = node.args
        types = [self._type(a, self.types) for a in args]
        self.relies_on_types |= name not in ("min", "max")
        replacement: ast.expr | None = None
        if name == "abs" and types == ["int"]:
            x = args[0]
            test = ast.Compare(left=x, ops=[ast.GtE()], comparators=[ast.Constant(value=0)])
            replacement = ast.IfExp(test=test, body=copy.deepcopy(x), orelse=ast.UnaryOp(op=ast.USub(), operand=copy.deepcopy(x)))
        elif name == "int" and types == ["int"]:
            replacement = args[0]
        elif name == "int" and types == ["bool"]:
            replacement = ast.IfExp(test=args[0], body=ast.Constant(value=1), orelse=ast.Constant(value=0))
        elif name == "bool" and types == ["bool"]:
            replacement = args[0]
        elif name == "bool" and types in (["int"], ["str"]):
            zero = ast.Constant(value=0 if types == ["int"] else "")
            replacement = ast.Compare(left=args[0], ops=[ast.NotEq()], comparators=[zero])
        elif name in ("min", "max") and len(args) >= 3:
            replacement = args[0]
            for arg in args[1:]:
                replacement = ast.Call(func=ast.Name(id=name, ctx=ast.Load()), args=[replacement, arg], keywords=[])
        elif name in ("min", "max"):
            return node
        elif name == "pow" and len(args) == 2:
            replacement = self.power(node, args[0], args[1])
        elif name == "isinstance" and len(args) == 2:
            replacement = self.isinstance_call(node, args[0], args[1])
        if replacement is None:
            shown = ", ".join(t or "?" for t in types)
            raise self.fail(node, f"Unsupported function call: {name}({shown}) is not modeled")
        return ast.copy_location(replacement, node)

    def module_call(self, node: ast.Call, sig: Signature) -> ast.expr:
        name = node.func.id  # type: ignore[attr-defined]
        call = self.resolve_call(node, sig)
        if sig.relies_on_types:
            for arg, ty, p in zip(call.args, sig.param_types, sig.params):
                if self.typed(arg) != ty:
                    raise self.fail(node, f"Unsupported function call: {name} relies on the type of `{p}`, "
                                          f"and the argument is not statically a {ty}")  # fmt: skip
        return call

    def resolve_call(self, node: ast.Call, sig: Signature) -> ast.Call:
        name = node.func.id  # type: ignore[attr-defined]
        if not node.keywords and len(node.args) == len(sig.params):
            return node
        if any(isinstance(a, ast.Starred) for a in node.args) or any(k.arg is None for k in node.keywords):
            raise self.fail(node, f"Unpacked arguments are not supported in call to {name}")
        if len(node.args) > len(sig.params):
            raise self.fail(node, f"Call to {name} has {len(node.args)} positional arguments for {len(sig.params)} parameters")
        given: dict[str, ast.expr] = dict(zip(sig.params, node.args))
        for kw in node.keywords:
            if kw.arg not in sig.params or kw.arg in given:
                raise self.fail(node, f"Unknown or repeated keyword argument `{kw.arg}` in call to {name}")
            given[kw.arg] = kw.value
        args: list[ast.expr] = []
        for p in sig.params:
            if p in given:
                args.append(given[p])
            elif p in sig.defaults and sig.bad_default is None:
                args.append(copy.deepcopy(sig.defaults[p]))
            else:
                raise self.fail(node, f"Missing argument `{p}` in call to {name}")
        return ast.copy_location(ast.Call(func=node.func, args=args, keywords=[]), node)

    def bitwise(self, node: ast.BinOp) -> ast.expr:
        """`e << k`, `e >> k` and `e & (2**k - 1)` on an `int`, with a literal `k`, or literal operands."""
        value = const_int(node)
        if value is not None:
            return ast.copy_location(_int_node(value), node)
        op = type(node.op).__name__
        right = const_int(node.right)
        left_literal = const_int(node.left)
        base = node.left
        if isinstance(node.op, ast.BitAnd) and right is None and left_literal is not None:
            base, right = node.right, left_literal
        if right is None or self.typed(base) != "int":
            raise self.fail(node, f"Unsupported binary op: {op} needs an int and an integer literal")
        if isinstance(node.op, (ast.LShift, ast.RShift)) and 0 <= right <= MAX_SHIFT:
            arith = ast.Mult() if isinstance(node.op, ast.LShift) else ast.FloorDiv()
            return ast.copy_location(ast.BinOp(left=base, op=arith, right=_int_node(2**right)), node)
        if isinstance(node.op, ast.BitAnd) and right >= 0 and (right + 1) & right == 0:
            # x & (2**k - 1) is x mod 2**k, negative x included (two's complement of unbounded width).
            return ast.copy_location(ast.BinOp(left=base, op=ast.Mod(), right=_int_node(right + 1)), node)
        raise self.fail(node, f"Unsupported binary op: {op} with this literal is not modeled")

    def membership(self, node: ast.Compare) -> ast.expr:
        """`x in (a, b)` is `x == a or x == b` for `int` or `str` values; `not in` is its negation."""
        if not any(isinstance(op, (ast.In, ast.NotIn)) for op in node.ops):
            return node
        container = node.comparators[0]
        if len(node.ops) != 1 or not isinstance(container, (ast.Tuple, ast.List, ast.Set)) or not container.elts:
            raise self.fail(node, "Unsupported comparison: In needs a literal tuple, list or set")
        x = node.left
        ty = self.typed(x)
        if ty not in ("int", "str") or any(self.typed(e) != ty or isinstance(e, ast.Starred) for e in container.elts):
            raise self.fail(node, "Unsupported comparison: In needs elements of the type, int or str, of the value")
        tests: list[ast.expr] = [ast.Compare(left=copy.deepcopy(x), ops=[ast.Eq()], comparators=[e]) for e in container.elts]
        result: ast.expr = tests[0] if len(tests) == 1 else ast.BoolOp(op=ast.Or(), values=tests)
        if isinstance(node.ops[0], ast.NotIn):
            result = ast.UnaryOp(op=ast.Not(), operand=result)
        return ast.copy_location(result, node)

    def power(self, node: ast.expr, base: ast.expr, exponent: ast.expr) -> ast.expr:
        k = const_int(exponent)
        if k is None or k < 0:
            raise self.fail(node, "Unsupported binary op: Pow needs a non-negative integer literal exponent")
        value = const_int(ast.BinOp(left=base, op=ast.Pow(), right=exponent))
        if value is not None:
            return ast.copy_location(_int_node(value), node)
        if self.typed(base) != "int":
            raise self.fail(node, "Unsupported binary op: Pow of a value that is not statically an int")
        if k > MAX_POW:
            raise self.fail(node, f"Unsupported binary op: Pow with an exponent above {MAX_POW}")
        if k == 0:
            return ast.copy_location(ast.Constant(value=1), node)
        product: ast.expr = base
        for _ in range(k - 1):
            product = ast.BinOp(left=product, op=ast.Mult(), right=copy.deepcopy(base))
        return ast.copy_location(product, node)

    def isinstance_call(self, node: ast.expr, value: ast.expr, classes: ast.expr) -> ast.expr:
        ty = self.typed(value)
        if ty is None or not self.total(value):
            raise self.fail(node, "Unsupported function call: isinstance needs an expression of a known type that cannot fail")
        names = classes.elts if isinstance(classes, ast.Tuple) else [classes]
        if not all(isinstance(c, ast.Name) and c.id in _CLASSES and c.id not in self.shadowed for c in names):
            raise self.fail(node, "Unsupported function call: isinstance needs builtin classes")
        return ast.Constant(value=any(c.id in _MRO[ty] for c in names))  # type: ignore[attr-defined]

    def total(self, e: ast.expr) -> bool:
        """Whether evaluating `e` cannot raise: it reads only parameters, which are always bound, and is well typed."""
        if isinstance(e, ast.Constant):
            return type(e.value) in (int, bool, str)
        if isinstance(e, ast.Name):
            return e.id in self.fn_args() and e.id in self.types
        if isinstance(e, ast.UnaryOp) and isinstance(e.op, (ast.Not, ast.USub)):
            return self.total(e.operand) and (isinstance(e.op, ast.Not) or self.typed(e.operand) == "int")
        if isinstance(e, ast.BinOp) and isinstance(e.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)):
            if isinstance(e.op, (ast.FloorDiv, ast.Mod)) and not const_int(e.right):
                return False
            return self.typed(e) == "int" and self.total(e.left) and self.total(e.right)
        if isinstance(e, ast.Compare):
            operands = [e.left, *e.comparators]
            types = [self.typed(o) for o in operands]
            for op, a, b in zip(e.ops, types, types[1:]):
                ordered = isinstance(op, (ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.Eq, ast.NotEq))
                if not (ordered and a == b and a in _PRIMITIVE and (a != "bool" or isinstance(op, (ast.Eq, ast.NotEq)))):
                    return False
            return all(self.total(o) for o in operands)
        if isinstance(e, (ast.BoolOp, ast.IfExp)):
            parts = e.values if isinstance(e, ast.BoolOp) else [e.test, e.body, e.orelse]
            return all(self.total(v) for v in parts)
        return False

    # 5. Constants -----------------------------------------------------------------------------

    def fold(self, body: list[ast.stmt]) -> list[ast.stmt]:
        class Folder(ast.NodeTransformer):
            def visit_UnaryOp(self, node: ast.UnaryOp) -> ast.expr:
                self.generic_visit(node)
                c = _bool_constant(node.operand)
                return ast.copy_location(ast.Constant(value=not c), node) if isinstance(node.op, ast.Not) and c is not None else node

            def visit_BoolOp(self, node: ast.BoolOp) -> ast.expr:
                self.generic_visit(node)
                neutral = isinstance(node.op, ast.And)  # True in `and`, False in `or`
                kept: list[ast.expr] = []
                for i, v in enumerate(node.values):
                    c = _bool_constant(v)
                    if c is neutral and i < len(node.values) - 1:
                        continue  # `True and e` is `e`
                    kept.append(v)
                    if c is not None and c is not neutral:
                        break  # `False and e` is `False`; what follows is never evaluated
                if len(kept) == 1:
                    return kept[0]
                node.values = kept
                return node

            def visit_IfExp(self, node: ast.IfExp) -> ast.expr:
                self.generic_visit(node)
                c = _bool_constant(node.test)
                return node if c is None else (node.body if c else node.orelse)

        folder = Folder()
        return self.prune([folder.visit(stmt) for stmt in body])

    def prune(self, stmts: list[ast.stmt]) -> list[ast.stmt]:
        out: list[ast.stmt] = []
        for stmt in stmts:
            if isinstance(stmt, ast.Assert) and _bool_constant(stmt.test) is True:
                continue  # `assert True, msg` does nothing; `msg` is not evaluated
            if isinstance(stmt, ast.If):
                c = _bool_constant(stmt.test)
                if c is not None:
                    out += self.prune(stmt.body if c else stmt.orelse)
                    continue
                stmt.body, stmt.orelse = self.prune(stmt.body), self.prune(stmt.orelse)
                if not stmt.body and not stmt.orelse:
                    raise self.fail(stmt, "Unsupported statement: If with two empty branches")
                if not stmt.body:  # `if c: <nothing> else: B` is `if not c: B`
                    stmt.test, stmt.body, stmt.orelse = ast.UnaryOp(op=ast.Not(), operand=stmt.test), stmt.orelse, []
            out.append(stmt)
        return out

    # 6. Branches that fall through ------------------------------------------------------------

    def push_tails(self, stmts: list[ast.stmt], budget: list[int]) -> list[ast.stmt]:
        for i, stmt in enumerate(stmts):
            if not isinstance(stmt, ast.If):
                continue
            rest = stmts[i + 1:]
            then_var = _single_assign(stmt.body)
            core_join = then_var is not None and (not stmt.orelse or _single_assign(stmt.orelse) == then_var)
            then_falls = _falls_through(stmt.body)
            else_falls = _falls_through(stmt.orelse)
            if rest and (then_falls or (stmt.orelse and else_falls)) and not core_join:
                budget[0] -= _count(rest)
                if budget[0] < 0:
                    raise self.fail(stmt, "Unsupported statement: If (the function is too large once the branches are joined)")
                copied = copy.deepcopy(rest)
                stmt.body = self.push_tails(stmt.body + (rest if then_falls else []), budget)
                stmt.orelse = self.push_tails(stmt.orelse + (copied if else_falls else []), budget)
                return stmts[:i] + [stmt]
            stmt.body = self.push_tails(stmt.body, budget)
            stmt.orelse = self.push_tails(stmt.orelse, budget)
        return stmts

    def run(self) -> ast.FunctionDef:
        fn = self.fn
        body = self.unroll(fn.body)
        body = self.split(body)
        self.infer_types(body)
        body = self.rewrite(body)
        body = self.fold(body)
        if _statements(body) > MAX_STATEMENTS:
            raise self.fail(fn, f"Unsupported statement: the desugared body has more than {MAX_STATEMENTS} statements")
        body = self.push_tails(body, [MAX_NODES])
        if _count(body) > MAX_NODES or _statements(body) > MAX_STATEMENTS:
            raise self.fail(fn, f"Unsupported statement: the desugared body is too large ({MAX_NODES} nodes, "
                                f"{MAX_STATEMENTS} statements at most)")  # fmt: skip
        fn.body = body
        fn.args.defaults = []
        # Callees come first (no recursion): a call has the type that every `return` of the callee has.
        returned = {self._type(n.value, self.types) if n.value else None
                    for stmt in body for n in ast.walk(stmt) if isinstance(n, ast.Return)}  # fmt: skip
        annotated = fn.returns.id if isinstance(fn.returns, ast.Name) else None
        if fn.name in self.signatures:
            self.signatures[fn.name].relies_on_types = self.relies_on_types
            if returned == {annotated} and annotated in _PRIMITIVE:
                self.signatures[fn.name].returns = annotated
        return ast.fix_missing_locations(fn)


class _Substitute(ast.NodeTransformer):
    """Replace each read of a variable by an integer literal."""

    def __init__(self, var: str, value: int) -> None:
        self.var, self.value = var, value

    def visit_Name(self, node: ast.Name) -> ast.expr:
        if node.id == self.var and isinstance(node.ctx, ast.Load):
            return ast.copy_location(_int_node(self.value), node)
        return node


def _bool_constant(e: ast.expr) -> bool | None:
    return e.value if isinstance(e, ast.Constant) and type(e.value) is bool else None


def desugar_function(
    fn: ast.FunctionDef,
    signatures: dict[str, Signature],
    shadowed: set[str],
    error: Callable[[str], Exception],
) -> ast.FunctionDef:
    """
    A desugared copy of `fn`, in the core subset where the rewrites apply. `signatures` gives the
    module functions, `shadowed` the module names that hide builtins; `error` builds the exception.
    """
    sig = signatures.get(fn.name) or signature(fn)
    if sig.bad_default is not None:
        raise error(f"Unsupported signature of {fn.name}: the default value of `{sig.bad_default}` is not a literal")
    try:
        return _Desugar(copy.deepcopy(fn), signatures, shadowed).run()
    except _Unsupported as exc:
        raise error(str(exc)) from None

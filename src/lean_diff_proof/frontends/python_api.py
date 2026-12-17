"""
Frontend 1: Pure Typed Python API Subset -> Human YAML Spec + Lean 4 Proofs.

Trusted Computing Base (TCB):
  This compiler is deterministic (AST-based, no LLM). It only accepts a pure,
  terminating subset of Python (no loops, no recursion, no mutation, no
  arbitrary I/O) and rejects unsupported constructs explicitly.
  Every module function is compiled from its own body, whatever its name, after
  the semantics-preserving rewrites of `python_desugar.py` (default parameters,
  keyword arguments, `for` over a literal `range`, tuple assignments, a few
  builtins on `int`). The only builtins left in the core subset are `min` and
  `max` with two positional arguments.
  `//` and `%` need a non-zero integer literal divisor: Python raises on a zero
  divisor, whereas Lean's total division returns a value.
  Each function and each verdict is classified against the decidable fragment F
  (`python_fragment.py`); the classification changes neither verdicts nor proofs.
"""

from __future__ import annotations

import ast
import itertools
import math
import operator
import random
import tempfile
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from functools import partial
from pathlib import Path
from types import CodeType
from typing import Any

import yaml

from lean_diff_proof.frontends import python_desugar
from lean_diff_proof.frontends.python_fragment import (
    Fragment,
    expression_in_complete_fragment,
    in_complete_fragment,
)
from lean_diff_proof.runner import VerificationReport, run_lean_verification

ENDPOINT_DECORATOR = "api_endpoint"
MODELED_BUILTINS = ("min", "max")
# Upper bound on the concrete inputs tried by one witness search.
MAX_PROBES = 20_000


class UnsupportedPythonError(ValueError):
    """Raised when input Python code falls outside the verified pure subset."""


@dataclass
class PyParam:
    name: str
    py_type: str   # "int", "bool", "str"

    def lean_type(self) -> str:
        return {"int": "Int", "bool": "Bool", "str": "String"}[self.py_type]


@dataclass
class PyFunction:
    name: str
    params: list[PyParam]
    return_type: str
    is_endpoint: bool
    lean_body: str
    inferred_bounds: tuple[int, int] | None = None
    ast_node: ast.FunctionDef | None = None
    # Membership in the decidable fragment F, all parameters unknown: "complete" or "outside: <reason>"
    fragment: str = "complete"

    def lean_return_type(self) -> str:
        return {"int": "Int", "bool": "Bool", "str": "String"}[self.return_type]


@dataclass
class PyModuleIR:
    functions: list[PyFunction] = field(default_factory=list)

    def endpoints(self) -> list[PyFunction]:
        return [f for f in self.functions if f.is_endpoint]

    def by_name(self, name: str) -> PyFunction | None:
        for f in self.functions:
            if f.name == name:
                return f
        return None


def _parse_type_annotation(ann: ast.expr | None, context: str) -> str:
    if ann is None:
        raise UnsupportedPythonError(f"Missing type annotation in {context}")
    if isinstance(ann, ast.Name) and ann.id in ("int", "bool", "str"):
        return ann.id
    raise UnsupportedPythonError(f"Unsupported type annotation in {context}: {ast.dump(ann)}")


def _is_api_endpoint(node: ast.FunctionDef) -> bool:
    """Tell whether `node` is an endpoint; any decorator but bare `@api_endpoint` is rejected."""
    for dec in node.decorator_list:
        if not (isinstance(dec, ast.Name) and dec.id == ENDPOINT_DECORATOR):
            raise UnsupportedPythonError(f"Unsupported decorator on {node.name}: {ast.unparse(dec)}")
    return bool(node.decorator_list)


def _check_plain_parameters(node: ast.FunctionDef, literal_defaults: bool = False) -> None:
    """
    Reject every parameter kind other than plain positional ones without default, or with a literal
    default when `literal_defaults` is set (`python_desugar` fills the defaults in at each call).
    """
    a = node.args
    for present, label in (
        (a.vararg, "*args"),
        (a.kwarg, "**kwargs"),
        (a.kwonlyargs, "keyword-only parameters"),
        (a.posonlyargs, "positional-only parameters"),
        (a.defaults and not literal_defaults, "default parameter values"),
    ):
        if present:
            raise UnsupportedPythonError(f"Unsupported signature of {node.name}: {label}")
    bad = python_desugar.signature(node).bad_default
    if bad is not None:
        raise UnsupportedPythonError(
            f"Unsupported signature of {node.name}: the default value of `{bad}` is not an int, bool or str literal"
        )


def _check_identity_decorator(node: ast.FunctionDef) -> None:
    """Accept a module-level `api_endpoint` only if it returns its argument unchanged."""
    _check_plain_parameters(node)
    body = node.body
    if not (
        not node.decorator_list
        and len(node.args.args) == 1
        and len(body) == 1
        and isinstance(body[0], ast.Return)
        and isinstance(body[0].value, ast.Name)
        and body[0].value.id == node.args.args[0].arg
    ):
        raise UnsupportedPythonError(f"`{ENDPOINT_DECORATOR}` must be the identity decorator")


def _imported_names(node: ast.Import | ast.ImportFrom) -> set[str]:
    """Return the names bound by an allowed import; reject every other import."""
    if isinstance(node, ast.ImportFrom) and node.level == 0:
        names = {alias.asname or alias.name for alias in node.names}
        if node.module == "__future__" and all(a.name == "annotations" for a in node.names):
            return names
        if node.module == "typing" and "*" not in names:
            return names
    raise UnsupportedPythonError(f"Unsupported import: {ast.unparse(node)}")


def _check_local_names(node: ast.FunctionDef, reserved: set[str]) -> None:
    """Reject parameters and local variables that shadow a callable name."""
    local_names = {arg.arg for arg in node.args.args} | {
        n.id for n in ast.walk(node) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
    }
    clash = sorted(local_names & reserved)
    if clash:
        raise UnsupportedPythonError(f"Local name in {node.name} shadows a function: {clash[0]}")


def _dependency_order(func_nodes: list[ast.FunctionDef]) -> list[ast.FunctionDef]:
    """Sort functions callees first (stable on source order); reject recursive call graphs."""
    by_name = {fn.name: fn for fn in func_nodes}
    ordered: list[ast.FunctionDef] = []
    done: set[str] = set()
    active: list[str] = []

    def visit(fn: ast.FunctionDef) -> None:
        if fn.name in done:
            return
        if fn.name in active:
            cycle = " -> ".join(active[active.index(fn.name):] + [fn.name])
            raise UnsupportedPythonError(f"Recursive call graph is not supported: {cycle}")
        active.append(fn.name)
        for n in ast.walk(fn):
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in by_name:
                visit(by_name[n.func.id])
        active.pop()
        done.add(fn.name)
        ordered.append(fn)

    for fn in func_nodes:
        visit(fn)
    return ordered


def _lean_string(value: str) -> str:
    """Render a Python string as a Lean string literal."""
    escaped = value.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\r", "\\r")
    return f'"{escaped}"'


def _check_divisor(expr: ast.BinOp) -> None:
    """Accept only a non-zero integer literal, possibly negated, as the divisor of `//` or `%`."""
    if not _int_literal(expr.right):
        raise UnsupportedPythonError(
            f"Division by a possibly-zero value is not modeled: `{ast.unparse(expr)}` "
            f"(the divisor must be a non-zero integer literal)"
        )


def _compile_expr(
    expr: ast.expr,
    helper_names: set[str],
    prop_mode: bool = False,
    bool_vars: set[str] | None = None,
) -> str:
    """Compile a pure Python expression AST into a Lean 4 expression."""
    bvars = bool_vars or set()
    if isinstance(expr, ast.Constant):
        if isinstance(expr.value, bool):
            if prop_mode:
                return "True" if expr.value else "False"
            return "true" if expr.value else "false"
        if isinstance(expr.value, int):
            return f"({expr.value} : Int)" if expr.value < 0 else str(expr.value)
        if isinstance(expr.value, str):
            return _lean_string(expr.value)
        raise UnsupportedPythonError(f"Unsupported constant: {expr.value!r}")

    if isinstance(expr, ast.Name):
        if expr.id in helper_names:
            raise UnsupportedPythonError(f"Function used as a value: {expr.id}")
        if prop_mode and expr.id in bvars:
            return f"({expr.id} = true)"
        return expr.id

    if isinstance(expr, ast.UnaryOp):
        operand = _compile_expr(expr.operand, helper_names, prop_mode=prop_mode, bool_vars=bvars)
        if isinstance(expr.op, ast.USub):
            return f"(-{operand})"
        if isinstance(expr.op, ast.Not):
            return f"(¬ {operand})" if prop_mode else f"(!{operand})"
        raise UnsupportedPythonError(f"Unsupported unary op: {type(expr.op).__name__}")

    if isinstance(expr, ast.BinOp):
        if isinstance(expr.op, (ast.FloorDiv, ast.Mod)):
            _check_divisor(expr)
        left = _compile_expr(expr.left, helper_names, prop_mode=False, bool_vars=bvars)
        right = _compile_expr(expr.right, helper_names, prop_mode=False, bool_vars=bvars)
        if isinstance(expr.op, ast.FloorDiv):
            return f"(Int.fdiv {left} {right})"
        if isinstance(expr.op, ast.Mod):
            return f"(Int.fmod {left} {right})"
        op_map = {
            ast.Add: "+",
            ast.Sub: "-",
            ast.Mult: "*",
        }
        op_sym = op_map.get(type(expr.op))
        if not op_sym:
            raise UnsupportedPythonError(f"Unsupported binary op: {type(expr.op).__name__}")
        return f"({left} {op_sym} {right})"

    if isinstance(expr, ast.BoolOp):
        parts = [_compile_expr(v, helper_names, prop_mode=prop_mode, bool_vars=bvars) for v in expr.values]
        if isinstance(expr.op, ast.And):
            sep = " ∧ " if prop_mode else " && "
        elif isinstance(expr.op, ast.Or):
            sep = " ∨ " if prop_mode else " || "
        else:
            raise UnsupportedPythonError(f"Unsupported bool op: {type(expr.op).__name__}")
        return "(" + sep.join(parts) + ")"

    if isinstance(expr, ast.Compare):
        if len(expr.ops) == 0:
            raise UnsupportedPythonError("Empty comparison")
        cmp_map_prop = {
            ast.Lt: "<",
            ast.LtE: "≤",
            ast.Gt: ">",
            ast.GtE: "≥",
            ast.Eq: "=",
            ast.NotEq: "≠",
        }
        cmp_map_bool = {
            ast.Lt: "<",
            ast.LtE: "≤",
            ast.Gt: ">",
            ast.GtE: "≥",
            ast.Eq: "==",
            ast.NotEq: "!=",
        }
        cmap = cmp_map_prop if prop_mode else cmp_map_bool
        operands = [expr.left] + list(expr.comparators)
        clauses = []
        for i, op in enumerate(expr.ops):
            sym = cmap.get(type(op))
            if not sym:
                raise UnsupportedPythonError(f"Unsupported comparison: {type(op).__name__}")
            lhs = _compile_expr(operands[i], helper_names, prop_mode=False, bool_vars=bvars)
            rhs = _compile_expr(operands[i + 1], helper_names, prop_mode=False, bool_vars=bvars)
            if not prop_mode and sym in ("<", "≤", ">", "≥"):
                clauses.append(f"(decide ({lhs} {sym} {rhs}))")
            else:
                clauses.append(f"({lhs} {sym} {rhs})")
        if len(clauses) == 1:
            return clauses[0]
        sep = " ∧ " if prop_mode else " && "
        return "(" + sep.join(clauses) + ")"

    if isinstance(expr, ast.IfExp):
        cond = _compile_expr(expr.test, helper_names, prop_mode=True, bool_vars=bvars)
        t_br = _compile_expr(expr.body, helper_names, prop_mode=False, bool_vars=bvars)
        f_br = _compile_expr(expr.orelse, helper_names, prop_mode=False, bool_vars=bvars)
        return f"(if {cond} then {t_br} else {f_br})"

    if isinstance(expr, ast.Call):
        if not isinstance(expr.func, ast.Name):
            raise UnsupportedPythonError(f"Only direct function calls are supported: {ast.dump(expr.func)}")
        fname = expr.func.id
        if expr.keywords:
            raise UnsupportedPythonError(f"Keyword arguments are not supported in call to {fname}")
        args = [_compile_expr(a, helper_names, prop_mode=False, bool_vars=bvars) for a in expr.args]
        if fname in MODELED_BUILTINS and len(args) == 2:
            return f"({fname} {args[0]} {args[1]})"
        if fname in helper_names:
            arg_str = " ".join(args)
            return f"({fname} {arg_str})" if arg_str else fname
        raise UnsupportedPythonError(f"Unsupported function call: {fname}")

    raise UnsupportedPythonError(f"Unsupported expression: {type(expr).__name__}")


def _extract_single_assign(stmts: list[ast.stmt]) -> tuple[str, ast.expr] | None:
    """Detect if a branch consists of a single `x = expr` assignment (SSA if-join)."""
    if len(stmts) == 1 and isinstance(stmts[0], ast.Assign):
        if len(stmts[0].targets) == 1 and isinstance(stmts[0].targets[0], ast.Name):
            return stmts[0].targets[0].id, stmts[0].value
    return None


def _compile_stmts(
    stmts: list[ast.stmt],
    helper_names: set[str],
    indent: int = 2,
    bool_vars: set[str] | None = None,
) -> str:
    """Compile a list of pure Python statements (including SSA if-reassignment) into Lean 4."""
    if not stmts:
        raise UnsupportedPythonError("Function branch ends without a return statement")
    bvars = bool_vars or set()
    pad = " " * indent
    first = stmts[0]
    rest = stmts[1:]

    if isinstance(first, ast.Expr) and isinstance(first.value, ast.Constant) and isinstance(first.value.value, str):
        return _compile_stmts(rest, helper_names, indent, bvars)

    if isinstance(first, ast.Return):
        if first.value is None:
            raise UnsupportedPythonError("Bare return without value is not supported")
        return f"{pad}{_compile_expr(first.value, helper_names, prop_mode=False, bool_vars=bvars)}"

    if isinstance(first, ast.Assign):
        if len(first.targets) != 1 or not isinstance(first.targets[0], ast.Name):
            raise UnsupportedPythonError("Only simple single-variable assignments are supported")
        var = first.targets[0].id
        val = _compile_expr(first.value, helper_names, prop_mode=False, bool_vars=bvars)
        body = _compile_stmts(rest, helper_names, indent, bvars)
        return f"{pad}let {var} := {val}\n{body}"

    if isinstance(first, ast.AnnAssign):
        if not isinstance(first.target, ast.Name) or first.value is None:
            raise UnsupportedPythonError("Unsupported annotated assignment")
        var = first.target.id
        next_bvars = set(bvars)
        if isinstance(first.annotation, ast.Name) and first.annotation.id == "bool":
            next_bvars.add(var)
        val = _compile_expr(first.value, helper_names, prop_mode=False, bool_vars=bvars)
        body = _compile_stmts(rest, helper_names, indent, next_bvars)
        return f"{pad}let {var} := {val}\n{body}"

    if isinstance(first, ast.If):
        cond = _compile_expr(first.test, helper_names, prop_mode=True, bool_vars=bvars)
        # Support sequential SSA-style reassignment: `if c: x = a else: x = b; <rest>`
        then_asgn = _extract_single_assign(first.body)
        else_asgn = _extract_single_assign(first.orelse) if first.orelse else None
        if rest and then_asgn is not None and else_asgn is not None and then_asgn[0] == else_asgn[0]:
            var = then_asgn[0]
            t_val = _compile_expr(then_asgn[1], helper_names, prop_mode=False, bool_vars=bvars)
            e_val = _compile_expr(else_asgn[1], helper_names, prop_mode=False, bool_vars=bvars)
            tail = _compile_stmts(rest, helper_names, indent, bvars)
            return f"{pad}let {var} := if {cond} then {t_val} else {e_val}\n{tail}"
        if rest and then_asgn is not None and not first.orelse:
            # `if c: x = a; <rest>` (falls back to existing `x`)
            var = then_asgn[0]
            t_val = _compile_expr(then_asgn[1], helper_names, prop_mode=False, bool_vars=bvars)
            tail = _compile_stmts(rest, helper_names, indent, bvars)
            return f"{pad}let {var} := if {cond} then {t_val} else {var}\n{tail}"

        then_branch = _compile_stmts(first.body, helper_names, indent + 2, bvars)
        if first.orelse:
            else_branch = _compile_stmts(first.orelse, helper_names, indent + 2, bvars)
        elif rest:
            else_branch = _compile_stmts(rest, helper_names, indent + 2, bvars)
        else:
            raise UnsupportedPythonError("`if` statement without `else` or fallthrough return")
        return f"{pad}if {cond} then\n{then_branch}\n{pad}else\n{else_branch}"

    raise UnsupportedPythonError(f"Unsupported statement: {type(first).__name__}")


def _is_clamp(node: ast.FunctionDef) -> bool:
    """Recognize `return max(lo, min(x, hi))` over the parameters `(x, lo, hi)`, by structure."""
    if len(node.args.args) != 3 or len(node.body) != 1 or not isinstance(node.body[0], ast.Return):
        return False
    x, lo, hi = (arg.arg for arg in node.args.args)
    value = node.body[0].value
    return value is not None and ast.unparse(value) == f"max({lo}, min({x}, {hi}))"


def _int_literal(expr: ast.expr) -> int | None:
    """Return the value of an integer literal, possibly negated, or None for anything else."""
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub):
        value = _int_literal(expr.operand) if isinstance(expr.operand, ast.Constant) else None
        return None if value is None else -value
    return expr.value if isinstance(expr, ast.Constant) and type(expr.value) is int else None


def _reachable_returns(stmts: list[ast.stmt]) -> tuple[list[ast.Return], bool]:
    """List the `return` statements reachable in `stmts`, and tell whether control can run past the end."""
    returns: list[ast.Return] = []
    for stmt in stmts:
        if isinstance(stmt, ast.Return):
            return returns + [stmt], False
        if isinstance(stmt, ast.If):
            then_returns, then_falls = _reachable_returns(stmt.body)
            else_returns, else_falls = _reachable_returns(stmt.orelse)
            returns += then_returns + else_returns
            if not (then_falls or else_falls):
                return returns, False
    return returns, True


def _infer_static_bounds(node: ast.FunctionDef, clamp_names: set[str]) -> tuple[int, int] | None:
    """
    Syntactic output range for the human-readable spec, or None when it is not known.
    Every reachable `return` must call a clamp helper with integer literal bounds `lo <= hi`.
    """
    returns, _ = _reachable_returns(node.body)
    bounds: list[tuple[int, int]] = []
    for ret in returns:
        call = ret.value
        if not (
            isinstance(call, ast.Call)
            and isinstance(call.func, ast.Name)
            and call.func.id in clamp_names
            and len(call.args) == 3
        ):
            return None
        lo, hi = _int_literal(call.args[1]), _int_literal(call.args[2])
        if lo is None or hi is None or lo > hi:
            return None
        bounds.append((lo, hi))
    if not bounds:
        return None
    return min(lo for lo, _ in bounds), max(hi for _, hi in bounds)


class _DesugarAugAssign(ast.NodeTransformer):
    """Rewrite `x op= e` on a simple variable into `x = x op e` for arithmetic operators."""

    _OPS = (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)

    def visit_AugAssign(self, node: ast.AugAssign) -> ast.stmt:
        self.generic_visit(node)
        if isinstance(node.target, ast.Name) and isinstance(node.op, self._OPS):
            load = ast.copy_location(ast.Name(id=node.target.id, ctx=ast.Load()), node.target)
            store = ast.copy_location(ast.Name(id=node.target.id, ctx=ast.Store()), node.target)
            value = ast.copy_location(ast.BinOp(left=load, op=node.op, right=node.value), node)
            return ast.fix_missing_locations(ast.copy_location(ast.Assign(targets=[store], value=value), node))
        return node


def parse_python_module(source_path: Path) -> PyModuleIR:
    """Parse a Python source file in the verified pure subset into PyModuleIR."""
    src = source_path.read_text(encoding="utf-8")
    tree = _DesugarAugAssign().visit(ast.parse(src, filename=str(source_path)))

    func_nodes: list[ast.FunctionDef] = []
    helper_names: set[str] = set()
    imported: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            if node.name == ENDPOINT_DECORATOR:
                _check_identity_decorator(node)
                continue
            if node.name in MODELED_BUILTINS:
                raise UnsupportedPythonError(f"Module function shadows the builtin `{node.name}`")
            if node.name in helper_names:
                raise UnsupportedPythonError(f"Function defined more than once: {node.name}")
            helper_names.add(node.name)
            func_nodes.append(node)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            imported |= _imported_names(node)
        elif isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant):
            continue
        else:
            raise UnsupportedPythonError(f"Unsupported top-level statement: {type(node).__name__}")

    reserved = helper_names | set(MODELED_BUILTINS)
    clash = sorted(imported & (reserved | {ENDPOINT_DECORATOR}))
    if clash:
        raise UnsupportedPythonError(f"Import shadows a function: {clash[0]}")

    clamp_names = {fn.name for fn in func_nodes if _is_clamp(fn)}
    ir = PyModuleIR()
    ordered = _dependency_order(func_nodes)
    signatures = {fn.name: python_desugar.signature(fn) for fn in func_nodes}
    for fn in ordered:
        _check_plain_parameters(fn, literal_defaults=True)
        _check_local_names(fn, reserved)
        params = [
            PyParam(name=arg.arg, py_type=_parse_type_annotation(arg.annotation, f"{fn.name}.{arg.arg}"))
            for arg in fn.args.args
        ]
        bool_vars = {p.name for p in params if p.py_type == "bool"}
        ret_type = _parse_type_annotation(fn.returns, f"{fn.name} return")
        fn = python_desugar.desugar_function(fn, signatures, helper_names | imported, UnsupportedPythonError)
        lean_body = _compile_stmts(fn.body, helper_names, indent=2, bool_vars=bool_vars)
        ir.functions.append(
            PyFunction(
                name=fn.name,
                params=params,
                return_type=ret_type,
                is_endpoint=_is_api_endpoint(fn),
                lean_body=lean_body,
                inferred_bounds=_infer_static_bounds(fn, clamp_names),
                ast_node=fn,
            )
        )
    nodes = _ast_nodes(ir)
    for f in ir.functions:
        f.fragment = str(in_complete_fragment(nodes, f.name))
    return ir


def _ast_nodes(ir: PyModuleIR) -> dict[str, ast.FunctionDef]:
    return {f.name: f.ast_node for f in ir.functions if f.ast_node is not None}


def diff_fragment(v1_path: Path, v2_path: Path, intent_path: Path) -> Fragment:
    """
    Classify a verification against the decidable fragment F: every endpoint that an obligation
    reads, in V1 and V2, and the intent expressions. Returns the first construct outside F, if any.
    """
    ir1, ir2 = parse_python_module(v1_path), parse_python_module(v2_path)
    intent = yaml.safe_load(intent_path.read_text(encoding="utf-8")) or {}
    changed: dict[str, Any] = intent.get("changed_endpoints") or {}
    names = list(changed) + [fn.name for fn in ir1.endpoints() if fn.name not in changed]
    for ir, path in ((ir1, v1_path), (ir2, v2_path)):
        nodes = _ast_nodes(ir)
        for name in names:
            if name in nodes and not (fragment := in_complete_fragment(nodes, name)).complete:
                return fragment.located(path.name)
    for ep_name, cfg in changed.items():
        fn2 = ir2.by_name(ep_name)
        if fn2 is None or not isinstance(cfg, dict):
            continue
        param_types = {p.name: p.py_type for p in fn2.params}
        for key in ("valid_input", "unchanged_when", "delta_output"):
            text = cfg.get(key)
            if not isinstance(text, str):
                continue
            expr = ast.parse(text.strip(), mode="eval").body
            if not (fragment := expression_in_complete_fragment(expr, param_types)).complete:
                return fragment.located(f"`{key}` of {ep_name}")
    return Fragment()


def extract_human_spec(source_path: Path) -> dict[str, Any]:
    """Generate a developer-readable YAML API specification from Python code."""
    ir = parse_python_module(source_path)
    endpoints_spec: dict[str, Any] = {}
    for fn in ir.endpoints():
        entry: dict[str, Any] = {
            "inputs": {p.name: p.py_type for p in fn.params},
            "output": {"type": fn.return_type},
        }
        if fn.inferred_bounds is not None:
            entry["output"]["range"] = [fn.inferred_bounds[0], fn.inferred_bounds[1]]
        entry["fragment"] = fn.fragment
        endpoints_spec[fn.name] = entry
    return {
        "domain": "python_api",
        "source": source_path.name,
        "endpoints": endpoints_spec,
    }


def _emit_lean_namespace(ns: str, ir: PyModuleIR) -> str:
    lines = [f"namespace {ns}", ""]
    for fn in ir.functions:
        params_str = " ".join(f"({p.name} : {p.lean_type()})" for p in fn.params)
        lines.append(f"def {fn.name} {params_str} : {fn.lean_return_type()} :=")
        lines.append(fn.lean_body)
        lines.append("")
    lines.append(f"end {ns}")
    return "\n".join(lines)


def _compile_intent_expr(key: str, text: Any, fn: PyFunction, prop_mode: bool) -> str:
    """Compile the intent expression under `key`, which may only use the parameters of `fn`, `min` and `max`."""
    if not isinstance(text, str):
        raise ValueError(f"Intent key `{key}` of {fn.name} must be a string, got {text!r}")
    expr = ast.parse(text, filename=f"`{key}` of {fn.name}", mode="eval").body
    allowed = {p.name for p in fn.params} | set(MODELED_BUILTINS)
    called = [n.func for n in ast.walk(expr) if isinstance(n, ast.Call)]
    for func in called:
        if not (isinstance(func, ast.Name) and func.id in MODELED_BUILTINS):
            raise UnsupportedPythonError(
                f"Unsupported function call in `{key}` of {fn.name}: {ast.unparse(func)} "
                f"(only min and max are allowed)"
            )
    called_ids = {id(func) for func in called}
    for n in ast.walk(expr):
        if isinstance(n, ast.Name) and id(n) not in called_ids and n.id not in allowed:
            raise UnsupportedPythonError(f"Unknown name in `{key}` of {fn.name}: {n.id}")
    bool_vars = {p.name for p in fn.params if p.py_type == "bool"}
    return _compile_expr(expr, set(), prop_mode=prop_mode, bool_vars=bool_vars)


def _eval_intent(expr: str | CodeType, env: dict[str, Any]) -> Any:
    """Evaluate an intent expression on concrete inputs (untrusted probing only)."""
    return eval(expr,{"__builtins__": {"min": min, "max": max}}, env)


def _load_pure_module(path: Path) -> dict[str, Any]:
    """Execute a verified pure Python module in an isolated namespace for witness probing."""
    ns: dict[str, Any] = {
        "__builtins__": {
            "min": min, "max": max, "abs": abs, "int": int, "bool": bool, "str": str, "pow": pow,
            "divmod": divmod, "range": range, "isinstance": isinstance, "float": float, "complex": complex,
            "list": list, "tuple": tuple, "dict": dict, "set": set, "frozenset": frozenset, "bytes": bytes,
            "object": object,
        },
    }  # fmt: skip
    # The namespace has no `__import__`. The allowed imports only serve annotations, which this
    # file's own `from __future__ import annotations` (inherited by `compile`) leaves unevaluated.
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    tree.body = [n for n in tree.body if not isinstance(n, (ast.Import, ast.ImportFrom))]
    exec(compile(tree, str(path), "exec"), ns)
    return ns


def _reachable_functions(ir: PyModuleIR, name: str) -> dict[str, PyFunction]:
    """Return the function `name` and every helper it reaches, by name."""
    found: dict[str, PyFunction] = {}
    pending = [name]
    while pending:
        fn = ir.by_name(pending.pop())
        if fn is None or fn.name in found or fn.ast_node is None:
            continue
        found[fn.name] = fn
        pending += [n.func.id for n in ast.walk(fn.ast_node) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)]
    return found


def _probe_inputs(params: list[PyParam], nodes: list[ast.AST]) -> Iterator[tuple[Any, ...]]:
    """
    Yield concrete inputs built from the literals of `nodes` and their neighbours (untrusted probing only).
    The order and the content are deterministic; a large input grid is sampled.
    """
    ints = [0, 1, 2, -1]
    strings = [""]
    for node in nodes:
        docstrings = {id(n.value) for n in ast.walk(node) if isinstance(n, ast.Expr)}
        for n in ast.walk(node):
            if not isinstance(n, ast.Constant) or id(n) in docstrings:
                continue
            if type(n.value) is int:
                ints += [n.value + 1, n.value, n.value - 1, -n.value - 1, -n.value, -n.value + 1]
            elif isinstance(n.value, str):
                strings.append(n.value)
    strings.append("other")
    by_type: dict[str, list[Any]] = {
        "int": list(dict.fromkeys(ints)),
        "bool": [False, True],
        "str": list(dict.fromkeys(strings)),
    }
    domains = [by_type[p.py_type] for p in params]
    if math.prod(len(d) for d in domains) <= MAX_PROBES:
        yield from itertools.product(*domains)
        return
    rng = random.Random(0)
    for _ in range(MAX_PROBES):
        yield tuple(rng.choice(d) for d in domains)


def _probe_nodes(irs: list[PyModuleIR], name: str, predicates: list[str]) -> list[ast.AST]:
    """Collect the syntax trees whose literals are worth probing for the endpoint `name`."""
    nodes: list[ast.AST] = [
        fn.ast_node for ir in irs for fn in _reachable_functions(ir, name).values() if fn.ast_node is not None
    ]
    return nodes + [ast.parse(text, mode="eval") for text in predicates]


def _auto_find_witness(
    v1_path: Path,
    v2_path: Path,
    fn2: PyFunction,
    valid_str: str,
    unchanged_str: str,
    bounds: tuple[int, int] | None,
) -> dict[str, Any] | None:
    """
    Heuristic witness search (untrusted — Lean's kernel certifies the final witness!).
    Looks for a valid input in the delta where V1 != V2 and, when `bounds = (old_hi, new_hi)` is
    given, where V2 = new_hi. Returns None when no probed input qualifies.
    """
    ns1 = _load_pure_module(v1_path)
    ns2 = _load_pure_module(v2_path)
    f1 = ns1[fn2.name]
    f2 = ns2[fn2.name]

    irs = [parse_python_module(v1_path), parse_python_module(v2_path)]
    probes = _probe_inputs(fn2.params, _probe_nodes(irs, fn2.name, [valid_str, unchanged_str]))
    if bounds is not None:
        old_hi, new_hi = bounds
        mid = (old_hi + new_hi) // 2
        by_type: dict[str, list[Any]] = {
            "int": list(dict.fromkeys([old_hi + 1, mid, new_hi, 0, 1, 2, old_hi])),
            "bool": [False, True],
            "str": ["", "pro", "admin"],
        }
        grid = itertools.product(*(by_type[p.py_type] for p in fn2.params))
        probes = itertools.chain(itertools.islice(grid, MAX_PROBES), probes)

    valid_code, unchanged_code = (compile(text.strip(), "<intent>", "eval") for text in (valid_str, unchanged_str))
    for combo in probes:
        env = {p.name: val for p, val in zip(fn2.params, combo)}
        try:
            if not _eval_intent(valid_code, env) or _eval_intent(unchanged_code, env):
                continue
            out1 = f1(*combo)
            out2 = f2(*combo)
            if out1 != out2 and (bounds is None or out2 == bounds[1]):
                return env
        except Exception:
            continue
    return None


def generate_lean_proof(
    v1_path: Path,
    v2_path: Path,
    intent_path: Path,
) -> tuple[str, list[tuple[str, str, str]]]:
    """
    Generate a complete Lean 4 file verifying:
      - Stage 1a (Safety)        : V2 respects all target output bounds, and returns exactly
                                   `delta_output` inside the delta when the intent declares it;
                                   V1 respects `changed_from` when the intent declares it
      - Stage 1b (Effectiveness) : one valid input in the delta reaches the new bound and differs from V1
      - Stage 2  (NonRegression) : V1 = V2 on unchanged inputs & all untouched endpoints

    An intent may have no `output_range`: there is then no range claim, and effectiveness only says
    that V1 and V2 differ somewhere in the delta. When both versions have a known static range, the
    key cannot be left out by accident: waiving the claim takes an explicit `output_range: null`.
    """
    ir1 = parse_python_module(v1_path)
    ir2 = parse_python_module(v2_path)
    intent = yaml.safe_load(intent_path.read_text(encoding="utf-8"))

    changed_endpoints: dict[str, Any] = intent.get("changed_endpoints", {})

    lean_parts = [
        "import DiffProve.Core",
        "open DiffProve",
        "",
        "-- Auto-generated by lean-diff-proof (Frontend: python_api)",
        f"-- V1: {v1_path.name}  |  V2: {v2_path.name}",
        "",
        _emit_lean_namespace("V1", ir1),
        "",
        _emit_lean_namespace("V2", ir2),
        "",
    ]

    # Collect unfold lists for simp
    v1_defs = ", ".join(f"V1.{f.name}" for f in ir1.functions)
    v2_defs = ", ".join(f"V2.{f.name}" for f in ir2.functions)
    builtin_defs = ", ".join(MODELED_BUILTINS)
    all_unfolds = ", ".join(x for x in [v1_defs, v2_defs, builtin_defs] if x)

    obligations: list[tuple[str, str, str]] = []

    # 1. Obligations for explicitly changed endpoints (instantiating DiffContract + CertifiedEvolution!)
    for ep_name, cfg in changed_endpoints.items():
        fn1 = ir1.by_name(ep_name)
        fn2 = ir2.by_name(ep_name)
        if fn1 is None or fn2 is None:
            raise ValueError(f"Endpoint '{ep_name}' not found in both V1 and V2")

        unchanged_str = cfg.get("unchanged_when")
        if not unchanged_str:
            raise ValueError(
                f"Missing required `unchanged_when` predicate for `{ep_name}` in {intent_path.name} "
                f"(Stage 2 Non-Regression cannot be silently skipped)"
            )

        params_decl = " ".join(f"({p.name} : {p.lean_type()})" for p in fn2.params)
        args_call = " ".join(p.name for p in fn2.params)
        struct_name = f"{ep_name}_Input"
        contract_name = f"{ep_name}_contract"

        valid_str = cfg.get("valid_input", "True")
        valid_lean = _compile_intent_expr("valid_input", valid_str, fn2, prop_mode=True)
        unchanged_lean = _compile_intent_expr("unchanged_when", unchanged_str, fn2, prop_mode=True)

        if "output_range" not in cfg and fn1.inferred_bounds and fn2.inferred_bounds:
            raise KeyError("output_range")
        output_range = cfg.get("output_range")
        spec_v2 = "True"
        if output_range is not None:
            new_lo, new_hi = output_range
            spec_v2 = f"{new_lo} ≤ out ∧ out ≤ {new_hi}"

        # Emit input structure and concrete DiffProve.DiffContract instance
        fields_decl = "\n".join(f"  {p.name} : {p.lean_type()}" for p in fn2.params)
        destruct_pat = "⟨" + ", ".join(p.name for p in fn2.params) + "⟩"
        lean_parts.append(
            f"structure {struct_name} where\n{fields_decl}\n\n"
            f"def {contract_name} : DiffContract {struct_name} {fn2.lean_return_type()} where\n"
            f"  v1         := fun {destruct_pat} => V1.{ep_name} {args_call}\n"
            f"  v2         := fun {destruct_pat} => V2.{ep_name} {args_call}\n"
            f"  validInput := fun {destruct_pat} => {valid_lean}\n"
            f"  inDelta    := fun {destruct_pat} => ¬ ({unchanged_lean})\n"
            f"  specV2     := fun _ {'out' if output_range is not None else '_'} => {spec_v2}\n"
        )

        # Stage 1a: Safety (new bounds respected on ALL valid inputs)
        thm_safety = f"{ep_name}_safety"
        if output_range is not None:
            obligations.append((
                thm_safety,
                "Stage 1a (Safety)",
                f"`{ep_name}` output always stays within [{new_lo:,}, {new_hi:,}]",
            ))
            lean_parts.append(
                f"theorem {thm_safety} : Safety {contract_name} := by\n"
                f"  intro {destruct_pat} hValid\n"
                f"  simp only [{contract_name}, {all_unfolds}] at hValid ⊢ <;> grind\n"
            )
        else:
            # No range claim: the certificate needs the theorem, but the report must not list it.
            lean_parts.append(f"theorem {thm_safety} : Safety {contract_name} := fun _ _ => trivial\n")

        # Stage 1a, optional: the declared baseline range holds for V1 on every valid input
        if "changed_from" in cfg:
            old_lo, old_hi = cfg["changed_from"]
            thm_baseline = f"{ep_name}_baseline_range"
            obligations.append((
                thm_baseline,
                "Stage 1a (Safety)",
                f"Declared baseline range of V1: `{ep_name}` output stays within [{old_lo:,}, {old_hi:,}]",
            ))
            lean_parts.append(
                f"theorem {thm_baseline} {params_decl} :\n"
                f"    {contract_name}.validInput {destruct_pat} →\n"
                f"    {old_lo} ≤ {contract_name}.v1 {destruct_pat} ∧ {contract_name}.v1 {destruct_pat} ≤ {old_hi} := by\n"
                f"  intro hValid\n"
                f"  simp only [{contract_name}, {all_unfolds}] at hValid ⊢ <;> grind\n"
            )

        # Stage 1a, optional: exact V2 output on every valid input in the delta
        if "delta_output" in cfg:
            output_str = str(cfg["delta_output"]).strip()
            output_lean = _compile_intent_expr("delta_output", output_str, fn2, prop_mode=False)
            thm_exact = f"{ep_name}_delta_exact"
            obligations.append((
                thm_exact,
                "Stage 1a (Safety)",
                f"`{ep_name}` returns exactly `{output_str}` on every valid input in the delta",
            ))
            lean_parts.append(
                f"theorem {thm_exact} {params_decl} :\n"
                f"    {contract_name}.validInput {destruct_pat} → {contract_name}.inDelta {destruct_pat} →\n"
                f"    {contract_name}.v2 {destruct_pat} = ({output_lean} : {fn2.lean_return_type()}) := by\n"
                f"  intro hValid hDelta\n"
                f"  simp only [{contract_name}, {all_unfolds}] at hValid hDelta ⊢ <;> grind\n"
            )

        # Stage 1b: Effectiveness / Tightness (always enforces new_hi on widening, even with explicit witness!)
        thm_witness = f"{ep_name}_effectiveness"
        witness_vals = cfg.get("witness_input")
        if witness_vals is None:
            # `changed_from` is optional; without it, the new range guides the witness search.
            bounds = (cfg.get("changed_from", output_range)[1], new_hi) if output_range is not None else None
            witness_vals = _auto_find_witness(v1_path, v2_path, fn2, valid_str, unchanged_str, bounds)
            if witness_vals is None:
                # Lean's kernel rejects this one if the bound is unreachable or the change is a no-op.
                fallback = {"bool": True, "str": "pro", "int": bounds[1] if bounds else 0}
                witness_vals = {p.name: fallback[p.py_type] for p in fn2.params}
        if output_range is not None:
            claim = f"`{ep_name}` actually reaches new upper bound {new_hi:,} (not a no-op or 32-bit overflow)"
            reaches = f"{contract_name}.v2 x = {new_hi} ∧ "
        else:
            shown = ", ".join(f"{p.name}={witness_vals[p.name]!r}" for p in fn2.params)
            claim = f"`{ep_name}` differs from V1 somewhere in the delta (witness: {ep_name}({shown}))"
            reaches = ""
        obligations.append((thm_witness, "Stage 1b (Effectiveness)", claim))
        w_terms = []
        for p in fn2.params:
            val = witness_vals[p.name]
            if isinstance(val, bool):
                w_terms.append("true" if val else "false")
            elif isinstance(val, str):
                w_terms.append(_lean_string(val))
            else:
                w_terms.append(f"({val} : Int)")
        w_struct = "⟨" + ", ".join(w_terms) + "⟩"
        # Prove the Effectiveness contract obligation, and Tightness with all conditions on one witness
        lean_parts.append(
            f"theorem {thm_witness} :\n"
            f"    Effectiveness {contract_name} ∧\n"
            f"    (∃ x : {struct_name}, {contract_name}.validInput x ∧ {contract_name}.inDelta x ∧\n"
            f"      {reaches}{contract_name}.v1 x ≠ {contract_name}.v2 x) := by\n"
            f"  constructor\n"
            f"  · refine ⟨{w_struct}, ?_⟩\n"
            f"    simp only [{contract_name}, {all_unfolds}] <;> grind\n"
            f"  · refine ⟨{w_struct}, ?_⟩\n"
            f"    simp only [{contract_name}, {all_unfolds}] <;> grind\n"
        )

        # Stage 2: Non-Regression outside delta for the modified endpoint
        thm_nr = f"{ep_name}_non_regression"
        obligations.append((
            thm_nr,
            "Stage 2 (Non-Regression)",
            f"`{ep_name}` strictly unchanged whenever `{unchanged_str}`",
        ))
        lean_parts.append(
            f"theorem {thm_nr} : NonRegression {contract_name} := by\n"
            f"  intro {destruct_pat} hValid hNotDelta\n"
            f"  simp only [{contract_name}, {all_unfolds}] at hValid hNotDelta ⊢\n"
            f"  try rfl\n"
            f"  try grind\n"
        )

        lean_parts.append(
            f"theorem {ep_name}_evolution_certified : CertifiedEvolution {contract_name} :=\n"
            f"  ⟨{thm_safety}, {thm_witness}.1, {thm_nr}⟩\n"
        )

    # 2. Global Non-Regression for ALL untouched endpoints
    for fn1 in ir1.endpoints():
        if fn1.name in changed_endpoints:
            continue
        fn2 = ir2.by_name(fn1.name)
        if fn2 is None:
            raise ValueError(f"Endpoint '{fn1.name}' was removed in V2 without being declared in intent.yaml")
        params_decl = " ".join(f"({p.name} : {p.lean_type()})" for p in fn1.params)
        args_call = " ".join(p.name for p in fn1.params)
        thm_untouched = f"{fn1.name}_untouched_equiv"
        obligations.append((
            thm_untouched,
            "Stage 2 (Non-Regression)",
            f"Untouched endpoint `{fn1.name}` returns the same output in V1 and V2 on every input",
        ))
        lean_parts.append(
            f"theorem {thm_untouched} {params_decl} :\n"
            f"    V1.{fn1.name} {args_call} = V2.{fn1.name} {args_call} := by\n"
            f"  simp only [{all_unfolds}]\n"
            f"  try rfl\n"
            f"  try omega\n"
            f"  try grind\n"
        )

    return "\n".join(lean_parts), obligations


def find_counterexamples(
    v1_path: Path,
    v2_path: Path,
    intent_path: Path,
    failed_theorems: set[str],
) -> dict[str, str]:
    """Synthesize concrete developer-readable counterexamples for failed Python API obligations."""
    if not failed_theorems:
        return {}
    ir1 = parse_python_module(v1_path)
    ir2 = parse_python_module(v2_path)
    intent = yaml.safe_load(intent_path.read_text(encoding="utf-8"))
    ns1 = _load_pure_module(v1_path)
    ns2 = _load_pure_module(v2_path)
    changed_endpoints: dict[str, Any] = intent.get("changed_endpoints", {})
    cex: dict[str, str] = {}

    for ep_name, cfg in changed_endpoints.items():
        fn2 = ir2.by_name(ep_name)
        if fn2 is None:
            continue
        f1, f2 = ns1[ep_name], ns2[ep_name]
        output_range = cfg.get("output_range")
        valid_str = cfg.get("valid_input", "True")
        if "changed_from" in cfg:
            old_lo, old_hi = cfg["changed_from"]

        if output_range is not None:
            new_lo, new_hi = output_range
            hi = cfg.get("changed_from", output_range)[1]
            int_vals = [0, 1, 2, hi, hi + 1, (hi + new_hi) // 2, new_hi, new_hi + 1]
            domains = [
                ([False, True] if p.py_type == "bool" else (["", "pro"] if p.py_type == "str" else int_vals))
                for p in fn2.params
            ]
            probes = partial(itertools.product, *domains)
        else:
            nodes = _probe_nodes([ir1, ir2], ep_name, [valid_str, cfg.get("unchanged_when", "True")])
            probes = partial(_probe_inputs, fn2.params, nodes)

        if f"{ep_name}_effectiveness" in failed_theorems and output_range is None:
            unchanged_str = cfg.get("unchanged_when", "True")
            if _auto_find_witness(v1_path, v2_path, fn2, valid_str, unchanged_str, None) is None:
                cex[f"{ep_name}_effectiveness"] = "found no valid input in the delta on which V1 and V2 differ"
        elif f"{ep_name}_effectiveness" in failed_theorems:
            # Show what V2 actually returns at the target upper bound
            probe = tuple(
                True if p.py_type == "bool" else ("pro" if p.py_type == "str" else (new_hi if i == 0 else 1))
                for i, p in enumerate(fn2.params)
            )
            args_fmt = ", ".join(f"{p.name}={v}" for p, v in zip(fn2.params, probe))
            reason = (
                "no valid input in the delta proved to reach this bound and differ from V1"
                if f2(*probe) == new_hi
                else f"never reaches target upper bound {new_hi:,}"
            )
            cex[f"{ep_name}_effectiveness"] = (
                f"{ep_name}({args_fmt}) -> V1={f1(*probe):,}, V2={f2(*probe):,} ({reason})"
            )

        if f"{ep_name}_baseline_range" in failed_theorems:
            for combo in probes():
                env = {p.name: v for p, v in zip(fn2.params, combo)}
                if _eval_intent(valid_str, env) and not old_lo <= f1(*combo) <= old_hi:
                    args_fmt = ", ".join(f"{p.name}={v}" for p, v in zip(fn2.params, combo))
                    cex[f"{ep_name}_baseline_range"] = (
                        f"{ep_name}({args_fmt}) -> V1={f1(*combo)}, outside [{old_lo}, {old_hi}]"
                    )
                    break

        if f"{ep_name}_delta_exact" in failed_theorems:
            output_str = str(cfg["delta_output"]).strip()
            for combo in probes():
                env = {p.name: v for p, v in zip(fn2.params, combo)}
                if not _eval_intent(valid_str, env) or _eval_intent(cfg["unchanged_when"], env):
                    continue
                expected = _eval_intent(output_str, env)
                if f2(*combo) != expected:
                    args_fmt = ", ".join(f"{p.name}={v}" for p, v in zip(fn2.params, combo))
                    cex[f"{ep_name}_delta_exact"] = (
                        f"{ep_name}({args_fmt}) -> V2={f2(*combo)}, expected {expected} (`{output_str}`)"
                    )
                    break

        if f"{ep_name}_non_regression" in failed_theorems:
            unchanged_str = cfg.get("unchanged_when", "True")
            for combo in probes():
                env = {p.name: v for p, v in zip(fn2.params, combo)}
                if _eval_intent(valid_str, env) and _eval_intent(unchanged_str, env):
                    if f1(*combo) != f2(*combo):
                        args_fmt = ", ".join(f"{p.name}={v}" for p, v in zip(fn2.params, combo))
                        cex[f"{ep_name}_non_regression"] = (
                            f"{ep_name}({args_fmt}) -> V1={f1(*combo)}, V2={f2(*combo)}"
                        )
                        break

    for fn1 in ir1.endpoints():
        thm = f"{fn1.name}_untouched_equiv"
        if thm not in failed_theorems:
            continue
        f1, f2 = ns1[fn1.name], ns2[fn1.name]
        domains = [
            ([False, True] if p.py_type == "bool" else (["", "pro"] if p.py_type == "str" else [0, 1, 2, -1, 10]))
            for p in fn1.params
        ]
        probes = partial(itertools.product, *domains)
        for combo in probes():
            if f1(*combo) != f2(*combo):
                args_fmt = ", ".join(f"{p.name}={v}" for p, v in zip(fn1.params, combo))
                cex[thm] = f"{fn1.name}({args_fmt}) -> V1={f1(*combo)}, V2={f2(*combo)}"
                break
    return cex


# Intent inference. Nothing below is trusted: it only proposes predicates, and Lean checks them.

# Limits beyond which the inference gives up on a precise predicate.
MAX_TREE_NODES = 2_000
MAX_CONJUNCTIONS = 32

_COMPARISONS: dict[type[ast.cmpop], Callable[[Any, Any], bool]] = {
    ast.Lt: operator.lt,
    ast.LtE: operator.le,
    ast.Gt: operator.gt,
    ast.GtE: operator.ge,
    ast.Eq: operator.eq,
    ast.NotEq: operator.ne,
}
_NEGATED: dict[type[ast.cmpop], type[ast.cmpop]] = {
    ast.Lt: ast.GtE,
    ast.LtE: ast.Gt,
    ast.Gt: ast.LtE,
    ast.GtE: ast.Lt,
    ast.Eq: ast.NotEq,
    ast.NotEq: ast.Eq,
}
_SWAPPED: dict[type[ast.cmpop], type[ast.cmpop]] = {
    ast.Lt: ast.Gt,
    ast.LtE: ast.GtE,
    ast.Gt: ast.Lt,
    ast.GtE: ast.LtE,
    ast.Eq: ast.Eq,
    ast.NotEq: ast.NotEq,
}

# A conjunction maps the source text of each atomic condition to its syntax tree; `{}` is true.
# A predicate in disjunctive normal form is a list of conjunctions; `[]` is false.
Conjunction = dict[str, ast.expr]


class InferredIntent(dict[str, Any]):
    """A proposed intent. `notes` holds the remarks for the reviewer, written as YAML comments."""

    def __init__(self, *args: Any) -> None:
        super().__init__(*args)
        self.notes: list[str] = []


class _TooComplex(Exception):
    """Raised when the versions have too many paths to derive a readable predicate."""


@dataclass(frozen=True)
class _Leaf:
    value: ast.expr


@dataclass(frozen=True)
class _Branch:
    test: ast.expr
    then: _Tree
    orelse: _Tree


_Tree = _Leaf | _Branch


def _children(expr: ast.expr) -> list[ast.expr]:
    """Return the operands of an expression of the verified subset, conditional expressions excepted."""
    if isinstance(expr, ast.UnaryOp):
        return [expr.operand]
    if isinstance(expr, ast.BinOp):
        return [expr.left, expr.right]
    if isinstance(expr, ast.BoolOp):
        return expr.values
    if isinstance(expr, ast.Compare):
        return [expr.left, *expr.comparators]
    return expr.args if isinstance(expr, ast.Call) else []


def _rebuild(expr: ast.expr, operands: list[ast.expr]) -> ast.expr:
    """Return `expr` with its operands replaced."""
    if isinstance(expr, ast.UnaryOp):
        return ast.UnaryOp(expr.op, operands[0])
    if isinstance(expr, ast.BinOp):
        return ast.BinOp(operands[0], expr.op, operands[1])
    if isinstance(expr, ast.BoolOp):
        return ast.BoolOp(expr.op, operands)
    if isinstance(expr, ast.Compare):
        return ast.Compare(operands[0], expr.ops, operands[1:])
    return ast.Call(expr.func, operands, []) if isinstance(expr, ast.Call) else expr


def _literal(expr: ast.expr) -> tuple[Any] | None:
    """Return the value of a literal in a 1-tuple, or None for any other expression."""
    value = _int_literal(expr)
    if value is not None:
        return (value,)
    return (expr.value,) if isinstance(expr, ast.Constant) else None


def _negate(atom: ast.expr) -> ast.expr:
    if isinstance(atom, ast.Compare) and len(atom.ops) == 1:
        return ast.Compare(atom.left, [_NEGATED[type(atom.ops[0])]()], atom.comparators)
    if isinstance(atom, ast.UnaryOp) and isinstance(atom.op, ast.Not):
        return atom.operand
    return ast.UnaryOp(ast.Not(), atom)


@dataclass(frozen=True)
class _Fact:
    """An atomic condition `expression op literal`."""

    op: type[ast.cmpop]
    value: Any
    text: str

    def interval(self) -> tuple[float, float]:
        """Inclusive range of the integers that satisfy the fact, infinite on an open side."""
        lo = {ast.Gt: self.value + 1, ast.GtE: self.value, ast.Eq: self.value}.get(self.op, -math.inf)
        hi = {ast.Lt: self.value - 1, ast.LtE: self.value, ast.Eq: self.value}.get(self.op, math.inf)
        return lo, hi


def _facts(conj: Conjunction) -> dict[tuple[str, type], list[_Fact]]:
    """Group the comparisons with a literal by compared expression and literal type."""
    facts: dict[tuple[str, type], list[_Fact]] = {}
    for text, atom in conj.items():
        if isinstance(atom, ast.Compare) and (literal := _literal(atom.comparators[0])):
            key = (ast.unparse(atom.left), type(literal[0]))
            facts.setdefault(key, []).append(_Fact(type(atom.ops[0]), literal[0], text))
    return facts


def _interval(facts: list[_Fact]) -> tuple[float, float]:
    ranges = [f.interval() for f in facts]
    return max((lo for lo, _ in ranges), default=-math.inf), min((hi for _, hi in ranges), default=math.inf)


def _conjoin(a: Conjunction, b: Conjunction) -> Conjunction | None:
    """Conjunction of `a` and `b` without the conditions implied by others, or None if it is contradictory."""
    conj = {**a, **b}
    if any(ast.unparse(_negate(atom)) in conj for atom in conj.values()):
        return None
    redundant: set[str] = set()
    for (_, literal_type), facts in _facts(conj).items():
        equal = next((f for f in facts if f.op is ast.Eq), None)
        if equal is not None:
            if not all(_COMPARISONS[f.op](equal.value, f.value) for f in facts):
                return None
            redundant |= {f.text for f in facts if f is not equal}
        elif literal_type is int:
            lo, hi = _interval(facts)
            if lo > hi or any(f.op is ast.NotEq and f.value == lo == hi for f in facts):
                return None
            tightest = {
                next((f.text for f in facts if f.interval()[0] == lo != -math.inf), None),
                next((f.text for f in facts if f.interval()[1] == hi != math.inf), None),
            }
            for f in facts:
                if f.op is ast.NotEq:
                    implied = not lo <= f.value <= hi
                else:
                    implied = f.text not in tightest
                if implied:
                    redundant.add(f.text)
    return {text: atom for text, atom in conj.items() if text not in redundant}


def _any_of(predicates: list[list[Conjunction]]) -> list[Conjunction]:
    """Disjunction of predicates in disjunctive normal form."""
    merged = [conj for predicate in predicates for conj in predicate]
    return [{}] if {} in merged else merged


def _all_of(predicates: list[list[Conjunction]]) -> list[Conjunction]:
    """Conjunction of predicates in disjunctive normal form."""
    result: list[Conjunction] = [{}]
    for predicate in predicates:
        result = [c for left in result for right in predicate if (c := _conjoin(left, right)) is not None]
        if len(result) > MAX_TREE_NODES:
            raise _TooComplex
    return _any_of([result])


def _comparison(left: ast.expr, op: type[ast.cmpop], right: ast.expr) -> list[Conjunction]:
    """Normalize `left op right`: literal on the right, constants folded, `min` and `max` split."""
    lhs, rhs = _literal(left), _literal(right)
    if lhs and rhs and type(lhs[0]) is type(rhs[0]):
        return [{}] if _COMPARISONS[op](lhs[0], rhs[0]) else []
    if lhs and not rhs:
        return _comparison(right, _SWAPPED[op], left)
    if rhs and isinstance(left, ast.Call) and op not in (ast.Eq, ast.NotEq):
        parts = [_comparison(arg, op, right) for arg in left.args]
        # `min(a, b) > c` needs both comparisons, `max(a, b) > c` only one, and conversely for `<`.
        needs_all = (ast.unparse(left.func) == "min") == (op in (ast.Gt, ast.GtE))
        return _all_of(parts) if needs_all else _any_of(parts)
    atom = ast.Compare(left, [op()], [right])
    return [{ast.unparse(atom): atom}]


def _dnf(expr: ast.expr, positive: bool = True) -> list[Conjunction]:
    """Disjunctive normal form of a condition, or of its negation."""
    if isinstance(expr, ast.Constant) and isinstance(expr.value, bool):
        return [{}] if expr.value == positive else []
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not):
        return _dnf(expr.operand, not positive)
    if isinstance(expr, ast.BoolOp):
        parts = [_dnf(value, positive) for value in expr.values]
        return _all_of(parts) if isinstance(expr.op, ast.And) == positive else _any_of(parts)
    if isinstance(expr, ast.Compare):
        operands = [expr.left, *expr.comparators]
        parts = [
            _comparison(left, type(op) if positive else _NEGATED[type(op)], right)
            for left, op, right in zip(operands, expr.ops, operands[1:])
        ]
        return _all_of(parts) if positive else _any_of(parts)
    atom = expr if positive else _negate(expr)
    return [{ast.unparse(atom): atom}]


def _implies(conj: Conjunction, other: Conjunction) -> bool:
    """Tell whether `conj` visibly implies `other` (incomplete: may miss an implication)."""
    return all(_conjoin(conj, negated) is None for atom in other.values() for negated in _dnf(atom, False))


def _minimize(predicate: list[Conjunction]) -> list[Conjunction]:
    """Drop redundant conjunctions and conditions from a disjunctive normal form."""
    conjs = list({tuple(sorted(conj)): conj for conj in predicate}.values())
    if len(conjs) > MAX_CONJUNCTIONS:
        raise _TooComplex

    def redundant_atom(i: int) -> str | None:
        """Find a condition of `conjs[i]` whose negation leads into another conjunction."""
        others = conjs[:i] + conjs[i + 1:]
        for text, atom in conjs[i].items():
            rest = {t: a for t, a in conjs[i].items() if t != text}
            flipped = [_conjoin(rest, negated) for negated in _dnf(atom, False)]
            if all(c is None or any(_implies(c, other) for other in others) for c in flipped):
                return text
        return None

    changed = True
    while changed:
        changed = False
        for i in reversed(range(len(conjs))):
            if any(_implies(conjs[i], other) for j, other in enumerate(conjs) if j != i):
                del conjs[i]
        for i in range(len(conjs)):
            while (text := redundant_atom(i)) is not None:
                conjs[i] = {t: a for t, a in conjs[i].items() if t != text}
                changed = True
    return conjs


def _negation_text(predicate: list[Conjunction]) -> str:
    """Render the negation of a disjunctive normal form as a Python expression."""
    clauses = [[ast.unparse(_negate(atom)) for atom in conj.values()] for conj in predicate]
    if not all(clauses):
        return "False"
    rendered = [" or ".join(clause) for clause in clauses]
    if len(clauses) > 1:
        rendered = [f"({text})" if len(clause) > 1 else text for text, clause in zip(rendered, clauses)]
    return " and ".join(rendered) or "True"


def _value_range(expr: ast.expr, conj: Conjunction) -> tuple[float, float]:
    """Inclusive range of an integer expression under `conj`, infinite where nothing is known."""
    literal = _int_literal(expr)
    if literal is not None:
        return literal, literal
    if isinstance(expr, ast.Call):
        pick = min if ast.unparse(expr.func) == "min" else max
        ranges = [_value_range(arg, conj) for arg in expr.args]
        return pick(lo for lo, _ in ranges), pick(hi for _, hi in ranges)
    return _interval(_facts(conj).get((ast.unparse(expr), int), []))


def _simplify_value(expr: ast.expr, conj: Conjunction) -> ast.expr:
    """Remove the `min` and `max` calls that `conj` decides."""
    operands = [_simplify_value(child, conj) for child in _children(expr)]
    if isinstance(expr, ast.Call):
        (a_lo, a_hi), (b_lo, b_hi) = (_value_range(operand, conj) for operand in operands)
        a_below, b_below = a_hi <= b_lo, b_hi <= a_lo
        if a_below or b_below:
            return operands[0 if a_below == (ast.unparse(expr.func) == "min") else 1]
    return _rebuild(expr, operands)


def _value_delta(a: ast.expr, b: ast.expr) -> list[Conjunction]:
    """Condition outside which `a` and `b` are equal, true when the syntax gives nothing better."""
    if ast.unparse(a) == ast.unparse(b):
        return []
    operands_a, operands_b = _children(a), _children(b)
    shape_a, shape_b = (
        ast.unparse(_rebuild(expr, [ast.Name("_", ast.Load())] * len(operands)))
        for expr, operands in ((a, operands_a), (b, operands_b))
    )
    if not operands_a or shape_a != shape_b:
        return [{}]
    if isinstance(a, ast.Call):
        split = []
        for operands in (operands_a, operands_b):
            literals = [v for v in map(_int_literal, operands) if v is not None]
            rest = [operand for operand in operands if _int_literal(operand) is None]
            if len(literals) == 1 and len(rest) == 1:
                split.append((literals[0], rest[0]))
        if len(split) == 2:
            # Both calls return the bounded expression unless it passes one of the two bounds.
            (bound_a, expr_a), (bound_b, expr_b) = split
            passes: list[Conjunction] = []
            if bound_a != bound_b:
                is_min = ast.unparse(a.func) == "min"
                bound = ast.Constant(min(bound_a, bound_b) if is_min else max(bound_a, bound_b))
                passes = _comparison(expr_a, ast.Gt if is_min else ast.Lt, bound)
            return _any_of([_value_delta(expr_a, expr_b), passes])
    return _any_of([_value_delta(x, y) for x, y in zip(operands_a, operands_b)])


class _Inliner:
    """Turns a function into a decision tree over its parameters, with helpers and locals inlined."""

    def __init__(self, ir: PyModuleIR) -> None:
        self.ir = ir
        self.budget = MAX_TREE_NODES

    def tree(self, name: str, args: list[ast.expr]) -> _Tree:
        fn = self.ir.by_name(name)
        assert fn is not None and fn.ast_node is not None
        return self._run(fn.ast_node.body, {p.name: arg for p, arg in zip(fn.params, args)})

    def _branch(self, test: ast.expr, then: Callable[[], _Tree], orelse: Callable[[], _Tree]) -> _Tree:
        condition = _dnf(test)
        if not condition:
            return orelse()
        if {} in condition:
            return then()
        self.budget -= 1
        if self.budget < 0:
            raise _TooComplex
        return _Branch(test, then(), orelse())

    def _bind(self, tree: _Tree, use: Callable[[ast.expr], _Tree]) -> _Tree:
        """Replace each leaf of `tree` by the tree that `use` builds from its value."""
        if isinstance(tree, _Leaf):
            return use(tree.value)
        return self._branch(tree.test, lambda: self._bind(tree.then, use), lambda: self._bind(tree.orelse, use))

    def _bind_all(
        self, exprs: list[ast.expr], env: dict[str, ast.expr], use: Callable[[list[ast.expr]], _Tree]
    ) -> _Tree:
        if not exprs:
            return use([])
        return self._bind(
            self._eval(exprs[0], env),
            lambda first: self._bind_all(exprs[1:], env, lambda others: use([first, *others])),
        )

    def _eval(self, expr: ast.expr, env: dict[str, ast.expr]) -> _Tree:
        if isinstance(expr, ast.Name):
            return _Leaf(env.get(expr.id, expr))
        if isinstance(expr, ast.IfExp):
            return self._bind(
                self._eval(expr.test, env),
                lambda test: self._branch(
                    test, lambda: self._eval(expr.body, env), lambda: self._eval(expr.orelse, env)
                ),
            )
        if isinstance(expr, ast.Call):
            name = ast.unparse(expr.func)
            if name not in MODELED_BUILTINS:
                return self._bind_all(expr.args, env, lambda args: self.tree(name, args))
        return self._bind_all(_children(expr), env, lambda operands: _Leaf(_rebuild(expr, operands)))

    def _run(self, stmts: list[ast.stmt], env: dict[str, ast.expr]) -> _Tree:
        """Execute statements accepted by `_compile_stmts`, which guarantees a final `return`."""
        first, rest = stmts[0], stmts[1:]
        if isinstance(first, ast.Return) and first.value is not None:
            return self._eval(first.value, env)
        if isinstance(first, (ast.Assign, ast.AnnAssign)) and first.value is not None:
            target = ast.unparse(first.targets[0] if isinstance(first, ast.Assign) else first.target)
            return self._bind(
                self._eval(first.value, env), lambda value: self._run(rest, {**env, target: value})
            )
        if isinstance(first, ast.If):
            return self._bind(
                self._eval(first.test, env),
                lambda test: self._branch(
                    test, lambda: self._run(first.body + rest, env), lambda: self._run(first.orelse + rest, env)
                ),
            )
        return self._run(rest, env)     # docstring


def _leaf_differences(tree1: _Tree, tree2: _Tree) -> list[tuple[Conjunction, ast.expr, ast.expr]]:
    """List the feasible path conditions under which the two trees end on different expressions."""
    rows: list[tuple[Conjunction, ast.expr, ast.expr]] = []
    budget = MAX_TREE_NODES

    def visit(a: _Tree, b: _Tree, path: Conjunction) -> None:
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise _TooComplex
        if isinstance(a, _Leaf) and isinstance(b, _Leaf):
            if ast.unparse(_simplify_value(a.value, path)) != ast.unparse(_simplify_value(b.value, path)):
                rows.append((path, a.value, b.value))
            return
        branch = a if isinstance(a, _Branch) else b
        assert isinstance(branch, _Branch)
        test = ast.unparse(branch.test)
        for positive in (True, False):
            # A tree that does not start with the same test is kept whole on both sides of it.
            next_a, next_b = (
                (t.then if positive else t.orelse) if isinstance(t, _Branch) and ast.unparse(t.test) == test else t
                for t in (a, b)
            )
            for condition in _dnf(branch.test, positive):
                if (extended := _conjoin(path, condition)) is not None:
                    visit(next_a, next_b, extended)

    visit(tree1, tree2, {})
    return rows


@dataclass(frozen=True)
class _Candidate:
    unchanged_when: str
    delta_output: str | None = None
    note: str = ""


def _candidate(delta: list[tuple[Conjunction, ast.expr]], note: str) -> _Candidate:
    """Build a candidate from the conditions of the delta, each with the V2 expression returned there."""
    unchanged = _negation_text(_minimize([conj for conj, _ in delta]))
    for outputs in (
        {ast.unparse(_simplify_value(value, conj)) for conj, value in delta},
        {ast.unparse(value) for _, value in delta},
    ):
        if len(outputs) == 1:
            return _Candidate(unchanged, outputs.pop(), note)
    return _Candidate(unchanged, None, note)


def _candidates(ir1: PyModuleIR, ir2: PyModuleIR, fn2: PyFunction) -> list[_Candidate]:
    """List the predicates to try for a changed endpoint, from the most precise to `False`."""
    last_note = "fallback: `unchanged_when` is False, so the whole input space may change"
    args: list[ast.expr] = [ast.Name(p.name, ast.Load()) for p in fn2.params]
    found: dict[str, _Candidate] = {}
    try:
        rows = _leaf_differences(_Inliner(ir1).tree(fn2.name, args), _Inliner(ir2).tree(fn2.name, args))
        refined = [
            (conj, b)
            for path, a, b in rows
            for part in _value_delta(a, b)
            if (conj := _conjoin(path, part)) is not None
        ]
        coarse_note = (
            "fallback: Lean did not prove the predicate refined with the changed bounds, "
            "so `unchanged_when` only uses the conditions of the branches that differ"
        )
        for delta, note in ((refined, ""), ([(path, b) for path, _, b in rows], coarse_note)):
            if delta:
                candidate = _candidate(delta, note)
                found.setdefault(candidate.unchanged_when, candidate)
    except _TooComplex:
        last_note += " (too many branches for a more precise predicate)"
    found.setdefault("False", _Candidate("False", None, last_note))
    return list(found.values())


@dataclass
class _Proposal:
    """The current proposal for one changed endpoint, weakened each time Lean rejects it."""

    name: str
    candidates: list[_Candidate]
    ranges: tuple[tuple[int, int], tuple[int, int]] | None
    level: int = 0
    keep_range: bool = True
    keep_output: bool = True

    def config(self) -> dict[str, Any]:
        cfg: dict[str, Any] = {}
        if self.ranges is not None and self.keep_range:
            cfg["changed_from"], cfg["output_range"] = map(list, self.ranges)
        elif self.ranges is not None:
            cfg["output_range"] = None
        candidate = self.candidates[self.level]
        cfg["unchanged_when"] = candidate.unchanged_when
        if candidate.delta_output is not None and self.keep_output:
            cfg["delta_output"] = candidate.delta_output
        return cfg

    def notes(self) -> list[str]:
        notes = [self.candidates[self.level].note]
        if self.ranges is not None and not self.keep_range:
            notes.append("`output_range` is null: Lean did not prove that the delta reaches the upper bound of V2")
        return [f"{self.name}: {note}" for note in notes if note]

    def weaken(self, failed: set[str]) -> bool:
        """Drop what Lean rejected. Returns False when nothing is left to drop."""
        if f"{self.name}_non_regression" in failed and self.level + 1 < len(self.candidates):
            self.level += 1
            self.keep_output = True
            return True
        weakened = False
        if f"{self.name}_delta_exact" in failed and "delta_output" in self.config():
            self.keep_output = False
            weakened = True
        range_claims = {f"{self.name}_{suffix}" for suffix in ("safety", "baseline_range", "effectiveness")}
        if range_claims & failed and self.ranges is not None and self.keep_range:
            self.keep_range = False
            weakened = True
        return weakened


def _check_intent(v1_path: Path, v2_path: Path, intent: dict[str, Any]) -> VerificationReport:
    """Verify an intent that is not written to a file yet."""
    with tempfile.TemporaryDirectory() as tmp:
        intent_path = Path(tmp) / "intent.yaml"
        intent_path.write_text(yaml.safe_dump(dict(intent), allow_unicode=True), encoding="utf-8")
        lean_source, obligations = generate_lean_proof(v1_path, v2_path, intent_path)
    return run_lean_verification("python_api", lean_source, obligations)


def _signature(fn: PyFunction) -> tuple[list[str], str]:
    return [p.py_type for p in fn.params], fn.return_type


def _changed_endpoints(ir1: PyModuleIR, ir2: PyModuleIR) -> list[str]:
    """List the V1 endpoints whose compiled code, or that of a helper they reach, differs in V2."""
    changed = []
    for fn1 in ir1.endpoints():
        fn2 = ir2.by_name(fn1.name)
        if fn2 is None:
            raise ValueError(f"Endpoint '{fn1.name}' was removed in V2: an intent cannot describe a removal")
        if _signature(fn1) != _signature(fn2):
            raise ValueError(f"Endpoint '{fn1.name}' has another signature in V2: its outputs cannot be compared")
        code1, code2 = (
            {f.name: (f.params, f.return_type, f.lean_body) for f in _reachable_functions(ir, fn1.name).values()}
            for ir in (ir1, ir2)
        )
        if code1 != code2:
            changed.append(fn1.name)
    return changed


def infer_intent(v1_path: Path, v2_path: Path) -> InferredIntent:
    """
    Propose the intent that the change from V1 to V2 appears to implement, for a human to review.

    The changed condition comes from comparing both versions as decision trees. Lean checks the
    proposal, which is weakened until it is proved. Raises ValueError when no proposal is proved.
    """
    ir1 = parse_python_module(v1_path)
    ir2 = parse_python_module(v2_path)
    functions = {name: fn for name in _changed_endpoints(ir1, ir2) if (fn := ir2.by_name(name)) is not None}
    old_names = {fn.name for fn in ir1.endpoints()}
    added = [fn.name for fn in ir2.endpoints() if fn.name not in old_names]
    notes: list[str] = []

    def build(proposals: list[_Proposal]) -> InferredIntent:
        intent = InferredIntent({"changed_endpoints": {p.name: p.config() for p in proposals}})
        if added:
            intent["added_endpoints"] = added
        return intent

    # Different code may still compute the same function: such an endpoint is not part of the delta.
    same_so_far = [
        name
        for name, fn in functions.items()
        if _auto_find_witness(v1_path, v2_path, fn, "True", "False", None) is None
    ]
    if same_so_far:
        results = {o.name: o for o in _check_intent(v1_path, v2_path, build([])).obligations}
        for name in same_so_far:
            result = results[f"{name}_untouched_equiv"]
            if not result.passed:
                raise ValueError(
                    f"Cannot infer an intent for '{name}': its code differs in V2, but no input with another "
                    f"output was found and Lean did not prove both versions equal ({result.error_detail})"
                )
            notes.append(f"{name}: the code differs, but Lean proves the same output on every input")

    proposals = []
    for name, fn2 in functions.items():
        fn1 = ir1.by_name(name)
        if name in same_so_far or fn1 is None:
            continue
        ranges = (fn1.inferred_bounds, fn2.inferred_bounds) if fn1.inferred_bounds and fn2.inferred_bounds else None
        proposals.append(_Proposal(name, _candidates(ir1, ir2, fn2), ranges))

    while proposals:
        report = _check_intent(v1_path, v2_path, build(proposals))
        if report.passed:
            break
        failed = [o for o in report.obligations if not o.passed]
        # A list, so that every proposal is weakened before the next run.
        if not any([p.weaken({o.name for o in failed}) for p in proposals]):
            reasons = "; ".join(f"{o.description}: {o.error_detail}" for o in failed)
            raise ValueError(f"Lean proved none of the inferred intents. {reasons}")

    intent = build(proposals)
    intent.notes = [note for p in proposals for note in p.notes()] + notes
    if proposals:
        intent.notes.append(
            "`valid_input` cannot be inferred, so the claims below hold for every input. "
            "Add it to an endpoint if only some inputs are legitimate."
        )
    if added:
        intent.notes.append("`added_endpoints` is informative: `verify` makes no claim about them.")
    return intent

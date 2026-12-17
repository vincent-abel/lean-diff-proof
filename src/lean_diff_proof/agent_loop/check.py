"""
One rewrite of a function, checked against its contract by the verified Python checker.

The contract is a function (with its helpers). The rewrite is the text of one or more function
definitions. Both are made into modules where the function is the only endpoint, with an empty intent:
the checker then has a single obligation, `untouched`, that the two versions return the same value on
every typed input. Every counterexample is evaluated again in CPython on the two modules; a
counterexample that CPython does not confirm is a bug of the checker, and is reported as such.

`check_evolution` checks a requested change instead: the same two modules, with the oracle intent of the
function in place of the empty one, and each refuting input replayed in CPython on the versions and the
intent. `forbidden_use` finds a construct that an instruction forbids (a branch, a loop).
"""

from __future__ import annotations

import ast
import copy
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from lean_diff_proof import symbolic
from lean_diff_proof.frontends import python_api
from lean_diff_proof.frontends.python_api import ENDPOINT_DECORATOR, UnsupportedPythonError
from lean_diff_proof.frontends.python_check import PythonProblem

ENDPOINT_SOURCE = f"def {ENDPOINT_DECORATOR}(fn):\n    return fn\n"
EMPTY_INTENT = "changed_endpoints: {}\n"

# Verdicts of a round. The first four come from the checker; `checker_bug` is a counterexample that
# CPython does not confirm; `parse_failure` is an answer that was not checked at all.
CERTIFIED = "certified"
COUNTEREXAMPLE = "counterexample"
UNSUPPORTED = "unsupported"
OUT_OF_FRAGMENT = "out_of_fragment"
CHECKER_BUG = "checker_bug"
PARSE_FAILURE = "parse_failure"
# An evolution that changes nothing where the change was requested (no input; the checker's `effectiveness`).
INEFFECTIVE = "ineffective"
# An answer that uses a construct that its instruction forbids (`branchfree`, `closedform`); not checked.
CONSTRAINT = "constraint"
CHECKED = (CERTIFIED, COUNTEREXAMPLE, INEFFECTIVE, UNSUPPORTED, OUT_OF_FRAGMENT, CHECKER_BUG)


@dataclass(frozen=True)
class FunctionCase:
    """A function of a task source: its definition and those of the helpers that it calls, callees first."""

    case_id: str
    name: str
    source: str
    helpers: tuple[str, ...] = ()
    origin: str = ""


class RewriteError(ValueError):
    """An answer of the agent that cannot be checked: no code, a syntax error, a missing function, a new signature."""


@dataclass
class Verdict:
    verdict: str
    reason: str = ""
    fragment: str = ""
    counterexample: dict[str, Any] | None = None
    checker_ms: float = 0.0
    replay_ms: float = 0.0
    answer_status: str = ""

    def as_json(self) -> dict[str, Any]:
        return {
            "verdict": self.verdict,
            "reason": self.reason,
            "fragment": self.fragment,
            "counterexample": self.counterexample,
            "checker_status": self.answer_status,
            "checker_ms": round(self.checker_ms, 1),
            "replay_ms": round(self.replay_ms, 1),
        }


def _functions(source: str, what: str) -> list[ast.FunctionDef]:
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        raise RewriteError(f"{what} is not valid Python: {exc.msg} (line {exc.lineno})") from None
    return [
        n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name != ENDPOINT_DECORATOR
    ]


def _signature(fn: ast.FunctionDef) -> str:
    """The signature as the agent has to keep it: names and annotations of the parameters, and the return annotation."""
    params = ", ".join(f"{a.arg}: {ast.unparse(a.annotation) if a.annotation else '?'}" for a in fn.args.args)
    returns = ast.unparse(fn.returns) if fn.returns else "?"
    return f"{fn.name}({params}) -> {returns}"


def module_source(name: str, definitions: list[str]) -> str:
    """
    A module of the frontend's subset: the identity decorator, then the functions of `definitions` in
    order, a later definition replacing an earlier one of the same name; `name` is the only endpoint.
    """
    by_name: dict[str, ast.FunctionDef] = {}
    for text in definitions:
        for fn in _functions(text, "a definition"):
            by_name.pop(fn.name, None)
            by_name[fn.name] = fn
    parts = [ENDPOINT_SOURCE]
    for fn_name, fn in by_name.items():
        fn = copy.copy(fn)
        fn.decorator_list = []
        text = ast.unparse(fn)
        parts.append(f"@{ENDPOINT_DECORATOR}\n{text}\n" if fn_name == name else f"{text}\n")
    return "\n\n".join(parts)


def rewrite_definitions(case: FunctionCase, code: str) -> list[str]:
    """The definitions of an answer, checked for the target function and its signature."""
    found = _functions(code, "the code block")
    by_name = {fn.name: fn for fn in found}
    if case.name not in by_name:
        raise RewriteError(f"the code block does not define `{case.name}`")
    expected = _signature(_functions(case.source, "the contract")[0])
    got = _signature(by_name[case.name])
    if got != expected:
        raise RewriteError(f"the signature changed: expected `{expected}`, got `{got}`")
    return [ast.unparse(fn) for fn in found]


def _call_text(name: str, params: list[str], args: list[Any]) -> str:
    return f"{name}({', '.join(f'{p}={v!r}' for p, v in zip(params, args))})"


def check(case: FunctionCase, definitions: list[str], workdir: Path, timeout_s: float | None = None) -> Verdict:
    """
    Check the functions `definitions` (the rewrite of `case.name`, with any new helper) against `case`.
    The modules and the intent are written in `workdir`, which is kept for the record.
    """
    workdir.mkdir(parents=True, exist_ok=True)
    v1, v2, intent = workdir / "v1.py", workdir / "v2.py", workdir / "intent.yaml"
    try:
        v1.write_text(module_source(case.name, [*case.helpers, case.source]), encoding="utf-8")
        v2.write_text(module_source(case.name, [*case.helpers, *definitions]), encoding="utf-8")
    except RewriteError as exc:
        return Verdict(PARSE_FAILURE, str(exc))
    intent.write_text(EMPTY_INTENT, encoding="utf-8")
    try:
        problem = PythonProblem(v1, v2, intent)
        fragment = python_api.diff_fragment(v1, v2, intent)
    except (UnsupportedPythonError, ValueError, KeyError, SyntaxError) as exc:
        return Verdict(UNSUPPORTED, f"outside the Python subset of the frontend: {exc}")
    fragment_text = str(fragment)
    started = time.perf_counter()
    try:
        answer = symbolic.run_checker(problem.request(), timeout_s)
    except symbolic.SymbolicEngineError as exc:
        return Verdict(UNSUPPORTED, f"the checker refused the request: {exc}", fragment_text)
    checker_ms = (time.perf_counter() - started) * 1000.0
    status = answer.get("status", "")
    if status == CERTIFIED:
        return Verdict(CERTIFIED, "", fragment_text, checker_ms=checker_ms, answer_status=status)
    if status == UNSUPPORTED:
        reason = str(answer.get("reason", "unsupported"))
        if not fragment.complete:
            return Verdict(OUT_OF_FRAGMENT, f"{fragment.report_line()}; the checker: {reason}", fragment_text,
                           checker_ms=checker_ms, answer_status=status)  # fmt: skip
        return Verdict(UNSUPPORTED, reason, fragment_text, checker_ms=checker_ms, answer_status=status)
    if status != COUNTEREXAMPLE:
        return Verdict(CHECKER_BUG, f"unexpected answer of the checker: {answer!r}", fragment_text,
                       checker_ms=checker_ms, answer_status=status)  # fmt: skip
    found = [
        o for o in answer.get("obligations", [])
        if o.get("endpoint") == case.name and o.get("result", {}).get("status") == COUNTEREXAMPLE
    ]  # fmt: skip
    if not found:
        return Verdict(CHECKER_BUG, f"a counterexample without an input: {answer!r}", fragment_text,
                       checker_ms=checker_ms, answer_status=status)  # fmt: skip
    args = list(found[0]["result"].get("input", []))
    replay_started = time.perf_counter()
    cex = replay(case.name, v1, v2, args)
    replay_ms = (time.perf_counter() - replay_started) * 1000.0
    if not cex["confirmed"]:
        return Verdict(CHECKER_BUG, f"CPython does not confirm the counterexample {cex['call']}: {cex['replay']}",
                       fragment_text, cex, checker_ms, replay_ms, status)  # fmt: skip
    return Verdict(COUNTEREXAMPLE, cex["call"], fragment_text, cex, checker_ms, replay_ms, status)


# --- Constraints on the form of an answer -----------------------------------------------------

# The constructs that an instruction forbids, by name: (AST classes, what the agent is told).
FORBIDDEN = {
    "branches": ((ast.If, ast.IfExp), "an `if` statement or a conditional expression"),
    "loops": ((ast.For, ast.While), "a loop"),
}


def reachable_definitions(name: str, definitions: list[str]) -> dict[str, ast.FunctionDef]:
    """The functions of `definitions` (a later one replacing an earlier one) that `name` reaches, by name."""
    by_name: dict[str, ast.FunctionDef] = {}
    for text in definitions:
        for fn in _functions(text, "a definition"):
            by_name[fn.name] = fn
    found: dict[str, ast.FunctionDef] = {}
    pending = [name]
    while pending:
        fn_name = pending.pop()
        fn = by_name.get(fn_name)
        if fn is None or fn_name in found:
            continue
        found[fn_name] = fn
        pending += [n.func.id for n in ast.walk(fn) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)]
    return found


def forbidden_use(name: str, definitions: list[str], forbidden: str) -> str | None:
    """Where `name`, or a function that it reaches, uses a construct of `FORBIDDEN[forbidden]`; None if nowhere."""
    classes, what = FORBIDDEN[forbidden]
    for fn_name, fn in reachable_definitions(name, definitions).items():
        for node in ast.walk(fn):
            if isinstance(node, classes):
                return f"`{fn_name}` uses {what} (`{ast.unparse(node).splitlines()[0]}`)"
    return None


# --- Evolutions against a hidden intent -------------------------------------------------------

# The obligations of a changed endpoint, in the order of the answer of the checker.
_EVOLUTION_OBLIGATIONS = ("range", "exact", "baseline", "effectiveness", "non_regression")


def check_evolution(case: FunctionCase, definitions: list[str], intent: dict[str, Any], workdir: Path,
                    timeout_s: float | None = None) -> Verdict:  # fmt: skip
    """
    Check the answer `definitions` (the new version of `case.name`) against the original `case` and the
    intent `intent` of `case.name` (the keys of one entry of `changed_endpoints`): the change is exactly
    where and what the intent says, and nothing else changes. Every counterexample is replayed in
    CPython, on the two modules and the intent.
    """
    import yaml

    workdir.mkdir(parents=True, exist_ok=True)
    v1, v2, intent_path = workdir / "v1.py", workdir / "v2.py", workdir / "intent.yaml"
    try:
        v1.write_text(module_source(case.name, [*case.helpers, case.source]), encoding="utf-8")
        v2.write_text(module_source(case.name, [*case.helpers, *definitions]), encoding="utf-8")
    except RewriteError as exc:
        return Verdict(PARSE_FAILURE, str(exc))
    intent_path.write_text(yaml.safe_dump({"changed_endpoints": {case.name: intent}}, sort_keys=False), encoding="utf-8")
    try:
        problem = PythonProblem(v1, v2, intent_path)
        fragment = python_api.diff_fragment(v1, v2, intent_path)
    except (UnsupportedPythonError, ValueError, KeyError, SyntaxError) as exc:
        return Verdict(UNSUPPORTED, f"outside the Python subset of the frontend: {exc}")
    fragment_text = str(fragment)
    started = time.perf_counter()
    try:
        answer = symbolic.run_checker(problem.request(), timeout_s)
    except symbolic.SymbolicEngineError as exc:
        return Verdict(UNSUPPORTED, f"the checker refused the request: {exc}", fragment_text)
    checker_ms = (time.perf_counter() - started) * 1000.0
    status = answer.get("status", "")
    if status == CERTIFIED:
        return Verdict(CERTIFIED, "", fragment_text, checker_ms=checker_ms, answer_status=status)
    if status == UNSUPPORTED:
        reason = str(answer.get("reason", "unsupported"))
        verdict = OUT_OF_FRAGMENT if not fragment.complete else UNSUPPORTED
        reason = f"{fragment.report_line()}; the checker: {reason}" if not fragment.complete else reason
        return Verdict(verdict, reason, fragment_text, checker_ms=checker_ms, answer_status=status)
    results = {
        o.get("obligation"): o.get("result", {}) for o in answer.get("obligations", []) if o.get("endpoint") == case.name
    }  # fmt: skip
    if status != COUNTEREXAMPLE or set(results) != set(_EVOLUTION_OBLIGATIONS):
        return Verdict(CHECKER_BUG, f"unexpected answer of the checker: {answer!r}", fragment_text,
                       checker_ms=checker_ms, answer_status=status)  # fmt: skip
    undecided = [k for k in _EVOLUTION_OBLIGATIONS if results[k].get("status") == UNSUPPORTED]
    failed = [k for k in _EVOLUTION_OBLIGATIONS if results[k].get("status") == COUNTEREXAMPLE]
    ineffective = results["effectiveness"].get("status") == INEFFECTIVE
    if not failed and not ineffective:
        if undecided:
            reason = f"not decided by the checker: {results[undecided[0]].get('reason', 'unsupported')}"
            return Verdict(OUT_OF_FRAGMENT if not fragment.complete else UNSUPPORTED, reason, fragment_text,
                           checker_ms=checker_ms, answer_status=status)  # fmt: skip
        return Verdict(CHECKER_BUG, f"a refutation without a failed obligation: {answer!r}", fragment_text,
                       checker_ms=checker_ms, answer_status=status)  # fmt: skip
    replay_started = time.perf_counter()
    cexs = [replay_evolution(case.name, v1, v2, intent, k, list(results[k].get("input", []))) for k in failed]
    replay_ms = (time.perf_counter() - replay_started) * 1000.0
    for cex in cexs:
        if not cex["confirmed"]:
            return Verdict(CHECKER_BUG, f"CPython does not confirm the counterexample {cex['call']} of "
                           f"`{cex['obligation']}`: {cex['replay']}", fragment_text, cex, checker_ms, replay_ms,
                           status)  # fmt: skip
    if not cexs:
        rng = intent.get("output_range")
        reason = (f"no input where the change applies reaches the new upper bound {rng[1]} and differs from the original"
                  if rng else "no input where the change applies on which the new version differs from the original")
        return Verdict(INEFFECTIVE, reason, fragment_text, None, checker_ms, replay_ms, status)
    first = dict(cexs[0])
    if len(cexs) > 1:
        first["others"] = cexs[1:]
    return Verdict(COUNTEREXAMPLE, "; ".join(c["call"] for c in cexs), fragment_text, first, checker_ms, replay_ms,
                   status)  # fmt: skip


def replay_evolution(name: str, v1: Path, v2: Path, intent: dict[str, Any], obligation: str,
                     args: list[Any]) -> dict[str, Any]:  # fmt: skip
    """
    Run both versions and the intent in CPython on `args`; the counterexample of `obligation` is confirmed
    when the input is valid and the obligation is violated there. `expected` is what the intent allows:
    the result of the original (`non_regression`), the requested value (`exact`), or a range (`range`).
    """
    ir = python_api.parse_python_module(v1)
    fn = ir.by_name(name)
    assert fn is not None
    params = [p.name for p in fn.params]
    types = {"int": int, "bool": bool, "str": str}
    record: dict[str, Any] = {
        "obligation": obligation, "call": _call_text(name, params, args), "inputs": dict(zip(params, args)),
        "args": args, "original": None, "expected": None, "got": None, "confirmed": False, "replay": "",
    }  # fmt: skip
    if len(args) != len(fn.params) or any(type(v) is not types[p.py_type] for p, v in zip(fn.params, args)):
        record["replay"] = "the input does not have the types of the parameters"
        return record
    env = dict(zip(params, args))
    try:
        out1 = python_api._load_pure_module(v1)[name](*args)
        out2 = python_api._load_pure_module(v2)[name](*args)
        valid = bool(python_api._eval_intent(str(intent.get("valid_input", "True")).strip(), dict(env)))
        unchanged = bool(python_api._eval_intent(str(intent["unchanged_when"]).strip(), dict(env)))
        exact = intent.get("delta_output")
        wanted = None if exact is None else python_api._eval_intent(str(exact).strip(), dict(env))
    except Exception as exc:  # the subset has no exceptions; a failure here is a disagreement
        record["replay"] = f"CPython raised {type(exc).__name__}: {exc}"
        return record
    record.update(original=out1, got=out2)
    if obligation == "non_regression":
        record["expected"] = out1
        confirmed = valid and unchanged and out1 != out2
    elif obligation == "exact":
        record["expected"] = wanted
        confirmed = valid and not unchanged and out2 != wanted
    elif obligation == "range":
        lo, hi = intent["output_range"]
        record["expected"] = f"a value in [{lo}, {hi}]"
        confirmed = valid and not (type(out2) is int and lo <= out2 <= hi)
    else:  # `baseline` is about the original only: a wrong intent, never a fault of the answer
        record["replay"] = f"the obligation `{obligation}` of the intent fails on the original"
        return record
    record["confirmed"] = confirmed
    record["replay"] = "the obligation is violated" if confirmed else (
        f"not a violation: valid={valid}, unchanged={unchanged}, original={out1!r}, new={out2!r}")
    return record


def replay(name: str, v1: Path, v2: Path, args: list[Any]) -> dict[str, Any]:
    """Run both versions in CPython on `args`; the counterexample is confirmed when they differ on well-typed arguments."""
    ir = python_api.parse_python_module(v1)
    fn = ir.by_name(name)
    assert fn is not None
    params = [p.name for p in fn.params]
    types = {"int": int, "bool": bool, "str": str}
    record: dict[str, Any] = {
        "call": _call_text(name, params, args), "inputs": dict(zip(params, args)), "args": args,
        "expected": None, "got": None, "confirmed": False, "replay": "",
    }  # fmt: skip
    if len(args) != len(fn.params) or any(type(v) is not types[p.py_type] for p, v in zip(fn.params, args)):
        record["replay"] = "the input does not have the types of the parameters"
        return record
    try:
        out1 = python_api._load_pure_module(v1)[name](*args)
        out2 = python_api._load_pure_module(v2)[name](*args)
    except Exception as exc:  # the subset has no exceptions; a failure here is a disagreement
        record["replay"] = f"CPython raised {type(exc).__name__}: {exc}"
        return record
    record.update(expected=out1, got=out2, confirmed=out1 != out2)
    record["replay"] = "both versions differ" if out1 != out2 else f"both versions return {out1!r}"
    return record


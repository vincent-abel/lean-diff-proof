"""
Tasks of the loop, built on the functions of a pluggable task source.

A task source is any iterable of `FunctionCase`. `load_source` reads the specification of one:

- `fixtures` (the default): the functions of the shipped examples and of the module texts in the
  Python test files, kept when they are in the decidable fragment F (`python_fragment.py`);
- `files:A.py,B.py`: the same selection, on other files;
- `corpus`: the functions of TheAlgorithms/Python and of the standard library that the frontend
  accepts (`corpus.py`);
- `loops`: small authored functions with a literal loop, for `closedform` (`corpus.py`);
- `evolve`: the functions of the evolution specs (`evolve.py`);
- `package.module:name`: `name` of an importable module, an iterable of `FunctionCase` or a function
  that returns one (for example a corpus of real functions);
- several of them joined by `+`, such as `corpus+loops`.

Each function gives one task for each instruction that applies to it. A `fix_bug` task shows a
seeded variant of the function (an integer constant off by one, a comparison off by one, or a wrong
constant) that the checker refutes, with a counterexample confirmed by CPython; its contract is the
original function. An `evolve` task is a change request with a hidden oracle intent (`evolve.py`),
one per spec of the function. `branchfree` applies to a function that branches (itself or a helper
that it calls), `closedform` to one with a loop, `wide` to one with an `int` parameter and a
comparison, a `//` or a `%`; the other instructions apply to every function.
"""

from __future__ import annotations

import ast
import copy
import hashlib
import importlib
import tempfile
from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from lean_diff_proof.agent_loop import check
from lean_diff_proof.agent_loop.check import FunctionCase
from lean_diff_proof.frontends import python_api
from lean_diff_proof.frontends.python_api import ENDPOINT_DECORATOR, UnsupportedPythonError

REPO_ROOT = Path(__file__).resolve().parents[3]

INSTRUCTIONS = ("optimize", "refactor", "simplify", "fix_bug", "evolve", "branchfree", "closedform", "wide")
# The instructions of a run without `--instructions`: the first four, as before the others existed.
DEFAULT_INSTRUCTIONS = INSTRUCTIONS[:4]
# The construct of `check.FORBIDDEN` that an instruction forbids in the answer.
FORBIDS = {"branchfree": "branches", "closedform": "loops"}

# The Python fixtures of the repository: the example modules, and the test files whose module texts
# are string constants.
FIXTURE_FILES = (
    "examples/python_api/api_v1.py",
    "examples/python_api/api_v2_good.py",
    "examples/python_api/api_v2_noop.py",
    "examples/python_api/api_v2_overflow.py",
    "examples/python_api/api_v2_regression.py",
    "tests/test_python_realistic.py",
    "tests/test_python_semantics.py",
    "tests/test_python_fragment.py",
    "tests/test_python_frontend.py",
    "tests/test_e2e.py",
    "tests/test_infer_python.py",
    "tests/test_symbolic_cli.py",
)


@dataclass(frozen=True)
class Task:
    """What the agent is asked: `shown` is the function that it sees, `case` the contract of its answer."""

    task_id: str
    instruction: str
    case: FunctionCase
    shown: str
    seeded: dict[str, Any] | None = field(default=None)
    # For `evolve`: {"slug", "request", "intent", "origin"}; the intent is never shown to the agent.
    oracle: dict[str, Any] | None = field(default=None)


# --- Task sources -----------------------------------------------------------------------------


def _module_texts(path: Path) -> Iterator[str]:
    """The file itself when it is a module of the subset, else its top-level string constants that are."""
    text = path.read_text(encoding="utf-8")
    try:
        tree = ast.parse(text)
    except SyntaxError:
        return
    if any(isinstance(n, ast.FunctionDef) and n.name == ENDPOINT_DECORATOR for n in tree.body):
        yield text
        return
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, str) and f"def {ENDPOINT_DECORATOR}(" in node.value:
            yield node.value


def _unparse(node: ast.FunctionDef) -> str:
    node = copy.copy(node)
    node.decorator_list = []
    return ast.unparse(node)


def cases_from_module(text: str, origin: str, scratch: Path, as_written: bool = False) -> Iterator[FunctionCase]:
    """
    The functions of a module text that are in F with all their parameters unknown: as the frontend
    reads them after its desugaring, or, with `as_written`, as they are written in `text`.
    """
    path = scratch / "module.py"
    path.write_text(text, encoding="utf-8")
    try:
        ir = python_api.parse_python_module(path)
    except (UnsupportedPythonError, SyntaxError, ValueError):
        return
    written = {n.name: n for n in ast.parse(text).body if isinstance(n, ast.FunctionDef)}

    def source(f: Any) -> str:
        return _unparse(written[f.name] if as_written and f.name in written else f.ast_node)

    for fn in ir.functions:
        if fn.fragment != "complete" or not fn.params or fn.ast_node is None:
            continue
        reach = python_api._reachable_functions(ir, fn.name)
        helpers = tuple(source(f) for f in ir.functions if f.name in reach and f.name != fn.name and f.ast_node)
        yield FunctionCase(f"{origin}:{fn.name}", fn.name, source(fn), helpers, origin)


class FileSource:
    """The functions in F of the module texts of some files, without repetition."""

    def __init__(self, paths: Iterable[Path]) -> None:
        self.paths = list(paths)

    def __iter__(self) -> Iterator[FunctionCase]:
        seen: set[str] = set()
        ids: set[str] = set()
        with tempfile.TemporaryDirectory(dir=_scratch_root()) as tmp:
            for path in self.paths:
                for k, text in enumerate(_module_texts(path)):
                    for case in cases_from_module(text, path.stem, Path(tmp)):
                        key = "\n".join([*case.helpers, case.source])
                        if key in seen:
                            continue
                        seen.add(key)
                        case_id = case.case_id
                        if case_id in ids:
                            case_id = f"{case_id}@{hashlib.sha256(key.encode()).hexdigest()[:6]}"
                        ids.add(case_id)
                        yield FunctionCase(case_id, case.name, case.source, case.helpers, case.origin)


def _scratch_root() -> Path:
    root = Path.home() / ".cache" / "lean-diff-proof" / "scratch"
    root.mkdir(parents=True, exist_ok=True)
    return root


def fixture_source() -> FileSource:
    return FileSource(REPO_ROOT / f for f in FIXTURE_FILES if (REPO_ROOT / f).exists())


class Joined:
    """Several task sources, one after the other, without repeating a case id."""

    def __init__(self, sources: list[Iterable[FunctionCase]]) -> None:
        self.sources = sources

    def __iter__(self) -> Iterator[FunctionCase]:
        seen: set[str] = set()
        for source in self.sources:
            for case in source:
                if case.case_id not in seen:
                    seen.add(case.case_id)
                    yield case


def load_source(spec: str) -> Iterable[FunctionCase]:
    """
    The task source named by `spec`: `fixtures`, `corpus`, `loops`, `evolve`, `files:A.py,B.py`,
    `package.module:name`, or several of them joined by `+`.
    """
    if "+" in spec:
        return Joined([load_source(part) for part in spec.split("+") if part])
    if spec == "fixtures":
        return fixture_source()
    if spec in ("corpus", "loops", "evolve"):
        from lean_diff_proof.agent_loop import corpus, evolve

        return {"corpus": corpus.CorpusSource, "loops": corpus.LoopSource, "evolve": evolve.EvolveSource}[spec]()
    if spec.startswith("files:"):
        return FileSource(Path(p) for p in spec[len("files:"):].split(",") if p)
    module_name, sep, attr = spec.partition(":")
    if not sep or not attr:
        raise ValueError(f"unknown task source {spec!r}: use fixtures, corpus, loops, evolve, files:A.py,B.py "
                         f"or package.module:name")
    source = getattr(importlib.import_module(module_name), attr)
    return source() if callable(source) else source


# --- Seeded bugs ------------------------------------------------------------------------------


_FLIPS = {ast.Lt: ast.LtE, ast.LtE: ast.Lt, ast.Gt: ast.GtE, ast.GtE: ast.Gt}
_SYMBOLS = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}


def _mutants(source: str) -> Iterator[tuple[str, str]]:
    """Variants of a function, each with one seeded bug: (description, source)."""
    tree = ast.parse(source)
    fn = tree.body[0]
    assert isinstance(fn, ast.FunctionDef)
    sites: list[tuple[int, ast.AST]] = [(i, n) for i, n in enumerate(ast.walk(fn))]
    divisors = {
        id(n.right) for n in ast.walk(fn) if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.FloorDiv, ast.Mod))
    }

    def variant(index: int, change: Any) -> str:
        copy_tree = ast.parse(source)
        node = list(ast.walk(copy_tree.body[0]))[index]
        change(node)
        return ast.unparse(copy_tree.body[0])

    kinds: list[tuple[str, int, Any]] = []
    for i, node in sites:
        if isinstance(node, ast.Constant) and type(node.value) is int:
            k = node.value
            for new, kind in ((k + 1, "off by one"), (k - 1, "off by one"), (k * 10 if k else 10, "wrong constant")):
                if id(node) in divisors and new == 0:
                    continue
                kinds.append((f"{kind}: the constant {k} became {new} (line {node.lineno})", i,
                              lambda n, new=new: setattr(n, "value", new)))  # fmt: skip
        if isinstance(node, ast.Compare):
            for j, op in enumerate(node.ops):
                if type(op) in _FLIPS:
                    flipped = _FLIPS[type(op)]

                    def change(n: Any, j: int = j, flipped: Any = flipped) -> None:
                        n.ops[j] = flipped()

                    kinds.append((f"off by one: `{_SYMBOLS[type(op)]}` became `{_SYMBOLS[flipped]}` in "
                                  f"`{ast.unparse(node)}` (line {node.lineno})", i, change))  # fmt: skip
    # Off-by-one changes first, in source order, then wrong constants.
    kinds.sort(key=lambda k: (not k[0].startswith("off by one"), k[1]))
    for description, index, change in kinds:
        yield description, variant(index, change)


def seed_bug(case: FunctionCase, workdir: Path, timeout_s: float | None = None, tries: int = 8) -> dict[str, Any] | None:
    """The first seeded variant that the checker refutes with a counterexample confirmed by CPython."""
    for k, (description, source) in enumerate(_mutants(case.source)):
        if k >= tries:
            return None
        verdict = check.check(case, [source], workdir / f"seed-{k}", timeout_s)
        if verdict.verdict == check.COUNTEREXAMPLE:
            return {"description": description, "source": source, "counterexample": verdict.counterexample}
    return None


def applies(instruction: str, case: FunctionCase) -> bool:
    """Whether `instruction` applies to `case` (see the docstring of the module); `evolve` needs a spec."""
    if instruction in FORBIDS:
        return check.forbidden_use(case.name, [*case.helpers, case.source], FORBIDS[instruction]) is not None
    if instruction == "wide":
        fn = ast.parse(case.source).body[0]
        assert isinstance(fn, ast.FunctionDef)
        has_int = any(a.annotation is not None and ast.unparse(a.annotation) == "int" for a in fn.args.args)
        tests = any(isinstance(n, (ast.Compare, ast.FloorDiv, ast.Mod)) for n in ast.walk(fn))
        return has_int and tests
    return True


def build_tasks(
    cases: Iterable[FunctionCase], instructions: Iterable[str], workdir: Path, timeout_s: float | None = None,
    select: Callable[[str], bool] | None = None,
) -> Iterator[Task]:
    """
    One task per case and instruction that applies to it, whose id `select` accepts; a case without a
    refuted seeded variant has no `fix_bug` task, and an `evolve` task is one per spec of the case.
    """
    from lean_diff_proof.agent_loop import evolve

    wanted = list(instructions)
    for case in cases:
        for instruction in wanted:
            if instruction == "evolve":
                for spec in evolve.specs_for(case):
                    task_id = f"{case.case_id}/evolve:{spec.slug}"
                    if select is None or select(task_id):
                        oracle = {"slug": spec.slug, "request": spec.request, "intent": spec.intent, "origin": spec.origin}
                        yield Task(task_id, instruction, case, case.source, oracle=oracle)
                continue
            task_id = f"{case.case_id}/{instruction}"
            if (select is not None and not select(task_id)) or not applies(instruction, case):
                continue
            if instruction != "fix_bug":
                yield Task(task_id, instruction, case, case.source)
                continue
            seeded = seed_bug(case, workdir / _safe(task_id), timeout_s)
            if seeded is not None:
                yield Task(task_id, instruction, case, seeded["source"], seeded)


def _safe(text: str) -> str:
    return "".join(c if c.isalnum() or c in "-_." else "_" for c in text)

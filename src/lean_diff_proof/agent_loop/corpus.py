"""
Task sources of real and of authored functions.

- `corpus`: the functions of TheAlgorithms/Python, at the commit of `docs/python-corpus.md`, that the
  frontend accepts as they are written, and the CPython standard-library functions of
  `tests/test_python_stdlib_corpus.py`, with the annotations and the inlined module constants of that
  test. Like `fixtures`, it keeps the functions in the fragment F with at least one parameter, and also
  drops those that the checker does not decide against themselves (a task that no answer can pass).
  The checkout of TheAlgorithms/Python is read from `PYTHON_CORPUS_DIR` (default
  `~/.cache/python-corpus`, see `tests/baselines/python_corpus.py fetch`); without it, a notice says so
  and only the standard-library functions are given.
- `loops`: small functions written for the `closedform` instruction, each with a `for` loop over a
  literal `range` that the frontend unrolls. They are authored here, not taken from a corpus.
"""

from __future__ import annotations

import ast
import importlib
import os
import sys
import tempfile
from collections.abc import Iterator
from pathlib import Path

from lean_diff_proof import symbolic
from lean_diff_proof.agent_loop import check
from lean_diff_proof.agent_loop.check import FunctionCase
from lean_diff_proof.frontends.python_api import ENDPOINT_DECORATOR

PINNED_SHA = "9059f70e80e3be3c987b9e7c20d63f5053b0d440"

PRELUDE = f"def {ENDPOINT_DECORATOR}(fn):\n    return fn\n\n"

# The 23 functions of TheAlgorithms/Python that the frontend accepts unmodified (docs/python-corpus.md).
THEALGORITHMS = (
    ("backtracking/word_search.py", "get_point_key"),
    ("bit_manipulation/is_even.py", "is_even"),
    ("bit_manipulation/is_even.py", "is_even_using_shift_operator"),
    ("boolean_algebra/imply_gate.py", "imply_gate"),
    ("boolean_algebra/nand_gate.py", "nand_gate"),
    ("boolean_algebra/nimply_gate.py", "nimply_gate"),
    ("boolean_algebra/nor_gate.py", "nor_gate"),
    ("boolean_algebra/not_gate.py", "not_gate"),
    ("boolean_algebra/xnor_gate.py", "xnor_gate"),
    ("data_structures/binary_tree/avl_tree.py", "my_max"),
    ("dynamic_programming/smith_waterman.py", "score_function"),
    ("graphs/minimum_spanning_tree_prims2.py", "get_parent_position"),
    ("graphs/minimum_spanning_tree_prims2.py", "get_child_left_position"),
    ("graphs/minimum_spanning_tree_prims2.py", "get_child_right_position"),
    ("hashes/md5.py", "sum_32"),
    ("maths/primelib.py", "is_even"),
    ("maths/primelib.py", "is_odd"),
    ("matrix/max_area_of_island.py", "is_safe"),
    ("project_euler/problem_001/sol2.py", "solution"),
    ("project_euler/problem_006/sol2.py", "solution"),
    ("project_euler/problem_031/sol1.py", "one_pence"),
    ("project_euler/problem_045/sol1.py", "hexagonal_num"),
    ("project_euler/problem_091/sol1.py", "is_right"),
)

# The standard-library functions of tests/test_python_stdlib_corpus.py: module, function, parameter
# types, return type, module constants to inline. `mul` and `imul` (outside F) and the four functions
# with a variable divisor (rejected by the frontend) are left out.
_BINARY_INT = {"a": "int", "b": "int"}
STDLIB = (
    ("calendar", "isleap", {"year": "int"}, "bool", {}),
    ("calendar", "leapdays", {"y1": "int", "y2": "int"}, "int", {}),
    ("_pydatetime", "_is_leap", {"year": "int"}, "bool", {}),
    ("_pydatetime", "_days_before_year", {"year": "int"}, "int", {}),
    ("_pydatetime", "_cmp", {"x": "int", "y": "int"}, "int", {}),
    ("token", "ISTERMINAL", {"x": "int"}, "bool", {"NT_OFFSET": 256, "ENDMARKER": 0}),
    ("token", "ISNONTERMINAL", {"x": "int"}, "bool", {"NT_OFFSET": 256, "ENDMARKER": 0}),
    ("token", "ISEOF", {"x": "int"}, "bool", {"NT_OFFSET": 256, "ENDMARKER": 0}),
    *(("operator", n, _BINARY_INT, "int", {}) for n in ("add", "sub", "iadd", "isub")),
    ("operator", "neg", {"a": "int"}, "int", {}),
    *(("operator", n, _BINARY_INT, "bool", {}) for n in ("lt", "le", "eq", "ne", "gt", "ge")),
    ("operator", "not_", {"a": "bool"}, "bool", {}),
)


def corpus_dir() -> Path:
    base = Path(os.environ.get("PYTHON_CORPUS_DIR", Path.home() / ".cache" / "python-corpus"))
    return base / f"Python-{PINNED_SHA}"


def _function(tree: ast.Module, name: str) -> ast.FunctionDef:
    return next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name)


def thealgorithms_modules(root: Path | None = None) -> Iterator[tuple[str, str]]:
    """(origin, module text) of each accepted TheAlgorithms/Python function, the function alone as an endpoint."""
    root = corpus_dir() if root is None else root
    if not root.exists():
        print(f"agent_loop: {root} not found, the corpus source has no TheAlgorithms/Python function "
              f"(run tests/baselines/python_corpus.py fetch)", file=sys.stderr)  # fmt: skip
        return
    for rel, name in THEALGORITHMS:
        fn = _function(ast.parse((root / rel).read_text(encoding="utf-8")), name)
        fn.decorator_list = [ast.Name(id=ENDPOINT_DECORATOR, ctx=ast.Load())]
        ast.fix_missing_locations(fn)
        origin = "ta." + rel.removesuffix(".py").replace("/", ".")
        yield origin, PRELUDE + ast.unparse(fn) + "\n"


def stdlib_function(module: str, name: str, params: dict[str, str], ret: str, consts: dict[str, int]) -> str:
    """The function `name` of the installed standard-library module, with these annotations and constants inlined."""
    path = importlib.import_module(module).__file__
    assert path is not None
    fn = _function(ast.parse(Path(path).read_text(encoding="utf-8")), name)
    fn.decorator_list = [ast.Name(id=ENDPOINT_DECORATOR, ctx=ast.Load())]
    for arg in fn.args.args:
        arg.annotation = ast.Name(id=params[arg.arg], ctx=ast.Load())
    fn.returns = ast.Name(id=ret, ctx=ast.Load())

    class Inline(ast.NodeTransformer):
        def visit_Name(self, node: ast.Name) -> ast.AST:
            if isinstance(node.ctx, ast.Load) and node.id in consts:
                return ast.Constant(value=consts[node.id])
            return node

    fn = Inline().visit(fn)
    ast.fix_missing_locations(fn)
    return ast.unparse(fn)


def stdlib_modules() -> Iterator[tuple[str, str]]:
    for module, name, params, ret, consts in STDLIB:
        yield f"stdlib.{module}", PRELUDE + stdlib_function(module, name, params, ret, consts) + "\n"


def decided(case: FunctionCase, workdir: Path, timeout_s: float | None = 60.0) -> bool:
    """Whether the checker certifies the function against itself."""
    try:
        return check.check(case, [case.source], workdir, timeout_s).verdict == check.CERTIFIED
    except symbolic.SymbolicEngineError:
        return False


class CorpusSource:
    """The functions of TheAlgorithms/Python and of the standard library that are in F and decided."""

    def __init__(self, root: Path | None = None, stdlib: bool = True) -> None:
        self.root, self.stdlib = root, stdlib

    def __iter__(self) -> Iterator[FunctionCase]:
        from lean_diff_proof.agent_loop.tasks import _scratch_root, cases_from_module

        modules = list(thealgorithms_modules(self.root))
        if self.stdlib:
            modules += list(stdlib_modules())
        with tempfile.TemporaryDirectory(dir=_scratch_root()) as tmp:
            for k, (origin, text) in enumerate(modules):
                for case in cases_from_module(text, origin, Path(tmp), as_written=True):
                    if decided(case, Path(tmp) / f"self-{k}"):
                        yield case


# --- Authored loops, for `closedform` ---------------------------------------------------------

LOOPS = '''\
def sum_shifted(n: int) -> int:
    total = 0
    for i in range(10):
        total += n + i
    return total


def weighted(x: int) -> int:
    total = 0
    for i in range(6):
        total += i * x
    return total


def odd_steps(x: int) -> int:
    total = 0
    for i in range(1, 12, 2):
        total += x - i
    return total


def doubled(x: int) -> int:
    p = x
    for i in range(5):
        p = p * 2
    return p


def alternating(x: int) -> int:
    s = 0
    for i in range(10):
        if i % 2 == 0:
            s += x
        else:
            s -= 1
    return s


def drain(x: int) -> int:
    for i in range(5):
        x = max(x - 3, 0)
    return x


def count_below(x: int) -> int:
    c = 0
    for i in range(8):
        if i < x:
            c += 1
    return c


def count_steps(x: int) -> int:
    c = 0
    for i in range(16):
        if 4 * i < x:
            c += 1
    return c


def count_multiples(x: int) -> int:
    c = 0
    for i in range(1, 31):
        if i % 3 == 0 and i <= x:
            c += 1
    return c


def saturate(x: int) -> int:
    for i in range(20):
        if x < 100:
            x += 7
    return x


def band_sum(x: int, y: int) -> int:
    total = 0
    for i in range(5):
        if x + i > y:
            total += 2
    return total


def countdown(x: int) -> int:
    for i in range(12):
        if x > 0:
            x -= 2
    return x
'''


class LoopSource:
    """The authored functions of `LOOPS`."""

    def __iter__(self) -> Iterator[FunctionCase]:
        from lean_diff_proof.agent_loop.tasks import _scratch_root, cases_from_module

        with tempfile.TemporaryDirectory(dir=_scratch_root()) as tmp:
            yield from cases_from_module(PRELUDE + LOOPS, "loops", Path(tmp), as_written=True)

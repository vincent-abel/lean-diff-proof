# Public Python Corpus Evaluation (Frontend A)

To complement the author-constructed scenarios (`examples/python_api/`, `tests/test_python_realistic.py`) and random linear-arithmetic benchmarks (`tests/test_python_model_gap.py`), we evaluate Frontend A (`python_api`), the fragment classifier (`python_fragment`), the verified symbolic checker (`DiffProve.PyCheck`), and the Lean 4 kernel fallback (the generated proofs of `--engine kernel`) on two public Python codebases:

1. **CPython 3.14 Standard Library (`Lib/`)**: scanned directly from the local Python installation (`tests/test_python_stdlib_corpus.py`), requiring zero network access or redistributed third-party files.
2. **`TheAlgorithms/Python`** at pinned commit `9059f70e80e3be3c987b9e7c20d63f5053b0d440` (`https://github.com/TheAlgorithms/Python`): fetched on demand into `~/.cache/python-corpus` via `tests/baselines/python_corpus.py`.

```bash
PYTHONPATH=src:tests python3 -m unittest tests/test_python_stdlib_corpus.py -v
PYTHONPATH=src python3 tests/baselines/python_corpus.py fetch
PYTHONPATH=src python3 tests/baselines/python_corpus.py run
```

---

## 1. Fail-Closed AST Census on Unmodified Public Code

Frontend A targets a narrow, side-effect-free subset over primitive types (`int`, `bool`, `str`) with explicit PEP-484 annotations. Running `parse_python_module` across **1,759 files** and **4,398 top-level functions** (`1,602` files / `2,789` functions in `TheAlgorithms/Python`, plus `157` top-level `Lib/*.py` modules / `1,609` functions in CPython 3.14) produced **zero crashes** after fixing one bug uncovered by the scan (`AttributeError: 'Compare' object has no attribute 'op'` when formatting the fail-closed error message for `in` / `is` comparisons in `python_api.py`). The scan stays crash-free with the desugaring below, also when every parameter and return is annotated `int` (`8,796` modules parsed).

### Desugaring (`python_desugar.py`)

Before compilation, the frontend rewrites a few more constructs into the core subset, each an identity of CPython on well-typed inputs (the list is in [coverage.md](coverage.md)): literal default parameters and keyword arguments, `for` over a `range` of at most 64 literal values (unrolled), tuple and chained assignments, `divmod`, `abs`, `int`, `bool`, `min`/`max` of three or more arguments, `**`, `<<`, `>>` and `& (2**k - 1)` with literal right operands, `in` over a literal tuple, `isinstance` on an expression of a known type, `assert` and `if` on a constant, and `if` branches that fall through. The frontend stays the trusted part: `tests/test_python_desugar.py` checks every rewrite against CPython on 150 random programs (CPython runs the source as written, the semantics of `DiffProve/Python.lean` runs the desugared program) and on chosen edge cases, and seeded mistakes in the rewrites (an off-by-one mask, a wrong loop value, a dropped `and` operand, `divmod` swapped) all make it fail.

### `TheAlgorithms/Python` (`9059f70e`, strict PEP-484 as-is)

First reason of rejection, before and after the desugaring (`tests/baselines/python_corpus.py run`):

| Category | Before | After | Notes |
|---|---:|---:|---|
| Non-primitive type annotations (`list`, `float`, `dict`, `Any`, ...) | 1,494 | 1,607 | Outside `{int, bool, str}`; 113 functions had literal defaults checked first before |
| Signature (`*args`, `**kwargs`, non-literal defaults) | 416 | 142 | Literal defaults are now accepted |
| Recursive call graph | 198 | 198 | Rejected fail-closed (`termination` outside subset) |
| Missing type annotation | 193 | 206 | Untyped parameters or return; never inferred |
| External / builtin calls | 172 | 165 | `len`, `str`, `range` outside a loop, stdlib helpers, ... |
| Imperative statements (`for`, `while`, `try`, `raise`, `assert`, ...) | 113 | 292 | See below |
| Other expressions / methods / attributes / float `/` | 192 | 156 | Rejected fail-closed |
| **Accepted unmodified (in linear fragment $F$)** | **8** | **18** | **16 certified by `PyCheck`, 2 `unsupported`** |
| **Accepted unmodified (outside $F$, non-linear products)** | **3** | **5** | **5 / 5 certified by Lean 4 `proof` fallback** |

The earlier version of this table gave 147 signature rejections: that was the count for the functions named `solution` only; the script counts 416. The 292 statement rejections after the desugaring are mostly loops whose bound is not a literal: `for` over `range` with a variable bound (117), over something other than `range` (59), with a tuple loop variable (26) or with `break`/`continue` (19), more than 64 iterations (7), and `while` (30), `raise` (21), `try` (8), `match` (3). Many of them were rejected earlier for their defaults or an `isinstance` check before.

The **23 unmodified PEP-484 functions** accepted directly by Frontend A (the 12 new ones are marked with the construct that made them accepted):
- **In linear fragment $F$ (16 decided by `PyCheck`, 2 `unsupported`):**
  - `boolean_algebra/not_gate.py::not_gate(int) -> int`
  - `boolean_algebra/xnor_gate.py::xnor_gate(int, int) -> int`
  - `boolean_algebra/imply_gate.py::imply_gate`, `nor_gate.py::nor_gate`, `nimply_gate.py::nimply_gate` (`int(...)` of a `bool`)
  - `boolean_algebra/nand_gate.py::nand_gate` (`int(not (input_1 and input_2))`; `unsupported`: `and` of two `int`s is outside the model of the checker, and the Lean proof does not type-check it either)
  - `bit_manipulation/is_even.py::is_even` (`isinstance` guard, `number & 1`), `is_even_using_shift_operator` (`(number >> 1) << 1`)
  - `maths/primelib.py::is_even`, `is_odd` (`assert isinstance(...)`)
  - `hashes/md5.py::sum_32` (`(a + b) % 2**32`)
  - `dynamic_programming/smith_waterman.py::score_function` (literal defaults; `unsupported`: two string parameters compared)
  - `data_structures/binary_tree/avl_tree.py::my_max(int, int) -> int`
  - `graphs/minimum_spanning_tree_prims2.py::get_parent_position(int) -> int` (`(position - 1) // 2`)
  - `graphs/minimum_spanning_tree_prims2.py::get_child_left_position(int) -> int` (`(2 * position) + 1`)
  - `graphs/minimum_spanning_tree_prims2.py::get_child_right_position(int) -> int` (`(2 * position) + 2`)
  - `matrix/max_area_of_island.py::is_safe(int, int, int, int) -> bool` (`0 <= row < rows and 0 <= col < cols`)
  - `project_euler/problem_031/sol1.py::one_pence() -> int` / base helper
- **Outside $F$ (5/5 non-linear two-variable products, accurately classified and certified by Lean 4 `proof`):**
  - `backtracking/word_search.py::get_point_key(int, int, int, int) -> int` (`len_board * len_board_column`)
  - `project_euler/problem_001/sol2.py::solution(n: int = 1000)` and `problem_006/sol2.py::solution(n: int = 100)` (literal defaults)
  - `project_euler/problem_045/sol1.py::hexagonal_num(int) -> int` (`n * (2 * n - 1)`)
  - `project_euler/problem_091/sol1.py::is_right(int, int, int, int) -> bool` (`x1 * x1 + y1 * y1`)

Each accepted function is also checked against a refactoring of itself: its body moves into a helper `<name>_impl`, which the endpoint calls with keyword arguments. `PyCheck` certifies 16 of these equivalences and the generated Lean proofs the 5 outside $F$; the 2 `unsupported` functions above are certified by neither engine.

What stays refused on purpose: `while` loops and `range` with a bound that is not a literal (unrolling needs a known, small iteration count), `break` and `continue`, exceptions (`raise` in a reachable branch, `try`, `assert` on anything but a constant), floats, containers (`len`, `sum`, subscripts), tuple returns (the IR returns one `int`, `bool` or `str`), recursion, and type inference for unannotated parameters: the corpus is scanned as written, and only the stdlib scenarios below supply annotations explicitly.

---

## 2. Differential Evolution Scenarios on CPython Standard Library Functions

In CPython `Lib/`, most pure scalar helpers predate PEP-484 (`1,090` of `1,609` top-level functions lack type annotations), while `Lib/token.py` (`ISTERMINAL`, `ISNONTERMINAL`, `ISEOF`) already carries `x: int -> bool` annotations. Across 20 core stdlib modules (`calendar`, `_pydatetime`, `token`, `operator`, `stat`, `locale`, `platform`, etc.), **46 top-level functions** have bodies directly inside the pure loop-free subset once primitive annotations (and integer module constants such as `token.NT_OFFSET = 256`) are supplied, and after adding arithmetic augmented-assignment desugaring (`x -= 1`, `x += 1`, ...) to Frontend A.

`tests/test_python_stdlib_corpus.py` extracts **26 real CPython stdlib functions** live from their installed `Lib/*.py` ASTs (without editing their bodies) and verifies valid evolutions, refactorings, and injected domain faults on both engines (`PyCheck` and the generated Lean 4 proofs):

1. **`calendar.leapdays` and `calendar.isleap` (`Lib/calendar.py`):**
   - Uses `y1 -= 1; y2 -= 1` and six floor divisions by `4`, `100`, and `400`.
   - Certifies full $\mathbb{Z}^2$ equivalence between CPython's in-place implementation and a helper-factored prefix count (`_leap_before(y2) - _leap_before(y1)`) in `PyCheck` with **zero `unsupported`**.
   - Certifies a contract evolution clamping inverted intervals (`y2 < y1 -> 0`) on both `PyCheck` and Lean 4 `proof`, while rejecting the classic Gregorian century bug (omitting the 400-year correction).
2. **`_pydatetime._days_before_year`, `_is_leap`, and `_cmp` (`Lib/_pydatetime.py`):**
   - Certifies guarding non-positive years (`year < 1 -> 0`) alongside an algebraic branch-order refactor of `_cmp(x, y)` and untouched `_is_leap`, and rejects an off-by-one `y = year` (instead of `y = year - 1`) bug.
3. **`token.ISTERMINAL`, `ISNONTERMINAL`, and `ISEOF` (`Lib/token.py`):**
   - Certifies widening `NT_OFFSET` from `256` to `512` on `ISTERMINAL` while preserving `ISNONTERMINAL` and `ISEOF`, and rejects an undeclared simultaneous edit to `ISNONTERMINAL`.
4. **`operator` scalar operators (`Lib/operator.py`, 18 functions):**
   - **12 linear functions** (`add`, `sub`, `iadd`, `isub`, `neg`, `lt`, `le`, `eq`, `ne`, `gt`, `ge`, `not_`) are classified in $F$ and certified by `PyCheck` with **zero `unsupported`**.
   - **2 non-linear two-variable products** (`mul`, `imul`) are classified outside $F$ and certified by the Lean 4 `proof` fallback alongside a widened endpoint.
   - **4 variable-divisor functions** (`floordiv`, `mod`, `ifloordiv`, `imod`) fail closed with `UnsupportedPythonError` because `b == 0` can raise `ZeroDivisionError`.

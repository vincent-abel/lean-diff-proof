# Agent loop

`scripts/agent_loop.py` runs a closed loop between an AI agent and the verified Python checker of
[diffprove-check.md](diffprove-check.md) (section Python). The agent is any OpenAI-compatible chat
endpoint (`POST {base_url}/chat/completions`), for example a local `llama-server`. The code is in
`src/lean_diff_proof/agent_loop/` and, besides the frontend and the checker, uses the standard library only.

## What one task is

A task is a function and an instruction:

| instruction | the agent sees | its answer is checked against |
|---|---|---|
| `optimize` | the function | the function |
| `refactor` | the function | the function |
| `simplify` | the function | the function |
| `fix_bug` | a variant with one seeded bug | the original function (the contract) |
| `evolve` | the function and a change request in words | the function and a hidden oracle intent |
| `branchfree` | the function | the function; no `if` and no conditional expression in the answer |
| `closedform` | a function with a literal loop | the function; no loop in the answer |
| `wide` | the function, and a hint about negative and very large inputs | the function |

`--instructions` defaults to the first four, as before the others existed. `branchfree` applies to a
function that branches (itself or a helper that it calls), `closedform` to one with a loop, `wide` to
one with an `int` parameter and a comparison, a `//` or a `%`; an `evolve` task needs a spec (below).
The constraint of `branchfree` and `closedform` covers the answer and every helper that it reaches, the
shown ones included: an answer that breaks it gets the verdict `constraint` and is not checked. `wide`
asks the same as `optimize`; the hint is the only difference, so that the two can be compared.

The seeded bug of a `fix_bug` task is an integer constant changed by one, a comparison changed by one
(`<` and `<=`, `>` and `>=`), or a constant multiplied by ten. The first variant, in that order, that the
checker refutes with a counterexample confirmed by CPython is used; a function with no such variant
among its first eight has no `fix_bug` task. The agent is told that there is an off-by-one error or a
wrong constant, not where, and not the failing input.

The helpers that the function calls are shown to the agent, and stay available to its answer. The
answer may also define new helpers, or replace shown ones.

### Evolutions

An `evolve` task (`agent_loop/evolve.py`) asks for a change, not a rewrite: the agent reads the function
and a request such as "Values that differ by exactly 1 now compare as equal (return 0). Nothing else
changes." The request has a hidden oracle, an intent of the format of the Python frontend (one entry of
`changed_endpoints`: `valid_input`, `unchanged_when`, and `delta_output`, `output_range` or
`changed_from`). The answer and the original are checked against it by the verified checker: on every
valid input, the answer stays in the output range, returns `delta_output` where `unchanged_when` is
false, differs from the original somewhere there (`effectiveness`), and returns what the original
returns wherever `unchanged_when` is true. With `delta_output` and no `valid_input`, as in most specs,
this fixes the answer on every input: a certificate means that the answer is exactly the requested
change.

The prompt has the request and the function, never the intent. A refutation goes back to the agent: an
input that the request does not cover, with the result of the original and that of the answer; an
input that it covers, with the requested result; a result outside the range; or, as the verdict
`ineffective`, the fact that the answer does not change anything where the change applies (or never
reaches the new bound of the range). Each refuting input is replayed in CPython on the two versions
and the intent; one that CPython does not confirm is a `checker_bug`.

There are 37 specs, each with a reference answer that the checker certifies and with the original
refuted (`tests/test_agent_loop.py` checks both):

- 9 reuse the intents of the fixtures: `examples/python_api/intent.yaml`, `BILLING_INTENT` and
  `WINDOW_INTENT` of `tests/test_python_realistic.py` (read from those files), and those of
  `tests/test_agent_repair_scenarios.py`, `tests/test_python_stdlib_corpus.py` (3),
  `tests/test_python_checker.py` and `tests/test_e2e.py` (copied, with the function when no task source
  has it);
- 28 are new, on the functions of the `corpus` source (20) and of the fixtures (8): one threshold changed,
  one special case added, the rounding direction changed, an output capped or saturated, a wrap-around
  added, a new tier or plan.

## The rounds

Each round is one call to the agent, with the whole conversation so far. The answer is checked:

1. the code is the last fenced block that defines the function (`<think>` sections are dropped);
2. the function must keep its name and signature (parameter names and annotations, return annotation);
3. the contract and the answer are written as two modules where the function is the only endpoint,
   with an empty intent (the oracle intent for `evolve`), and the checker decides whether they return the
   same value on every typed input (meet the intent, for `evolve`);
4. a counterexample is run again in CPython on the two modules (and the intent, for `evolve`).

| verdict | meaning | what the agent is told next |
|---|---|---|
| `certified` | equivalent on every input, by the verified checker | nothing: the task ends |
| `counterexample` | an input where they differ, confirmed by CPython | the call and both results |
| `unsupported` | outside the subset of the frontend, or no verdict from the checker | the reason |
| `ineffective` | an `evolve` answer that changes nothing where the change applies | that the change is missing |
| `out_of_fragment` | the answer leaves the fragment F, and the checker gave no verdict | the construct and the reason |
| `constraint` | a `branchfree` or `closedform` answer with a branch or a loop; not checked | the construct |
| `parse_failure` | no code block, invalid Python, no such function, or a changed signature | the reason |
| `checker_bug` | a counterexample that CPython does not confirm | nothing: the task ends |
| `agent_error` | the endpoint gave no usable answer (network, HTTP status, malformed body) | nothing: the task ends |

An answer outside F that the checker still decides keeps its verdict: the theorems of the checker do
not depend on F, which only says where the checker is complete. The task also ends after
`--max-rounds` rounds (3 by default).

## Running it

Copy the committed configuration to its local name, which `.gitignore` excludes, and set the real
values there:

```sh
cp agent_loop.json agent_loop.local.json
$EDITOR agent_loop.local.json
python3 scripts/agent_loop.py --list            # the tasks, without calling the agent
python3 scripts/agent_loop.py                   # every task, results under ~/.cache
python3 scripts/agent_loop_report.py ~/.cache/lean-diff-proof/agent-loop/<run>
```

The configuration keys are `base_url`, `model`, `api_key` (optional), `temperature` (`null` to leave it
out), `max_tokens` (`null` to leave it out) and `timeout_s` (per call). Keys that start with `_` are
comments; any other key is an error. Each value is chosen in this order:

1. the environment: `AGENT_LOOP_BASE_URL`, `AGENT_LOOP_MODEL`, `AGENT_LOOP_API_KEY`;
2. the file of `--config` or of `AGENT_LOOP_CONFIG`, else `agent_loop.local.json`, else `agent_loop.json`,
   whose values are mockups (`https://example.com:8080/v1`, the model `model`); a notice says when it is used;
3. without any file, `http://127.0.0.1:8080/v1` and the model `model`.

The key is sent as `Authorization: Bearer ...` and never written to the results.

| option | default | meaning |
|---|---|---|
| `--results DIR` | `~/.cache/lean-diff-proof/agent-loop/<UTC time>-<model>` | results directory; a run appends to its log |
| `--source SPEC` | `fixtures` | task source, see below |
| `--instructions LIST` | all four | for example `optimize,fix_bug` |
| `--max-rounds N` | 3 | agent calls per task |
| `--match REGEX` | | only the tasks whose id matches, such as `^api_v1:` or `/fix_bug$` |
| `--limit N` | | at most N tasks |
| `--checker-timeout S` | 60 | seconds for one call of the checker |
| `--list` | | print the task ids and stop |

The ids of the tasks are `<origin>:<function>/<instruction>`, with a short digest after the function
when two different functions of an origin have the same name.

## Task sources

A task source is an iterable of `FunctionCase` (`agent_loop/check.py`): an id, the name of the
function, its definition and the definitions of the helpers that it calls, callees first.

- `fixtures`: the functions of `examples/python_api/` and of the module texts in the Python test files
  (`tasks.FIXTURE_FILES`) that are in the fragment F with all their parameters unknown, as
  `python_fragment.in_complete_fragment` classifies them, without repetition;
- `files:A.py,B.py`: the same selection on other files, a module of the subset or a file whose string
  constants are such modules;
- `corpus` (`agent_loop/corpus.py`): the functions of TheAlgorithms/Python that the frontend accepts as
  they are written ([python-corpus.md](python-corpus.md), checkout under `~/.cache/python-corpus` or
  `PYTHON_CORPUS_DIR`), and the 20 standard-library functions in F of
  `tests/test_python_stdlib_corpus.py`, with the annotations and inlined constants of that test. As
  for `fixtures`, a function must be in F with at least one parameter, which leaves out the 5 functions
  outside F and `one_pence` (no parameter); the source also drops `nand_gate` and `score_function`,
  which the checker does not decide even against themselves. That leaves 15 functions of
  TheAlgorithms/Python and 35 in all, shown as written (docstrings included), not desugared. Without
  the checkout, a notice says so and only the standard library is used;
- `loops`: 12 small functions written for `closedform`, each with a `for` loop over a literal `range`;
- `evolve`: the functions of the evolution specs, from `fixtures`, `corpus` and the tests named above;
- `package.module:name`: `name` in an importable module, a list of `FunctionCase` or a function that
  returns one. This is how a corpus of real functions plugs in;
- several of them joined by `+`, such as `fixtures+corpus+loops`, without repeating a function.

## Results

The results directory holds `agent_loop.jsonl`, one JSON object per line, and `work/`, with the modules
that the checker read in each round (`v1.py` is the contract, `v2.py` the answer) and those of the
seeded variants.

| `type` | keys |
|---|---|
| `run` | `time`, `agent` (the configuration without the key), `max_rounds`, `checker_timeout_s` |
| `task` | `task_id`, `instruction`, `function`, `case_id`, `origin`, `contract`, `helpers`, `shown`, `seeded` (the description, source and counterexample of the seeded bug, or `null`), `oracle` (for `evolve`: the slug, request, intent and origin of the spec, or `null`) |
| `round` | `task_id`, `round`, `prompt` (the last user message), `reply`, `code`, `verdict`, `reason`, `fragment`, `counterexample`, `checker_status`, `timings_ms` (`agent`, `check_total`, `checker`, `replay`), `usage`, `finish_reason` |
| `task_end` | `task_id`, `rounds`, `verdicts`, `end`, `certified_round` |

A counterexample is `{"call", "inputs", "args", "expected", "got", "confirmed", "replay"}`: `expected`
is the result of the contract in CPython, `got` that of the answer. For `evolve` it also has
`obligation` (`non_regression`, `exact` or `range`) and `original`, the result of the original;
`expected` is then what the intent allows there, and further refuting inputs of the same round are
under `others`.

`scripts/agent_loop_report.py DIR` prints one row per task and these totals (`--json` for all of them):

- certified at round 1, certified after feedback, never certified, and the same for each instruction;
- counterexamples, those confirmed by CPython, and checker bugs (counterexamples not confirmed);
- the checker unsupported rate: rounds `unsupported` or `out_of_fragment` among the rounds that reached
  the checker (all but `parse_failure` and `agent_error`);
- for the seeded bugs: tasks, bugs caught (at least one answer got a confirmed counterexample) and bugs
  fixed (an answer was certified);
- for the evolutions: tasks, caught (an answer was refuted, by a confirmed counterexample or as
  `ineffective`) and fixed (certified in a later round);
- `ineffective` rounds and rounds against the constraint of the instruction;
- the agent of each run in the log (model, endpoint, reasoning effort).

## Real run on the four original instructions

The same agent (`qwen4`, local server, one request at a time, at most 3 rounds, run on 2026-12-14) on the
97 tasks of the `fixtures` source: 26 each for `optimize`, `refactor` and `simplify`, and 19 `fix_bug`
tasks with a seeded bug. Reasoning effort `low`:

| instruction | tasks | round 1 | after feedback | never |
|---|---|---|---|---|
| `optimize` | 26 | 24 | 2 | 0 |
| `refactor` | 26 | 23 | 3 | 0 |
| `simplify` | 26 | 24 | 2 | 0 |
| `fix_bug` | 19 | 14 | 4 | 1 |
| all | 97 | 85 | 11 | 1 |

4 counterexamples, all confirmed by CPython (no checker bug); the checker answered `unsupported` or
`out_of_fragment` in 10 of 110 checked rounds (9.1 %); 4 of the 19 seeded bugs were caught by a
counterexample and 18 were fixed. The one task that was never certified is a server timeout (600 s) on
`api_v2_overflow`. At the default effort of the server, an earlier run of the same 97 tasks gave 86 at
round 1, 7 after feedback and 4 never (3 timeouts and `api_v2_noop`). A first attempt at effort `low`
failed on all 97 tasks (connection refused: the server was stopped) and is not counted.

## Real runs on the new kinds

Agent: `qwen4` on a local server, one request at a time, `--max-rounds 3`, temperature 0.2, run on
2026-12-14. The numbers are those of `scripts/agent_loop_report.py`.

| instruction | effort | tasks | round 1 | after feedback | never | counterexamples (confirmed) |
|---|---|---|---|---|---|---|
| `evolve` | low | 37 | 36 | 1 | 0 | 1 (1) |
| `evolve` | none | 37 | 35 | 2 | 0 | 2 (2) |
| `closedform` | low | 12 | 12 | 0 | 0 | 0 |
| `wide` | low | 16 | 15 | 0 | 1 (never answered) | 0 |
| `branchfree` | low | 31 | 15 | 7 | 9 (6 agent errors) | 0 |

- No checker bug: all 3 counterexamples were confirmed by CPython.
- `evolve` is where the loop does work. The 3 refutations are `compute_quota/evolve:enterprise_16gb`
  at both efforts and `bucket/evolve:negative_round_down` at effort none: the model changed the
  function in a way that the request did not ask for, and fixed it once it was shown an input. Most
  requests are small and clear, so a strong model gets them right the first time: 71 of 74 runs.
- `branchfree` is the hard one. The checker answered `unsupported` in 29 of 51 rounds (56.9%): the
  rewrites use arithmetic on booleans, min/max chains or comparisons that the decision procedure does not
  decide exactly. `unsupported` is not a refutation, so the agent is told to write something simpler;
  7 tasks got there, 9 did not, 6 of them ending in an agent error (a timeout of the server, 600 s) in a
  later round. This run was stopped before its rerun of the timeouts.
- `closedform` is easy for a 35B model on 12 small loops (all certified at round 1).
- `wide`: the hint changes nothing here, since `optimize` already certifies these functions. The one
  task that is `never` has 0 rounds, because the run ended before it was asked.
- The `corpus` source was run only on 8 tasks (4 instructions on 2 functions of
  TheAlgorithms/Python: 7 round 1, 1 after one `unsupported`), then the run was stopped to free the
  GPU. It is not a result.

The limits are the usual ones, and more: the evolve specs and their reference answers were written by
the author of the checker, a request is a one-line sentence on a small function, and each configuration
was run once.

To reproduce: `scripts/agent_loop.py --source corpus+fixtures+loops --instructions evolve --max-rounds 3`
with `AGENT_LOOP_REASONING_EFFORT=low`, and the same with `branchfree`, `closedform` and `wide`.

## What a run shows, and what it does not

- `certified` means that the answer and the contract return the same value on every input of their
  types (unbounded integers, all strings, both booleans), by the theorems of the checker
  (`PyCheck.check_certified`). What is trusted, and not proved, is the same as for
  `lean-diff-proof verify --engine compiled`: the translation of the modules to the request, the
  decoding of the request, and the compilation of the checker.
- The claim is about the model of `DiffProve/Python.lean`. The Python subset is chosen so that the model
  is the behaviour of CPython on it, and every counterexample is checked in CPython, but a certificate
  is not a test run.
- The text of the agent is untrusted. Only the code block is used, and only after the frontend has
  accepted it as a module of the subset (no imports, globals or other builtins, no loops but `for` over a
  `range` of at most 64 literal values); it is then run in CPython, with no builtins but `min`, `max`,
  `abs`, `int`, `bool`, `str`, `pow`, `divmod`, `range`, `isinstance` and the builtin classes that
  `isinstance` may test, on the counterexamples only.
  Explanations and claims in the reply are ignored.
- A counterexample proves that the answer is wrong; a `checker_bug` would be a bug in the checker or in
  the translation, and stops the task instead of telling the agent something false.
- `unsupported` and `out_of_fragment` prove nothing either way.
- A `fix_bug` task certifies that the answer is the original function, the contract; it says nothing of
  whether the original is what a user wants.
- The loop measures an agent on small functions of the fragment F. It does not show anything about code
  outside the subset.

## Tests

`tests/test_agent_loop.py` runs the whole loop against a stub endpoint (`http.server` on a port that the
system picks, on `127.0.0.1`) with scripted replies: a correct rewrite, a wrong one then a corrected one,
a reply with no code, a rewrite outside F, an HTTP error, and a fake checker answer that CPython does not
confirm. For the other kinds: an `evolve` answer that changes nothing, then one with a regression, then
one out of the range, then a correct one; a wrong value in the delta region; a fake refutation of an
evolution that CPython does not confirm; a `branchfree` answer with a conditional expression, then one
with a branch in a new helper; a `closedform` answer that keeps the loop, then one wrong on negative
inputs; the hint of `wide`. It also checks that no prompt of an `evolve` task holds its intent, that
every spec is met by its reference and not by the original, and the `corpus` and `loops` sources. It
makes no other network call.

# Scalability benchmark

`run_benchmarks.py` measures how verification time grows with the size of a configuration. It
compares two Lean proof strategies (`naive` and `compositional`), the compiled checker
(`compiled`), and, for firewalls, an SMT baseline built on Z3.

To reproduce the paper's scalability table (3 runs per configuration, 30 s timeout):

```sh
(cd lean_core && lake build && lake build diffprove-check)
PYTHONPATH=src python3 benchmarks/run_benchmarks.py --repeats 3 --timeout 30 --baseline none
```

To time the `compiled` mode alone on the nginx families, up to 1000 routes:

```sh
PYTHONPATH=src python3 benchmarks/run_benchmarks.py --domain nginx --modes compiled \
    --families routes,mixed --sizes 10,100,200,500,1000 --repeats 3 --timeout 30 --baseline none
```

## Running

Build the Lean library once, then run the script from the repository root:

```sh
(cd lean_core && lake build)
PYTHONPATH=src python3 benchmarks/run_benchmarks.py
```

The Z3 baseline needs the `z3` Python module (package `z3-solver`). Without it, the script prints a
notice and runs the Lean modes only.

| Option | Default | Meaning |
| --- | --- | --- |
| `--domain firewall\|nginx\|all` | `all` | Domains to run |
| `--sizes 10,50,...` | `10,50,100,200,500` | Number of rules or routes in V1 (at least 3) |
| `--repeats N` | `5` | Runs per configuration |
| `--timeout S` | `60` | Time limit of one run, in seconds |
| `--out DIR` | `results` next to the script | Output directory; files from an earlier run are overwritten |
| `--baseline z3\|none` | `z3` if installed | SMT baseline for the firewall domain |
| `--modes naive,compiled,...` | all | Modes to run, among `naive`, `compositional`, `compiled` (formerly `symbolic`) and `z3` |
| `--families routes,mixed,...` | those of the paper's table | Families to run; `mixed` is not in the table |

With the defaults, a configuration that always times out takes five minutes. For a quick check, use
`--sizes 10 --repeats 1`.

## Inputs

All inputs are synthetic and deterministic. `N` is the size of V1.

- **firewall / disjoint**: rules with distinct, non-overlapping /24 sources. The new rule comes after
  all of them, just before the final DROP.
- **firewall / overlap**: /24 sources followed by the /16 that contains them, on shared ports, with
  ACCEPT and DROP mixed. The new rule is inserted in the middle. The rules before it are disjoint from
  the delta; a later DROP covers the delta.
- **nginx / routes**: exact routes, one of which gets a larger body limit.
- **nginx / mixed** (only with `--families`): the same, with the routes split in four kinds: exact,
  prefix, `^~` and regular-expression locations.

## Modes

- **naive**: the Lean frontend with `compositional=False`. The proof unfolds both configurations in
  full and leaves the goal to general tactics. It is an ablation, not a competing tool, and it can
  fail on valid evolutions.
- **compositional**: the Lean frontend with `compositional=True`, as the generated proofs of
  `--engine kernel`. The proof uses the congruence and prefix-skipping theorems of `lean_core`.
- **compiled**: the compiled Lean checker binary (`diffprove-check`, `--engine compiled`).
- **z3** (firewall only): the script encodes V1 and V2, as parsed by the firewall frontend, into
  bit-vector formulas and checks the same three obligations: safety on the delta, one effectiveness
  witness, and non-regression outside the delta. Each one holds when its negation is unsatisfiable.
  This mode trusts the solver and the encoding; it produces no proof checked by the Lean kernel.

## Outcomes

- `proved`: every obligation was proved.
- `failed`: the tool finished without proving every obligation. This includes Lean stopping at one of
  its own limits, such as the heartbeat or recursion limit.
- `timeout`: the run reached `--timeout`.

## Timings

Timings are wall-clock, for one complete run: parsing the input files, generating the proof or the
formulas, and checking them. For the Lean modes this includes starting Lean and loading the library
in a new process for each run. Z3 runs inside the Python process, so its timings include no start-up
cost; keep this in mind when comparing small sizes.

For the Lean modes, `--timeout` limits the Lean process. For Z3, it covers the whole run; the solver
may overshoot it slightly. A run that times out is counted with its elapsed time in the median,
minimum and maximum.

## Output files

- `results.csv`: one row per run, with its time, its outcome and the obligations that were not proved.
- `summary.csv`: one row per domain, family, size and mode, with the number of runs per outcome and the
  median, minimum and maximum time. The outcome is `mixed` when the runs disagree.
- `table.tex`: the summary as a `booktabs` tabular, with each cell as median [min--max] in milliseconds.
- `environment.txt`: Lean, Python and Z3 versions, CPU model and core count, all read at run time, plus
  the repeat count and the timeout.

## Real firewalls

Some tests read rulesets from the public corpus of Diekmann et al. Its licences, mostly
CC BY-NC-SA 3.0, restrict reuse, so it is downloaded and never committed:

```sh
python3 scripts/fetch_corpus.py
```

The script checks out one pinned commit in `benchmarks/corpus/`, or in the directory given by `--dir` or
the `LEAN_DIFF_PROOF_CORPUS` environment variable. Without the corpus, those tests are skipped.

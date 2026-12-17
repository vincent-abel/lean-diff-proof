# `diffprove-check`

`diffprove-check` is the native program behind `--engine compiled`. It runs the symbolic checkers of
`lean_core/DiffProve`, which have soundness and completeness theorems against the models of
`Network.lean`, `Http.lean` and `Python.lean`. Build it with `lake build diffprove-check` in `lean_core`; the Python
code builds it when it is missing or older than its sources.

It reads one JSON object on the standard input and prints one JSON object on the standard output.

| exit code | meaning |
|---|---|
| 0 | the request is well formed, whatever the answer is |
| 2 | the request is malformed: `{"status": "error", "reason": "..."}` |

With `--serve`, it answers one request for each line of the standard input, with one line each, until the
end of the input. A malformed line gets an `error` answer, and the next lines are still answered. For the firewall and nginx kinds, it keeps the evaluation of recent inputs (firewall partitions and
searches, or nginx server trees and pre-explored difference and outcome boxes, whose cached search is proved
sound and complete by `Cli.checkServersCached_absent_iff` and `Cli.checkRegionsCached_certified_iff`): a
repeated request about the same inputs does not pay for them again, and the answers are the same. With this
proved binary, the 36-test `tests/test_infer_nginx.py` module runs in 20.0 s wall-clock (19.9 s unittest
time), down from 178 s before caching.
A request may carry its inputs in full. The checker decodes them and reuses a kept evaluation only when
the decoded inputs (`kind`, `main`, `old`, `new`) are equal to those it was computed from, by decidable
equality on the model types (which does not walk two rulesets that are one value in memory,
`Cli.sameRuleset_eq`). The searches kept with a firewall evaluation are keyed by their kind (on
decisions only, as `compare: decisions` asks, or on the full result) and by their decoded region
(`FirewallStatefulSym.pktsBeq`, which implies equality), not by the text of the request. A kept
evaluation is therefore always the evaluation of the inputs of the request, and a kept search the search
of its region in it (`Cli.ServeCache.Valid`, `Cli.MemoValid`). From a valid cache, `Cli.runCached_fst`
proves that the serve mode prints the answer of a single run, and `Cli.runCached_valid` that the cache stays
valid.

A serve session may also hold rulesets that the client sends once and names, so that later firewall
requests do not carry them again. The line

```text
{"kind": "define", "name": "r1", "ruleset": {"policy": "accept", "depth": 2, "chains": [...]}}
```

decodes the ruleset (as `old` and `new` are decoded) and answers `{"status": "defined", "name": "r1"}`, or
an `error` when it does not decode. The session then keeps the JSON value sent with the ruleset decoded
from it, the 16 most recent definitions (a new definition of a name replaces the old one). In a later
request of kind `firewall`, `firewall_stateful` or `firewall_intent`, `old` or `new` may be such a name, a
string, in place of a ruleset: it stands for the value defined under it, and the checker takes the
ruleset that it decoded from that value, without reading or comparing it again. A name that the session
does not define is not a ruleset, and the request gets an error. The binary never answers for a ruleset
that it did not decode from a value that the client sent in the session: every kept ruleset is the
decoding of the value kept with it (`Cli.Session.Valid`), `CliSpec.runSession_fst` proves that the answer
to a request is that of a single run to the request with each name replaced by the value defined under it,
and `CliSpec.runSession_valid` that the session stays valid (`CliSpec.define_valid` for a definition). A
session that defines nothing answers as `runCached` (`CliSpec.decodeBy_ruleset`).

The Python client (`symbolic._Server`) defines each ruleset once in each live checker, keyed by its
whole JSON text, and then sends its name; the names are never reused, and it forgets them in the order
the checker does. The rulesets of an inference are written to text once (`symbolic.JsonText`, whose text
cannot change after it is written), so that each request does not write them again. The client only uses
a digest of the content to choose which live checker gets a request.
It also keeps the answers to the last intent requests by their whole text, so that an identical request,
such as the verification that `infer` prints after the one that it makes, is not sent again.

A firewall intent is answered on several threads: the obligations of the changes are searched at the same
time, and so are the regression and the comparison of the persistent state. These two searches cover the
whole hook, so they are cut by input and then output interface (`Cli.splitRegions`, which covers the same
packets by `CliSpec.mem_splitRegions`), and the parts are searched at the same time
(`FirewallStatefulSym.parFindSome`). With the stateful checker, one search first compares both the decision
and the persistent state outside the changes (`FirewallPrepared.quiet`); when it finds nothing, the search
for a regression and, with `state_changes: allowed`, the comparison of the persistent state are not made,
since they would find nothing either (`CliSpec.quiet_sound`). The answer is that of the searches on one
thread (`Cli.answerIntentPar_eq`), so `CliSpec.firewallIntent_complete` is unchanged. A search cut in parts
computes every part, even when an early one has an answer, so only the searches of an intent, which usually
have none, are cut; the searches of the other requests stay on one thread.

## What the printed status means

`lean_core/DiffProve/CliSpec.lean` states the theorems at the level of the program. `Cli.run` is the
decoding of the request (`Cli.decode`, into a `Cli.Request`) followed by its answer (`Cli.answer`).
`Cli.Holds j` is the contract that the JSON request `j` denotes, defined on the decoded request
(`Cli.Request.Holds`):

| kind, mode | `Holds` |
|---|---|
| `firewall`, `equiv` | every valid packet gets the same decision from both rulesets |
| `firewall`, `evolution` | `CertifiedEvolution (FirewallSym.mkContract v1 v2 valid delta safety)`, and a valid packet of `valid`, `delta` and `witness_region` whose decision changes |
| `firewall_stateful`, `equiv` | every valid packet gets the same decision from both rulesets and leaves the same persistent state (`Network.evalRulesetFull`) |
| `firewall_stateful`, `evolution` | `CliSpec.StatefulContract`: `CertifiedEvolution (FirewallStatefulSym.mkFullContract f1 f2 valid delta safety)` on the decision and persistent state `f1`, `f2` of each version, and, unless `state_changes`, the same persistent state for every valid packet of the delta (`FirewallStatefulSym.StateKept`); and a valid packet of `valid`, `delta` and `witness_region` whose decision or persistent state changes |
| `firewall`, `firewall_stateful`, `evolution` with `compare: decisions` | as `firewall`, `evolution`: decisions only |
| `firewall_intent` | `Intent.FwIntent.Holds main old new i`: the meaning of the intent `i` (section Firewall intents); with `stateful`, also `Intent.StateKept` on `Intent.FwIntent.keptRegion` |
| `nginx_intent` | `Intent.NgIntent.Holds Sendable old new i`: the meaning of the intent `i` (section Nginx intents) |
| `nginx`, `equiv` | every request that a client can send (`Sendable`) gets the same outcome |
| `nginx`, `evolution` | `CertifiedEvolution (regionContract old new delta safety)`, and with `witness_region`, a request of the delta and of that region whose outcomes visibly differ |
| `python` | `PyCheck.Certified` |
| `python_eval` | never: this kind prints values |

For `run j = .ok entries`, with `statusOf entries` the text of the key `status`:

- `Cli.run_sound`: `certified` implies `Holds j`;
- `Cli.run_refutes`: `counterexample` implies `¬ Holds j`;
- `Cli.run_complete`: unless the status is `unsupported`, it is `certified` exactly when `Holds j`.

### The static fragment

`run_complete` says "complete when it answers". `Request.fragment` (in `Cli.lean`) gives a fragment
on which it always answers, computed from the inputs of the request without any search:

- `Cli.run_complete_fragment`: if `decode j = .ok r` and `r.fragment = true`, the status is not
  `unsupported`, and it is `certified` exactly when `Holds j`.

| kind | `Request.fragment` | theorem |
|---|---|---|
| `firewall`, `firewall_stateful` | `firewallFragment`: every called chain exists and calls are nested at most `depth` deep (`callsOk`), and every rule is in `isStatelessChains`, or `isStatefulChains` with the keys of the `recent` lists and the flags of the ip sets | `firewall_complete_static`; `prepareFirewall_reason_eq_none` shows that this is exactly when the checker evaluates the rulesets, so for the firewall the run-time condition was already static |
| `firewall_intent` | `firewallIntentFragment`: the same for the two rulesets and, for `preserve_earlier_rules` and `delta.limit`, for the reference version and V2 (with the stateful checker if the stateless one does not apply) | `firewallIntent_complete_static` |
| `nginx` | `nginxFragment`: the trees that the searches explore are static (`Tree.static`): they cannot reach an unsupported construct (`fail`) on any branch, and their questions to the environment (files, directories, uninterpreted patterns) are pairwise compatible, so `Box.addPos` and `Box.addNeg` never fail. These trees are built from the locations, the regions and the obligations only | `nginx_complete_static` |
| `nginx_intent` | `nginxIntentFragment`: the search of a difference is static, as for `nginx`, and so is every search of the claims of the intent (`intentStatic`, which follows `intentChecks`: each `lookIn` of a region by `Tree.static` of its tree, each search of a change by a test of its region that asks nothing of the environment) | `nginxIntent_complete_static` |
| `python` | `false` | none |

The Nginx predicate follows every branch of the trees, also those that the exploration leaves out
because no request reaches them. So it is stricter than the run-time condition (a construct that no
request reaches counts), and its cost can be exponential in the number of locations where the search is
linear: `diffprove-check --fragment` prints it with the answer (key `fragment`), for the tests and for the
measures of `docs/coverage.md`, and the checker itself never computes it. An automaton over the limits of
`DFA.Machine.toDFA` is a construct that the tree reaches, so it is outside the fragment; it cannot be
told apart from the inputs more simply than by building the automaton.

The packet printed with a firewall counterexample is a witness (`Cli.firewall_difference_witness`,
`Cli.firewall_counterexample_witness`); for nginx, the request printed is the one of
`Cli.checkServersCached_found`, `Cli.checkRegionsCached_safetyViolation` and
`Cli.checkRegionsCached_regression`; for Python, `PyCheck.check_refuted`.

What remains trusted in the program: `Json.parse` (the text read into a `Json` value), `Json.compress`
(the answer printed from its entries), the IO loops of `main` and `serve` (which read lines, print one
answer for each, and pass the session from one request to the next), the pointer comparison of
`withPtrEq` in `Cli.sameRuleset` (part of the Lean runtime), and the Lean compiler. The decoding of a
`Json` value into a request, the answer, the cache and the defined rulesets of the serve mode and the status
are proved.

What remains trusted around the program, for `--engine compiled`:

| part | where | what it does |
|---|---|---|
| parsers of the configurations | `frontends/firewall.py`, `frontends/nginx.py` | the rulesets and servers of the request, from the files |
| YAML parsing and resolution of the firewall intent | `firewall_changes.parse_intent` and its `_parse_*` functions (`changes`, about 180 lines); `frontends/firewall._validate_intent`, `_validate_intent_entry`, `cidr_to_range`, `PROTO_NUMBERS` and `_Evolution._declared_bucket` (`delta`) | the YAML file is read, and each value resolved to numbers: CIDR blocks to address ranges, ports to ranges, names of protocols and ICMP types to numbers, TCP flags to masks, MAC addresses to numbers, the rate of `delta.limit` to the number of its bucket in the rulesets |
| writing of the resolved intent | `firewall_changes.intent_json`, `header_json` (35 lines), `symbolic.invariant_json` and `FirewallProblem.__init__` (30 lines) | the request `firewall_intent`, with the keys of the YAML file |
| YAML parsing and resolution of the nginx intent | `nginx_changes.parse_intent`, its `_parse_*` functions and `_overlap` (`changes`, about 220 lines); `frontends/nginx._resolve_delta`, `_delta_limits`, `_static_location`, `_resolve_invariants` and `NginxServer.select_definite` (`delta`, about 65 lines) | the YAML file is read, and each value resolved: the names of the servers to indexes, sizes to numbers of bytes, the location that a claim names to its context id and body limit |
| writing of the resolved nginx intent | `nginx_changes._answer_json`, `_header_json`, `_directive_tables`, `_directives_of`, `ChangesProblem.request`, `_limit` (about 115 lines), the end of `symbolic.NginxProblem.__init__` (about 35 lines) | the request `nginx_intent`; for a claim about directives, the tables that number the contexts by their directives without the listed ones |

The translation of a firewall intent to the searches of the checker is in Lean, and proved: the regions of
the fields, the hook of the chain, the claims of each change, the overlaps, and the two-request reduction of
`preserve_earlier_rules` and `delta.limit` (section Firewall intents). So is the translation of an nginx
intent: the regions, the outcome lists, the claims about directives, `partial` and the invariants (section
Nginx intents).

## Engines

| `--engine` | what decides | what the verdict relies on |
|---|---|---|
| `kernel` | generated Lean proofs; when a firewall rule can change the persistent state, the claim on that state is decided by the stateful checker evaluated by the kernel in a second file (`symbolic.firewall_proofs_with_state`); when no proof can be generated, the checker evaluated by the Lean kernel in a generated file (`symbolic.check_in_kernel`); for an intent with `changes`, the answer of `Cli.run` to the request, evaluated by the kernel (`symbolic.kernel_answer`, below). This program is never run | the Lean kernel |
| `compiled` | this program | the theorems of the checkers and of `CliSpec.lean`, the Lean compiler, `Json.parse`, `Json.compress` and the IO loop of the program, and the Python parts of the table above |
| `auto` (default) | `compiled`, or `kernel` when `compiled` is unsupported (but for an intent with `changes`, where `kernel` evaluates the same checker, with the same fragment) | as for the engine that decided |

`lean-diff-proof verify` and `scripts/pr_verify_hook.py` both accept this option. The former names `proof`,
`symbolic` and `symbolic-kernel` are deprecated aliases of `auto`, `compiled` and `kernel`: they still work
and print a notice. Each report ends with an `Engine:` line that names the engine and the component that
decided (`compiled`; `kernel` with generated proofs; `kernel` with the checker), what the verdict relies
on, and, after a fallback, why the compiled checker gave no verdict. For a `delta`, the checker evaluated by
the kernel proves or refutes the evolution as a whole: a rejection rejects every obligation and gives no
counterexample. For `changes`, see the next section.

### Cost and trust of the two engines

`compiled` and `kernel` run the same proved checker and agree on every target the kernel decides. `compiled` is fast (`examples/nginx`: 0.4 s, 127 MB; the real Nginx histories are within reach); `kernel` takes seconds to a minute and a few GB (`examples/nginx`: 10 to 13 s, 2.2 to 2.5 GB) and does not reach the real histories (see the step-0 measurements below). The kernel engine is not fully optimised (more compact certificates, certified regex automata, proofs split into small declarations remain), but even optimised it stays slower and hungrier than the compiled program by nature: the kernel reduces immutable terms, has no machine integers or arrays beyond a few accelerated literals, never updates in place and frees nothing before the end of a declaration. In exchange, a `compiled` verdict is as sound as a `kernel` verdict up to a bug in the Lean compiler and runtime and the JSON/IO glue of the program; `kernel` takes the compiler out of the trusted base.

## The kernel engine on intents with `changes`

`symbolic.kernel_answer` decides the request `firewall_intent` or `nginx_intent` that the compiled program
would get, without running it:

1. The interpreter of the Lean elaborator runs `Cli.run` on the request (`#eval`, `interpreted_answer`):
   an untrusted hint, in the format of this program.
2. A generated file holds the request as a `Lean.Json` term, `req`, and states the status of `run req` and
   the booleans of each obligation (`holds`, `empty`, `replacement`, and the `holds` of the claims of a
   `partial` Nginx change) as the hint gives them: `checker_answer : kernelAnswer req = some (status,
   verdicts)`, proved by `decide +kernel`. Then `request_certified : Holds req` (`KernelRun.run_sound_of`)
   or `request_refuted : ¬ Holds req` (`run_refutes_of`): through `CliSpec.run_sound` and `run_refutes`,
   `firewallIntent_complete` and `nginxIntent_complete` give their meaning for the decoded intent.
3. For each obligation that fails with a packet or a request, the file defines that packet
   (`frontends/firewall._packet_to_lean`) or request (`nginx_changes._request_to_lean`) and proves
   `FwCounterexample req b p` or `NgCounterexample req b s` (`KernelRun.lean`): for the intent decoded
   from `req`, the packet is valid (the request is one that a client can send), it is in the region of
   the obligation `b`, and the versions decide it as `b` forbids: V1 or V2 outside the decisions of a
   change, V2 against an invariant, other decisions (`evalRuleset`), other persistent states
   (`evalRulesetFull`, a cell of `changedCells`) or other outcomes (`evalServers`) outside the changes.
   The proof is `fwCounterexample_of`, `ngCounterexample_of` or `ngDeltaCounterexample_of` (an intent
   with a `delta`) of a boolean test evaluated by `decide +kernel`. The report adds `(checked by the Lean kernel: <theorem>)` to each such
   counterexample; one that the kernel does not prove keeps its text, and the `Engine:` line says
   that the kernel did not check it.

The verdict relies on the kernel only: a wrong hint makes `checker_answer` fail, and the report is then an
internal error (the kernel evaluated the claim to `false`) or `unsupported`. Each example is also evaluated
again by the Python evaluators, as for the compiled program. Lean runs with at most
`symbolic.KERNEL_MEMORY_MB` (8,192 MB) and the time limit of the verification; past either
the answer is `unsupported` with this reason. The memory limit is a hard one: every Lean process that
the project starts (the generated proofs, the kernel engine, `scripts/kernel_budget.py`,
`scripts/kernel_probe.py`, the tests) runs through `runner.capped_lean_command`, in a transient scope
of the user's systemd (`systemd-run --user --scope -p MemoryMax=… -p MemorySwapMax=0`) when it is
available, else under `prlimit --as` (a limit on the address space, the limit plus the 8,192 MB that
Lean reserves before it computes anything), else Lean is not started and the answer says why.
`lean -M` at the same value is kept, since Lean then stops with its own message where it can, but
it is not a bound: runs reached 53 GB under `-M 8192`. A run that the limit stops is reported as
`memory: Lean was stopped at its hard memory limit of … MB`. The default limit of the other Lean
runs is 8,192 MB too (`runner.DEFAULT_MEMORY_MB`, or `LEAN_DIFF_PROOF_MEMORY_MB`). The stateful checker is tried first, then the stateless one,
as by the compiled engine.

The firewall checker is fast enough in the kernel on the fixtures (2 to 7 s for most intents of `tests/test_infer_firewall.py`), except where several rules decide on the connection mark: those pass 8,192 MB.
On Nginx, the kernel engine first tries the certificate checker (section The kernel engine on the
certificate checker, step 6, below), which decides every configuration whose locations are direct
within its own bounds; what follows describes the fallback, the Nginx checker evaluated as a whole,
which only the configurations with a location that is not direct still reach. That checker is
not fast: its time and memory grow fast with the characters of the paths of the locations and of the changes,
and the kernel engine answers `unsupported` above a size of 7 (`nginx_changes.MAX_KERNEL_CHANGES_SIZE`)
(the sum of the lengths of the distinct paths of the locations and of the changes, plus 4 for each
directive of a location that asks about files, methods or other URIs), measured on the fixtures of
`tests/test_infer_nginx.py`. With the arrays of the automata read through lists (`RegexDFA.aget`, below), 23 of the
24 intents at most this size get the verdict of the compiled checker within 60 s and 4,096 MB (median 7.7 s
and 1.8 GB, at most 22 s and 3.8 GB); one passes 4,096 MB. The configurations above the limit are far
above it: size 8 to 43 for the other fixtures, 29 for `examples/nginx`, 156 to 929 for 30 sampled pairs
of the real Nginx histories; at size 8 (two locations, `/` and `/s/`) the kernel already needs 47 s and
6.3 GB for the obligations alone. `tests/test_kernel_changes.py` runs every intent with
`changes` that `test_infer_firewall.py` and `test_infer_nginx.py` verify with both engines, with at most 180 s and 4,096 MB for each kernel run (about 8 minutes, two runs at a time). Of 112 firewall intents, 101 get the verdict of the compiled checker on every obligation (66 certified, 35 rejected), one is an invalid intent for both engines, 8 are past these bounds (the kernel did not reach the check of overlapping changes for one more invalid intent), and 2 are outside the fragment for both engines. Of 83 Nginx intents, 59 get the verdict of the compiled checker (39 certified, 20 rejected; 23 before the certificate path of step 6, below), 23 are above the size limits and 1 is past these bounds. The kernel checks every counterexample of these rejections: 39 firewall and 26 Nginx obligations.

### Where the kernel spends its time

`scripts/kernel_budget.py` measures the engine on its targets: the time of each run, the peak memory of
its Lean runs (each target in a child process, since `getrusage(RUSAGE_CHILDREN)` is a high-water mark
over every child), and whether it gives the verdict of the compiled checker.

    python3 scripts/kernel_budget.py --targets examples --lift-limit --timeout 300 --memory 16384
    python3 scripts/kernel_budget.py --targets fixtures --history 30

The kernel has no special support for `Array`: each `Array.getD` rebuilds the list behind the array, so
2,000 reads of an array of 200 elements take 22 s and 3.8 GB, against 1.7 s through `Array.toList` and
0.1 s for bits of a `Nat` (whose operations the kernel runs on GMP numbers); 500 `Array.push` take
4.6 s. Reading the arrays of an automaton through lists (`RegexDFA.aget`, equal to `Array.getD` by
`aget_eq`, with `@[csimp]` so that the compiled program keeps `Array.getD`) halved the cost of the
checker; it is not enough, and the rest is measured below on `examples/nginx` (size 29, a `delta`),
which the kernel decides in 101 s to 167 s and 16 GB — `nginx_v2_good.conf`, certified, and
`nginx_v2_broken_auth.conf`, rejected; the machine also ran the test suite, and the time follows its
load. Of 30 pairs of class (c) of the real histories (`--history 30`), whose sizes are 470 to 593,
the kernel engine refuses all of them at the limit of 7 without starting Lean. A rejection of a `delta`
rejects every obligation of the report, so `agreed` is false for `nginx_v2_broken_auth.conf` although
the compiled checker rejects the same two obligations: the kernel decides the evolution as a whole
(above).

- **The two explorations of `prepareNginx` are 76 s of the 130 s** of the answer: the boxes of the
  difference between the two versions (`diffBoxes`, 36.7 s and 8 GB) and the boxes of the outcomes of
  V2 (`t2Boxes`, 35.5 s and 7.7 GB). They share nothing: each explores the whole request space on its
  own tree. The obligations take the rest.
- **Each exploration refines few boxes but expensively.** On `examples/nginx` the first splits `Box.univ`
  41 times and ends with 18 boxes, the second 33 times and 16 boxes: about 0.9 s per split. A split on
  the path of a location is `b.path.inter d` and, when it is not empty, `b.path.diff d`, each a full
  `DFA.combine`; one of them on a pair of prefix automata of 7 and 14 states over 16 character classes
  costs about 3 s and 1.2 GB. With 30 to 40 path splits per exploration, that is the whole budget.
- **There is no single hot spot to remove.** Of the 3.2 s and 1.2 GB of one `DFA.combine` on that pair,
  dropping `checkCombine` saves 0.5 s, and dropping the partition refinement, the choice of the columns
  or the search for the pairs makes the candidate automaton larger and the whole slower (6.0 s, 6.1 s
  and 5.3 s). The search itself, the refinement, the numbering and the building of the candidate each
  take less than 0.7 s alone. The cost is spread over the evaluation of the whole combination, so a
  faster search of the same shape cannot reach 60 s and 4 GB.
- **A measurement that projects a field measures nothing.** `(d1.inter d2).numStates` forces one field
  of the result and takes 0.3 s, against 2.9 s for the same expression with its tables and one run on a
  word forced: the tables of an automaton are lazy, and the states of a candidate are known long before
  they are checked. Every number above forces the tables of the automata it builds.

What lifting the size limit would buy today, on the 83 intents with `changes` of
`tests/test_infer_nginx.py`, at 60 s and 4,096 MB each (`--lift-limit --workers 2`): the kernel decides
29 of them, every one with the verdict of the compiled checker on every obligation (median 11.1 s and
2,018 MB, at most 20.6 s and 4,004 MB), against the 17 that `tests/test_kernel_changes.py` counts at the
limit of 7. The other 54 stop at 4,096 MB, in 19.8 s to 50 s, never at 60 s. The limit is therefore not
what holds the engine back: the cost of one box split is, and it does not follow the size of the
configuration alone.

So deciding the larger configurations within 60 s and 4 GB needs a much cheaper check, not a faster
search: the automata and the boxes that the compiled checker computes, packed for the kernel (lists,
tables of `Nat` numbers), given as a certificate that a verified checker checks in the kernel, with the
kernel-checked counterexample of a rejection (`KernelRun.lean`). The firewall intents past the bounds
have two rules on the connection mark (`-m mark --mark 1` and `--mark 2`): each test of the mark that
fails splits a symbolic branch into up to 32, one for each bit, and each pair of branches is compacted
and tested for emptiness over functions from the 32 bits; tabulating these functions in `Nat` numbers
did not bring them under 4 GB. They need a representation of mark inequality that does not split.

### The first brick of the certificate: a checked product of automata

`lean_core/DiffProve/ProductCert.lean` is the first brick: a product of automata that share one
character partition, as a certificate the kernel checks. The structure `ProductCert` holds the shared
partition, the product states as tuples of component states (`states : List (List Nat)`, the state
`0` being the tuple of the start states), and, for every product state and every class of the
partition, the index of the successor state (`trans`). `ProductCert.check ds c` validates a
certificate for a list of automata `ds`: the states are nonempty, every automaton of `ds` shares
the partition of the certificate, every tuple has the length of `ds` with components in range, the
first tuple is the tuple of the start states, and the table of successors has one correct row per
state, whose entry on a class is a state number whose tuple is the tuple of the successors of the
components on that class. The check reads the transitions of the components through lists
(`DFA.next`, `RegexDFA.aget`) and compares tuples: its cost is linear in the size of the tables,
with no `combine` and no search. `ProductCert.check_sound` states its meaning: if
`ProductCert.check ds c = true`, then the run of the certificate on every word `w` from the state
`0` ends at a product state whose tuple is the tuple of the runs of the components of `ds` over
`w`, from their start states; the induction on `w` is `runFrom_spec`. Corollaries: the acceptance
of every component on `w` is read from the product state (`accepts_read`), so any Boolean
combination of two components is a function of the product state (`combine_is_function`;
`inter_read` and `diff_read` spell out `inter` and `diff` — the winner of a list of locations is
such a combination). Every new theorem depends on `propext`, `Classical.choice`, `Quot.sound` only
(`tests/test_product_cert.py` audits them).

The producer is untrusted (`src/lean_diff_proof/product_cert.py`): it merges the partitions of the
components as `CharPartition.merge` does, retabulates every automaton over the merge (the
representative of a merged class is in the class of the component that contains it, so no language
changes), builds the reachable product by BFS from the tuple of the start states, and renders the
components, the certificate and the theorem as a generated Lean file proved by `decide +kernel`.

Measured on `examples/nginx` (`nginx_v1.conf`), by `tests/test_product_cert.py`: the selection
machinery of `DiffProve.NginxSym` builds five automata for the five locations of the parsed
configuration (`= /api/health`, `= /api/upload`, `= /admin`, `/`, and the empty `^~ ''` location
the parser adds for the paths that do not start with `/`); their partitions differ, so the producer
merges them (19 boundaries, 20 classes) and retabulates the five automata over the merge. The
reachable product has 24 states; the generated file is 7 KB; the kernel checks the certificate in
1.5 s and 737 MB (`decide +kernel`, `--memory=8192`). One `DFA.combine` — the union of the first
two automata of the certificate, its acceptance of `/api/health` forced — costs the kernel 5.2 s
and 1495 MB on the same machine: the check is 3.5 times faster and uses half the memory of a single
combination, on the smallest configuration of the examples. The combination is the cost the
certificate removes — it grows with the search over the pairs of states, the refinement and the
candidate building, while the check is linear in the table the producer emits.

What this brick does not do: connecting a certificate to `Holds` and `KernelRun` (the verdicts of
`--engine kernel` still come from the checker evaluated by the kernel), the boxes of
`prepareNginx`, the method and body dimensions, and the firewall marks.

### The second brick: the winner of the location selection from the product

`lean_core/DiffProve/NginxCert.lean` reads the winner of the Nginx location selection from a
checked product, with no automaton combination. `ProductCert.firstLabelGo` reads the label of the
first component that accepts a word from a product state (the component at position `k` is tested
at its state in the tuple, `stateAt`); `firstLabelGo_spec` and `firstMatch_read` state that this is
the winner of `SymSet.firstMatch` over the guards, once the certificate is checked
(`ProductCert.accepts_read` gives the acceptances). `ProductCert.retab_accepts` states that
retabulating an automaton over a coarser partition — every boundary of the first in the second —
keeps its language, so the retabulated components of a certificate decide the guards they are built
from. `NginxCert.selectLocation_read` is the per-path lemma: for a server whose selection guards
are all automata (`dfaGuards (locationGuards locs) = some gs`), the winner of `Http.selectLocation`
on a path — the location selection of `Http.evalServers` — is `firstLabelGo` at the product state
where the run of the certificate on the path ends. `tests/test_nginx_cert.py` checks it on handmade
automata and on two handcrafted configurations: one exact location, whose guard is the component of
the certificate; and — through the untrusted producer (`product_cert.generated_select_file`) — an
exact and a prefix location: the tables of the two selection guards are extracted, their partitions
merged, the automata retabulated over the merge and the reachable product built (5 states over 6
classes). The generated file has the kernel check the certificate, bridge the retabulated components
to the guards (`retab_accepts`, its table hypotheses decided by the kernel on the guards themselves)
and apply the lemma; the winners the lemma reads on `/a` and `/b` are decided against
`selectLocation` directly — on the small configuration the file takes the kernel 0.6 s and 536 MB.
The same test on `examples/nginx` (`nginx_v1.conf`): five guards — the three exact locations and
the two prefix locations, the empty `^~` guard being a `DFA.diff` of two prefix automata — over the
merged partition (19 boundaries) and their product (24 states): the kernel checks the certificate,
the five bridges and the lemma in 6.2 s and 787 MB, and decides the winners on `/api/health`,
`/admin` and `/`. The bridges cost building the tables of each guard once per file, not per box
split: a guard that is a combination costs what one combination costs. The lemma is applied as a
term, so the kernel never evaluates `selectLocation` through the guards. Every new theorem depends
on `propext`, `Classical.choice`, `Quot.sound` only.

Two outcome-reading theorems extend the lemma. `NginxCert.evalNginx_read` reads the outcome of
`Http.evalNginx` on a configuration whose locations are all direct (`isDirect`): the winner read
from the product state, handled by `LocationBlock.handle`, or the status `404` when no location is
selected. `NginxCert.evalServers_read` reads the outcome of `Http.evalServers` on a list of
servers that share one product: the producer numbers the components of every server one after the
other (`ProductCert.concat`), the guards of a server are its slice from its offset
(`ProductCert.serverOffset`, `ProductCert.serverSlice`), and the outcome is the null byte refusal,
the unmodelled server outside the list, and the winner of the server's slice handled.
`tests/test_nginx_cert.py` applies both as terms on handcrafted configurations — one direct exact
location; two servers on the same guard automaton, the guards their own components and the
diagonal certificate of the two copies — and decides the outcomes the lemma reads on concrete
requests (both servers, and a server outside the list) against the outcomes the evaluation gives.
The reading also goes end to end through the producer: `product_cert.generated_slice_file` renders
the file on a two-server configuration — the three guards extracted and retabulated over the
merged partition, their reachable product (6 states), the bridges to the guards, the lemma applied
as a term — and the kernel checks it in 1.0 s and 538 MB, deciding the outcomes read on `/a` and
`/b` (server 0) and `/c` (server 1) against the evaluation.
A building block of the per-obligation evaluation is in place too: `Cli.normalizedPath_no_null_byte`
and `Cli.Sendable_no_null` — a path that a client can send has no null byte, so the 400 refusal of
`Http.evalServers` never fires for the requests the obligations quantify over (`tests/test_nginx_cert.py`
decides it on concrete words).

The outcome reading goes per product state and per dimensions as well:
`NginxCert.cellOutcome_read` reads the outcome of `Http.evalServers` on every request without a
null byte in its path from the product state where its run ends and from the dimensions of the
request other than the path (`NginxCert.cellOutcome`: the winner of the request's server read from
the product state, handled with the dimensions, or `404`, or the `unmodeled` outcome of a server
outside the list), because `NginxCert.handle_dims_congr` shows that `LocationBlock.handle` reads
nothing of the request beyond the method, the body size, the content length, the credentials and
the client address (`tests/test_nginx_cert.py` applies the lemma as a term on a two-server
configuration whose locations read the address, the credentials, the method, the body size and the
server, and decides the outcomes the reading gives — 403, 401, 404, 405, proxy, 413 under and over
the limit, at the limit, and the server outside the list — against the outcomes the evaluation
gives). The reduction to the cells is in place too: `NginxCert.ngDecides_read` checks an
obligation `Intent.NgDecides` — every valid request of a set gets an outcome of `allowed` — per
cell: a product state and the dimensions of the request other than the path, the states of a
checked certificate being finite and a run staying in them (`ProductCert.runFrom_lt`), so a check
of every cell (that the valid requests of the cell are in the set only when its outcome is
covered) gives the obligation (`tests/test_nginx_cert.py` instantiates it on the one-server
configuration, the cell check vacuous for a set no sendable request is in).

The dimensions of a request other than the path are enumerated into finite cells too:
`NginxCert.DimCell` is a class of the method (a `FinCofin` set), of the body size and of the
client address (an `Interval` each), of the content length and of the credentials (a boolean
each) and of the server (an `Interval`), and the producer enumerates them as a cross product
(`NginxCert.crossProduct`) of the classes of each dimension. The checks of the enumeration are
decidable on the emitted lists — `methodCellsCover` (the seven known methods and the `other` of
each name the configuration mentions are singleton cells, one cofinite cell excludes them all),
`intervalsCover` (the interval lists tile `[0, ∞)`: the first starts at 0, the consecutive ones
follow without a gap, the last is unbounded), `boolsCover` (both values) — and
`NginxCert.crossProduct_cover` states that every `rest` is in one cell of the enumeration when
those checks hold (`tests/test_nginx_cert.py` decides the checks on a handcrafted enumeration,
rejects a wrong one, and applies the coverage as a term, the membership of a concrete request in
a concrete cell decided by the kernel).

The outcome reading is constant on a cell too: `NginxCert.cellConstPs` checks the emitted cell
against the configuration it reads — the method class agrees on the behavior `LocationBlock.handle`
reads of the method over the `limit_except` lists (`methodCellConst`), the body interval does not
straddle a body limit (`Interval.gtSide`), the address interval does not straddle a rule range
(`Interval.coversSide`, `Interval.addressAllowed_const`), and the server interval is one index of
the list or entirely outside it (`Interval.serverSide`) — and `NginxCert.cellOutcome_congr` states
that two tuples of dimensions of a checked cell give the same outcome of `cellOutcome` at the
product state, the winner being read from the product state and the server
(`handle_rest_congr`: `handle` reads of the dimensions only what the cell splits)
(`tests/test_nginx_cert.py` decides the check on the two-server configuration — a cell straddling
the body limit or two server indices fails it — and applies the constancy as a term, the outcomes
decided against the evaluation).

The region of a change or of an exception is read per field too, without the kernel ever building
it: `Intent.NgHeader.regionIn` tests each field of the header on a request — the possible
requests (a path starting with `/`, an IPv4 address, one of the `n` servers), the server list,
the path prefixes and exacts, the methods, the credentials, the body interval and the client
addresses — and `Intent.NgHeader.regionIn_eq` states that membership in `NgHeader.region n` is
exactly that test, proven through the membership lemmas of `allOf`, `anyOf` and the per-field
sets (`Intent.allOf_mem`, `Intent.anyOf_mem`, `pathIn_eq`, …); `Intent.NgChange.regionIn_eq`
reads the region of a change the same way: the header holds and no exception does
(`tests/test_nginx_cert.py` decides the per-field test on a handcrafted header — a request of it,
and one refused by each field — applies the two equalities as terms, and proves a request in an
exception of its own header out of the region of the change through them).

The verdicts per cell assemble into the obligation: `NginxCert.ngDecides_cells` takes an
enumeration of cells covering every dimensions tuple (`hcover`, from the decided class covers)
and, per cell and per product state, the disjunction — either the outcome of the cell at that
state covers `allowed`, or no valid request of the set has its dimensions in the cell and its path
run ending at that state — and gives `Intent.NgDecides`: `cellOutcome_read` reads the outcome of
every request from its cell, `ProductCert.runFrom_lt` keeps the runs in the states of a checked
certificate, and the request itself refutes the second disjunct
(`tests/test_nginx_cert.py` instantiates it on the one-server configuration with the full
enumeration of the cells and a set no request is in, every cell taking its second disjunct).

The membership analysis of a cell in a region — the disjunction of `ngDecides_cells`, per cell and
per product state — splits into a rest side and a path side, and the path side starts from two
pieces of `ProductCert.lean`: a *closed marking* (`closedOk`: the marking marks state `0` and the
successors of every marked state, a plain list check linear in the size of the table) keeps every
run of a checked certificate inside (`closedOk_spec`, `runFrom_in_closed`), whatever the word —
the producer emits the reachable states as the marking, and the kernel only checks that it is
closed; and the certificate enters a joint product as a DFA component (`certDFA`: the states of
the certificate, the successors reading its table, the acceptance marking the state `i`), whose
run is the run of the certificate (`certDFA_runFrom`). The joint product of the certificate
component with the path automata of a leaf (the normalisation, the prefix `/`, the paths of the
header and the negated paths of the chosen exception) then reads, at the joint state where the run
ends, both the certificate state `i` and the acceptances of the path automata
(`ProductCert.accepts_read`).

The rest side of the membership analysis is in place: per-field checks decide that no value
satisfies every constraint of a field — the method class, the body interval, the credentials,
the client address and the server interval of the cell against the header's field test, the
negated test of the chosen exception and the standard names `valid` refuses (`methodLeafEmpty`,
`bodyLeafEmpty`, `authLeafEmpty`, `clientsLeafEmpty`, `serverLeafEmpty`, the atom intersection
`atomSetEmpty` and the side patterns of the client intervals) — each with its specification
(`*_spec`) that turns the check into the contradiction, and the wrappers `restLeafEmptyCons`
(one check per branch of the case analysis on the exception's region test) and
`restLeafEmptyNoExn` (a change without exceptions). `regionIn_facts` and `cellMem_facts` read
the region and the cell per field, `pathIn_prefix` / `pathIn_exact` / `startsWithSlash_accepts`
bridge the path fields to the prefix and exact path DFAs, and `ngDecides_restEmpty` refutes a
cell whose header region, cell and `valid` are unsatisfiable on the rest fields (tests:
`TestRestMembership` decides the checks on handcrafted data and instantiates the refutation on
the one-server configuration).

The path side of the membership analysis is in place too. `NginxCert.ngExnPaths` and
`restLeafEmptyFor` pick the case analysis of a leaf: the path fields of the first exception of the
change and its rest checks (or the checks without exceptions). `NginxCert.pathLeaf` reads the path
constraints of a leaf at a joint state of the joint product of the checked certificate — the
certificate component of the run, which marks the state `i` and whose acceptance is the run of the
certificate ending there (`ProductCert.certDFA_accepts`), the normalisation and the prefix `/`, the
header's path DFAs (one accepts) and the negated path DFAs of the exception (all refuse) — and
`NginxCert.pathLeafEmpty` checks that no joint state of a closed marking is a leaf, a plain list
check linear in the size of the tables. `NginxCert.ngDecides_cellEmpty` refutes a cell at a
product state: the case analysis on the first exception's region test — the shared conjuncts
contradict the header's region (`regionIn_facts`), the rest fields are refuted by the rest checks,
and the paths by the joint leaf: the run of the request ends at a joint state that is a leaf
(`ProductCert.accepts_read` reads the acceptances at the joint state), the closed marking keeps
every run inside (`ProductCert.runFrom_in_closed`) and the leaf-emptiness check refutes it. No
automaton combination. (Test: `TestPathMembership` decides the leaf emptiness of the joint product
of a handcrafted change — empty at the state `0`, which the only path of the region does not reach,
and not empty at the state `1`, which it reaches — decides the rest checks and the bridges of the
retabulated components to the path DFAs, and instantiates the refutation: no sendable request is
in the region and in the cell with its path run ending at the state `0`.)

What remains of the membership analysis is the covers side of the per-cell disjunction — the
outcome of a cell at its representative dimensions, decided by the kernel and constant on the
cell (`cellOutcome_congr`); what remains of the per-obligation evaluation is the assembly of the
obligations of an intent from the per-cell verdicts and the wiring.

What the second brick does not do yet: the obligations of an Nginx intent are not evaluated from a
certificate yet (the verdicts of `--engine kernel` still come from the checker evaluated by the
kernel, within the size limit), the boxes of `prepareNginx`, the per-cell outcome checks, and the
firewall marks.

### What a certificate checker would cost the kernel (measured before a redesign)

A review of the two bricks found them sound but not composable into `Holds j` for the targets of
the kernel engine, and proposed a redesign: one product over the raw matchers of the locations of V1
and V2 (`DFA.exactPath`, `DFA.prefixPath`, the automaton of each pattern) and the path automata of
the intent, the region and `Sendable` read per product state and cell, signature groups and decision
trees over the other dimensions, one Boolean `nginxCertCheck j cert` that decodes `j` itself, and
the locations that are not direct (`root`, `try_files`, `error_page`, rewrite programs, `index`).
Before building it, `scripts/kernel_probe.py` measures what its parts cost the kernel on the
targets: the two configurations of `examples/nginx`, the 83 Nginx intents with `changes` of
`tests/test_infer_nginx.py`, and 30 pairs of class (c) of the real histories (all of them from the
Discourse series; sizes 260 to 593, and 672 for the largest of the 34 pairs of the cache).

    python3 scripts/kernel_probe.py --history 30
    python3 scripts/kernel_probe.py --history 30 --kernel --timeout 120 --memory 4096

Times below include the start of Lean and the elaboration of the generated file (0.3 s to 1 s;
`base` in the output of the script).

**The shares of the targets.** Every pattern location of every target compiles (`DFA.ofRegex`, run
by the interpreter), and no target has an uninterpreted pattern. Every location is direct in the 2
examples, in 58 of the 83 fixtures (the other 25 use `root` in 22, a rewrite program in 10,
`try_files` in 6, `error_page` in 2) and in none of the 30 history pairs (all of them use `root` and
`try_files`). So 60 of the 115 targets are all direct with compiled patterns; every history pair
needs the locations that are not direct.

**The size of the product.** One component per distinct raw matcher of V1 and V2, plus
`Cli.normalizedPath` and the prefix `/`, over the merged partition, built by BFS from the start
tuple: the examples have 32 states over 22 classes (7 components); the fixtures at most 73 states
(median 23); the history pairs 466 to 5,629 states (median 2,190) over 52 to 62 classes, with 10 to
23 components. The work of a check — entries of the table times components — is at most 9,928 on
the fixtures, and 242,320 to 6,180,642 (median 2,360,365) on the history pairs. Minimising the
product of the largest pair (2,259 states) by the acceptances of its components still leaves 1,509
states.

**`decode j`.** Cheap: whether the request decodes to an intent, and every location forced (a
decidable equality of the decoded lists), take 1.1 s and 1.2 s on `examples/nginx` (size 29), and
2.5 s and 3.4 s, 1.1 GB, on the largest pair (size 672, 22 KB of JSON).

**`DFA.ofRegex` in the kernel.** Out of reach. On the 10 distinct patterns of the largest pair by
JSON size, with the tables of the automaton forced: one trivial pattern in 0.2 s; three in 7.6 s /
2.1 GB, 14.5 s / 3.6 GB and 15.1 s / 3.8 GB; the six others pass 4.5 GB within 27 s. Without a hard
memory bound, three patterns of the pair of size 672 ran past 114 s / 26 GB, 203 s / 53 GB and
235 s / 53 GB before they were stopped. The automata of the patterns would have to come as
certificates checked against `Regex.test` (for example a closure of derivatives), a new verified
piece.

**The check of the product.** The kernel checks the product of `examples/nginx` (704 entries, 7
components) in 2.2 s with the current `ProductCert.check`, whose `rowOk` reads the tuple of each
successor by `getD` in the list of states. On the history pairs the certificate cannot even be
written as list literals: the 2,259 × 62 table of the pair of size 672, as nested list literals,
takes the elaborator 87 s and then fails on its recursion depth. Rows packed in one `Nat` each (the
kernel runs `Nat` operations on GMP numbers) are elaborated in a few seconds, but the check stays
far too slow: on the largest fixture (73 states, 17 classes, 8 components) it takes 1.7 s with a
lookup in the list of states and 2.6 s with a binary tree; on the smallest history pair (466 states,
52 classes, 10 components) it passes 4 GB after 101 s with the list, and 400 s with the tree; on the
pair of size 672 (2,259 states, 62 classes, 23 components) the tree check passes 600 s, and on the
largest product (5,629 states) both pass 120 s. The kernel pays about 0.2 ms per entry and component
(1.1 s for the 4,928 of `examples/nginx`), so the median history pair would need about 500 s and the
largest about 1,400 s for the check of the product alone, before any region, outcome or location
that is not direct. A binary tree does not help at these sizes: the cost is the successor tuples,
not the lookup.

**Strings in the kernel.** `String.toList` of a literal is quadratic in the kernel of this Lean
(a `String` is a byte array, decoded as UTF-8): 0.05 s for 20 characters, 2.2 s / 1.0 GB for 200,
8.5 s / 2.5 GB for 400, past 8 GB for 1,000. The paths of the locations are short, but no
certificate data may be carried as a string.

**Memory bounds.** `lean -M` (`symbolic.KERNEL_MEMORY_MB`) is not a hard bound on the kernel: the
`DFA.ofRegex` runs above reached 53 GB with `-M 8192`. Every Lean run of the project now has a hard
limit (`runner.capped_lean_command`, above).

**Conclusion.** The target — every target decided within 60 s and 4 GB — is out of reach for the
history pairs with this design, even before the locations that are not direct: the pattern automata
cannot be built in the kernel, and the check of their product alone costs 4 to 25 times the time
budget. The redesign would reach the examples and the fixtures (products of at most 73 states,
checked in about 1 to 3 s; 60 targets all direct, 25 more with the locations that are not direct).
Reaching the history pairs needs, besides certificates for the pattern automata, a check whose cost
does not grow with entries × components of the full product — for example one trie component for
all the exact and prefix locations, which leaves the patterns as the only other components (about
half the work on the pair of size 672, still several times the budget), and a coarser path
abstraction than the reachable product.

### The redesign for the examples and the fixtures (steps 1 to 3)

Three Lean files hold the parts of the redesign that do not depend on an obligation; the
Boolean check of the obligations, its soundness to `Holds j` and the wiring into `--engine kernel`
are not written yet, so the kernel engine still answers as above.

- `lean_core/DiffProve/PathCert.lean`: one product over the raw matchers of the locations of V1
  and V2 (`PathCert.comp`: `DFA.exactPath`, `DFA.prefixPath` or the automaton of the pattern), each
  stepped on its own partition through the representative of the class of the merged partition
  (`stepOn`), and any extra automata after them (`PathCert.layout`). `PathCert.check` validates the
  certificate of the producer (`product_cert.path_product`) and `check_sound` states that the run
  of every path ends at a state whose tuple holds the state of every component. The location
  selection is read from the acceptances at that state: `selectFromAccs` takes the acceptances of
  the slice of a server (exact, prefix, regex, with the pattern order of Nginx) and
  `selectLocation_layout` states that it is `Http.selectLocation` of the server, for every path.
- `lean_core/DiffProve/NginxRead.lean`: the extra automata are `Cli.normalizedPath`, the prefix `/`
  and every path of the intent (`extras`); the region of a header or of a change and
  `Cli.Sendable` are read from their acceptances (`headerRead_eq`, `changeRead_iff`,
  `sendableRead_iff`), and so is the outcome of `Http.evalServers` on configurations whose
  locations are all direct (`outcomeAt_read`).
- `lean_core/DiffProve/NginxProj.lean`: the dimensions of a request other than its path (method,
  body size, content length, credentials, client address, server) are projected onto finite
  representatives (`projReq`, `reps`) given by thresholds that Boolean checks validate against the
  configuration and the intent; `Agree` relates a request to its projection (`agree_proj`), and
  the reads of a product state — region, `Sendable`, outcome — give the same answer on both
  (`changeAt_agree`, `sendableAt_agree`, `outcomeAt_agree`). A check over the product states and
  the representatives then covers every request.

`tests/test_path_cert.py` checks the product and the reading of the winners in the kernel: on
`examples/nginx` (V1 and V2 in one product: 10 components, 24 product states) the kernel decodes
the request, builds the matchers, checks the certificate and decides five winners in about 20 s
and 1.1 GB.

### The certificate checker of the obligations (step 4)

`lean_core/DiffProve/NginxCheck.lean` defines the Boolean checker `ngVerdicts j cert`, evaluated by
the kernel. It decodes the request itself (`ctxOf j`), checks the base conditions (`baseOk`: the
product, the compiled patterns, no oracle location, every location direct, the constants of every
location and region among those of the projection, and the groups of product states with the same
acceptances), and gives every obligation of the plan with its verdict (`planOf`: the claims of each
change, the disjunct chosen by the producer for a partial change, the effect by a concrete witness or
its absence, the invariants, the non-regression, and for a `delta` its parts, its witness and the
non-regression outside it). Each check runs over one state per group of product states whose path a
client can send, every server below the bound, and the representatives of the other dimensions of
that server (`forallReads`); the winner of a server is read once per state and server.
`product_cert.ng_extraction_script` and `generated_ng_file` are the untrusted producer.

`lean_core/DiffProve/NginxCheckSound.lean` proves what the verdicts mean, with the requests that a
client can send (`Cli.Sendable`) as the valid ones:

- `forallReads_sound`: a loop of a check covers every request that a client can send. Every read
  of a product state (`Sendable`, the region of a change or of a box, the winner and the outcome of
  a server) is a function of the acceptances at the state (`SameAcc`, so one state stands for its
  group); it gives the same answer on a request and on its representative (`NginxProj.Agree`, from
  the constants that `baseOk` checks), and the representative is among those of its server
  (`projReq_mem_repsAt`). `outR_proj` states that the outcome read at the representative is
  `Http.evalServers` of V1 or V2 on the request.
- The regions of the obligations as boxes: `invBoxes_matches` and `deltaParts_matches` (the parts of
  the invariants, with and without `possible n`, and of a `delta`, one for one with
  `NgInvariant.parts` and `NgDelta.parts`), `deltaBox_for` (the region of a `delta`),
  `witnessIn_mem` (its witness region), `outsideR_read` (the requests outside the changes).
- `obCheck_sound`: a verdict `true` means its obligation (`NgOb.Means`: `NgDecides`, `Replaces`, the
  equality of the relabelled outcomes, `NgDiffersIn` by the witness, its negation for a change
  without effect, the invariants, the non-regression, and for a `delta` its parts, its witness
  (`VisiblyDiffer`) and the non-regression outside it).
- `ngVerdicts_sound`, `ngVerdicts_get` (one obligation by its index) and `ngCertified_of`: when every
  verdict is `true` and no change is without effect (`ngCertifies j cert`), `Cli.Holds j`, the
  contract of `KernelRun.run_sound_of`, for the same `j`, through `decode j`. The generated file
  states `cert_verdicts : ngVerdicts req cert = some [(obligation, verdict), …]` by
  `decide +kernel` and then `req_holds : Holds req` (`ngCertified_of_verdicts`) when it certifies.
  A rejected obligation of an intent with `changes` is shown by a request that the kernel checks
  with `ngCounterexample_of`, as above.

Their axioms are `propext`, `Classical.choice` and `Quot.sound` (`tests/test_path_cert.py`).

On `examples/nginx` (`nginx_v2_good.conf`: 15 components, 32 product states in 7 groups, 6
obligations) the kernel decides the six verdicts and proves `Holds req` in 12.2 s and 2.5 GB
(`tests/test_path_cert.py`). A first version, without groups and with all the representatives of
every server for every state (172,800 pairs per obligation), passed 4 GB after 117 s: the kernel
spends about 30 µs per pair on the traversal alone. The locations that are not direct are not read yet.

### Locations that are not direct (step 5)

A location with `root`, `try_files`, `error_page` or `index` answers from files that the request does not
give (every theorem ranges over every set of files and directories) and can redirect the request to
another URI or to a named location, which selects a location again. `lean_core/DiffProve/NginxAbs.lean`
reads such a location from abstract states that the kernel evaluates:

- an abstract state (`AState`) stands for the states of `Http.State` whose URI is the request path
  followed by a known text (`AUri.path`, for `index.html` after a path that ends with a slash, or `$uri/`
  of `try_files`) or a known text (`AUri.lit`, for `error_page 404 /f.html`, a fallback `/index.php?$args`
  or an absolute index file), with its name, method, and flags (`internal`, body checked, `error_page`
  used, redirected) known;
- every test of a file or a directory gives both answers, so `aEval` (one location: `aStep`, mirroring
  `LocationBlock.step`) gives a list of abstract outcomes (`AOut`: an upstream, a status, a file under the
  directory of its `root` or `alias`, `unmodeled`, each with its context and whether it was redirected)
  that covers the outcome of every world. A file that `try_files` finds without `alias` shows that the URI
  does not end with a slash, which keeps the index files out of that branch;
- the location that a redirected URI selects comes from the product: for the request path followed by a
  text, the winner at the product state reached from the state of the path by that text
  (`PathCert.runFrom`); for a known text, the winner at the state of that text; for a name, the named
  location of the server.

`aEval_sound` states that every outcome of `Http.evalFrom` from a state that an abstract state stands for
is covered by one of the abstract outcomes; `aSame_sound` that two servers that select the same blocks in
every abstract state that the evaluation meets (`aSame`) give the same outcome; `evalNginx_of_direct` that
a server whose selected location is direct answers `handle`, whatever its other locations. A program of
one `rewrite` whose replacement is a URI of the fragment (`rewrite ^ /f.html last;`) is read with both
answers of its pattern, or only the match when the pattern is `^` (`matchesAll`, `search_of_matchesAll`),
and each flag as `exec` and `afterRewrite` give it (`aHit`). The evaluation answers `none`, and the
checker does not confirm the obligation (no verdict, never a wrong one), for another rewrite program
(several directives, `if`, `set`, `return` inside the program), a template with a variable, a capture
or `$request_uri`, a fallback URI that depends on the path, a text after the path that the signature
below does not read, or an oracle pattern.

In `NginxCheck`, the outcome of a version at a product state and a server is read by `outR`, as before,
when the selected location is direct or there is none (`directAt`); otherwise `outOk` checks every
abstract outcome of `absOut` against the allowed outcomes (`coversA`, sound by `coversA_sound`). V1 and
V2 give a request the same outcome when both locations are direct and `outR` gives equal outcomes, or
when they select the same blocks along the whole evaluation (`lockR`, for the non-regression and the
changes without effect; not for `directives`, whose relabelled outcomes it does not compare). The groups
of product states are now groups with the same signature (`sig`: the acceptances at the states reached by
each text of `sufsOf`, the texts after the path that the abstract evaluation reads), so that one state
still stands for its group (`SameSig`, `forallReads_sound`). `baseOk` no longer asks for direct
locations. `absOut_sound`, `outOk_sound` and `lockR_sound` connect the reads to `Http.evalServers`;
`ngCertified_of` keeps its statement.

Because the abstraction may not separate what the compiled checker proves, the kernel first computes the
verdicts of a configuration with a location that is not direct (`product_cert.kernel_verdicts`:
`Lean.Kernel.whnf` of a number whose bits are the verdicts, an untrusted hint): an obligation that the
compiled checker proves and the certificate checker does not confirm makes the answer `unsupported` with
its name; an obligation that the certificate checker proves and the compiled checker rejects is an
internal error. Only then does the generated file state the verdicts (`decide +kernel` on a false
statement explains its failure with the reduction of the elaborator, which can take far more memory than
the kernel).

### The kernel engine on the certificate checker (step 6)

With `--engine kernel`, an Nginx intent (`nginx_changes.ChangesProblem.verify`, and
`symbolic.check_in_kernel` for the intents of `NginxProblem`, a `delta` included) goes first through
`product_cert.cert_kernel_answer`:

1. The compiled checker answers the request. Its answer is only a hint: it gives the disjunct of each
   partial change, the witness of each effect and of a `delta`, and the expected verdict of each
   obligation. When it does not give a verdict (a partial change whose two disjuncts both fail: the
   answer names `from` for one obligation and `to` for the other), or when a location is not direct,
   the kernel computes the verdicts first (`kernel_verdicts`, step 5); a wrong hint only makes the
   kernel fail, never certify.
2. The extraction (`ng_extraction_script`) builds the product, the representatives and the texts of the
   signature (`sufsOf`). A configuration that the compiled patterns do not cover leaves this path, and so
   does one whose obligations the certificate checker does not confirm (step 5).
3. The work of the kernel is estimated before Lean starts (`cert_work`): the entries of the product
   times its components (the check of the product), and the (group, server, representative) triples of
   one loop times the loops of the plan. Above `MAX_KERNEL_CERT_ENTRIES` (16,000) or
   `MAX_KERNEL_CERT_PAIRS` (350,000) the answer is unsupported.
4. The generated file proves `cert_verdicts` by `decide +kernel` and, when it certifies, `req_holds`
   by `ngCertified_of_verdicts`; each rejected obligation of an intent with `changes` gets its
   `NgCounterexample` theorem as before. A kernel that does not confirm the hint is an internal error,
   not a verdict. For an intent with a `delta`, the request of the first rejected part of each safety
   claim and the request of the regression get a `NgDeltaCounterexample` theorem (`KernelRun`, proved
   by `ngDeltaCounterexample_of`): the request can be sent, it is in the part (`NgDelta.parts`, then
   `NgInvariant.parts`) or outside the region of the `delta`, and V2 gives it no outcome of the part,
   or V1 and V2 give it other outcomes.

A configuration that leaves this path goes to the checker evaluated as a whole, under
`nginx_changes.MAX_KERNEL_CHANGES_SIZE` (still 7).

Measured by `scripts/kernel_budget.py --targets examples fixtures --workers 2` (60 s and 4,096 MB per
target) on the two configurations of `examples/nginx` and the intents with `changes` of
`tests/test_infer_nginx.py` (81 distinct ones: two of the 83 repeat the same files):

| Targets | Decided | Same verdict as compiled | Time (median, max) | Memory (median, max) | Not decided |
|---|---|---|---|---|---|
| `examples/nginx` (size 29) | 2 of 2 (1 certified, 1 rejected) | 2 | 10.6 s, 12.7 s | 2,261 MB, 2,528 MB | 0 |
| Fixtures | 74 of 83 (49 certified, 25 rejected) | 74 | 9.7 s, 29.0 s | 2,265 MB, 3,898 MB | 9, below |

So 76 of the 85 targets are decided, each with the verdict of the compiled checker on every obligation
(60 before step 5; every fixture whose locations are all direct is decided). The largest certificates
decided reach 15,232 entries and 325,248 triples, below the bounds. The 9 fixtures not decided:

- 4 above the work bound (13,090 to 21,204 entries, 67,584 to 491,520 triples);
- 2 whose obligations the certificate checker does not confirm, so the answer is `unsupported` with
  the name of the obligation: 1 with a rewrite that keeps a capture (`rewrite ^/c(.*)$ /d$1 last`), 1
  claim of `directives` on locations with `try_files` and `error_page` (`lockR` does not compare
  relabelled outcomes);
- 2 where the kernel computing the verdicts (`kernel_verdicts`) passed 4,096 MB (a `try_files` or a
  rewrite into a location that redirects again, with patterns);
- 1 with a rewrite that keeps a capture, left to the checker evaluated as a whole, past 4,096 MB.

The real Nginx histories stay on `compiled`: on the 30 sampled pairs (`--history 30`) the certificate
path now accepts their locations, but every product is above the work bound (508,872 to 13,734,760
entries times components, 232,320 to 1,309,440 triples; the bounds are 16,000 and 350,000), so the
kernel decides none of them, and `DFA.ofRegex` on their patterns is also out of reach in the kernel.

The generated firewall proofs compare decisions. When a rule of V1 or V2 can change the persistent state
(a token bucket, a `recent` list, the connection mark, an ip set), the kernel engine also proves
`NonRegression` of `mkFullContract` and `StateKept` (unless the intent says `state_changes: allowed`) with
`checkStatefulRulesetFullEvolution` evaluated by the kernel, and joins this claim to the obligation
`firewall_non_regression`. It never certifies such an evolution on its decisions alone: outside the
fragment of the stateful checker the answer is `unsupported`. On the 75 firewall fixtures, the kernel
engine gives the verdict of the compiled checker on every obligation (32 certified, 43 rejected; 37
fixtures need the claim on the state), which
`test_kernel_agrees_with_compiled_on_firewall_fixtures` checks. Each example that the
program prints is evaluated again by the Python evaluators before it is shown. If they disagree, the
command ends with an internal error (exit code 2) and gives no verdict.

## When the answer is `certified`

| kind | condition that the program evaluates | theorem |
|---|---|---|
| `firewall` | `isStatelessChains` on both rulesets | `checkRulesetEquiv_none_iff`, `checkRulesetEvolution_none_iff` |
| `firewall_stateful` | `isStatefulChains km` on both rulesets, `km` being the key of the first match of each `recent` list and the flags of the first match or SET target of each ip set | `checkStatefulRulesetFullEquiv_none_iff`, `checkStatefulFullEvolution_none_iff` (`checkStatefulRulesetEvolution_none_iff` with `compare: decisions`) |
| `nginx`, `equiv` | `isSettled (checkServersCached (prepareNginx old new))` | `Cli.checkServersCached_absent_iff`, `Cli.checkServersCached_found` |
| `nginx`, `evolution` | `regionsCachedSupported old new delta safety` | `Cli.checkRegionsCached_certified_iff`, `Cli.checkRegionsCached_certified` |
| `python` | `certifies P`, the conjunction of the obligations (section Python) | `PyCheck.check_certified`, `PyCheck.check_certified_iff` |

The firewall checkers also need `callsOk`: every called chain exists, within `depth` nested calls.
Anything else is `unsupported`, with a reason.

**Nginx.** The theorems are about every `HttpRequest` of `Http.lean` that a client can send (`Sendable`,
the `validInput` of the contract): any path, method, body size and
address, any set of existing files and directories, any answer of the uninterpreted patterns, and any
index of the server. The evaluation of a configuration is a decision tree (`NginxSym.serversTree`), and
the checker looks for a branch that shows a difference or a violation. The condition of the table is
evaluated by the program. It is false when a branch that some request can take reaches one of these
constructs, and the reason then names the construct, the version, the server and the location:

- a regular expression with an anchor inside that stays inside when its alternations are taken apart (`a^b`, `a$b`,
  `(?:a$)+`; `\.php(?:$|/)` is covered), or whose automaton has more than 4096 states;
- `$request_uri` in a text;
- `$request_method` in a text, except in a comparison with a constant;
- a text that can contain the path twice, such as `$uri$uri`;
- a `try_files` whose last parameter contains the path, for a path that contains `?`;
- a comparison whose automaton is over the limit of its number of states.

Such a construct does not matter in a location that no request reaches. The pattern of a location always
counts, since it takes part in the choice of the location.

The type `HttpRequest` also has values that no client can send: an address of more than 32 bits, and a
method such as GET written as an unknown method. They are outside the statement: two configurations that
differ only for them are equivalent, as `deny 0.0.0.0/0` and `deny all`, and the program never gives them
as an example.

A `rewrite` whose replacement uses a capture (`$1`, `$2`) is exact: the captured text is a function of the
path that the automaton of the pattern reads, and the replacement is compared as a text of that path.

## Firewall intents

The kind `firewall_intent` carries an intent of `docs/firewall-intent.md` (`delta` or `changes`) with the
keys of its YAML file, and the two rulesets:

| key | content |
|---|---|
| `kind` | `firewall_intent` |
| `stateful` | optional, `false` by default: the fragment of the checker, as `firewall_stateful` |
| `main`, `old`, `new` | the analysed chain, and V1 and V2, as for `firewall` |
| `intent` | `chain` (optional, equal to `main`), `security_invariants`, `state_changes` (optional, `allowed` or `kept`), and `delta` or `changes` |

The values are resolved to numbers by the caller: a CIDR block or a list of them is a list of `[lo, hi]`
(for `delta.source_cidr` and `except_source_cidr`, one `[lo, hi]`), a port or a list of ports a list of
ranges (`delta.dst_port` and the `dst_port` of an invariant are one number), a protocol its number,
`icmp_type` is `[type, code or null]`, `tcp_flags` `[mask, set]`, `source_mac` a number or `null` for no
address, `from` and `to` lists of decisions, `witness_ip` a number, and `delta.limit` the number of the
bucket, with `over_limit_action`. `DiffProve/Intent.lean` builds the regions (`Intent.Field.region`,
`FwChange.region`, `hookRegion`, `FwInvariant.region`, `FwDelta.region`) and states the meaning of the
intent, `Intent.FwIntent.Holds`:

| form | `Holds` |
|---|---|
| `delta` | V2 gives the expected decision to every valid packet of the delta; the invariants hold in V2; a valid packet of the delta, seen by the hook of the chain and from `witness_ip` if given, changes its decision; no valid packet outside the delta does |
| `changes` | among the packets that the hook sees: no packet is in two changes that share no decision of V1, or none of V2; in the region of each change, V1 decides `from` and V2 `to` (for a `partial` change, one of them does, and the other one decides `from` or `to`), and a packet changes; the invariants hold in V2; no packet outside the regions changes |

With `preserve_earlier_rules`, the claim about the delta is only for the packets that reach the change
(`Network.reachesWindow`, for the window that `Intent.patches` computes: the longest common beginning,
then end, of each chain); the change must be in one chain, with the same policy, or the request is
malformed. With `delta.limit`, the packets get the expected decision while the bucket has a token, and
`over_limit_action` otherwise. Neither is a question about one region of headers: the checker asks
instead whether V2 agrees in the delta with a reference version, and two theorems show that this is the
claim.

| field | reference version | theorem |
|---|---|---|
| `preserve_earlier_rules` | `Intent.probe`: V2 with one unconditional rule of the expected decision in place of the window | `Intent.preserve_iff_agrees`, from `Network.evalChain_reached_iff_probe` |
| `limit` | `Intent.limitVersion`: a rule `["limit", bucket]` with the expected decision, and `over_limit_action` as policy | `Intent.limit_iff_agrees`, from `Intent.limitVersion_eval` |

With `stateful`, the intent is also about the persistent state that each packet leaves
(`Network.Persistent`: the connection mark, the token buckets, the `recent` lists, the ip sets): no valid packet that
the intent is about (the delta and the rest for `delta`, the packets that the hook sees for `changes`)
leaves another persistent state in V2 than in V1. With `state_changes: allowed`, the packets of the delta,
or of the regions of the changes, may: the claim is then about the packets outside them only
(`Intent.FwIntent.keptRegion`, `Intent.StateKept`). The rules that consume a token, set a `recent` entry,
change an ip set or save a connection mark are such changes: a V2 that adds or drops one in the delta needs
`state_changes: allowed`.

The reference and V2 are evaluated in the fragment of the request, or else in the stateful one. The rest
of the claim of `preserve_earlier_rules`, that a packet that does not reach the change keeps its V1
decision, is the theorem `evalChain_prefix_matched_preserved`, since only one chain changes.

`Cli.firewallIntent_complete` proves that, unless the answer is `unsupported`, it is `certified` exactly
when `Intent.FwIntent.Holds` holds, and with `stateful`, `Intent.StateKept` (`CliSpec.stateFindings_all`): the translation of the intent to searches is exact. With the theorems
on `run`, it covers what the program prints. The answer has `status` and `obligations`, a list of
`{"name", "holds", ...}` with an example when there is one: for `delta`, `delta_safety` (with
`"reference": true` and the decision of the reference as `old` when it is an agreement), `invariant` for
each invariant, `effectiveness`, `non_regression`; for `changes`, `overlap`, then `baseline`, `safety`
(each with the decisions that it `allowed`) and `effectiveness` (with `empty` when it fails) for each
change, `invariant` for each invariant, and `non_regression`. With `stateful`, a last obligation `state`
gives a packet whose persistent state changes where the intent keeps it, with the cells that differ
(`state_differs`, below). With the stateful checker, the checker evaluated by the kernel also evaluates
`checkStatefulRulesetFullEvolution` in the kernel, and its `non_regression` theorem states the claim on the
persistent state as well. For `changes`, the kernel engine evaluates `Cli.run` on the request itself
(section The kernel engine on intents with `changes`); for a `delta`, the checker is not evaluated by the
kernel for `preserve_earlier_rules` and `delta.limit`, which the generated proofs cover.

## Nginx intents

The kind `nginx_intent` carries an intent of `docs/nginx-intent.md` (`delta` or `changes`) with the keys of
its YAML file, and the two versions:

| key | content |
|---|---|
| `kind` | `nginx_intent` |
| `old`, `new` | V1 and V2, as for `nginx`; for `changes`, with the same number of servers |
| `intent` | `security_invariants`, and `delta` or `changes` |

The values are resolved by the caller: a server is its index, a path a list of bytes, a size a number of
bytes (`body_larger_than`, `body_up_to`; `old_max_body` and `new_max_body` are `null` when unlimited), a
client a list of `[lo, hi]`, and the location that a delta or an invariant names is given by its `context`
id (and, for an invariant, its `max_body_bytes`). An outcome of `from` and `to` is one of `proxy`, `status`
or `file` (a directory, which covers the files under it), with `redirected` and `context` optional. A
claim about directives is `{"directives": {"old_contexts": [[id, n], ...], "new_contexts": [...]}}`: the
two tables give the same number `n` to the contexts that differ only by the listed directives.
`DiffProve/Intent.lean` builds the regions (`NgHeader.region`, `NgChange.region`, `NgInvariant.parts`,
`NgDelta.region`) and states the meaning of the intent, `Intent.NgIntent.Holds`:

| form | `Holds` |
|---|---|
| `delta` | V2 gives the expected outcome to every request of the delta, and 413 over the new limit; the invariants hold in V2; a request of the delta (POST, with credentials and the witness body) gets visibly different outcomes; no request outside the delta changes outcome |
| `changes` | in the region of each change, without its exceptions: V1 gives an outcome of `from` and V2 one of `to`, or, for directives, the outcomes are equal once the contexts are numbered by the tables; for a `partial` change, one of the versions does and the other gives an outcome of `from` or `to`, or each request either keeps its outcome (contexts aside) or goes from `from` to `to`; and a request changes. The invariants hold in V2; no request outside the regions changes |

`Cli.nginxIntent_complete` proves that, unless the answer is `unsupported`, it is `certified` exactly when
`Intent.NgIntent.Holds` holds for the requests that a client can send (`Sendable`). There is no altered copy
of the versions: the outcomes that a claim allows are tested in Lean (`Intent.coversAny`), and the file
names under a directory by an automaton (`Cli.fileSafety`). The answer has `status` and `obligations`: for
`delta`, `delta_safety` for each part of the claim, `invariant` for each part of each invariant,
`effectiveness` and `non_regression`; for `changes`, `baseline` and `safety` (or one `partial`, with its
`baseline`, `safety` and `replacement`, or one `directives`) and `effectiveness` for each change, then
`invariant` for each invariant and `non_regression`. The answer is `unsupported` when one search is.
For `changes`, the kernel engine evaluates `Cli.run` on the request, on small configurations only (section
The kernel engine on intents with `changes`).

## Request

| key | kinds | content |
|---|---|---|
| `kind` | all | `firewall`, `firewall_stateful` or `nginx` (for `firewall_intent` and `nginx_intent`, see the sections Firewall intents and Nginx intents; for `python` and `python_eval`, the section Python) |
| `mode` | all | `equiv` (same decisions everywhere) or `evolution` |
| `old`, `new` | all | V1 and V2 |
| `main` | firewall | the analysed chain |
| `delta` | all, `evolution` | region where the decisions may change |
| `safety` | all, `evolution` | list of `{"region": ..., "allowed": [...]}`, all of them required of V2 |
| `valid` | firewall, `evolution`, optional | region of the packets that count; all of them by default |
| `witness_region` | all, `evolution`, optional | the change must have an effect in this part of the delta |
| `state_changes` | `firewall_stateful`, `evolution`, optional | `true`: the persistent state may change in the delta; `false` by default |
| `compare` | firewall, `evolution`, optional | `decisions` to compare the decisions only, or `full` (the default): with `firewall_stateful`, the decisions and the persistent state |

An unknown key is an error, so that a misspelled obligation is never ignored.

`witness_region` only adds a condition to `certified`. For nginx, the two outcomes of the witness must
also differ by more than context ids and redirects, and neither may be `unmodeled`.

### Regions

`["all"]`, `["none"]`, `["not", r]`, `["and", r, ...]`, `["or", r, ...]`, or a leaf:

- firewall: a test of the packet header, among those of the stateless fragment below;
- nginx: `["path", p]`, `["path_prefix", p]`, `["method", [m, ...]]` with any names, `["has_auth", b]`,
  `["has_content_length", b]`, `["body_size", lo, hi or null]`, `["client_address", lo, hi]`,
  `["server", i]`.

An index that selects no server gives the outcome `unmodeled`, which no safety obligation allows. The
region of an nginx safety obligation therefore has to name its server, even when there is only one.

### Rulesets

A ruleset is `{"policy": action, "depth": n, "chains": [{"name": ..., "rules": [...]}]}`. A rule is
`{"conds": [{"negated": false, "test": [...]}], "target": [...]}`; `negated` is optional.

Targets: `["accept"]`, `["drop"]`, `["reject"]`, `["continue"]`, `["return"]`, `["jump", chain]`,
`["goto", chain]`, `["update", u]`, where `u` is `["mark", keep, value]`, `["connmark", keep, value]`,
`["save_mark", keep, mask]`, `["restore_mark", keep, mask]`, `["set_member", set, flags, add]` (SET
`--add-set` when `add` is true, `--del-set` otherwise) or `["bump", source, change]`.

| tests | fragment |
|---|---|
| `["src", lo, hi]`, `["dst", lo, hi]`, `["proto", n]`, `["sport", ranges]`, `["dport", ranges]`, `["ports", ranges]` | stateless |
| `["in_iface", name, wildcard]`, `["out_iface", name, wildcard]`, `["state", [s, ...]]`, `["tcp_flags", mask, value]` | stateless |
| `["icmp", type, code or null]`, `["has_src_mac"]`, `["src_mac", n]`, `["opaque", i]` | stateless |
| `["mark", mask, value]`, `["connmark", mask, value]`, `["limit", bucket]` | stateful |
| `["recent", op, list, dst, mask, window or null, count, ttl]`, with one `dst` and `mask` for each list | stateful |
| `["attr_in", attribute, ranges]` | stateful |
| `["attr_bits", attribute, mask, value]`, `["attr_any_bit", attribute, mask]` | stateful, for attributes up to 255 |
| `["state_or_nat", states, bits]`, with `bits` among 0, 16 (SNAT), 32 (DNAT) and 48 | stateful |
| `["in_set", set, flags]`, with one `flags` for each set, the same in its SET targets | stateful |
| `["opaque_at", i, source]`, `["opaque_each", i]` | none |

Addresses are numbers and `ranges` is a list of `[lo, hi]`. Buckets, lists, ip sets and opaque tests are
numbers chosen by the caller, the same ones in V1 and V2.

An ip set holds elements, each a list of numbers: an address, or a port as `proto * 65536 + port` (for
ICMP, `type * 256 + code`; 0 for a protocol without ports). `flags` is a list of booleans, true for `src`
and false for `dst`, one for each dimension (`Network.Packet.setKey`). With fewer flags than the set has
dimensions, the kernel (`ip_set_test`, `ip_set_add` and `ip_set_del` in `ip_set_core.c`) does nothing:
the match never holds, its negation always holds, and a SET target leaves the set unchanged; the model
does the same (`Network.Packet.setDimsOk`, which counts the flags as 1 to 6, the numbers iptables
accepts). Which dimensions are ports is part of the environment (`Packet.setPorts`),
since the type of a set is defined outside the ruleset. The initial content of the sets is an input, the
same for V1 and V2; a SET target adds or deletes exactly the element of the packet, so the model assumes
sets whose elements are single keys (`hash:ip`, `hash:ip,port`, `bitmap:ip`, ...), that are never full,
and without timeouts. A `set` match is exact for every type; a SET target on a `hash:net` set, which
adds a whole network, is not.

An interface test with `wildcard` true matches every name that starts with `name` (`-i eth+`), the
name itself included; with `false`, only `name`. The checker represents sets of names as tries
(`PrefixSet` in `SymSet.lean`), so wildcards, exact names and their negations are decided exactly over
all names. A witness name is as short as the trie allows: a prefix that the set requires followed by one
digit or letter (`eth0` for `eth+`, `x0` when no name is required), or a name of the rules. The model does
not bound the length of a name, but a witness is at most one character longer than the deepest name or
prefix of the rules that it follows, so with the names that iptables accepts it has at most 15
characters unless the rules exclude every shorter one.

`["opaque", i]` is an uninterpreted test, such as `-m policy --dir in --pol ipsec`: its result is an
unknown Boolean of the packet (`oracle i 0`), one for each number, the same in V1 and V2 and for the
whole traversal. The checker decides over every assignment of these Booleans (`LitSet`), so a
certificate holds whatever the tests mean, and a counterexample states the result of each of them.
The tests whose result changes during the traversal (`opaque_at`, `opaque_each`) stay outside both
fragments.

### Servers and locations

A configuration is a list of servers, and a server is the list of its locations. `path` and `kind` are required; the other keys
have the default values of `Http.LocationBlock`. Strings hold one character per byte.

| key | value |
|---|---|
| `kind` | `["plain"]`, `["exact"]`, `["noRegex"]`, `["named"]`, `["pattern", regex, nocase]`, `["regex", i]` |
| `max_body_bytes`, `upstream`, `return_status` | a value or `null` |
| `require_auth`, `satisfy_any`, `internal`, `opaque` | Booleans |
| `ctx`, `hop_ctx`, `index` | context ids, list of names |
| `rules` | list of `[allow, [lo, hi] or null]` |
| `limit_except` | `[methods, rules, require_auth]` or `null` |
| `error_pages` | list of `[codes, target]`, with `["uri", u]`, `["named", n]` or `["redirect", code, ctx]` |
| `try_files` | `[[[template, is_dir], ...], fallback]`, with `["code", n]`, `["uri", template]` or `["named", n]` |
| `root` | `[dir, strip]` or `null` |
| `program` | list of `["set", name, template]`, `["ret", code, ctx, plain]`, `["branch", negated, cond, size]`, `["rewrite", regex, template, flag]` |

Regular expressions, templates and conditions are the tuples of `frontends/nginx.py`, as arrays. An allowed
outcome of `safety` is `["proxy_pass", upstream, ctx]` or `["status", code, ctx]`, without redirect.

## Answer

| key | content |
|---|---|
| `status` | `certified`, `counterexample`, `unsupported` or `error` |
| `failure` | for a counterexample: `safety`, `ineffective` or `regression`, the first one in this order |
| `reason` | text |
| `packet` or `request`, `old`, `new` | the example, and the decisions of V1 and V2 for it |
| `obligations` | for `evolution`: `safety` (one entry for each obligation), `effectiveness`, `non_regression`; each entry has `holds` and an example when there is one |
| `elapsed_ms` | time spent by the program |

An `ineffective` change has no example. In `equiv` mode a difference is a `regression`.

With `firewall_stateful`, an example also has `old_state` and `new_state`, the persistent state that each
version leaves after the packet (`connmark`, `tokens` as `[bucket, count]` for the buckets of the rules,
and for each `recent` list of the rules the entry of the address of the packet, with `same_ttl` and the
`hits` of the windows of the rules, and `sets` as `[set, element, member]` for the element of the packet
in each set of the rules), and `state_differs`, the cells that differ, such as `"tokens 0"`,
`"recent 1"`, `"set 2"` or `"connmark"`. A packet with the same decision in V1 and V2 and a non-empty `state_differs`
is a change of the persistent state only.

A packet also holds the state that it finds: `attributes` that are not the default ones, `tokens` as
`[bucket, count]`, and for each `recent` list the address, `same_ttl` and the `hits` as `[window, count]`,
the window `null` standing for all the recorded hits, `sets` as `[set, element, member]` for the
element of the packet in each set of the rulesets, and `opaque` as `[i, result]` for each test
`["opaque", i]` of the rulesets.

A request holds `path`, `method` (any name), `body_size`, `has_content_length`, `has_auth`,
`client_address`, and the world in which it is evaluated:

| key | content |
|---|---|
| `server` | index of the server that gets the request |
| `files`, `directories` | the names that exist; no other one does |
| `matching` | numbers of the uninterpreted patterns that match the path of the request |
| `matching_at` | list of `[number, uri]`: the patterns that match a URI reached by an internal redirect |

These strings hold one character per byte, like those of the locations. An outcome is an object with
`kind` (`status`, `proxy_pass`, `file` or `unmodeled`), `value`, `ctx`, and `via`, the internal redirects
that lead to it.

## Python

The kind `python` checks an evolution of a Python module of `frontends/python_api.py`; the kind
`python_eval` evaluates a function of a program, for the tests of the model against CPython. Their
requests have none of the keys above.

The model is `DiffProve/Python.lean`: integers, booleans and strings; `+`, `-`, `*`, `//` and `%` with
floor semantics, `min`, `max`, comparisons, `and`, `or`, `not`, conditional expressions, `if`
statements, assignments and calls of functions defined before. The checker
(`DiffProve/PyCheck.lean`) executes each obligation symbolically (`DiffProve/PySym.lean`), and decides
the linear integer constraints of each path by Fourier-Motzkin elimination with the rounding of the
Omega test (`DiffProve/PyLia.lean`). For an obligation that holds on every input, the checker needs every
path to be infeasible; for one that needs an input (the effectiveness), a model of one path, which the
theorems show to be an input of the model with the claimed values.

The symbolic execution carries the literals of the path to each node, and does not ask again a
question that they decide (the same linear combination up to a constant, its negation, the same
string), nor a constant one: both versions of an endpoint are executed in the same query, so where
their code is the same the product of their trees keeps one leaf per path instead of all pairs. A
second `x // k` of the same term reuses the variable of the first one. Each path gets only the
definitions of `x // k` that its constraints depend on. The solver drops a constraint that another one
implies, stops at two constraints whose sum is a negative constant, reduces an equality whose
coefficients are not 1 or -1 by changes of variables (Euclid's algorithm, as in the equality step of the
Omega test), substitutes a variable with the coefficient 1 or -1 in an equality instead of combining all
its bounds, and eliminates the variable that leaves the fewest constraints among the exact ones.

| theorem | statement |
|---|---|
| `PyCheck.check_certified` | `certifies P = true → Certified P`: every changed endpoint satisfies its `CertifiedEvolution` contract, its baseline range, the tightness of its new range and its exact output, and every untouched endpoint gives the same value in V1 and V2, for every typed input |
| `PyCheck.check_refuted` | an obligation with a counterexample, or an ineffective change, refutes `Certified P` |
| `PyCheck.check_certified_iff` | when no obligation is `unsupported`, `certifies P = true ↔ Certified P` |
| `PyLia.solve_decides` | when the solver does not answer `unknown`, it answers `unsat` exactly when the constraints have no integer solution |

An obligation is `unsupported` for a product of two terms that are not constants, a division or a
modulo by an expression that is not a non-zero literal, an operation on values of the wrong type, and when an
elimination step is not exact and its model does not satisfy the constraints (the dark and grey shadows
of the full Omega test are not implemented). An elimination is exact when, for each pair of bounds, one
coefficient is 1 or -1, or their combination is a constant at least `(a - 1) * (b - 1)` for the
coefficients `a` and `b` (the two bounds of `q = x // k`), or when the variable has the coefficient 1 or -1
in an equality. Inside the fragment F of `frontends/python_fragment.py`, only
the last case remains.

`lean-diff-proof verify python_api` uses this checker with the engines `compiled` and `auto`; the kernel
engine uses the generated proofs, since this checker is not evaluated by the kernel yet. With the default
engine `auto` and no `--keep-lean`, when the checker answers `unsupported`, the generated proofs decide,
and the `Fragment` line of the report says so.

| key | content |
|---|---|
| `old`, `new` | lists of functions, callees first: `{"name", "params": [[name, type], ...], "ret", "body"}`, a type being `int`, `bool` or `str` |
| `changes` | list of `{"name", "params", "old_index", "new_index", "valid", "unchanged", "range", "baseline", "exact"}`: the positions of the endpoint in the two programs, the intent expressions (`exact` may be `null`), and the ranges as `[lo, hi]` or `null` |
| `untouched` | list of `{"name", "params", "old_index", "new_index"}` |

A statement is `["return", e]`, `["assign", x, e, rest]` or `["if", c, then, else]`. An expression is
`["lit", v]`, `["var", x]`, `["neg", a]`, `["not", a]`, `[op, a, b]` with `op` one of `add`, `sub`,
`mul`, `min`, `max`, `and`, `or`, `["floordiv", a, k]`, `["mod", a, k]`, `["cmp", op, a, b]` with `op`
one of `<`, `<=`, `>`, `>=`, `==`, `!=`, `["ite", c, t, e]` and `["call", j, [a, ...]]`, `j` being the
position of the callee.

The answer has `status` (`certified`, `counterexample` or `unsupported`, then with a `reason`) and
`obligations`, a list of `{"endpoint", "obligation", "result"}`. The obligations of a changed endpoint are
`range`, `exact`, `baseline`, `effectiveness` and `non_regression`, in this order, then come those of the
untouched endpoints, `untouched`. A result has `status`: `proved` (with the `input` of the witness for
`effectiveness`), `counterexample` with its `input`, `ineffective`, or `unsupported` with its `reason`.

A `python_eval` request has `program`, `index` and `inputs`, a list of lists of arguments; its answer is
`{"status": "values", "values": [...]}`, with `null` where the evaluation fails.

## Examples

### `firewall`

```json
{"kind": "firewall", "mode": "evolution", "main": "INPUT",
 "old": {"policy": "drop", "depth": 0, "chains": [{"name": "INPUT", "rules": []}]},
 "new": {"policy": "drop", "depth": 0, "chains": [{"name": "INPUT", "rules": [
   {"conds": [{"test": ["proto", 6]}, {"test": ["dport", [[443, 443]]]}], "target": ["accept"]}]}]},
 "delta": ["and", ["proto", 6], ["dport", [[443, 443]]]],
 "safety": [{"region": ["dport", [[22, 22]]], "allowed": ["drop"]}]}
```

The answer is `certified`, with a packet to port 443 under `obligations.effectiveness`.

### `firewall_stateful`

```json
{"kind": "firewall_stateful", "mode": "equiv", "main": "INPUT",
 "old": {"policy": "drop", "depth": 0, "chains": [{"name": "INPUT", "rules": [
   {"conds": [{"test": ["limit", 0]}], "target": ["accept"]}]}]},
 "new": {"policy": "drop", "depth": 0, "chains": [{"name": "INPUT", "rules": []}]}}
```

The answer is a `counterexample`: a packet with `"tokens": [[0, 1]]`, `"old": "accept"` and `"new": "drop"`,
and `"state_differs": ["tokens 0"]`, since V1 takes the token and V2 does not. Two versions with the policy
`accept`, one with the `limit` rule and one without, are not equivalent either: the packet is the same,
with `"old": "accept"`, `"new": "accept"` and `"state_differs": ["tokens 0"]`.

### `nginx`

```json
{"kind": "nginx", "mode": "evolution",
 "old": [[{"path": "/up", "kind": ["exact"], "max_body_bytes": 5, "upstream": "http://up.example.com"}]],
 "new": [[{"path": "/up", "kind": ["exact"], "max_body_bytes": 9, "upstream": "http://up.example.com"}]],
 "delta": ["and", ["path", "/up"], ["body_size", 6, 9]],
 "safety": [{"region": ["and", ["server", 0], ["path", "/up"], ["body_size", 0, 9]],
             "allowed": [["proxy_pass", "http://up.example.com", 0]]}]}
```

The answer is `certified`.

## Cost

Wall-clock times on one desktop machine, process start included. The inputs are the shipped examples and
the synthetic families of `benchmarks/run_benchmarks.py`. They give an order of magnitude only. The rows of
the synthetic families in the first two columns were measured again on 2026-12-15 with that script (median of
three runs, as in the paper).

| input | `kernel`, generated proofs | `compiled` | `kernel`, checker evaluated by the kernel |
|---|---|---|---|
| firewall example, 4 rules | 0.3 s | 0.03 s | 0.6 s |
| firewall `disjoint`, 25 rules | 0.4 s | 0.05 s | 2.2 s |
| firewall `disjoint`, 50 rules | 0.5 s | 0.04 s | 6 s |
| firewall `disjoint`, 100 rules | 0.7 s | 0.06 s | 19 s |
| firewall `disjoint`, 200 rules | 1.1 s | 0.12 s | not measured |
| nginx example, 4 locations | 0.4 s | 0.09 s | unsupported, see below |
| nginx, 10 exact locations and `/` | 0.4 s | 0.04 s | unsupported |
| nginx, 100 exact locations and `/` | 1.1 s | 0.13 s | unsupported |
| nginx, 200 exact locations and `/` | 2.0 s | 0.24 s | unsupported |
| nginx, 500 exact locations and `/` | 4.8 s | 0.64 s | unsupported |
| nginx, 1000 exact locations and `/` | not measured | 1.5 s | unsupported |
| nginx `mixed`, 200 locations | not measured | 0.77 s | unsupported |
| nginx `mixed`, 1000 locations | not measured | 4.7 s | unsupported |
| Python example, each of the four V2 | 0.45 s | 0.14 s | unsupported |

- `compiled` is faster than the generated proofs on firewalls and on nginx at these sizes. On nginx its time grows
  about linearly with the number of locations (`mixed`: a quarter each of exact, prefix, `^~` and
  regular-expression locations; `benchmarks/README.md` gives the command). It used to grow with the
  square: 5.3 s for 200 exact locations, 33 s for 500, 128 s for 1000, and 630 s for 200 `mixed`
  locations. Three changes removed this, with the theorems unchanged:
  - `diffTree` follows the two decision trees together (`Tree.zip`): a question that V1 and V2 ask at
    the same point is asked once, so two servers that share most locations cost about one;
  - the automaton of a prefix location subtracts only the prefixes that extend its own, which are the
    only ones that can beat it (`startsWith_of_beats`);
  - the conditions of location selection are compiled once per server, not once per search, and the
    pieces of V2 alone, which only safety obligations by region read, are computed when one needs them.
  For 1000 exact locations, the checker takes 0.8 s, the rest is the Python frontend.
- On Python, `compiled` is the verified checker of the section Python (the column of the generated
  proofs is the run with `--engine kernel`).
  The checker itself answers in about 40 ms on each example. Before the pruning of the paths by their
  literals and the other changes of the section Python, it took 0.9 s on `api_v2_good` and 12 s on
  `api_v2_overflow` (26 s on a loaded machine). On the 120 random programs of
  `tests/test_python_model_gap.py`, each checked against itself with its last result rewritten
  (`e + 0`, `not not e`), it decided 92 programs within 60 s, gave no answer on 26 (out of time or of
  memory) and answered `unsupported` on 2; it now decides all 120, in 50 ms at most. On 1000 random
  programs checked against a copy with one integer literal changed, it decides 975 (739 certified,
  236 counterexamples, all confirmed by CPython), in 1.5 s at most and 30 ms in the median, and
  answers `unsupported` on 4, whose eliminations need the dark or grey shadow; 21 programs were outside
  the frontend's subset after the change.
- The checker evaluated by the kernel is practical up to about 100 firewall rules.
- The checker evaluated by the kernel on nginx is practical only for two or three locations with very short paths: 6.5 s for
  the paths `/a` and `/`, 25 s for `/abcd` and `/`, 63 s for `/a`, `/` and a location `/b` with `root`.
  With a path of 11 characters there was no answer after 90 s, and the previous checker filled the memory.
  Above a small size it answers `unsupported` without starting Lean. The size is the number of
  characters in the distinct paths of the locations, plus 4 for each `root`, `try_files`, `rewrite` or
  `if`, `limit_except` and `error_page` of a location; the limit is 9 (`symbolic.MAX_KERNEL_SIZE`). Use
  `compiled` or the generated proofs for such a configuration. Lifted, the limit costs about 2 minutes
  and 16 GB on `examples/nginx` (size 29), which the kernel decides as the compiled checker does on
  `nginx_v2_good.conf`; `scripts/kernel_budget.py` measures these runs.

Both modes stop at the limit of `LEAN_DIFF_PROOF_TIMEOUT` (300 s by default). A checker that gives no
answer in time is `unsupported`; a kernel evaluation that does not end is a failed report.

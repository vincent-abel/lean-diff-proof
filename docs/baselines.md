# Baselines

## fffuu

fffuu is the stand-alone Haskell tool of Diekmann, Hupel, Michaelis, Haslbeck and Carle, "Verified iptables
Firewall Analysis and Verification" (Journal of Automated Reasoning, 2018). More than 80% of its code is
generated from the Isabelle/HOL theories `Iptables_Semantics`. This section says what it can and cannot do on
the firewall pairs of this project.

### Status: not run

fffuu was not run in this comparison. What blocked it:

- No prebuilt binary is available. The only GitHub release of `diekmann/Iptables_Semantics`
  (`stable_jun_2017`) has no assets. The README of `haskell_tool/` points to nightly builds on Bintray, a
  service that has since closed (from memory, not checked again here).
- Building from source needs GHC and cabal or stack. The cabal file of `haskell_tool/` (repository head
  `e0a2516`, May 2018) says `tested-with: GHC >= 7.8 && < 8.1` and pins `containers < 0.6` and
  `bytestring < 0.10.9`, so a current GHC would need relaxed bounds and maybe source fixes. The GHC package of
  the distribution installs about 1 GB, which is beyond the small packages allowed for this work, and
  installing a toolchain with ghcup in a user directory was refused by the permission policy of the session.
- Isabelle was not considered: the theories need gigabytes and, by the README, about 14 CPU hours to check.

The comparison below is therefore static. It reads the fffuu sources at `e0a2516` (`haskell_tool/lib/Network/
IPTables/{Parser,Ruleset,Analysis,Main}.hs`) and the journal paper (preprint from the authors' page), and it
lists, for each pair, which features of the rulesets fffuu reads exactly, which it abstracts and which make it
stop. No fffuu verdict or runtime was measured. A script `tests/baselines/fffuu_compare.py` was not written,
because it could not have been checked against a real fffuu.

To run it later: build `fffuu` from `haskell_tool/`, then run `fffuu --chain FORWARD V1` and the same on V2
(or `--chain INPUT`), with `--service_matrix_dport P` for each TCP port of interest, and compare the two
outputs by hand or with a diff of the "to simple firewall" sections and of the service matrices.

### What fffuu does

From the sources and the paper:

- **One ruleset at a time.** The command takes one `iptables-save` file (`Main.hs`: one unlabeled argument),
  loads one table (default `filter`) and one chain (default `FORWARD`), unfolds user-defined chains into one
  linear chain, and prints the simple firewall, a check of spoofing protection per interface, and service
  matrices. There is no option to load a second ruleset, and no equivalence or difference check between two
  versions. Two versions can only be compared by comparing these outputs, which are over-approximations
  (below), so equal outputs do not show that the rulesets are equivalent, and different outputs do not give a
  packet whose decision changes.
- **NEW packets only.** The simple firewall and the service matrices are computed after
  `packet_assume_new` (`Analysis.hs`). The paper, Section 10: "We only consider NEW packets, i. e.,
  --ctstate NEW and --syn for TCP packets". Changes for ESTABLISHED, RELATED or INVALID traffic are outside
  every analysis.
- **Unknown matches are abstracted.** The parser reads `-p`, `-s`, `-d`, `-i`, `-o`, `-m iprange`,
  `-m tcp`/`-m udp` with `--sport`, `--dport`, `--tcp-flags`, `-m multiport`, `-m state --state` and
  `-m conntrack --ctstate`. Every other token becomes an unknown primitive (`Extra`). The paper, Section 6.1:
  "we [...] treat all primitives which are not definitely stateless as 'unknown'". The default analysis is the
  upper closure, an over-approximation: in the words of `Main.hs`, "if the analysis concludes that the
  packets you want to be dropped are dropped in the loaded overapproximation, then they are also dropped for
  your real firewall". Rules on `limit`, `recent`, `mac`, `mark`, `connmark`, `owner`, `length`, `set`,
  `connlimit`, `icmp` types and `--syn` are thus approximated, not decided.
- **Two decisions.** `REJECT` is rewritten to `DROP` (paper, Section 5: "replacing Reject actions with Drop
  actions" preserves the semantics, since both deny the packet). A change between `REJECT` and `DROP` is not
  visible.
- **Supported actions.** `ACCEPT`, `DROP`, `REJECT`, `LOG`, `RETURN`, calls to user-defined chains, and `-g`
  when `rewrite_Goto_safe` succeeds (the README of the repository: "GOTO to terminal chains"). Any other target
  is parsed as a call to an undefined chain and the load stops (`Ruleset.hs`: "Unfolding ruleset failed [...]
  Are there any actions not supported by this tool?"); the paper, Section 4, names `CONNMARK`, `NFQUEUE` and
  `NFLOG` as examples.
- **Service matrices are TCP only**, for one source and one destination port each (default 10000 to 22 and
  to 80): `mk_parts_connection_TCP` in `Analysis.hs`. UDP and ICMP services have no matrix.
- **Scope.** The `filter` table; `fffuu` for IPv4 and `fffuu6` for IPv6. Packet modification (NAT, mangle)
  is not supported. Input must be `iptables-save` format with Unix newlines.

### Comparison with the checker of this project

| | fffuu | lean-diff-proof checker |
|---|---|---|
| Input | one `iptables-save` file | two rulesets (`iptables-save`, `iptables -S` or nft) and an intent, or none for `infer` |
| Question answered | which NEW packets may be accepted (over-approximation), service matrices, spoofing protection | does every packet keep its decision outside the declared change, and does the change hold |
| Connection state | NEW only | the five `conntrack` states, the same unknown state in both versions |
| `limit`, `recent`, marks | abstracted (unknown) | modeled, state treated as equal in both versions (`docs/firewall-model-gap.md`) |
| `REJECT` vs `DROP` | merged | distinct |
| MARK, CONNMARK, SET targets in filter | load stops | see `docs/coverage.md` |
| User chains, `RETURN` | unfolded | modeled |
| Counterexample | none (no comparison) | a packet with both decisions |
| Proof | Isabelle theorems for the generated code | Lean theorems (soundness and completeness of the checker against the model) |
| IPv6 | yes (`fffuu6`) | no (IPv4 filter table) |

### Per pair

For each pair, the features found in the `filter` table of both versions (static scan, see Method).
"Abstracted" means that the verdict fffuu would give is an approximation for the rules that use these
features; "stops" means that fffuu would refuse the file.

| Pair | Rules (V1) | Read exactly | Abstracted by fffuu | fffuu would | What our checker reports | Visible to fffuu? |
|---|---|---|---|---|---|---|
| `examples/firewall` (3 V2 variants) | 4 | `-s`, `-p`, `--dport` | none once converted | load after conversion to `iptables-save` format | good: certified; shadowed and leak: rejected with a packet | the leak and the shadowing show in the port 443 service matrix of V2, if a reader compares it with V1; no verdict |
| Medium-sized company, 30.01 to 31.01.2016 | 585 | `conntrack`, `tcp`, `udp` | `recent` (6 rules), ICMP type; 58 `REJECT` rules become `DROP` | load | established traffic to 52 blocklisted addresses: `REJECT` to `ACCEPT`; UDP 1194 on INPUT: `REJECT` to `ACCEPT` | the first change is about ESTABLISHED packets, so no; the second concerns NEW packets but UDP, so no service matrix shows it; it can only be found by comparing the simple INPUT firewalls by hand, and the `recent` rule that keeps it partial is abstracted |
| TUM chair, 2015-05-13 to 2015-05-15 | 4822 | `state`, `tcp`, `udp`, `multiport` | `mac` (1639 rules), `recent` (7), `limit` (3), `sctp` (2); 15 `REJECT` | load | 35 changes | only through the over-approximation of NEW packets |
| TUM chair, 2015-05-15 to 2015-09-03 | 4814 | same | `mac` (up to 1653 rules), `recent`, `limit`, `sctp` | load | 27 changes | same |
| TUM chair, 2015-09-03 to 2016-03-16 | 4946 | same | `mac` (up to 1653), `recent`, `limit`, `sctp` | load | 15 changes | same |
| TUM chair, 2016-03-16 to 2016-06-27 | 4911 | same | `mac` (up to 1931), `recent`, `limit`, `sctp` | load | 16 changes | same |

The rule counts are those of the whole `filter` table. Our results are those of `paper/main.tex`
(section "Real-World Firewalls and Public Histories") and `docs/firewall-intent.md`.

The 75 firewall fixture pairs of `tests/test_symbolic_cli.py` (`test_firewall_fixtures`) are written in
`iptables -S` format; fffuu needs `iptables-save` format. The conversion is mechanical through
`iptables-restore` and `iptables-save` in a network namespace, which also adds the `-m tcp` or `-m udp` that
`iptables-save` always writes: as written, the port matches of 21 fixture files and of `examples/firewall`
have no module prefix, and the parser of fffuu would read them as unknown tokens. By test class:

| Fixture class | Pairs | Only exact features | Abstracted features | fffuu would stop |
|---|---|---|---|---|
| `TestEvolutions` | 23 | 9 | 14 (`limit` 11, `mac`, `mark`, `policy`, `--syn`) | 0 |
| `TestLimitEvolutions` | 7 | 0 | 7 (`limit`) | 0 |
| `TestStateEvolutions` | 26 | 0 | 17 (`recent` 11, `mark` 7, `owner`, `connmark`, `set`, `limit`, `length`, `connlimit`) | 9 (targets `MARK`, `CONNMARK`, `SET`) |
| `TestChainEvolutions` | 12 | 6 | 6 (ICMP type, `limit`) | 0 (7 pairs use `-g`, which loads only if the goto can be rewritten) |
| `TestEarlierRules` | 6 | 6 | 0 | 0 |
| `TestChainScale` | 1 | 1 | 0 | 0 |
| Total | 75 | 22 | 44 | 9 |

Even on the 22 pairs with only exact features, fffuu gives no verdict on the change: it describes each version.
25 pairs use `REJECT`, whose difference with `DROP` it does not see, and the `TestStateEvolutions` pairs that
change only non-NEW traffic are outside its analysis.

### Runtime on the TUM FORWARD chains

Not measured. The paper (Section 14, Table 1, firewall A, the same chair) reports, for dumps of May 2015 with
4814 rules and of September 2015 with 4946 rules (the rule counts of our dumps of 2015-05-15 and
2015-09-03), 477 s and 578 s for the over-approximation and 618 s and 820 s for the under-approximation. These
times are for code run inside Isabelle (code reflection) on an i7-2620M laptop with 2 cores and 8 GB, include
the code generator, and cover the translation to the simple firewall, the partition of the address space and
two service matrices, for one ruleset. The paper adds that fffuu "adds another order of magnitude of speedup",
without a figure. Comparing two versions with fffuu takes two such runs and gives no verdict.

On the same pairs, our checker decides one request in 4 s and `infer` gives a certified intent in 39 s to
2 min 37 s (`paper/main.tex`). The tasks differ, so these numbers are not a speed comparison.

### Method

- fffuu facts: sources of `diekmann/Iptables_Semantics` at `e0a2516` (`haskell_tool/`), its READMEs, and the
  preprint of the journal paper. Statements marked "from memory" were not checked.
- Feature scan: for each file, the `-A` lines of the `filter` table were split into tokens; each `-m` module
  and each option was classed against the parser of fffuu (exact if `Parser.hs` reads it, abstracted
  otherwise), and each target against the actions of `Parser.hs` and the chains of the file (a target that is
  neither stops fffuu). The fixtures were collected by running `test_firewall_fixtures` with `symbolic.load`
  wrapped to copy its input files. The TUM dumps and the corpus files are not in the repository; see
  `scripts/fetch_corpus.py` for the corpus.

### Limits

- Nothing here was measured with fffuu. A load that the scan predicts can still fail (for example on a
  parse error not covered by the scan, or a goto that cannot be rewritten), and an abstracted feature can
  still let fffuu give the exact answer when the over-approximation happens to be tight.
- The scan reads tokens, not the full grammar of fffuu: an option of a known module that fffuu does not read
  (such as `-m tcp --syn`) makes fffuu treat the module tokens as unknown; the scan counts such options
  separately but may miss rare forms.
- The runtime figures are those of the paper, on other hardware, for another task.

## SMT (Z3)

An SMT encoding of the firewall differential problem, solved with Z3, compared with `diffprove-check`
(`--engine compiled`). The encoding is **not verified**: it is a baseline written by hand from
`lean_core/DiffProve/Network.lean`, and a verdict of it proves nothing. Script:
`tests/baselines/smt_firewall.py`.

### Method

**Same input, different decision procedure.** The script reads the JSON requests of `diffprove-check`
([diffprove-check.md](diffprove-check.md)): both sides share the frontend (parser, chain unfolding into the
request) and differ only in how they decide. For the fixtures and the inferred intents, the script replaces
`symbolic.run_checker` with a spy: every firewall request that the Python code sends goes to the checker,
then to Z3, and the two answers are compared. A request of kind `firewall`, or `firewall_intent` without
`stateful`, that the checker rejects as outside the stateless fragment is not compared, since the Python
code asks again with the stateful checker. The client may hold the text of a ruleset in place of its value
(`symbolic.JsonText`) and gives the rulesets names in a live checker (`define`, since 2808b1b); the spy sits
in front of `symbolic.run_checker`, above that naming, and reads the value back from the text, so it always
compares whole requests.

**Encoding.** One set of packet variables, shared by V1 and V2:

| field | sort |
|---|---|
| source and destination addresses | 32-bit vectors |
| source and destination ports | 16-bit vectors |
| protocol, ICMP type and code | 8-bit vectors |
| TCP flags | 8-bit vector below 64, tested under a mask |
| input and output interfaces | an integer over the classes of names that the tests tell apart: each exact name, the empty name, one name for each wildcard prefix, one other name; exact, wildcards included |
| connection state | an integer over `new`, `established`, `related`, `invalid`, `untracked` |
| source MAC | a Boolean (present) and an integer |
| packet and connection marks | 32-bit vectors |
| tokens of each `limit` bucket | a natural number |
| `recent` list | for the key of the packet (one key per list, as the checker requires): hits in each window of the tests, in the shortest window (0 s, which only the comparison of states reads), monotone in the window and at most the total, and `same_ttl` |
| ip set | whether the element of the packet is in the set, a Boolean (one list of flags per set, as the checker requires, so the packet has one element per set), and whether the set has more dimensions than flags (a free Boolean: the type of a set is outside the ruleset), in which case its tests fail and SET changes nothing |
| bounded attributes (`length`, `ttl`, `ctstatus`, owner, ...) | 33-bit vectors with the bounds and relations of `Packet.attrValid` |
| `opaque` test that reads no version | a Boolean, the same in V1 and V2 |

A chain is evaluated forward, as `evalTail`: a rule fires when it is still reached and its conditions hold;
the state (marks, tokens, `recent` entries, ip sets) is threaded through each condition (`condsHold`,
`condsAfter`: the conditions after the first false one are not evaluated) and through MARK, CONNMARK,
`--save-mark` and `--restore-mark`, which change the connection mark only for tracked packets, and SET,
which adds or deletes the element of the packet. A rule changes the state only while the chain is still
evaluated for the packet, so the state at the end is the one that `evalRulesetFull` leaves. `jump` inlines
the called chain and goes on when it gives no verdict, `goto` inlines it in place of the rest, `return`
leaves the chain, and calls nest at most `depth` times, as `evalCalled`. The decision term is shared: a
chain called twice with the same state terms is encoded once.

**Queries.** For `equiv`: is there a valid packet where V1 and V2 differ. For `evolution`, one query for
each obligation, with the regions of the request: for each safety obligation, a packet of `valid` and of
its region that V2 does not give an allowed decision (safety); a packet of `valid ∩ delta` where V1 and V2
differ (the change has an effect), then of `valid ∩ delta ∩ witness_region` (effectiveness); a packet of
`valid \ delta` where they differ (non-regression). With `firewall_stateful`, unless `compare: decisions`,
"differ" means another decision or another persistent state (connection mark, tokens, the `recent` entry
of the packet, the elements of the packet in the ip sets: `Network.Persistent`, as `evalRulesetFull`), and,
unless `state_changes: true`, a packet of `valid ∩ delta` whose persistent state differs is a regression
too (`stateRegression`). The status follows the order of the checker: safety, then no effect in the delta,
then regression, then no effect in the witness region.

For `firewall_intent`, the obligations of `Cli.answerIntent`, in its order, each one query on the regions of
`Intent.lean` (`hookRegion`, `Field.region`, `FwChange.region`, `FwInvariant.region`, `FwDelta.region`,
`FwDelta.witness`, `overlaps`): for a `delta`, `delta_safety` (V2 gives the expected decision in the delta,
or, with `preserve_earlier_rules` or `delta.limit`, V2 agrees with the reference version there, which the
script builds as `Intent.probe` and `Intent.limitVersion` do), each `invariant`, `effectiveness` and
`non_regression`; for `changes`, `overlap`, then `baseline`, `safety` and `effectiveness` for each change
(with the two cases of a `partial` change, `keepsV1`), each `invariant` and `non_regression`; with
`stateful`, the obligation `state` on `FwIntent.keptRegion`. Each query has the time left of 300 s for the
request; Z3 `unknown` is reported as unsupported.

**Checks of both sides.** Every packet that either side gives is evaluated again by a concrete evaluator
of `Network.lean` written in the script, which must give the decisions that the side claims, and, when the side says whether the persistent state
changes (`state_differs` of the checker, the model of Z3), the same answer on the cells of the packet;
an example of the reference version of an intent is evaluated with that version. The fixtures
also carry the verdict that their test states (that of the proof engine), which decides the requests that
the checker does not support. Agreement means the same status, the same failure and the same `holds` for
each obligation (for an intent, the same list of obligation names with the same `holds`).

**Inputs.**

- `fixtures`: the 51 firewall fixtures of `TestAgainstProofEngine` in `tests/test_symbolic_cli.py`
  (`TestEvolutions`, `TestLimitEvolutions`, `TestStateEvolutions`, `TestChainEvolutions`, `TestEarlierRules`,
  `TestChainScale`): 74 distinct requests, all `firewall_intent` since the fixtures send their intents
  to the checker as such (three fixtures send none: no change, or an intent that the frontend refuses).
- `random`: small random requests (three chains with `jump`, `goto` and `return`, marks, CONNMARK,
  `limit`, `recent` with each operation, negations, regions), three quarters stateful, one third `equiv`.
  `random --extended` adds two ip sets (`set` tests and SET targets), `compare: decisions` and
  `state_changes: true` on some evolutions, and makes one third of the requests `firewall_intent` (a
  `delta`, with `witness_ip`, `delta.limit` or `preserve_earlier_rules` on a one-rule edit, or one or two
  `changes` with exceptions and `partial`; invariants; `state_changes` allowed or kept; `stateful`).
- `real`: the real pairs of the public corpus (`scripts/fetch_corpus.py`): the pair of the paper
  (`configs_medium-sized-company`, 30 and 31 January 2016) and four consecutive pairs of
  `configs_chair_for_Network_Architectures_and_Services` (TUM), on INPUT and FORWARD. For each, the `equiv`
  request, then, when the decisions differ and `infer` gives an intent, the requests of its verification.
  The TUM FORWARD chains do not parse strictly (anonymised MAC addresses `XX:XX:XX:XX:XX:XX`); both sides
  then get the same model with those rules skipped (`allow_skip`): 3268 to 3552 rules skipped and 6182 to
  6694 modelled, counted over both versions.
- `scale`: random `equiv` requests of 100, 500, 1000 and 5000 rules, flat or spread over 10 user chains
  called from INPUT, V2 being V1 with one rule more: either a copy of the next rule (no decision changes,
  the query is unsatisfiable) or, first in its chain, a rule for one source and TCP port 4444 with a
  decision that V1 does not give to it.

Times are wall-clock times on a 6-core desktop (i5-9600KF), with Z3 5.5.0 from `pip install z3-solver`
in a virtual environment. "checker" is the time of `symbolic.run_checker`, process start and JSON included;
its own `elapsed_ms` is given in brackets when it matters. "SMT" is the time of the script: building the
Z3 terms in Python, then solving. The SMT side runs in a child process for `real` and `scale`, to stop it
after 300 s; no request reached that limit.

### Results

**Agreement.** Re-run on 2026-12-15, with the persistent state, ip sets and intents in the encoding:

| input | requests | both supported | agree | disagree | examples replayed wrongly |
|---|---|---|---|---|---|
| fixtures | 74 | 74 | 74 | 0 | 0 |
| random (500, seed 1) | 500 | 500 | 500 | 0 | 0 |
| random `--extended` (1000, seed 1) | 1000 | 1000 | 1000 | 0 | 0 |
| real pairs | 12 | 12 | 12 | 0 | 0 |
| scale | 16 | 16 | 16 | 0 | 0 |

On the fixtures, 32 intents are certified by both and 42 have a counterexample on both sides, with the
same obligations failing. `random --extended` has 334 `equiv`, 333 `evolution` (some with
`compare: decisions` or `state_changes: true`) and 333 `firewall_intent` requests, with ip sets in both
versions. No disagreement between the SMT encoding and the checker was found once the encoding was right;
the bugs met while writing it were in the baseline, found by the comparison (see Limits).

**The 68 differences of the decisions-only encoding.** Before this re-run, the encoding compared decisions
only, while `firewall_stateful` compares the decision and the persistent state by default: `random` (the
same 500 requests, seed 1) agreed on 432 and differed on 68. Each of the 68 was checked again: with
`compare: decisions` on both sides (for `equiv`, every example of the checker has the same decision in
V1 and V2), both sides agree on all 68, and the decisions-only encoding gives the same answer as before;
with the state in the encoding, both sides agree on all 68 with the default comparison, and every example
replays. So every difference was the comparison of the persistent state, none a checker bug. By the cells
that the checker reports as changed (`state_differs`): connection mark 35, tokens 15, `recent` entry 9,
two or three of them 9. By outcome: 35 evolutions where both sides found the same safety failure but
another `holds` for effectiveness or non-regression, 15 evolutions and 8 `equiv` that the decisions-only
encoding certified and the checker rejected as a regression (a state that changes outside the delta, or
inside it without `state_changes`), 9 evolutions it called ineffective and the checker a regression, and 1
ineffective on both sides with another `holds` for non-regression.

**Where only one side answers (fixtures).** None. `TestStateEvolutions.test_set_target`, which neither
side decided before (SET with the `bump` update), is now decided by both (certified, then non-regression
fails, as the test states), since the frontend models SET as a change of the ip set. The fixtures with
interface wildcards and the opaque test of `-m policy` get the verdict that the fixtures state on both
sides: `TestEvolutions.test_change_split_in_several_rules` (`-i tun+`) and
`test_witness_avoids_earlier_rules` (`-i eth+`) certified, `test_interface_rule_leaks` (`-i wlan+`) a
regression, `test_rule_ahead_may_break_safety` (`-m policy`) a failed delta safety.

**Real pairs (`equiv`).** Both sides find a regression on the same pairs and certify the same ones; the
examples differ but each one replays. The INPUT chain of every pair is decided by the stateful checker (its
rules use `limit` or `recent`), so the persistent state counts: the TUM pair of 2015-05-15 to 2015-09-03,
certified when only decisions were compared, now has a regression on both sides, a packet that both
versions drop but that leaves another persistent state (the new rules send the packets of two more
interfaces to a chain that changes it). `infer` gives no intent for it, since no decision changes.

| pair | chain | rules (V1 + V2) | verdict (both) | checker | SMT |
|---|---|---|---|---|---|
| medium-sized company, 30 to 31.01.2016 | INPUT | 39 | regression (UDP 1194, reject to accept) | 0.07 s | 0.03 s |
| medium-sized company, 30 to 31.01.2016 | FORWARD | 1141 | regression (established/related, reject to accept) | 0.04 s | 0.12 s |
| TUM 2015-05-13 to 2015-05-15 | INPUT | 74 | certified | 0.07 s | 0.06 s |
| TUM 2015-05-13 to 2015-05-15 | FORWARD | 6182 (rules skipped) | regression | 1.40 s | 5.16 s |
| TUM 2015-05-15 to 2015-09-03 | INPUT | 74 | regression (persistent state only) | 0.07 s | 0.08 s |
| TUM 2015-05-15 to 2015-09-03 | FORWARD | 6288 (rules skipped) | regression | 1.94 s | 5.03 s |
| TUM 2015-09-03 to 2016-03-16 | INPUT | 74 | certified | 0.07 s | 0.06 s |
| TUM 2015-09-03 to 2016-03-16 | FORWARD | 6390 (rules skipped) | regression | 2.55 s | 5.56 s |
| TUM 2016-03-16 to 2016-06-27 | INPUT | 74 | certified | 0.07 s | 0.06 s |
| TUM 2016-03-16 to 2016-06-27 | FORWARD | 6694 (rules skipped) | regression | 2.64 s | 6.89 s |

On the paper's pair, `infer` gives an intent for each chain; its verification sends one request
`firewall_intent` for each chain, and both sides certify both. The checker answers them in 2 ms (INPUT) and
12 ms (FORWARD), since it keeps the evaluated rulesets between requests (`--serve`); the SMT side starts
again each time, 33 ms on INPUT and 0.19 s on FORWARD. On the largest TUM chain, the SMT time splits into
about 4.5 s of building the terms in Python and 2.4 s of solving.

**Scaling (`equiv`, timeout 300 s).**

| rules in V1 | structure | V2 | verdict (both) | checker | SMT (of which building the terms) |
|---|---|---|---|---|---|
| 100 | flat | copy of a rule | certified | 0.09 s | 0.07 s (0.07 s) |
| 100 | flat | new rule | regression | 0.03 s | 0.07 s (0.06 s) |
| 100 | 10 chains | copy of a rule | certified | 0.03 s | 0.07 s (0.07 s) |
| 100 | 10 chains | new rule | certified (shadowed) | 0.05 s | 0.07 s (0.07 s) |
| 500 | flat | copy of a rule | certified | 0.12 s | 0.29 s (0.28 s) |
| 500 | flat | new rule | regression | 0.04 s | 0.29 s (0.28 s) |
| 500 | 10 chains | copy of a rule | certified | 0.05 s | 0.29 s (0.29 s) |
| 500 | 10 chains | new rule | certified (shadowed) | 0.04 s | 0.29 s (0.28 s) |
| 1000 | flat | copy of a rule | certified | 0.05 s | 0.56 s (0.56 s) |
| 1000 | flat | new rule | regression | 0.04 s | 0.57 s (0.56 s) |
| 1000 | 10 chains | copy of a rule | certified | 0.11 s | 0.55 s (0.55 s) |
| 1000 | 10 chains | new rule | certified (shadowed) | 0.11 s | 0.57 s (0.55 s) |
| 5000 | flat | copy of a rule | certified | 0.33 s | 2.79 s (2.76 s) |
| 5000 | flat | new rule | regression | 0.09 s | 2.81 s (2.77 s) |
| 5000 | 10 chains | copy of a rule | certified | 0.09 s | 2.76 s (2.75 s) |
| 5000 | 10 chains | new rule | certified (shadowed) | 0.24 s | 2.79 s (2.77 s) |

With 10 chains, the new rule sits in the sixth chain, and the chains called before it decide every packet
that it matches: both sides certify. Neither side came near the timeout.

**Fixtures, times.** Over the 74 requests, the median is 35 ms for the checker (1 ms of its own time, the
rest is the start of the process) and 6 ms for SMT; the largest (`TestChainScale.test_500_rules_in_10_chains`,
1001 rules) takes 0.38 s for the checker and 0.37 s for SMT. The times of this re-run were measured while
other jobs ran on the machine.

### Reading

- **Agreement.** No case where the verified checker and the SMT encoding disagree, on 1602 compared
  requests of the re-run (the decision and the persistent state, ip sets, intents) and 2122 of the first
  run (decisions only), and every example of both sides replays in an independent evaluator. This is
  evidence, not a proof, for the encoding; the checker's verdicts rest on its theorems, not on this comparison.
- **Coverage.** Both sides decide interface wildcards (`eth+`) and the opaque tests that read no version
  (`-m policy`, and the other matches that the frontend makes opaque without versions), ip sets and SET;
  both leave out the tests with versions and the `bump` update. The checker used to refuse wildcards and
  opaque tests; it now represents names as tries and the opaque results as terms of literals (`PrefixSet`, `LitSet` in
  `SymSet.lean`), with the same soundness and completeness theorems.
- **Where SMT wins.** Small requests: without a
  process to start, SMT answers the small fixtures and the TUM INPUT chains faster than a fresh checker
  process. Effort: the encoding and its queries are about 650 lines of Python (intents included), against the symbolic checkers and their
  proofs in Lean.
- **Where the checker wins.** Large rulesets: 9 to 47 times faster at 5000 random rules, and 1.4 to 3.3
  times faster on the TUM FORWARD chains, where the queries are harder (Z3 needs about 3 s to solve, against
  less than 0.1 s on the random ones). Repeated requests on the same rulesets: the checker keeps its
  evaluation (`--serve`), which `infer` and the hook use; the baseline does not. Trust: the checker's
  `certified` is a theorem about the model; the SMT `certified` rests on an unverified encoding and on Z3.
- **What the comparison does not separate.** Most of the SMT time on large rulesets is spent building Z3
  terms through the Python API (above 95% at 5000 rules); an encoder written in C++, or SMT-LIB text given
  to a Z3 process, would narrow the gap, so the factors above bound this baseline, not SMT itself.

### Limits

- Unverified: the encoding was checked only by the comparisons above. Two bugs of the baseline itself were
  found this way while writing it, both fixed: the cache of chain calls keyed rulesets by Python `id`, which
  a freed dictionary can reuse (V2 was then encoded as V1), and an `evolution` without effect in the witness
  region was reported `ineffective` before a regression, where the checker reports the regression first.
  The comparison of states needed one more fix in the encoding: the rules after a verdict changed the state
  terms (a later `limit` took a token), which no decision could show.
- Left out, answered `unsupported`: `opaque_at` and `opaque_each` (matches whose result changes during the
  traversal), the `bump` update, a `recent` list used with two keys and an ip set used with two lists of
  flags (both also refused by the checker).
- Approximated: the attributes `connsFrom n` and `connsTo n` (`connlimit`), natural numbers in the model,
  are 64-bit vectors; no request of these inputs uses them. `hashlimit` reaches both sides as a `limit`
  bucket, so both have the abstraction of the frontend.
- Shared: the frontend. Rules that it cannot model (such as the anonymised MAC addresses of the TUM FORWARD
  chains) are skipped for both sides, so the TUM FORWARD verdicts are about the modelled rules only. Gaps
  between the model and the kernel ([firewall-model-gap.md](firewall-model-gap.md)) are the same on both sides.
- The `valid` packets are those of `Packet.valid` (the stateful kind) for every request. For a request of
  kind `firewall`, the checker quantifies over `Packet.headerValid` only; the two coincide on the stateless
  fragment, which has no test that reads the marks or the attributes.
- The `infer` searches themselves were not compared, only the verification of the intents that they give.
- A state difference only in a window of a `recent` list that no rule reads (the shortest one stands for
  them) is decided by both sides, but the packet that the checker prints does not give the hits of that
  window, so such an example replays on the windows that it gives only; none occurred.

To run it: `pip install z3-solver` (a virtual environment is enough), then
`python3 tests/baselines/smt_firewall.py fixtures|random|real|scale [--json rows.json]`, or
`python3 -m unittest tests/baselines/smt_firewall.py` for a quick agreement test. `real` reads the corpus
of `scripts/fetch_corpus.py` (`LEAN_DIFF_PROOF_CORPUS` sets another directory). Without `z3`, the command
says so and exits with 0, and the test is skipped.

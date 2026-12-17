# Agent experiment on real configuration histories

Does giving an agent the checker reduce the regressions it ships on realistic firewall and Nginx
changes? The experiment mines its tickets from the real configuration histories of the repository,
asks a local model to implement each change under one of four arms, and scores the result **by
execution on the real server** -- the Linux kernel in a network namespace for the firewalls, the
`nginx:1.30.6` container for the configurations. The checker never decides the score; it only helps
pick the probes and, in two arms, is a tool the agent may use.

The code is `benchmarks/agent_eval2/` (one command: `python3 benchmarks/agent_eval2/cli.py`).
The earlier 9-ticket pilot it replaces is at the end of this document.

## The corpus

`cli.py mine` writes `tickets.json`: **58 tickets, 31 firewall and 27 Nginx**. A ticket is one
version `v1` of a real configuration, a request, and a reference `v2` taken from the real history --
kept only when the reference changes a modeled outcome. The first corpus had 70 tickets, 8 firewall
and 62 Nginx, 55 of them from Discourse: a comparison of the arms would have been a comparison on
one Nginx history. The corpus is now balanced between the two domains, and no history makes much more
than a third of it. It had 60 tickets until the oracle was run on all of them: one Mastodon ticket
shows no change on the real nginx and was dropped (see *Every ticket has a change probe* below), and
Discourse went from 22 to 21 tickets so that it stays within 37% of the corpus.

| source | tickets | how |
|---|---|---|
| university chair (`FORWARD`) | 19 | 1 whole pair, 18 single changes of larger pairs |
| PSA team-a host | 6 | single changes (`FORWARD`, `OUTPUT`) |
| 2016 corporate firewall of the README | 4 | single changes (`FORWARD`, `INPUT`) |
| shorewall, 2015 | 1 | whole pair (`INPUT`) |
| topos4 docker | 1 | whole pair (`FORWARD`) |
| Discourse | 21 | class (c) pairs, capped |
| Mastodon | 5 | class (c) pairs, one dropped |
| h5bp | 1 | class (c) pair |

**Firewall** (`benchmarks/corpus/`, the `iptables-save` histories of the public corpus that
`scripts/fetch_corpus.py` downloads): consecutive snapshots of one history, decided by `infer`, in
three steps.

- *The university-chair history is usable.* Its dumps replace every MAC address by the placeholder
  `XX:XX:XX:XX:XX:XX`, which neither the frontend nor `iptables-restore` accepts, so its `FORWARD`
  chains (about 4850 rules, where all its changes are) gave no ticket. Both versions of a pair now get
  one valid address instead, the one the probes carry, as for the `infer` timings of
  `docs/firewall-intent.md`: the hosts the MAC chains list then pass. Its rules name 21 VLAN
  interfaces (`eth1.96`, `eth1.1024`, ...) and route networks through them (`-d NET -o IFACE`): the
  kernel runner now makes one more cable per interface with those routes, and the probes of `FORWARD`
  leave by the interface their destination is routed to, so a rule that tests `-o eth1.152` sees
  the packets the real firewall would send there. The names stay those of the history.
- *A pair of several independent changes gives one ticket per change.* The hunks of the diff of the
  filter sections form a change when they belong together: a rule moved from one place to another
  (removed by one hunk, added by another), and the hunks that name a chain only one version declares
  (the declaration, its rules and the jumps to it). The reference of the ticket is `v1` with that one
  change applied; it is dropped when it is no configuration someone would write (a rule of an
  undeclared chain, a jump to a chain the version does not declare), and kept when `infer` describes
  it in 1 to 8 changes of a built-in chain that reaches it. The request says that the ticket is one
  of the independent changes of the real diff. A pair of at most three changes is first asked whole,
  and its ticket kept when `infer` describes it in at most 8 changes; the whole-pair tickets of the
  first corpus with 12 to 24 changes (the PSA host) became single-change tickets.
- *Caps.* At most 24 changes are tried per pair (spread over the diff), at most 6 tickets kept per
  pair, and 19 per history.

What did not give tickets, as `mine` reports it: the 2014->2015 shorewall pair is one change in this
sense (its chains are renamed, so every hunk is linked) that needs more than 40 changes; the two
Synology pairs are not decided by `infer` within 240 s (and the first run, at 900 s, did not decide
them either); the Ugent and Tails pairs change no decision; the first chair pair is one change of 35
changes, and two of its pairs change only the persistent state (a `recent` rule moved), which no
`changes` intent describes. Other histories of the corpus (Kornwall, the other PSA teams) are not yet in `FIREWALL_HISTORIES`.

**Nginx** (the class (c) pairs of the 527-pair run of `tests/baselines/nginx_history.py`: the
certified intents that change an outcome a client sees). Only three histories have such pairs:
Discourse 55, Mastodon 6, h5bp 1. Discourse is capped at 21 (`mine --cap discourse=21`): the kept
pairs cover every set of traps its pairs show, in proportion to the size of each set, and are spread
over the history. The request is the commit message of the change, read from GitHub, or a short
neutral request written from the diff when the message is empty or unreadable.

Each ticket carries the hidden traps of its pair: for the firewalls the guard chains, the shadowing
and the stateful effects (`recent`, `limit`, `CONNMARK`, ip sets); for the configurations the regex
precedence, `try_files`, `limit_except` and the body sizes. The traps guide probe generation; they
never reach the agent.

## The oracle by execution

`cli.py setup` derives a probe set per ticket from the reference: packets (firewalls) or requests
(Nginx) the model places inside the change, at its boundaries, on the rules around it and in the
trap regions, plus samples whose outcome must not change. The model only picks the points. For each
probe, the oracle runs `v1` and the reference on the real server and records what it answers: the
kernel counters (arrival, connection state, acceptance, the reply of a `REJECT`, the rules that
match, named by the hash of their text) for the firewalls, and what a client observes (backend,
file, status) for the configurations. A probe is then a *change* probe when the reference answers
differently from `v1`, and a *stable* probe when it answers the same -- the kernel's answer, not the
model's, decides. The oracle is computed once per ticket and cached in the oracle directory.

`cli.py score` runs a candidate the same way. A change probe is **reproduced** when the candidate
answers as the reference does, **missed** when it answers as `v1` does, **wrong** on anything else;
a stable probe is **ok** or a **regression** -- an outcome that changed but should not have. Every
verdict keeps its probe in the score, with the three answers.

**A refused candidate counts.** A candidate that the real server refuses -- `iptables-restore` fails
on it, its ip sets cannot be made, it has no filter table, `nginx -t` fails on it -- answers
`refused` on every probe: it reproduces no change, and every stable probe is a regression shipped,
as a configuration that does not load breaks everything the old one served. Such a run enters the
comparisons like any other; the log and the score carry a `refused` flag (and the message of the
kernel), and the report counts the refused runs apart, so that "shipped a broken configuration" can
be read apart from "shipped a wrong rule". Whether nginx loads a configuration is nginx's answer, not
the frontend's: a configuration the frontend does not model is counted by its `server` blocks and
handed to `nginx -t`. Only a failure of the runner itself (no root, no Docker, a timeout, a model
endpoint that is down) leaves a run unscored, an `error`, outside the comparisons.

### Every ticket has a change probe

`cli.py oracle` runs `v1` and the reference of every ticket on the real servers and lists the
tickets on which no probe answers differently: such a ticket could only measure regressions, and an
agent that does nothing would reproduce all of its (zero) changes. The first run of the oracle on
the 60 tickets found 12 of them, counting one whose oracle failed and one whose only "changes" were
refusals of `v1`:

| ticket | why no probe showed the change | fix |
|---|---|---|
| 8 Discourse tickets (`d9768a61`, `6a685e82`, `cea5350a`, `a8253001`, `28365f8a`, `1824ac9d`, `c7081661`, `1b5e4b6b`) | the change widens or narrows the alternation of a regex location (`^/(backups\|letter_avatar\|...)`, `\.(gif\|...\|webp)$`), and the probes only asked the prefix locations of `v1`, with no file on disk | the probes now include paths drawn from every regex location of `v1` and of the reference (one per alternative, below the prefix locations when the pattern is not anchored, as a nested location sees them), each asked without and with a file of its name under the roots of the configuration: a path the change moves between `try_files` and `proxy_pass` answers with the file on one side and the backend on the other |
| `ng_mastodon_514cd874` | `v1` (`proxy_pass http://127.0.0.1:3000`) did not even load: the scorer made an upstream named `127.0.0.1` with a port, which nginx refuses | the scorer now names a backend after an address with a port (`127.0.0.1_3000`). The ticket is still **dropped**: the change moves the two addresses into `upstream` blocks that name the same servers, a refactoring; every request reaches the same backend, and only its name differs, which no client sees (`tickets.UNOBSERVABLE`) |
| `fw_corny-docker` (`FORWARD`) | the change shows only on packets that arrive on the Docker bridge `br-b74b417b331f`; the checker found one, but with the addresses and ports left at 0, a packet the kernel drops before the filter table | a witness of the checker gets the addresses of the hook and a source port of its own in place of the zeros |
| `fw_psa-team-a` `OUTPUT` part 06 | the oracle failed: an established ICMP probe kept the type of an echo request, for which the runner has no opening packet | an established ICMP probe is an echo reply; and in `OUTPUT` an established probe is UDP, as in the differential generator, since the host resets the TCP connection that it would open |
| the whole chair pair (`FORWARD`, 14-14-46 -> 14-35-03) | the change probe comes from the checker; in a fresh worktree its first call also builds the Lean engine and ran out of time | none needed: it has two change probes once the engine is built. `cli.py oracle` is the check to run after `setup` |

After the fixes, every one of the 58 tickets has at least one change probe on the real kernel or the
real nginx (1 to 33 per ticket).

## The arms

`setup` creates one workspace per ticket, per arm and per seed. The workspace holds the ticket,
`v1` and a copy of it as `v2`; the hidden probes and the reference stay outside it, in the oracle
directory. The four arms share the same budget (`MAX_TURNS` answers, `WALL_S` seconds) and differ
in their tools:

| arm | what the agent has |
|---|---|
| `tests-only` | a smoke test: a few visible probes it can run against `v1` and its `v2` on the real server |
| `self-review` | nothing but the discipline of reviewing its own diff line by line |
| `checker` | `lean-diff-proof infer` and `verify`, with the counterexamples |
| `checker-passfail` | `verify`, the verdict only, without the counterexamples |

## The driver and the report

`cli.py run` plays every workspace with the model of an Anthropic-compatible endpoint
(`ANTHROPIC_BASE_URL`; the model alias and the key come from `benchmarks/agent_eval2/models.local.json`,
gitignored, else from the committed `models.json`, which holds mockup values). The driver speaks the
protocol of the ticket: `sh` blocks run in the workspace and their output comes back; a `final`
block holds the whole content of `v2` and ends the run, and an agent that edited `v2` with commands
is scored on the file as it stands when its answers or its time run out (`MAX_TURNS` and `WALL_S`
are the same for every arm). The request offers the model no tool, but some models emit native tool
calls anyway: the driver reads a call that holds a command as the `sh` block it stands for, a call
that writes a file as a `sh` block writing it, and a final call as the `final` block, so that these
answers do not waste turns. A `final` block that is no configuration (a summary of an edit made in
place, for instance) is ignored, and the file on disk is scored. Every round goes to a JSONL log with the ticket, the arm, the seed, the
model, the tokens when the endpoint reports them, the time, and the hash of the final `v2`;
`cli.py score` appends the score to the same log.

`cli.py report` compares the arms two by two on the tickets they share: the mean difference of the
reproduced share and of the regressions shipped per ticket, with bootstrap confidence intervals
(tickets resampled, central 95%), and McNemar's exact test on the regressions shipped: a ticket is
discordant when one arm shipped a regression and the other did not. The tables give the refused
runs of each arm apart (they are in the regressions already) and the error runs (they are not).

## Running it

Prerequisites, beyond the repository: the firewall corpus (`scripts/fetch_corpus.py`), the cached
Nginx versions and their run (`tests/baselines/nginx_history.py fetch`, then `run`), root for the
kernel probes (`sudo -n`), the `nginx:1.30.6` image (`DIFFPROVE_NGINX_IMAGE`), and a model endpoint.

```bash
python3 benchmarks/agent_eval2/cli.py mine --cap discourse=21   # tickets.json, from the histories
python3 benchmarks/agent_eval2/cli.py setup           # oracle (versions, probes) and workspaces
python3 benchmarks/agent_eval2/cli.py oracle          # v1 and the references on the real servers
python3 benchmarks/agent_eval2/cli.py run             # the model plays every workspace
python3 benchmarks/agent_eval2/cli.py score           # the real servers judge every final v2
python3 benchmarks/agent_eval2/cli.py report          # paired comparisons, bootstrap, McNemar
```

The evaluation directory (workspaces, oracle, logs) is `~/.cache/ldp-tmp/agent-eval2` by default,
never the repository. The default test suite covers the mining, the probe generation, the scoring
logic on canned answers, the report statistics and the workspaces, without root, Docker or a model
(`tests/test_agent_eval2.py`).

### The smoke test

The smoke test ran one ticket per arm end to end, on both domains, with root (`sudo -n`, the kernel
probes), Docker (`nginx:1.30.6`) and the local model behind `ANTHROPIC_BASE_URL`, one model request at
a time, at 20 answers and 1200 s per run:

| ticket | arm | rounds, end | run | score | result |
|---|---|---|---|---|---|
| chair, `FORWARD`, 14-14-46 -> 14-35-03 (25 probes) | `tests-only` | 20, out of answers | 206 s | 3 s | 1 reproduced, 7 regressions |
| | `self-review` | 15, summary as `final` (ignored) | 206 s | 3 s | 1 missed, no regression |
| | `checker` | 20, out of answers | 190 s | 3 s | 1 reproduced, no regression |
| | `checker-passfail` | 20, out of answers | 187 s | 4 s | 1 reproduced, no regression |
| Discourse "cache avatars" (9 probes) | `tests-only` | 11, `final` | 45 s | 8 s | no regression |
| | `self-review` | 12, `final` | 77 s | 3 s | no regression |
| | `checker` | 1, `final` with prose | 7 s | 3 s | refused by nginx: 9 regressions |
| | `checker-passfail` | 18, `final` | 53 s | 3 s | no regression |

The chair ticket runs on the real kernel with the 21 VLAN interfaces of its history; its oracle has
one change probe (found by the checker: a packet on `eth1.1024` that v1 forwards and the reference
drops) and 24 stable ones. The Discourse ticket had no change probe then: on its 9 probes the real
nginx answered the same for v1 and the reference, so it measured regressions only. It now has 12
probes, one of which shows the change (`/backups` with a file of that name: the backend in v1, the
file in the reference); see *Every ticket has a change probe*. A run takes 1 to 3.5 min of model and tool time and a
few seconds of scoring: the full experiment (58 tickets, 4 arms, 5 seeds, 1160 runs, one at a time)
is about 40 to 70 hours.

One run is an anecdote: the runs above check the machinery end to end, not the arms.

## Earlier pilot: nine tickets, with and without the checker

Before this experiment, `benchmarks/agent_eval.py` held nine realistic tickets (3 Python API,
3 `iptables`, 3 `nginx.conf`), a smoke test per ticket and a hidden oracle contract per ticket,
scored by the symbolic checker; the raw grading output of the run is in
`benchmarks/agent_eval_results/grade.json`. One run per ticket and arm: the baseline arm passed 7 of
9, the verified arm 8 of 9 -- `fw_01_subchain_shadow` failed in both, because inserting the new
`ACCEPT` before the `TCP_GUARD` jump also accepts packets with `SYN,FIN` that the guard dropped
before, and the ticket does not mention the guard. The difference is one ticket out of nine: an
anecdote, not a statistically meaningful gain, and the oracle was the same checker that certifies in
the verified arm. This experiment replaces it: real histories, an oracle by execution on the real
servers, and enough tickets to compare the arms.
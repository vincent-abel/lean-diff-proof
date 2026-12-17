# Differential runs against the kernel

Archive of runs of `tests/test_firewall_differential.py` (see `firewall-model-gap.md`).

## 2026-12-15: ip sets against the kernel, 60 and 600 tables, seed 17

The generator now gives 20 of the 60 default tables (seed 17, 837 packets) two ip sets, `s`
(`hash:ip`) and `t` (`hash:ip,port`), with random initial elements, `-m set --match-set` matches and
`SET --add-set` / `--del-set` targets, some of them with one flag on the two-dimensional set `t` (the
kernel then never matches the set and SET leaves it unchanged, `Packet.setDimsOk`). After each packet, the kernel side reads `ipset save`, and the
test compares the content of each set with the one that the Python mirror leaves, next to the decision
and the matched rules. Without root, the default suite already checks the same tables, sets included,
between the mirror and Lean (`TestPythonMirrorAgainstLean`, with the sets of `evalRulesetFull`), and
`TestTheFaultsThatTheKernelCatches` now has 21 faults, four of them on ip sets (each one changes the
decision, the matched rules or the content of the sets of 1 to 9 default tables).

The run needs the `ipset` tool (package `ipset`) and root. From the repository root, the default run with
both variants, then the 600-table run:

```sh
sudo env "PATH=$PATH" DIFFPROVE_IPTABLES=1 DIFFPROVE_DIFF_VERBOSE=1 PYTHONPATH=src:tests \
  python3 -m unittest -v tests.test_firewall_differential.TestAgainstTheKernel
sudo env "PATH=$PATH" DIFFPROVE_IPTABLES=1 DIFFPROVE_DIFF_CASES=600 DIFFPROVE_DIFF_SEED=17 \
  DIFFPROVE_DIFF_VERBOSE=1 PYTHONPATH=src:tests \
  python3 -m unittest -v tests.test_firewall_differential.TestAgainstTheKernel.test_random_filter_tables
```

Only the kernel class runs as root, so that no file of the Lean build becomes root's. Without
`ipset`, the test leaves the tables with sets out and reports a skip after checking the others.

Result on Linux 7.3.0, `iptables` 1.8.11, `ipset` 7.19, with the generator that also writes `set` matches
and SET targets with fewer flags than the set has dimensions (part of the `t` rules):

| run | tables | packets | matched rules | set elements compared | disagreements |
|---|---|---|---|---|---|
| default | 60 | 836 | 2,597 | 1,404 | 0 with `iptables-nft`, 0 with `iptables-legacy` |
| 600 tables | 600 | 8,290 | 29,892 | 26,747 | 0 with `iptables-nft`, 0 with `iptables-legacy` |

The default run takes about 20 s, the 600-table run about 4 min 40 s. No table was refused by the model.

## 2026-12-13: 17-fault mutant campaign and real-kernel `-m policy` (IPsec/XFRM)

Command:

```sh
TMPDIR=/home/user/.cache/tmp DIFFPROVE_IPTABLES=1 PYTHONPATH=src:tests \
python3 -m unittest -v \
  tests.test_firewall_differential.TestTheFaultsThatTheKernelCatches \
  tests.test_firewall_differential.TestAgainstTheKernel.test_policy_match_ipsec_xfrm
```

### 17 injected faults (`seed 17`, 60 default tables)

All 17 observable faults in `MUTANTS` change the decision or matched-rule list of at least 2 tables of the default run (on which the kernel agrees with the unmutated model on every packet):

| # | Injected fault | Tables that catch it |
|---|---|---|
| 1 | `--save-mark does nothing` | 8 / 60 |
| 2 | `--save-mark clears the bits outside --ctmask` | 7 / 60 |
| 3 | `--save-mark ignores --nfmask` | 8 / 60 |
| 4 | `--save-mark swaps the masks` | 6 / 60 |
| 5 | `--restore-mark does nothing` | 7 / 60 |
| 6 | `--restore-mark clears the bits outside --nfmask` | 3 / 60 |
| 7 | `--restore-mark ignores --ctmask` | 4 / 60 |
| 8 | `--restore-mark swaps the masks` | 2 / 60 |
| 9 | `CONNMARK --set-mark does nothing` | 9 / 60 |
| 10 | `MARK does nothing` | 13 / 60 |
| 11 | `MARK sets bits with or, not xor` | 3 / 60 |
| 12 | `an untracked packet has a connection mark` | 4 / 60 |
| 13 | `a limit takes no token` | 8 / 60 |
| 14 | `recent --set does nothing` | 7 / 60 |
| 15 | `--remove forgets nothing` | 5 / 60 |
| 16 | `--hitcount is one too high` | 7 / 60 |
| 17 | `--rttl is ignored` | 6 / 60 |

Two further faults remain unobservable by any ruleset: letting an untracked packet set or save a connection mark (and nothing else) cannot affect any later rule, because an untracked packet has no connection whose mark can be read.

### Real-kernel `-m policy` with IPsec/XFRM

Two isolated network namespaces connected by a veth pair (`10.99.0.1` and `10.99.0.2`) with a transport-mode ESP SA (`enc aes`, `auth sha1`, `spi 0x1000`) and XFRM policy protecting UDP/5000 while leaving UDP/5001 in cleartext.

| Variant | `OUTPUT` counts (5000 ipsec/none, 5001 ipsec/none) | `INPUT` counts (5000 ipsec/none, 5001 ipsec/none) | Result |
|---|---|---|---|
| iptables-nft | `[1, 0, 0, 1]` | `[1, 0, 0, 1]` | OK |
| iptables-legacy | `[1, 0, 0, 1]` | `[1, 0, 0, 1]` | OK |

## 2026-12-13: 60 tables, seed 17, more interface wildcards

The generator now also writes `-i eth1+`, `-i +`, `-i wlan+`, `-i lo+`, `-o eth0+`, `-o +` and `-o tun+`,
and aims packets at the interfaces that a wildcard matches. Default run, both variants at once:

```sh
TMPDIR=/home/user/.cache/tmp DIFFPROVE_IPTABLES=1 DIFFPROVE_DIFF_VERBOSE=1 PYTHONPATH=src:tests \
python3 -m unittest -v tests.test_firewall_differential
```

| Variant | Tables | Packets | Matched rules | Result |
|---|---|---|---|---|
| iptables-nft | 60 | 829 | 2849 | OK, no disagreement |
| iptables-legacy | 60 | 829 | 2849 | OK, no disagreement |

Same environment as below. The model refused no table, and `TestTheFaultsThatTheKernelCatches` passes
on the new default run.

## 2026-12-13: 600 tables, seed 17

Command, once for each variant (`VARIANT` is `iptables-nft` or `iptables-legacy`):

```sh
TMPDIR=/home/user/.cache/tmp DIFFPROVE_IPTABLES=VARIANT DIFFPROVE_DIFF_CASES=600 \
DIFFPROVE_DIFF_SEED=17 DIFFPROVE_DIFF_VERBOSE=1 PYTHONPATH=src:tests \
python3 -m unittest -v tests.test_firewall_differential.TestAgainstTheKernel
```

Environment: Linux 7.3.0-11-generic, iptables v1.8.11 (nf_tables) and v1.8.11 (legacy),
Python 3.14, a network namespace made with `unshare -n` under `sudo -n`, commit 4a0f5c9.

| Variant | Tables | Packets | Matched rules | Wall time | Result |
|---|---|---|---|---|---|
| iptables-nft | 600 | 8293 | 25693 | 209 s | OK, no disagreement |
| iptables-legacy | 600 | 8293 | 25693 | 128 s | OK, no disagreement |

The model refused no table. Packets by connection state: new 4564, invalid 2475, established 529,
untracked 395, related 330. Decisions of the model: accept 3265, drop 3442, reject 1586. Both
variants agree with the model, and so with each other, on every decision and every list of rules.

The number of matched rules (25 693) is higher than the "about 16 000" in `firewall-model-gap.md`;
the number of packets (8 293) matches "about 8 300". The matched-rule count is the sum, over the
packets, of the rules that the model says match, counting every rule that a packet matches.

# Firewall Model Gap and Differential Testing

The firewall model (`DiffProve.Network`, mirrored by `frontends/firewall.py`) is compared with the
filter table of a real kernel. This is the counterpart of `docs/model-gap.md` for nginx.

## What Is Compared

`tests/test_firewall_differential.py` generates seeded random filter tables and packets, and sends
the packets through a real kernel in a network namespace of its own. Two virtual cables join the
firewall side (`eth0`, `eth1`) and the sender side. Packets come from the sender through
`AF_PACKET`, with correct IP, TCP, UDP and ICMP checksums, or, for the `OUTPUT` chain, from a raw
socket of the firewall itself.

The kernel is not asked for a verdict only. Every tested rule carries a comment, and after each
packet the test reads the counters of `iptables-save -c`. It compares, for each packet:

1. the decision (accepted or not), read from a counting rule at the end of the hook;
2. **the exact list of rules that matched**, in the model and in the kernel, including `LOG`,
   `MARK`, `CONNMARK` and `RETURN` rules, jumps and gotos;
3. the connection state that the kernel assigned (`NEW`, `ESTABLISHED`, `RELATED`, `INVALID`,
   `UNTRACKED`), which the model takes as a given of the packet;
4. whether the kernel sent an answer back for a `REJECT`;
5. the content of every ip set that the table uses, read with `ipset save` after each packet.

The state that the rules keep from one packet to the next (`limit` and `hashlimit` tokens, `recent`
lists, with their TTL, and the elements of the ip sets) is carried over by the test, in the order of
the packets, as the model defines it. The rates are so slow that a bucket never refills during a run.
A table that uses ip sets gets two sets, made with `ipset` in the namespace before its rules are
loaded: `s` (`hash:ip`) and `t` (`hash:ip,port`), each with random initial elements among the
addresses of the test (and, for `t`, TCP or UDP ports). When `ipset` is not installed, the kernel test
leaves these tables out and reports a skip after checking the others.

This state is part of what the checker compares (`Network.evalRulesetFull`, `Network.Persistent`: the
connection mark, the buckets, the `recent` lists and the ip sets), so the mirror's version of it is checked too:
`TestPythonMirrorAgainstLean`, without root, evaluates every table and packet of the default 60-table run
in Lean, and compares the persistent state that `evalRulesetFull` leaves with the one of the mirror
(`FirewallIR.evaluate_full`), besides the decision.

Modules and options covered: `-s`/`-d` (CIDR, netmask), `iprange` (including reversed ranges), `-i`/`-o`
(names, and wildcards that match both interfaces of the test, one, or none: `eth+`, `eth1+`, `e+`, `+`,
`wlan+`), `-p` (names and numbers), `tcp`/`udp` ports and `multiport`, TCP flags, ICMP types
and codes, `mac`, `length`, `ttl`, `dscp`, `tos`, `pkttype`, `addrtype`, `owner`, `state`, `conntrack`
(state, direction, status, protocol, original and reply addresses and ports), `mark`, `connmark`,
`limit`, `hashlimit`, `recent` (`--set`, `--rcheck`, `--update`, `--remove`, `--seconds`, `--hitcount`,
`--rttl`), `set` (`--match-set` with one flag per dimension of the set, sometimes one more, negated or
not), negations, user chains, `-j`, `-g`, `RETURN`, and the targets `MARK` and `CONNMARK` (set, and,
or, xor, save, restore, with masks) and `SET` (`--add-set`, `--del-set`).

Half of the tables have a theme (only `recent` rules, rules that write marks next to rules that read
them, connection tracking, header bits, ip sets), so that what one rule writes is read by another
one. In the ip set theme, each SET target is followed by tests of the element that it changed and of
the element of the other side of the packet.

## How to Run

```sh
DIFFPROVE_IPTABLES=1 PYTHONPATH=src:tests python3 -m unittest tests/test_firewall_differential.py -v
```

The test is off by default: it needs `sudo` without a password (or root) to create a network
namespace. `DIFFPROVE_IPTABLES` takes `1` for both variants of `iptables` (`iptables-nft` and
`iptables-legacy`), or the name of one. `DIFFPROVE_DIFF_CASES` and `DIFFPROVE_DIFF_SEED` choose the
number of tables and the seed; `DIFFPROVE_DIFF_VERBOSE=1` prints the number of packets by state and
decision. On a mismatch, the test writes the tables, the packets and both answers to a JSON file.

## Result

The default run is 60 tables with seed 17 (836 packets; 20 tables use ip sets). In a run of 600
tables with a fixed seed, 8 293 packets and 25 693 matched rules, with both variants of `iptables`,
the model and the kernel agree on every decision and every list of rules; the run of 2026-12-15 with ip
sets in the generator (8 290 packets, 26 747 set elements compared) also has no disagreement. `docs/differential-runs.md`
gives the commands, seeds, environment and counts.

`TestTheFaultsThatTheKernelCatches` checks that the test can fail. It does not run the kernel: it
injects 21 observable faults into the Python mirror (`MUTANTS`: four wrong mask or no-op handlings of
`CONNMARK --save-mark` and four of `--restore-mark`, a `CONNMARK --set-mark` no-op, a `MARK` no-op and
a `MARK` with or instead of xor, an untracked packet with a connection mark, a `limit` that takes no
token, a `recent --set` no-op, `--remove`, `--hitcount` off by one, `--rttl`, a SET `--add-set` or
`--del-set` no-op, and a `set` match that swaps its flags or reads only the address) and checks that
each one changes the decision, the matched rules or the content of the sets of 1 to 9 tables in the
default 60-table (837-packet) run, compared with the unmutated mirror (`docs/differential-runs.md`). Since the kernel test asserts
that the kernel and the unmutated mirror agree on every packet of that run, each fault would make it
fail. Letting an untracked packet set or save the connection mark, and nothing else, is not a fault
that any table can show: no rule can read that mark afterwards.

## Discrepancies Found and Fixed

1. **Reversed ranges.** iptables only warns that `-m iprange --src-range 10.0.0.9-10.0.0.1` "will
   never match" and keeps the rule; the model refused it. It now reads such a range as a match that
   no packet satisfies (and its negation as one that every packet satisfies).
2. **`! --icmp-type any`.** The kernel reads type 255 as any type, so the negation matches nothing;
   the model refused it, and now reads it as the match that no packet satisfies.

iptables itself refuses an inverted `multiport` range and a negative length range: the model refuses
them too. An inverted port range such as `60000:29` is different: iptables loads the rule and the range
matches nothing, and the model keeps the rule with an empty range.

## Limits

- `-m policy` (IPsec) is verified separately on the real kernel (`test_policy_match_ipsec_xfrm` sets up
  a transport-mode ESP security association with `ip xfrm` between two namespaces and checks `--dir in|out --pol ipsec|none` on both `iptables-nft` and `iptables-legacy`, `docs/differential-runs.md`). Inside the Lean model and checkers, `-m policy` remains uninterpreted: one unknown truth value for each text, the same in V1 and V2, decided over every value; a counterexample states the values that it assumes.
- Interface names in the Lean firewall model are bounded to 15 characters (`IFNAMSIZ - 1`, via `BoundedPrefixSet 15` in `DiffProve.SymSet`), matching the Linux kernel limit.
- IPv4 and the `filter` table only. The packets are sent one by one; there is no fragment, no
  option, no tunnel, and no packet with a bad checksum.
- Connection states that need a real peer (`RELATED` for an application helper) are only reached
  through ICMP errors; the others (`DNAT`, `SNAT` status bits, `connlimit`, `ctexpire`) are checked
  by the model and the Lean proofs, but not against the kernel. `--ctstate SNAT` and `DNAT` read bits 4
  and 5 of the status of a tracked connection (`IPS_SRC_NAT`, `IPS_DST_NAT`), as `xt_conntrack` does;
  the stateful checker decides them exactly (`AttrSym.nat`, `natHolds_iff`, and the differential test
  `test_stateful_firewall_nat_states`, against the Python mirror).
- The IPv6 modules (`icmp6`, `rt`, `frag`, `hbh`, `dst`, `ipv6header`, `mh`) are uninterpreted, as
  `-m policy` is: they read headers that the IPv4 model does not have, and that the filter table never
  changes, so each text has one unknown truth value for the whole traversal, which both checkers decide.
- `-m set` and the SET target are modeled, and the kernel test covers them on `hash:ip` and
  `hash:ip,port` sets (no disagreement on 600 tables, `docs/differential-runs.md`). The content of each set is persistent state, like the `recent` lists, and its initial content
  is an input shared by V1 and V2. A `set` match reads the element of the packet that its flags name, with the ports as `proto * 65536 + port` like ipset; a SET target
  adds or deletes exactly that element. This is exact for the matches whatever the type of the set, and
  for the targets on sets whose elements are single keys (`hash:ip`, `hash:ip,port`, `bitmap:ip`, ...).
  It is not for a `hash:net` set, where an add covers a network, nor for a full set, timeouts
  (`--timeout`, `--exist` refreshing one), or the `--map-set` target, which the frontend refuses. The
  counters of `--packets-gt` and friends, and `--return-nomatch`, stay opaque at each evaluation. A set
  that the ruleset reads but that does not exist is refused by `iptables-restore`, and the frontend cannot
  see it. With fewer flags than the set has dimensions, `ip_set_test`, `ip_set_add` and `ip_set_del` in
  the kernel return early (`opt->dim < set->type->dimension` in `ip_set_core.c`): the match never
  holds, `! --match-set` always holds, and a SET target changes nothing. The model does the same
  (`Packet.setDimsOk`), and the generator now produces such rules on the `hash:ip,port` set, so the
  run as root will test them.
- `limit` and `recent` windows that depend on elapsed time are tested with windows far longer than
  the run, never across a refill or an expiry.
- The model takes the connection state, the address types and the socket owner as inputs of the
  packet. The test checks that the kernel gives the state the model expects for the packets that it
  sends; it does not check the tracking itself for traffic that the generator does not produce.

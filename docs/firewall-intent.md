# Firewall intents

An intent states what a change of ruleset is meant to do. `lean-diff-proof verify firewall V1 V2 intent.yaml`
checks it. A firewall intent has one of two forms:

- `delta`: one opening or closing, for one source, one port and one protocol (see `examples/firewall`);
- `changes`: a list of changes, each with the decision before and the decision after. This page is about it.

## Example

```yaml
chain: INPUT

changes:
  - source_cidr: 10.20.0.0/16
    proto: tcp
    dst_port: [80, 443]
    from: drop
    to: accept
    except:
      - {source_cidr: 10.20.9.0/24}
  - proto: udp
    dst_port: 53
    from: accept
    to: drop

security_invariants:
  - {dst_port: 22, proto: tcp, must_be: drop, except_source_cidr: 10.0.1.0/24}
```

## Fields

At the top: `chain` (INPUT by default, FORWARD or OUTPUT), `changes` (a non-empty list),
`security_invariants`, as with `delta`, and `state_changes` (`allowed` or `kept`, `kept` by default; also
with `delta`, see below). An intent cannot have both `delta` and `changes`. Unknown keys are errors.

A change tests any of these fields. A field that is absent may have any value.

| key | value |
|---|---|
| `source_cidr`, `destination_cidr` | an IPv4 address or CIDR block, or a list of them |
| `proto` | a name such as `tcp`, or a number |
| `dst_port`, `src_port` | a port, a range such as `1024-65535`, or a list of them |
| `in_interface`, `out_interface` | the full name of an interface, without wildcard |
| `state` | a list among `new`, `established`, `related`, `invalid`, `untracked` |
| `icmp_type` | a type such as `8`, a type and a code such as `3/1`, or a name of iptables |
| `tcp_flags` | as `--tcp-flags` of iptables: the flags to look at, then those that are set, such as `FIN,SYN,RST,ACK SYN` |
| `source_mac` | a MAC address in quotes, such as `'02:00:00:00:00:01'`, or `none` for a packet without one |

The other keys of a change:

| key | value |
|---|---|
| `from`, `to` | the decisions of V1 and V2: `accept`, `drop` or `reject`, not the same one; or a list of them (see below) |
| `except` | a list of groups of the fields above; the packets of any of them are not in the change |
| `partial` | `true` if some packets of the region may keep their decision; `false` by default, and not with a list in `from` or `to` |

## Meaning

The region of a change is the set of packets that its fields describe, less its exceptions. For every
packet that the hook of the chain can see, with any kernel state (marks, token buckets, `recent` lists):

1. in the region of each change, V1 decides `from`;
2. in the region of each change, V2 decides `to`;
3. each change has an effect on at least one packet;
4. outside the union of the regions, V1 and V2 decide the same;
5. the security invariants hold in V2.

When the rulesets use `limit`, `recent` or `CONNMARK` (the stateful checker), the intent is also about the
state that a packet leaves for the next ones: the connection mark, the token buckets and the `recent`
lists. Then:

6. no packet leaves another such state in V2 than in V1; with `state_changes: allowed`, this is claimed
   only outside the union of the regions (outside the delta for an intent with `delta`).

A V2 that keeps every decision but no longer sets a `recent` entry, saves a connection mark or takes a
token from a bucket breaks claim 6: the report gives the packet and the cell that differs, such as
"no longer updates `recent` list `ssh`". A change that is meant to take a token or record an address in its
region needs `state_changes: allowed`; outside the regions, the state must stay the same.

Two changes that overlap must have the same `from` and `to`; otherwise the intent is refused, with a
packet that is in both.

The hook of INPUT sees packets with an input interface and no output interface, OUTPUT the opposite, and
FORWARD packets with both. A change that needs another combination has no effect.

**Partial changes.** A decision may depend on something that no field shows: a token bucket, a `recent`
list, a mark. No region then has a constant decision. With `partial: true`, one
version has a constant decision in the region (V1 decides `from`, or V2 decides `to`), and the other one
decides either `from` or `to`. Every packet of the region that changes therefore goes from `from` to `to`, at
least one does, and the others keep their decision. This is a weaker claim, so it has to be written.

**Several decisions.** `from` and `to` may each be a list, such as `from: [accept, drop, reject]` with
`to: drop`. Claims 1 and 2 then say that, in the region, V1 takes one of the decisions of `from` and V2 one
of the decisions of `to`. Claims 3 to 5 do not change: at least one packet of the region changes, and no
packet changes outside the regions. Nothing is claimed about which decision a given packet gets, and a
packet of the region may keep its decision. This is the weakest form. It is for a region where the decision
depends on what no field shows in both versions, or where one rule of V2 now decides what many rules of V1
decided. The first decision of a list is the one that the inference saw in the usual kernel state; the order
has no other meaning. Two such changes that overlap must share a decision in `from` and one in `to`.
When both lists hold the three decisions, claims 1 and 2 say nothing: what is left is that at least one
packet of this region changes (claim 3) and that no packet changes outside the regions (claim 4). The
inference writes such a change for a chain where many rules differ.

## Verification

Intents with `changes` are verified by the compiled checker (`docs/diffprove-check.md`), with the engines
`compiled` and `auto` (the default). With `--engine kernel`, the same checker is evaluated by the Lean
kernel on the same request, and the kernel also checks each counterexample (section The kernel engine on
intents with `changes` of `docs/diffprove-check.md`); `--keep-lean` keeps the generated file.

The intent goes to the checker as one request, `firewall_intent`, with its values resolved to numbers.
`lean_core/DiffProve/Intent.lean` states the claims above (`FwIntent.Holds`, and for claim 6
`StateKept` on `FwIntent.keptRegion`), and `Cli.firewallIntent_complete` proves that the checker certifies
the intent exactly when they hold. The report gives a failure of claim 6 as a failure of non-regression. Each packet that the checker gives is evaluated again by the Python evaluator. Rulesets outside the
fragment of the checker (opaque modules whose result may change during the traversal: `set`, `time`,
`socket`, `rpfilter`, unknown modules) are unsupported, never accepted. Interface wildcards and the other
opaque modules, such as `-m policy`, are decided: an opaque module is an unknown truth value, the same in
V1 and V2, and a counterexample states which ones it assumes true.

## Inference

```
lean-diff-proof infer firewall V1 V2 [--chain FORWARD] [--max-changes 40] [--time-limit 600] [-o intent.yaml]
```

The command proposes an intent from two rulesets. It describes what the change does, which may not be what
was intended: the file has to be reviewed. It is written only if the verification above certifies it.

Until no packet changes outside the regions found, the inference takes such a packet from the checker and
generalises it:

1. when the packet gets its decision in a user-defined chain where 8 rules or more differ between the
   versions, one change stands for all the packets that the calls of this chain test: it has all the
   decisions that V1 and V2 take for them. There would be about one change for each rule that differs;
2. when the packet gets its decision from one rule, or one chain, of a version, and at least 8 rules of the
   other version may decide for the packets of that rule or chain, with two other decisions or more, one
   change stands for all of them: its region is what the rule or the chain tests, its exceptions are the
   packets that leave the chain or get a decision before it, and the other version has a list of decisions.
   Rules of a chain that differ only in the value of one test, such as a list of hosts, are joined;
3. otherwise it starts from the fields that the two deciding rules test, and finds the exceptions, such as
   the packets that an earlier rule decides. If that fails, it starts from the header of the packet. A region
   that would keep a MAC address or TCP flags that no rule tests is not used: there would be one for each
   value;
4. it removes or widens one field at a time as long as both decisions stay constant in the region, with the
   bounds that the rules of both versions use;
5. if no region has a constant decision in a version, the change gets the lists of the decisions that V1 and
   V2 take for the fields that the deciding rules test, or else for the header of the packet. When 8 rules or
   more may decide for these fields, this comes before the header of the packet, and the search for
   exceptions stops after 400 questions to the checker, or 4000 regions in these questions;
6. it merges regions that differ in one field, and at the end removes those that the others cover.

These steps look at decisions only (`compare: decisions`). Then, with the stateful checker, the inference
looks at the persistent state. A packet outside the regions whose state changes stops the inference: no
change can describe it, and the command fails with the packet and what changes, such as
"`ACCEPT` in V1 and V2, and it no longer updates `recent` list `ssh`". A packet inside the regions whose
state changes adds `state_changes: allowed` to the intent, with a note that names it.

When the rulesets use `limit` or `recent`, the inference first works in the usual kernel state: no address
is in a `recent` list, and every token bucket has tokens. It then states each change for every state: it asks
the checker for all the decisions that V1 and V2 take in the region, and the change becomes `partial`, or
gets a list of decisions, when there is more than one. Last, it looks for the changes that only other states
show. If the decisions of a packet depend on something else that no field shows, such as a mark, the change
is `partial`, or has lists of decisions. The inference fails when both versions take the three decisions for
the header of a packet.

When the two versions have 500 rules or more together, the search for a packet that changes outside the
regions is made once for each interface name that the rules test, and once for the other interfaces, both in
the inference and in the verification. The claim is the same; each question to the checker is smaller, and
up to 6 checkers answer at the same time, one for each processor. The inference then gets one packet for
each of these parts, always in the order of the parts, so that the result does not depend on which checker
answers first. Each checker keeps about 160 MB for rulesets of 5000 rules.

The inference stops after `--time-limit` seconds, 600 by default: the command then fails and prints the
changes found so far. The verification of the result comes after, and is not counted.

The comments of the file are for the reviewer:

- each change names the rules that decide in V1 and V2. They are found with sample packets: when several
  rules are involved, some may be missing;
- a change with a list of decisions says what else the decisions depend on, or that it is one change for a
  whole region;
- well-known ports have their service name;
- a warning lists the changes where traffic becomes accepted although the rule that blocked it is still in
  V2. This happens when a rule moved, or when a new rule that is not narrower comes first;
- a warning lists the changes that accept new connections from any source;
- a note names the other built-in chains whose decisions also change.

When more than `--max-changes` changes are needed, the command fails and prints those found so far.

## Limits

- Two changes are merged when they differ in one field and have the same exceptions. On the FORWARD chain of the
  mid-sized company of the public corpus (566 rules in V1), the inference gives 4 changes in about 4 s; one of
  them holds the 52 addresses whose blocking rule no longer decides for established connections.
- The result is not the shortest one: it depends on the packets that the checker gives.
- On the FORWARD chain of a university firewall of the public corpus (about 4850 rules, with `recent`, `limit`
  and MAC address rules, with the MAC address placeholder of the dumps replaced by one address), two versions
  that differ by 90 rule lines give 35 changes with lists of decisions in 37 s on 6 processors, of which 14 s
  is the verification. Versions that differ by 500 to 3600 rule lines give 15, 16 and 27 changes in 48 s to
  2 min 12 s, of which 15 to 44 s is the verification. The verification compares the persistent state and
  searches the whole chain again. Each live checker gets each ruleset once and then its name (see
  `docs/diffprove-check.md`), so that a request of the inference costs a few milliseconds of checker
  time; the inference makes 580 to 3200 of them, mostly one after the other. Measured one after the other
  on the same machine, the checker that named the rulesets by a digest and did not compare the persistent
  state takes 39 s, 2 min 46 s, 1 min 40 s and 1 min 15 s on the four pairs, against 37 s, 2 min 12 s,
  1 min 16 s and 48 s now. A safety search passes over the pieces of the partition that do not meet the
  region of the obligation before it builds their intersection with the valid packets, and the checker
  gathers once per pair of rulesets what it prints of a packet and of the persistent state, instead of
  reading all the rules again for each packet that it shows. A third to two thirds of the changes are
  changes for a whole chain where both lists hold the three decisions: they say where decisions change, not
  what they become.
- Ports exist for every protocol in the model, as arbitrary numbers. A change that tests a port without
  `proto` also concerns these.

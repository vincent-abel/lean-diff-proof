"""
SMT baseline (Z3) for the firewall differential problem, to compare with `diffprove-check`.

The encoding below is NOT verified: it is a baseline only, written from `lean_core/DiffProve/Network.lean`.
It reads the same JSON requests as `diffprove-check` (docs/diffprove-check.md), so both sides share the
parser of the frontend and differ only in the decision procedure. For each request it answers in the same
format: `certified`, `counterexample` (with `failure` and a packet) or `unsupported`, and for an
`evolution` request each obligation with `holds`.

Packet: source and destination addresses (32 bits), ports (16 bits), protocol (8 bits), TCP flags, ICMP
type and code, input and output interfaces (one class of names for each set of names that the rules tell
apart, so wildcards are exact), connection state (new, established, related, invalid, untracked), source
MAC address. With the stateful tests: the packet and connection marks (32 bits, changed by MARK, CONNMARK,
`--save-mark`, `--restore-mark`), the tokens of each `limit` bucket (a natural number, one token used by
each evaluation of the match), the bounded attributes (`attr_in`, `attr_bits`, `attr_any_bit`,
`state_or_nat`) with the relations of `Packet.attrValid`, `recent` lists (with one key for each list, as
the checker requires: the entry of the packet's key, its hits in each window of the tests, monotone in the
window, and `same_ttl`; `--set`, `--update` and `--remove` change it), ip sets (with one list of flags
for each set, as the checker requires: whether the element of the packet is in the set, changed by SET,
and whether the set has more dimensions than flags, so that it is never matched nor changed),
and `opaque` tests that read no version (one free Boolean each, the same in V1 and V2). First match: a
chain is evaluated forward, with the state threaded through the conditions and the rules; `jump` and
`goto` inline the called chain (with at most `depth` nested calls, as `evalCalled`), `return` leaves it.

With `firewall_stateful` (unless `compare: decisions`), V1 and V2 are compared on the decision and on the
persistent state that the packet leaves (`Network.Persistent`: connection mark, tokens, the `recent`
entry of the packet with its hits in each window of the tests, all hits and the shortest window, and the
ip sets), as `evalRulesetFull`. Requests `firewall_intent` are encoded from `Intent.lean` and the
obligations of `Cli.answerIntent` (`delta` with its reference version, or `changes`, the invariants, and
with `stateful` the obligation `state`).

Left out (answer `unsupported`): `opaque_at` and `opaque_each` tests and `bump` updates (ipset versions),
a `recent` list used with two keys, and an ip set used with two lists of flags. The attributes `connsFrom n` and `connsTo n`, unbounded natural numbers in the model,
are 64-bit vectors here. `hashlimit` reaches both sides as a `limit` bucket. TCP flags are a 6-bit field
compared under a mask: they are encoded exactly.

Use:
    python3 tests/baselines/smt_firewall.py fixtures      # the fixtures of test_symbolic_cli
    python3 tests/baselines/smt_firewall.py random        # small random stateful requests
    python3 tests/baselines/smt_firewall.py random --extended   # with ip sets, options and intents
    python3 tests/baselines/smt_firewall.py real          # the real pairs of the public corpus
    python3 tests/baselines/smt_firewall.py scale         # random rulesets of 100 to 5000 rules
    python3 -m unittest tests/baselines/smt_firewall.py   # a quick agreement test

Without the `z3` module (`pip install z3-solver`), the command prints why and exits with 0, and the test
is skipped.
"""

from __future__ import annotations

import argparse
import contextlib
import io
import json
import multiprocessing
import os
import random
import sys
import tempfile
import threading
import time
import unittest
from collections import Counter
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
for _path in (ROOT / "src", ROOT / "tests"):
    if str(_path) not in sys.path:
        sys.path.insert(0, str(_path))

try:
    import z3
except ImportError:         # the baseline is optional
    z3 = None

Json = dict[str, Any]

STATES = ("new", "established", "related", "invalid", "untracked")
ACTIONS = ("accept", "drop", "reject")
NONE = 0                    # no verdict: the chain falls through or returns
CODE = {"accept": 1, "drop": 2, "reject": 3}
NAME = {code: name for name, code in CODE.items()}
U32 = 4294967296

# `Field.bounds` and `Field.default` of Network.lean
FIELD_BOUNDS = {
    "length": 65535, "ttl": 255, "tos": 255, "pktType": 7,
    **{f: 11 for f in ("srcType", "dstType", "srcTypeIn", "dstTypeIn", "srcTypeOut", "dstTypeOut")},
    "socket": 1, "uid": U32, "gid": U32, "ctReply": 1, "ctStatus": U32 - 1, "ctProto": 255,
    "ctOrigSrc": U32 - 1, "ctOrigDst": U32 - 1, "ctOrigSrcPort": 65535, "ctOrigDstPort": 65535,
    "ctReplSrc": U32 - 1, "ctReplDst": U32 - 1, "ctReplSrcPort": 65535, "ctReplDstPort": 65535,
    "ctExpire": U32 - 1,
}  # fmt: skip
FIELD_DEFAULTS = {"length": 60, "ttl": 64, "uid": U32, "gid": U32,
                  **{f: 1 for f in ("srcType", "dstType", "srcTypeIn", "dstTypeIn", "srcTypeOut", "dstTypeOut")}}

UNSUPPORTED_TESTS = {"opaque_at", "opaque_each"}


class Unsupported(Exception):
    """A construct that the SMT encoding leaves out."""


# --- What a request uses -------------------------------------------------------------------------


def _region_leaves(region: list[Any]) -> Iterator[list[Any]]:
    tag = region[0]
    if tag in ("all", "none"):
        return
    if tag in ("not", "and", "or"):
        for sub in region[1:]:
            yield from _region_leaves(sub)
    else:
        yield region


def _ruleset_tests(ruleset: Json) -> Iterator[list[Any]]:
    for chain in ruleset["chains"]:
        for rule in chain["rules"]:
            for cond in rule["conds"]:
                yield cond["test"]


def _ruleset_updates(ruleset: Json) -> Iterator[list[Any]]:
    for chain in ruleset["chains"]:
        for rule in chain["rules"]:
            if rule["target"][0] == "update":
                yield rule["target"][1]


def _all_tests(request: Json) -> list[list[Any]]:
    tests = [*_ruleset_tests(request["old"]), *_ruleset_tests(request["new"])]
    for key in ("delta", "valid", "witness_region"):
        if key in request:
            tests += _region_leaves(request[key])
    for obligation in request.get("safety", []):
        tests += _region_leaves(obligation["region"])
    if request.get("kind") == "firewall_intent":
        intent = Intent(request)
        for region in intent.regions():
            tests += _region_leaves(region)
        if intent.reference is not None:
            tests += _ruleset_tests(intent.reference)
    return tests


def set_flags(request: Json) -> dict[int, list[bool]]:
    """The flags of each ip set of the rulesets."""
    flags: dict[int, list[bool]] = {}
    for version in ("old", "new"):
        for test in _ruleset_tests(request[version]):
            if test[0] == "in_set":
                flags.setdefault(test[1], test[2])
        for update in _ruleset_updates(request[version]):
            if update[0] == "set_member":
                flags.setdefault(update[1], update[2])
    return flags


def unsupported_reason(request: Json) -> str:
    """Why the SMT encoding does not cover the request, or ''."""
    keys: dict[int, tuple[bool, int]] = {}
    for test in _all_tests(request):
        if test[0] == "recent" and keys.setdefault(test[2], (test[3], test[4])) != (test[3], test[4]):
            return f"two keys for the `recent` list {test[2]}"
    flags = set_flags(request)
    for version in ("old", "new"):
        uses = [t[1:3] for t in _ruleset_tests(request[version]) if t[0] == "in_set"]
        uses += [u[1:3] for u in _ruleset_updates(request[version]) if u[0] == "set_member"]
        for number, used in uses:
            if flags[number] != used:
                return f"two lists of flags for the ip set {number}"
    for version in ("old", "new"):
        for chain in request[version]["chains"]:
            for index, rule in enumerate(chain["rules"], start=1):
                for cond in rule["conds"]:
                    if cond["test"][0] in UNSUPPORTED_TESTS:
                        return f"{version}, chain {chain['name']}, rule {index}: test `{cond['test'][0]}`"
                target = rule["target"]
                if target[0] == "update" and target[1][0] == "bump":
                    return f"{version}, chain {chain['name']}, rule {index}: update `bump`"
    return ""


class Interfaces:
    """
    The classes of interface names: each exact name of a test (and the empty name, no interface), for
    each wildcard prefix one name that has this prefix and is no exact name, and one other name. Two
    names in one class satisfy the same tests, so a variable over the classes is exact.
    """

    def __init__(self, tests: list[list[Any]]) -> None:
        exact, prefixes = {""}, set()
        for test in tests:
            if test[0] in ("in_iface", "out_iface"):
                (prefixes if test[2] else exact).add(test[1])
        used = "".join(exact | prefixes)
        mark = next(c for c in "~#%@_=" + "".join(map(chr, range(0x100, 0x200))) if c not in used)
        names = sorted(exact) + [p + mark for p in sorted(prefixes)] + [mark + "other"]
        self.names = list(dict.fromkeys(names))
        self.index = {name: i for i, name in enumerate(self.names)}


# --- Concrete evaluation (Network.lean), to replay the examples of both sides ---------------------


def _in_ranges(ranges: list[list[int]], value: int) -> bool:
    return any(lo <= value <= hi for lo, hi in ranges)


def concrete_holds(test: list[Any], p: Json, s: Json) -> bool:
    kind, *a = test
    attr = lambda f: p["attributes"].get(f, FIELD_DEFAULTS.get(f, 0))  # noqa: E731
    tracked = p["conn_state"] not in ("invalid", "untracked")
    match kind:
        case "src":
            return a[0] <= p["src_ip"] <= a[1]
        case "dst":
            return a[0] <= p["dst_ip"] <= a[1]
        case "proto":
            return p["proto"] == a[0]
        case "sport":
            return _in_ranges(a[0], p["src_port"])
        case "dport":
            return _in_ranges(a[0], p["dst_port"])
        case "ports":
            return _in_ranges(a[0], p["src_port"]) or _in_ranges(a[0], p["dst_port"])
        case "in_iface" | "out_iface":
            iface = p[kind]
            return iface.startswith(a[0]) if a[1] else iface == a[0]
        case "state":
            return p["conn_state"] in a[0]
        case "state_or_nat":
            return p["conn_state"] in a[0] or (tracked and attr("ctStatus") & a[1] != 0)
        case "tcp_flags":
            return p["tcp_flags"] & a[0] == a[1]
        case "icmp":
            return p["icmp_type"] == a[0] and (a[1] is None or p["icmp_code"] == a[1])
        case "has_src_mac":
            return p["src_mac"] is not None
        case "src_mac":
            return p["src_mac"] == a[0]
        case "attr_in":
            return _in_ranges(a[1], attr(a[0]))
        case "attr_bits":
            return attr(a[0]) & a[1] == a[2]
        case "attr_any_bit":
            return attr(a[0]) & a[1] != 0
        case "mark" | "connmark":
            return s[kind] & a[0] == a[1]
        case "limit":
            return s["tokens"].get(a[0], 0) > 0
        case "recent":
            op, lst, _dst, _mask, window, count, ttl = a
            if op == "set":
                return True
            entry = s["recent"].get(lst, {"hits": {}, "same_ttl": False})
            return count <= entry["hits"].get(window, 0) and (not ttl or entry["same_ttl"])
        case "opaque":
            return bool(p.get("oracle", {}).get(a[0], False))
        case "in_set":        # fewer flags than dimensions: never in the set (`Packet.setDimsOk`)
            return not p.get("set_short", {}).get(a[0], False) and s["sets"].get(a[0], False)
    raise Unsupported(f"test `{kind}`")


def concrete_recent_after(test: list[Any], holds: bool, s: Json) -> Json:
    """`Cond.after` for a `recent` test whose condition (negation included) gives `holds`."""
    op, lst, _dst, _mask, _window, _count, ttl = test[1:]
    empty = {"hits": {}, "same_ttl": False}
    entry = s["recent"].get(lst, empty)
    has_entry = entry["hits"].get(None, 0) >= 1 and (not ttl or entry["same_ttl"])
    touch = {"hits": {w: n + 1 for w, n in entry["hits"].items()}, "same_ttl": True}
    if op == "set" or (op == "update" and holds and has_entry):
        entry = touch
    elif op == "remove" and has_entry:
        entry = {"hits": {w: 0 for w in entry["hits"]}, "same_ttl": False}
    return {**s, "recent": {**s["recent"], lst: entry}}


def concrete_eval(ruleset: Json, main: str, p: Json) -> str:
    """`evalRuleset`: the decision for the packet `p`, a packet of the answers."""
    return concrete_eval_full(ruleset, main, p)[0]


def concrete_eval_full(ruleset: Json, main: str, p: Json) -> tuple[str, Json]:
    """
    `evalRulesetFull`: the decision and the persistent state, on the cells of the packet (the element of
    the packet in each set, its entry in each `recent` list, with the windows that the packet gives).
    """
    chains = {c["name"]: c["rules"] for c in ruleset["chains"]}
    tracked = p["conn_state"] not in ("invalid", "untracked")

    def conds(cs: list[Json], s: Json) -> tuple[bool, Json]:
        for c in cs:
            h = concrete_holds(c["test"], p, s) != c.get("negated", False)
            if c["test"][0] == "limit":
                b = c["test"][1]
                s = {**s, "tokens": {**s["tokens"], b: max(0, s["tokens"].get(b, 0) - 1)}}
            elif c["test"][0] == "recent":
                s = concrete_recent_after(c["test"], h, s)
            if not h:
                return False, s
        return True, s

    def update(u: list[Any], s: Json) -> Json:
        kind, keep, x = u
        if kind == "mark":
            return {**s, "mark": s["mark"] & keep ^ x}
        if not tracked:
            return s
        if kind == "connmark":
            return {**s, "connmark": s["connmark"] & keep ^ x}
        if kind == "save_mark":
            return {**s, "connmark": s["connmark"] & keep ^ (s["mark"] & x)}
        if kind == "restore_mark":
            return {**s, "mark": s["mark"] & keep ^ (s["connmark"] & x)}
        raise Unsupported(f"update `{kind}`")

    def update_any(u: list[Any], s: Json) -> Json:
        if u[0] == "set_member":       # whether the packet is tracked or not
            if p.get("set_short", {}).get(u[1], False):
                return s
            return {**s, "sets": {**s["sets"], u[1]: u[3]}}
        return update(u, s)

    def chain(name: str, depth: int, s: Json) -> tuple[str | None, Json]:
        if depth == 0:
            return None, s
        for rule in chains.get(name, []):
            matched, s = conds(rule["conds"], s)
            if not matched:
                continue
            target = rule["target"]
            match target[0]:
                case "accept" | "drop" | "reject":
                    return target[0], s
                case "continue":
                    pass
                case "update":
                    s = update_any(target[1], s)
                case "return":
                    return None, s
                case "jump":
                    verdict, s = chain(target[1], depth - 1, s)
                    if verdict:
                        return verdict, s
                case "goto":
                    return chain(target[1], depth - 1, s)
        return None, s

    recent = {e["list"]: {"hits": dict(e["hits"]), "same_ttl": e["same_ttl"]} for e in p.get("recent", [])}
    for test in _ruleset_tests(ruleset):        # every window counts, with 0 hits unless given
        if test[0] == "recent":
            entry = recent.setdefault(test[2], {"hits": {}, "same_ttl": False})
            for window in (None, test[5]):
                entry["hits"].setdefault(window, 0)
    tokens = {test[1]: 0 for test in _ruleset_tests(ruleset) if test[0] == "limit"} | dict(p.get("token_map", {}))
    state = {"mark": p["mark"], "connmark": p["connmark"], "tokens": tokens, "recent": recent,
             "sets": dict(p.get("set_map", {}))}  # fmt: skip
    verdict, end = chain(main, ruleset["depth"] + 1, state)
    return verdict or ruleset["policy"], {k: v for k, v in end.items() if k != "mark"}


def concrete_in_region(region: list[Any], p: Json) -> bool:
    tag, *args = region
    if tag in ("all", "none"):
        return tag == "all"
    if tag == "not":
        return not concrete_in_region(args[0], p)
    if tag == "and":
        return all(concrete_in_region(r, p) for r in args)
    if tag == "or":
        return any(concrete_in_region(r, p) for r in args)
    return concrete_holds(region, p, {"mark": 0, "connmark": 0, "tokens": {}, "recent": {}, "sets": {}})


def checker_packet(raw: Json, flags: dict[int, list[bool]] | None = None) -> Json:
    """A packet of `diffprove-check`, in the form of `concrete_eval`. `flags` are those of each ip set
    (`set_flags`): a set with more dimensions than flags is never matched nor changed."""
    flags = flags or {}
    short = {n: len(kinds) > min(max(len(flags.get(n, [])), 1), 6) for n, kinds in raw.get("set_ports", [])}
    recent = [{**e, "hits": [(w, n) for w, n in e["hits"]]} for e in raw.get("recent", [])]
    return {**raw, "attributes": dict(raw.get("attributes", [])), "token_map": dict(raw.get("tokens", [])),
            "recent": recent, "oracle": dict(raw.get("opaque", [])),
            "set_map": {n: member for n, _element, member in raw.get("sets", [])}, "set_short": short}


# --- SMT encoding ---------------------------------------------------------------------------------


class Encoder:
    """The packet variables, and the decision of each ruleset as a term over them."""

    def __init__(self, request: Json) -> None:
        tests = _all_tests(request)
        self.request = request
        self.ifaces = Interfaces(tests)
        bv = z3.BitVec
        self.src, self.dst = bv("src_ip", 32), bv("dst_ip", 32)
        self.sport, self.dport = bv("src_port", 16), bv("dst_port", 16)
        self.proto = bv("proto", 8)
        self.flags, self.icmp_type, self.icmp_code = bv("tcp_flags", 8), bv("icmp_type", 8), bv("icmp_code", 8)
        self.in_if, self.out_if, self.state = z3.Int("in_iface"), z3.Int("out_iface"), z3.Int("conn_state")
        self.has_mac, self.mac = z3.Bool("has_src_mac"), z3.Int("src_mac")
        self.mark, self.connmark = bv("mark", 32), bv("connmark", 32)
        self.tokens: dict[int, Any] = {}
        self.attrs: dict[str, Any] = {}
        self.oracles: dict[int, Any] = {}
        # `recent`: one entry for each list, that of the key of the packet (one key for each list):
        # the hits in each window of the tests, `None` standing for all the hits, and `same_ttl`
        self.recent: dict[tuple[str, int, Any], Any] = {}
        self.recent_keys: dict[int, tuple[bool, int]] = {}
        n = len(self.ifaces.names)
        self.valid = [
            z3.ULT(self.flags, 64), 0 <= self.in_if, self.in_if < n, 0 <= self.out_if, self.out_if < n,
            0 <= self.state, self.state < len(STATES), self.mac >= 0,
        ]  # fmt: skip
        for test in tests:
            if test[0] == "limit":
                self._token(test[1])
            elif test[0] in ("attr_in", "attr_bits", "attr_any_bit"):
                self._attr(test[1])
            elif test[0] == "state_or_nat":
                self._attr("ctStatus")
            elif test[0] == "recent":
                self.recent_keys[test[2]] = (test[3], test[4])
                for window in (None, test[5]):
                    self._hits(test[2], window)
        for lst in self.recent_keys:
            # The shortest window too, which no test reads but the persistent state compares
            self._hits(lst, 0)
            self.recent["ttl", lst, None] = z3.Bool(f"recent_{lst}_same_ttl")
            windows = sorted(w for (kind, l, w) in self.recent if kind == "hits" and l == lst and w is not None)
            everything = self.recent["hits", lst, None]
            self.valid += [self.recent["hits", lst, w] <= everything for w in windows]
            self.valid += [self.recent["hits", lst, a] <= self.recent["hits", lst, b] for a, b in zip(windows, windows[1:])]
        # `Packet.attrValid`: an owner implies a socket, a user and a group come together, the first
        # packet of a connection is not a reply
        if "uid" in self.attrs or "gid" in self.attrs or "socket" in self.attrs:
            uid, gid, socket = self._attr("uid"), self._attr("gid"), self._attr("socket")
            self.valid += [(uid == U32) == (gid == U32), z3.Implies(uid != U32, socket == 1)]
        if "ctReply" in self.attrs:
            self.valid.append(z3.Implies(self.state == 0, self.attrs["ctReply"] == 0))
        # Whether the element of the packet is in each ip set (one list of flags for each set)
        self.sets = {n: z3.Bool(f"set_{n}") for n in set_flags(request)}
        # Whether each set has more dimensions than flags (its type is outside the ruleset), so that the
        # kernel never matches nor changes it (`Packet.setDimsOk`)
        self.short = {n: z3.Bool(f"short_{n}") for n in set_flags(request)}
        self._calls: dict[Any, tuple[Any, dict[Any, Any]]] = {}
        self._rulesets: list[dict[str, list[Json]]] = []

    def _token(self, bucket: int) -> Any:
        if bucket not in self.tokens:
            self.tokens[bucket] = t = z3.Int(f"tokens_{bucket}")
            self.valid.append(t >= 0)
        return self.tokens[bucket]

    def _hits(self, lst: int, window: int | None) -> Any:
        key = ("hits", lst, window)
        if key not in self.recent:
            self.recent[key] = h = z3.Int(f"recent_{lst}_hits_{'all' if window is None else window}")
            self.valid.append(h >= 0)
        return self.recent[key]

    def _attr(self, name: str) -> Any:
        if name not in self.attrs:
            width = 33 if name in FIELD_BOUNDS else 64     # `connsFrom n`, `connsTo n`: unbounded
            self.attrs[name] = a = z3.BitVec(f"attr_{name}", width)
            if name in FIELD_BOUNDS:
                self.valid.append(z3.ULE(a, FIELD_BOUNDS[name]))
        return self.attrs[name]

    @staticmethod
    def _range(x: Any, lo: int, hi: int) -> Any:
        width = x.size()
        if lo > hi or lo >= 2**width:
            return z3.BoolVal(False)
        hi = min(hi, 2**width - 1)
        if lo == hi:
            return x == lo
        parts = ([z3.ULE(lo, x)] if lo > 0 else []) + ([z3.ULE(x, hi)] if hi < 2**width - 1 else [])
        return z3.And(*parts) if parts else z3.BoolVal(True)

    def _ranges(self, x: Any, ranges: list[list[int]]) -> Any:
        return z3.Or(*[self._range(x, lo, hi) for lo, hi in ranges]) if ranges else z3.BoolVal(False)

    @staticmethod
    def _masked(x: Any, mask: int, value: int) -> Any:
        full = 2 ** x.size() - 1
        if value & ~(mask & full):
            return z3.BoolVal(False)
        return (x & (mask & full)) == value

    def _iface(self, var: Any, name: str, wildcard: bool) -> Any:
        hits = [i for i, n in enumerate(self.ifaces.names) if (n.startswith(name) if wildcard else n == name)]
        return z3.Or(*[var == i for i in hits]) if hits else z3.BoolVal(False)

    def tracked(self) -> Any:
        return self.state < 3

    def holds(self, test: list[Any], s: dict[Any, Any]) -> Any:
        kind, *a = test
        match kind:
            case "src":
                return self._range(self.src, a[0], a[1])
            case "dst":
                return self._range(self.dst, a[0], a[1])
            case "proto":
                return self.proto == a[0] if a[0] < 256 else z3.BoolVal(False)
            case "sport":
                return self._ranges(self.sport, a[0])
            case "dport":
                return self._ranges(self.dport, a[0])
            case "ports":
                return z3.Or(self._ranges(self.sport, a[0]), self._ranges(self.dport, a[0]))
            case "in_iface":
                return self._iface(self.in_if, a[0], a[1])
            case "out_iface":
                return self._iface(self.out_if, a[0], a[1])
            case "state":
                return z3.Or(*[self.state == STATES.index(x) for x in a[0]]) if a[0] else z3.BoolVal(False)
            case "state_or_nat":
                listed = z3.Or(*[self.state == STATES.index(x) for x in a[0]]) if a[0] else z3.BoolVal(False)
                status = self._attr("ctStatus")
                return z3.Or(listed, z3.And(self.tracked(), (status & (a[1] & (2**33 - 1))) != 0))
            case "tcp_flags":
                return self._masked(self.flags, a[0], a[1])
            case "icmp":
                if a[0] >= 256 or (a[1] is not None and a[1] >= 256):
                    return z3.BoolVal(False)
                return z3.And(self.icmp_type == a[0], *([self.icmp_code == a[1]] if a[1] is not None else []))
            case "has_src_mac":
                return self.has_mac
            case "src_mac":
                return z3.And(self.has_mac, self.mac == a[0])
            case "attr_in":
                return self._ranges(self._attr(a[0]), a[1])
            case "attr_bits":
                return self._masked(self._attr(a[0]), a[1], a[2])
            case "attr_any_bit":
                x = self._attr(a[0])
                return (x & (a[1] & (2 ** x.size() - 1))) != 0
            case "mark" | "connmark":
                return self._masked(s[kind], a[0], a[1])
            case "limit":
                return s[("tokens", a[0])] > 0
            case "recent":
                op, lst, _dst, _mask, window, count, ttl = a
                if op == "set":
                    return z3.BoolVal(True)
                return z3.And(count <= s["hits", lst, window], *([s["ttl", lst, None]] if ttl else []))
            case "opaque":
                if a[0] not in self.oracles:
                    self.oracles[a[0]] = z3.Bool(f"opaque_{a[0]}")
                return self.oracles[a[0]]
            case "in_set":
                return z3.And(z3.Not(self.short[a[0]]), s["set", a[0]])
        raise Unsupported(f"test `{kind}`")

    def region(self, region: list[Any]) -> Any:
        tag, *args = region
        if tag in ("all", "none"):
            return z3.BoolVal(tag == "all")
        if tag == "not":
            return z3.Not(self.region(args[0]))
        if tag in ("and", "or"):
            parts = [self.region(r) for r in args]
            if not parts:
                return z3.BoolVal(tag == "and")
            return (z3.And if tag == "and" else z3.Or)(*parts)
        return self.holds(region, self.initial_state())

    def initial_state(self) -> dict[Any, Any]:
        return {"mark": self.mark, "connmark": self.connmark, **{("tokens", b): t for b, t in self.tokens.items()},
                **self.recent, **{("set", n): member for n, member in self.sets.items()}}

    @staticmethod
    def state_differs(a: dict[Any, Any], b: dict[Any, Any]) -> Any:
        """Whether two states leave another persistent state (`State.persistent`: all but the packet mark)."""
        return z3.Or(*[a[k] != b[k] for k in a if k != "mark" and not a[k].eq(b[k])])

    # The state is a dictionary of terms. `ite` keeps a term that does not change as it is, so that the
    # stateless rules leave the same terms and the chains called with them are encoded once.

    @staticmethod
    def ite(c: Any, a: Any, b: Any) -> Any:
        return a if a.eq(b) else z3.If(c, a, b)

    def ite_state(self, c: Any, a: dict[Any, Any], b: dict[Any, Any]) -> dict[Any, Any]:
        if z3.is_true(c) or all(a[k].eq(b[k]) for k in a):
            return a
        return {k: self.ite(c, a[k], b[k]) for k in a}

    def conds(self, conds: list[Json], s: dict[Any, Any]) -> tuple[Any, dict[Any, Any]]:
        """`condsHold` and `condsAfter`: whether the conditions hold, and the state after them."""
        if not conds:
            return z3.BoolVal(True), s
        c = conds[0]
        h = self.holds(c["test"], s)
        if c.get("negated", False):
            h = z3.Not(h)
        after = s
        if c["test"][0] == "limit":
            t = s[("tokens", c["test"][1])]
            after = {**s, ("tokens", c["test"][1]): z3.If(t > 0, t - 1, 0)}
        elif c["test"][0] == "recent":
            after = self.recent_after(c["test"], h, s)
        rest, end = self.conds(conds[1:], after)
        return z3.And(h, rest), self.ite_state(h, end, after)

    def recent_after(self, test: list[Any], holds: Any, s: dict[Any, Any]) -> dict[Any, Any]:
        """`Cond.after` of a `recent` test whose condition (negation included) is `holds`."""
        op, lst, _dst, _mask, _window, _count, ttl = test[1:]
        if op == "check":
            return s
        keys = [k for k in s if isinstance(k, tuple) and k[0] == "hits" and k[1] == lst]
        has_entry = z3.And(s["hits", lst, None] >= 1, *([s["ttl", lst, None]] if ttl else []))
        if op == "remove":
            new = {k: z3.IntVal(0) for k in keys} | {("ttl", lst, None): z3.BoolVal(False)}
            when = has_entry
        else:
            new = {k: s[k] + 1 for k in keys} | {("ttl", lst, None): z3.BoolVal(True)}
            when = z3.BoolVal(True) if op == "set" else z3.And(holds, has_entry)
        return {**s, **{k: self.ite(when, v, s[k]) for k, v in new.items()}}

    def update(self, u: list[Any], s: dict[Any, Any]) -> dict[Any, Any]:
        if u[0] == "set_member":        # whether the packet is tracked or not
            return {**s, ("set", u[1]): z3.If(self.short[u[1]], s["set", u[1]], z3.BoolVal(u[3]))}
        kind, keep, x = u
        keep, x = keep & (U32 - 1), x & (U32 - 1)
        tracked = self.tracked()
        match kind:
            case "mark":
                return {**s, "mark": s["mark"] & keep ^ x}
            case "connmark":
                return {**s, "connmark": z3.If(tracked, s["connmark"] & keep ^ x, s["connmark"])}
            case "save_mark":
                return {**s, "connmark": z3.If(tracked, s["connmark"] & keep ^ (s["mark"] & x), s["connmark"])}
            case "restore_mark":
                return {**s, "mark": z3.If(tracked, s["mark"] & keep ^ (s["connmark"] & x), s["mark"])}
        raise Unsupported(f"update `{kind}`")

    def chain(self, chains: dict[str, list[Json]], name: str, depth: int, s: dict[Any, Any]) -> tuple[Any, Any]:
        """`evalCalled`: the verdict term (`NONE` when there is none) and the state that the chain leaves."""
        if depth == 0:
            return z3.IntVal(NONE), s
        key = (id(chains), name, depth, tuple(sorted((str(k), v.get_id()) for k, v in s.items())))
        if key in self._calls:
            return self._calls[key]
        verdict: Any = z3.IntVal(NONE)
        alive: Any = z3.BoolVal(True)           # no verdict and no return yet
        left: list[tuple[Any, dict[Any, Any]]] = []     # states in which the chain gives no verdict
        for rule in chains.get(name, []):
            m, after = self.conds(rule["conds"], s)
            target = rule["target"]
            fire = z3.And(alive, m)
            # A rule changes the state only while the chain is still evaluated: once a packet has a
            # verdict or has returned, the later rules leave its state as it is
            reached, before = alive, s
            match target[0]:
                case "accept" | "drop" | "reject":
                    verdict = z3.If(fire, CODE[target[0]], verdict)
                    alive, s = z3.And(alive, z3.Not(m)), after
                case "continue":
                    s = after
                case "update":
                    s = self.ite_state(m, self.update(target[1], after), after)
                case "return":
                    left.append((fire, after))
                    alive, s = z3.And(alive, z3.Not(m)), after
                case "jump":
                    sub, sub_state = self.chain(chains, target[1], depth - 1, after)
                    decided = z3.And(m, sub != NONE)
                    verdict = z3.If(z3.And(alive, decided), sub, verdict)
                    alive, s = z3.And(alive, z3.Not(decided)), self.ite_state(m, sub_state, after)
                case "goto":
                    sub, sub_state = self.chain(chains, target[1], depth - 1, after)
                    verdict = z3.If(z3.And(fire, sub != NONE), sub, verdict)
                    left.append((fire, sub_state))
                    alive, s = z3.And(alive, z3.Not(m)), after
                case other:
                    raise Unsupported(f"target `{other}`")
            s = self.ite_state(reached, s, before)
        end = s
        for cond, state in left:
            end = self.ite_state(cond, state, end)
        self._calls[key] = (verdict, end)
        return verdict, end

    def decision(self, ruleset: Json, main: str) -> Any:
        """`evalRuleset`: the code of the action."""
        return self.full(ruleset, main)[0]

    def full(self, ruleset: Json, main: str) -> tuple[Any, dict[Any, Any]]:
        """`evalRulesetFull`: the code of the action, and the state that the chain leaves."""
        chains = {c["name"]: c["rules"] for c in ruleset["chains"]}
        self._rulesets.append(chains)           # `id(chains)` names it in the cache of the calls
        verdict, end = self.chain(chains, main, ruleset["depth"] + 1, self.initial_state())
        return z3.If(verdict == NONE, CODE[ruleset["policy"]], verdict), end

    def packet(self, model: Any) -> Json:
        """The packet of a model, in the form of the answers of `diffprove-check`."""
        val = lambda x: model.eval(x, model_completion=True).as_long()  # noqa: E731
        packet = {
            "src_ip": val(self.src), "dst_ip": val(self.dst), "src_port": val(self.sport),
            "dst_port": val(self.dport), "proto": val(self.proto),
            "in_iface": self.ifaces.names[val(self.in_if)], "out_iface": self.ifaces.names[val(self.out_if)],
            "conn_state": STATES[val(self.state)], "tcp_flags": val(self.flags),
            "icmp_type": val(self.icmp_type), "icmp_code": val(self.icmp_code),
            "src_mac": val(self.mac) if z3.is_true(model.eval(self.has_mac, model_completion=True)) else None,
            "mark": val(self.mark), "connmark": val(self.connmark),
        }  # fmt: skip
        packet["attributes"] = {name: val(a) for name, a in self.attrs.items()}
        # Attributes that are not tested keep their default value
        for name, value in FIELD_DEFAULTS.items():
            packet["attributes"].setdefault(name, value)
        packet["token_map"] = {b: val(t) for b, t in self.tokens.items()}
        packet["recent"] = []
        for lst, (dst, mask) in self.recent_keys.items():
            hits = [(w, val(h)) for (kind, l, w), h in self.recent.items() if kind == "hits" and l == lst]
            address = (packet["dst_ip"] if dst else packet["src_ip"]) & mask
            same_ttl = z3.is_true(model.eval(self.recent["ttl", lst, None], model_completion=True))
            packet["recent"].append({"list": lst, "address": address, "same_ttl": same_ttl, "hits": hits})
        packet["oracle"] = {i: z3.is_true(model.eval(o, model_completion=True)) for i, o in self.oracles.items()}
        packet["set_map"] = {n: z3.is_true(model.eval(m, model_completion=True)) for n, m in self.sets.items()}
        packet["set_short"] = {n: z3.is_true(model.eval(m, model_completion=True)) for n, m in self.short.items()}
        return packet


# --- Firewall intents (Intent.lean) ---------------------------------------------------------------

_FIELD_KEYS = ("source_cidr", "destination_cidr", "proto", "dst_port", "src_port", "in_interface",
               "out_interface", "state", "icmp_type", "tcp_flags", "source_mac")


def _field_region(key: str, value: Any) -> list[Any]:
    """`Intent.Field.region`, as a region of the requests."""
    match key:
        case "source_cidr" | "destination_cidr":
            return ["or", *[["src" if key == "source_cidr" else "dst", lo, hi] for lo, hi in value]]
        case "proto":
            return ["proto", value]
        case "dst_port":
            return ["dport", value]
        case "src_port":
            return ["sport", value]
        case "in_interface":
            return ["in_iface", value, False]
        case "out_interface":
            return ["out_iface", value, False]
        case "state":
            return ["state", value]
        case "icmp_type":
            return ["icmp", value[0], value[1]]
        case "tcp_flags":
            return ["tcp_flags", value[0], value[1]]
        case "source_mac":
            return ["not", ["has_src_mac"]] if value is None else ["src_mac", value]
    raise Unsupported(f"intent field `{key}`")


def _header_region(fields: Json) -> list[Any]:
    return ["and", *[_field_region(k, fields[k]) for k in _FIELD_KEYS if k in fields]]


def hook_region(chain: str) -> list[Any]:
    """`Intent.hookRegion`: an input interface except in OUTPUT, an output interface except in INPUT."""
    no_input, no_output = ["in_iface", "", False], ["out_iface", "", False]
    return ["and", no_input if chain == "OUTPUT" else ["not", no_input],
            no_output if chain == "INPUT" else ["not", no_output]]  # fmt: skip


def _rule_key(rule: Json) -> str:
    conds = [{"negated": c.get("negated", False), "test": c["test"]} for c in rule["conds"]]
    return json.dumps([conds, rule["target"]], sort_keys=True)


def _rules(ruleset: Json, name: str) -> list[Json]:
    """`Chains.rules`: the rules of the first chain of that name."""
    return next((c["rules"] for c in ruleset["chains"] if c["name"] == name), [])


def _common_prefix(a: list[Json], b: list[Json]) -> int:
    n = 0
    while n < min(len(a), len(b)) and _rule_key(a[n]) == _rule_key(b[n]):
        n += 1
    return n


def probe_version(old: Json, new: Json, chain: str, action: str) -> Json:
    """`Intent.probe`: V2 with one unconditional rule of decision `action` in place of the window of `chain`."""
    chains = []
    for c in new["chains"]:
        rules = c["rules"]
        if c["name"] == chain:
            r1 = _rules(old, c["name"])
            i = _common_prefix(r1, rules)
            j = _common_prefix(r1[i:][::-1], rules[i:][::-1])
            rules = rules[:i] + [{"conds": [], "target": [action]}] + rules[len(rules) - j:]
        chains.append({"name": c["name"], "rules": rules})
    return {**new, "chains": chains}


class Intent:
    """A request `firewall_intent`: its regions, its reference version, as `Cli.firewallIntent` decodes it."""

    def __init__(self, request: Json) -> None:
        self.request, self.main = request, request["main"]
        intent = request["intent"]
        self.allowed = intent.get("state_changes", "kept") == "allowed"
        self.invariants = [self._invariant(i) for i in intent.get("security_invariants", [])]
        self.hook = hook_region(self.main)
        self.delta = intent.get("delta")
        self.changes = intent.get("changes")
        self.reference: Json | None = None
        if self.delta is not None:
            d = self.delta
            lo, hi = d["source_cidr"]
            self.region = ["and", ["src", lo, hi], ["dport", [[d["dst_port"], d["dst_port"]]]], ["proto", d["proto"]]]
            witness_ip = d.get("witness_ip")
            self.witness = ["and", self.hook, *([["src", witness_ip, witness_ip]] if witness_ip is not None else [])]
            if d.get("limit") is not None:
                rule = {"conds": [{"test": ["limit", d["limit"]]}], "target": [d["expected_action"]]}
                self.reference = {"policy": d["over_limit_action"], "depth": 0,
                                  "chains": [{"name": self.main, "rules": [rule]}]}  # fmt: skip
            if d.get("preserve_earlier_rules"):
                old, new = request["old"], request["new"]
                names = list(dict.fromkeys([c["name"] for c in old["chains"]] + [c["name"] for c in new["chains"]]))
                changed = [n for n in names if [*map(_rule_key, _rules(old, n))] != [*map(_rule_key, _rules(new, n))]]
                if len(changed) > 1:
                    raise Unsupported("`preserve_earlier_rules` needs a change in a single chain")
                if changed:
                    if old["policy"] != new["policy"]:
                        raise Unsupported("`preserve_earlier_rules` needs the same policy in both versions")
                    self.reference = probe_version(old, new, changed[0], d["expected_action"])
        else:
            self.change_list = [self._change(c) for c in self.changes]

    @staticmethod
    def _invariant(i: Json) -> tuple[list[Any], str]:
        """`FwInvariant.region` and `mustBe`."""
        parts: list[Any] = [["src", 0, U32 - 1]]
        if i.get("except_source_cidr") is not None:
            parts.append(["not", ["src", *i["except_source_cidr"]]])
        parts += [["dport", [[i["dst_port"], i["dst_port"]]]], ["proto", i["proto"]]]
        return ["and", *parts], i["must_be"]

    @staticmethod
    def _change(c: Json) -> Json:
        region = ["and", _header_region(c), *[["not", _header_region(e)] for e in c.get("except", [])]]
        return {"region": region, "from": c["from"], "to": c["to"], "partial": c.get("partial", False)}

    def overlaps(self) -> list[Any]:
        """`Intent.overlaps`: the packets of two changes that share no decision of V1, or none of V2."""
        parts = []
        cs = self.change_list
        for i, c in enumerate(cs):
            for d in cs[i + 1 :]:
                shared = any(a in d["from"] for a in c["from"]) and any(a in d["to"] for a in c["to"])
                if not shared:
                    parts.append(["and", c["region"], d["region"]])
        return ["or", *parts]

    def outside(self) -> list[Any]:
        """The packets of the hook outside every change."""
        return ["and", self.hook, ["not", ["or", *[c["region"] for c in self.change_list]]]]

    def kept(self) -> list[Any]:
        """`FwIntent.keptRegion`."""
        if self.delta is not None:
            return ["not", self.region] if self.allowed else ["all"]
        return self.outside() if self.allowed else self.hook

    def regions(self) -> list[list[Any]]:
        if self.delta is not None:
            return [self.region, self.witness, *(r for r, _ in self.invariants)]
        return [self.hook, *(c["region"] for c in self.change_list), *(r for r, _ in self.invariants)]


# --- Answers ----------------------------------------------------------------------------------------


class _Search:
    """One solver for the valid packets of a request, and the packets that it finds."""

    def __init__(self, enc: Encoder, valid: Any, timeout_s: float, start: float) -> None:
        self.enc, self.timeout_s, self.start = enc, timeout_s, start
        self.solver = z3.Solver()
        self.solver.add(valid)
        self.timed_out: list[Any] = []

    def find(self, decisions: tuple[Any, Any], states: tuple[Any, Any] | None, *constraints: Any) -> Json | None:
        """A packet of the constraints, with the decisions of `decisions`, and whether `states` differ."""
        remaining = self.timeout_s - (time.perf_counter() - self.start)
        if remaining <= 0:
            self.timed_out.append(True)
            return None
        solver = self.solver
        solver.push()
        solver.set("timeout", max(1, int(remaining * 1000)))
        solver.add(*constraints)
        result = solver.check()
        packet = None
        if result == z3.sat:
            model = solver.model()
            packet = self.enc.packet(model)
            packet["old"] = NAME[model.eval(decisions[0], model_completion=True).as_long()]
            packet["new"] = NAME[model.eval(decisions[1], model_completion=True).as_long()]
            if states is not None:
                differs = Encoder.state_differs(*states)
                packet["state_differs"] = z3.is_true(model.eval(differs, model_completion=True))
        elif result == z3.unknown:
            self.timed_out.append(solver.reason_unknown())
        solver.pop()
        return packet


def smt_answer(request: Json, timeout_s: float = 300.0) -> Json:
    """The answer of the SMT baseline to a request of `diffprove-check`, in the same format."""
    start = time.perf_counter()
    try:
        if reason := unsupported_reason(request):
            return {"status": "unsupported", "reason": reason, "elapsed_ms": 0.0}
        if request["kind"] == "firewall_intent":
            return _intent_answer(request, timeout_s, start)
        main = request["main"]
        enc = Encoder(request)
        (d1, s1), (d2, s2) = enc.full(request["old"], main), enc.full(request["new"], main)
        valid = z3.And(*enc.valid, enc.region(request.get("valid", ["all"])))
    except Unsupported as exc:
        return {"status": "unsupported", "reason": str(exc), "elapsed_ms": (time.perf_counter() - start) * 1000}
    search = _Search(enc, valid, timeout_s, start)
    encode_ms = (time.perf_counter() - start) * 1000
    # `firewall_stateful` compares the decision and the persistent state, unless `compare: decisions`
    full = request["kind"] == "firewall_stateful" and request.get("compare", "full") != "decisions"
    states = (s1, s2) if full else None
    state_differs = Encoder.state_differs(s1, s2)
    differ = z3.Or(d1 != d2, state_differs) if full else d1 != d2

    def find(*constraints: Any) -> Json | None:
        return search.find((d1, d2), states, *constraints)

    answer: Json
    if request["mode"] == "equiv":
        cex = find(differ)
        answer = {"status": "certified"} if cex is None else {"status": "counterexample", "failure": "regression",
                                                               "packet": cex}  # fmt: skip
    else:
        safety = []
        for obligation in request["safety"]:
            allowed = [CODE[a] for a in obligation["allowed"]]
            cex = find(enc.region(obligation["region"]), *[d2 != a for a in allowed])
            safety.append({"holds": cex is None, **({"packet": cex} if cex else {})})
        delta = enc.region(request["delta"])
        effect = find(delta, differ)
        witness = find(delta, enc.region(request.get("witness_region", ["all"])), differ) if effect else None
        regression = find(z3.Not(delta), differ)
        if regression is None and full and not request.get("state_changes", False):
            # `stateRegression`: the persistent state is kept in the delta too
            regression = find(delta, state_differs)
        obligations = {
            "safety": safety,
            "effectiveness": {"holds": witness is not None, **({"packet": witness} if witness else {})},
            "non_regression": {"holds": regression is None, **({"packet": regression} if regression else {})},
        }
        failed = next((o for o in safety if not o["holds"]), None)
        if failed:
            answer = {"status": "counterexample", "failure": "safety", "packet": failed["packet"]}
        elif effect is None:
            answer = {"status": "counterexample", "failure": "ineffective"}
        elif regression:
            answer = {"status": "counterexample", "failure": "regression", "packet": regression}
        elif witness is None:           # the change has an effect in the delta, none in the witness region
            answer = {"status": "counterexample", "failure": "ineffective"}
        else:
            answer = {"status": "certified"}
        answer["obligations"] = obligations
    if search.timed_out:
        return {"status": "unsupported", "reason": f"Z3 gave no answer: {search.timed_out[0]}",
                "elapsed_ms": (time.perf_counter() - start) * 1000}  # fmt: skip
    answer["elapsed_ms"] = (time.perf_counter() - start) * 1000
    answer["encode_ms"] = encode_ms
    return answer


def _intent_answer(request: Json, timeout_s: float, start: float) -> Json:
    """`Cli.answerIntent`: the obligations of the intent, in its order."""
    main, intent = request["main"], Intent(request)
    enc = Encoder(request)
    (d1, s1), (d2, s2) = enc.full(request["old"], main), enc.full(request["new"], main)
    search = _Search(enc, z3.And(*enc.valid), timeout_s, start)
    encode_ms = (time.perf_counter() - start) * 1000
    stateful = request.get("stateful", False)
    states = (s1, s2) if stateful else None
    region = enc.region

    def finding(name: str, ok_if_none: bool, packet: Json | None, **extra: Any) -> Json:
        holds = packet is None if ok_if_none else packet is not None
        return {"name": name, "holds": holds, **extra, **({"packet": packet} if packet else {})}

    def decides(of_v1: bool, where: list[Any], allowed: list[str]) -> Json | None:
        d = d1 if of_v1 else d2
        return search.find((d1, d2), states, region(where), *[d != CODE[a] for a in allowed])

    def differs(where: list[Any]) -> Json | None:
        return search.find((d1, d2), states, region(where), d1 != d2)

    findings: list[Json] = []
    if intent.delta is not None:
        d = intent.delta
        if intent.reference is None:
            findings.append(finding("delta_safety", True, decides(False, intent.region, [d["expected_action"]])))
        else:
            dr, _ = enc.full(intent.reference, main)
            found = search.find((dr, d2), None, region(intent.region), dr != d2)
            findings.append(finding("delta_safety", True, found, **({"reference": True} if found else {})))
        findings += [finding("invariant", True, decides(False, r, [a])) for r, a in intent.invariants]
        findings.append(finding("effectiveness", False, differs(["and", intent.region, intent.witness])))
        findings.append(finding("non_regression", True, differs(["not", intent.region])))
    else:
        hook = intent.hook
        findings.append(finding("overlap", True, decides(False, ["and", hook, intent.overlaps()], [])))
        for c in intent.change_list:
            r = ["and", hook, c["region"]]
            v1, v2 = decides(True, r, c["from"]), decides(False, r, c["to"])
            both = c["from"] + c["to"]
            if not c["partial"]:
                baseline, safety = (v1, c["from"]), (v2, c["to"])
            elif v1 is None or v2 is not None:      # `keepsV1`
                baseline, safety = (v1, c["from"]), (decides(False, r, both), both)
            else:
                baseline, safety = (decides(True, r, both), both), (v2, c["to"])
            findings.append(finding("baseline", True, baseline[0], allowed=baseline[1]))
            findings.append(finding("safety", True, safety[0], allowed=safety[1]))
            findings.append(finding("effectiveness", False, differs(r)))
        findings += [finding("invariant", True, decides(False, ["and", hook, r], [a])) for r, a in intent.invariants]
        findings.append(finding("non_regression", True, differs(intent.outside())))
    if stateful:
        found = search.find((d1, d2), states, region(intent.kept()), Encoder.state_differs(s1, s2))
        findings.append(finding("state", True, found))
    if search.timed_out:
        return {"status": "unsupported", "reason": f"Z3 gave no answer: {search.timed_out[0]}",
                "elapsed_ms": (time.perf_counter() - start) * 1000}  # fmt: skip
    return {"status": "certified" if all(f["holds"] for f in findings) else "counterexample",
            "obligations": findings, "elapsed_ms": (time.perf_counter() - start) * 1000, "encode_ms": encode_ms}


# --- Comparison with diffprove-check --------------------------------------------------------------


def _replay(request: Json, packet: Json, old: str, new: str, reference: bool = False, state: bool | None = None) -> str:
    """
    '' when the concrete evaluation gives the decisions claimed for `packet` (with `reference`, `old` is
    that of the reference version of the intent) and, if `state` is given, whether the persistent states
    differ; else what differs.
    """
    try:
        first = Intent(request).reference if reference else request["old"]
        (d1, s1), (d2, s2) = (concrete_eval_full(v, request["main"], packet) for v in (first, request["new"]))
    except Unsupported as exc:
        return f"not replayed ({exc})"
    if (d1, d2) != (old, new):
        return f"claimed {old}/{new}, concrete evaluation gives {d1}/{d2}"
    if state is not None and (s1 != s2) != state:
        return f"claimed that the persistent state {'differs' if state else 'is kept'}, concrete evaluation: {s1} / {s2}"
    return ""


def _examples(answer: Json) -> Iterator[Json]:
    """The packets of an answer, each with the decisions and the claims that it shows."""
    entries = [answer] if "packet" in answer else []
    obligations = answer.get("obligations") or {}
    for entry in obligations if isinstance(obligations, list) else obligations.values():
        entries += [e for e in (entry if isinstance(entry, list) else [entry]) if "packet" in e]
    for e in entries:
        yield e["packet"] | {"old": e.get("old", e["packet"].get("old")), "new": e.get("new", e["packet"].get("new")),
                             "reference": e.get("reference", False),
                             "differs": bool(e["state_differs"]) if "state_differs" in e
                             else e["packet"].get("state_differs")}  # fmt: skip


def _verdict(answer: Json) -> str:
    if answer["status"] in ("certified", "unsupported", "error") or "failure" not in answer:
        return answer["status"]
    return f"{answer['status']}:{answer['failure']}"


def _holds(answer: Json) -> Any:
    o = answer.get("obligations")
    if not o:
        return None
    if isinstance(o, list):         # an intent
        return [(x["name"], x["holds"]) for x in o]
    return ([x["holds"] for x in o["safety"]], o["effectiveness"]["holds"], o["non_regression"]["holds"])


def compare(request: Json, checker: Json, smt: Json) -> Json:
    """The verdicts of both sides, whether they agree, and the replay of every example."""
    row: Json = {
        "checker": _verdict(checker), "smt": _verdict(smt),
        "checker_ms": checker.get("elapsed_ms"), "smt_ms": smt.get("elapsed_ms"), "smt_encode_ms": smt.get("encode_ms"),
    }  # fmt: skip
    for side, answer in (("checker", checker), ("smt", smt)):
        if answer["status"] in ("unsupported", "error"):
            row[f"{side}_reason"] = answer.get("reason", "")
    both = checker["status"] not in ("unsupported", "error") and smt["status"] not in ("unsupported", "error")
    row["both_supported"] = both
    row["agree"] = both and row["checker"] == row["smt"] and _holds(checker) == _holds(smt)
    problems = []
    for side, answer in (("checker", checker), ("smt", smt)):
        for raw in _examples(answer):
            packet = checker_packet(raw, set_flags(request)) if side == "checker" else raw
            if problem := _replay(request, packet, raw["old"], raw["new"], raw["reference"], raw["differs"]):
                problems.append(f"{side}: {problem}")
    row["replay_problems"] = problems
    if "packet" in smt:
        row["smt_example"] = _short_packet(smt["packet"])
    if "packet" in checker:
        row["checker_example"] = _short_packet(checker_packet(checker["packet"], set_flags(request)) | {"old": checker.get("old"),
                                                                                     "new": checker.get("new")})
    return row


def _ip(n: int) -> str:
    return ".".join(str(n >> s & 255) for s in (24, 16, 8, 0))


def _short_packet(p: Json) -> str:
    text = (f"{_ip(p['src_ip'])}:{p['src_port']} -> {_ip(p['dst_ip'])}:{p['dst_port']} proto {p['proto']}"
            f" in={p['in_iface']!r} out={p['out_iface']!r} {p['conn_state']}")
    if p.get("tcp_flags"):
        text += f" flags={p['tcp_flags']}"
    return text + f": {p.get('old')} -> {p.get('new')}"


class Spy:
    """Replaces `symbolic.run_checker`: each request goes to the checker, then to Z3, and is compared."""

    def __init__(self, label: str = "", smt_timeout_s: float = 300.0) -> None:
        from lean_diff_proof import symbolic

        self.symbolic, self.real = symbolic, symbolic.run_checker
        self.rows: list[Json] = []
        self.label, self.smt_timeout_s = label, smt_timeout_s
        self.seen: set[str] = set()
        self.lock = threading.Lock()            # Z3 is called from one thread at a time

    def __call__(self, request: Json, timeout_s: float | None = None, **options: Any) -> Json:
        start = time.perf_counter()
        answer = self.real(request, timeout_s, **options)
        wall = (time.perf_counter() - start) * 1000
        if not request.get("kind", "").startswith("firewall"):
            return answer
        with self.lock:
            self._compare(request, answer, wall)
        return answer

    def _compare(self, request: Json, answer: Json, wall: float) -> None:
        # The client may hold the text of a ruleset (`symbolic.JsonText`) in place of its value; the
        # names that it gives the rulesets in a live checker (`define`) stay inside `symbolic._Server`
        request = {k: v.value() if isinstance(v, self.symbolic.JsonText) else v for k, v in request.items()}
        # The callers ask again with the stateful kind: that request is the one compared
        stateless = request["kind"] == "firewall" or (request["kind"] == "firewall_intent" and not request.get("stateful"))
        if stateless and "outside the stateless fragment" in answer.get("reason", ""):
            return
        text = json.dumps(request, sort_keys=True)
        # The same request about the same rulesets is compared once
        if text not in self.seen and "old" in request:
            self.seen.add(text)
            smt = smt_answer(request, self.smt_timeout_s)
            row = compare(request, answer, smt)
            row.update(label=self.label, kind=request["kind"], mode=request.get("mode", "intent"), checker_wall_ms=wall,
                       rules=sum(len(c["rules"]) for v in ("old", "new") for c in request[v]["chains"]))  # fmt: skip
            self.rows.append(row)

    @contextlib.contextmanager
    def installed(self) -> Iterator[Spy]:
        self.symbolic.run_checker = self
        try:
            yield self
        finally:
            self.symbolic.run_checker = self.real


# --- Fixtures of test_symbolic_cli ----------------------------------------------------------------


def fixture_classes() -> list[type]:
    import test_firewall_chains
    import test_firewall_model
    import test_firewall_stateful

    return [
        test_firewall_model.TestEvolutions, test_firewall_stateful.TestLimitEvolutions,
        test_firewall_stateful.TestStateEvolutions, test_firewall_chains.TestChainEvolutions,
        test_firewall_chains.TestEarlierRules, test_firewall_chains.TestChainScale,
    ]  # fmt: skip


def run_fixtures(limit: int | None = None) -> list[Json]:
    """Every request that the firewall fixtures of `TestAgainstProofEngine` send to the checker."""
    import test_symbolic_cli

    from lean_diff_proof import symbolic

    rows: list[Json] = []
    for case_class in fixture_classes():
        for name in unittest.TestLoader().getTestCaseNames(case_class):
            if limit is not None and len(rows) >= limit:
                return rows
            spy = Spy(f"{case_class.__name__}.{name}")

            def check(files: Any, rejected: set[str], spy: Spy = spy) -> None:
                first = len(spy.rows)
                with spy.installed():
                    symbolic.check(symbolic.load("firewall", *files))
                # The verdict that the fixture states, that of the proof engine
                for row in spy.rows[first:]:
                    row["fixture_rejects"] = sorted(rejected)

            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                test_symbolic_cli.recorder(case_class, check)(name).run()
            rows += spy.rows
    return rows


# --- Real pairs -----------------------------------------------------------------------------------

CORPUS_PAIRS = [
    ("configs_medium-sized-company/iptables-save.iptables_mainfw_30.01.2016",
     "configs_medium-sized-company/iptables-save.iptables_mainfw_31.01.2016"),
    *[(f"configs_chair_for_Network_Architectures_and_Services/iptables-save-{a}",
       f"configs_chair_for_Network_Architectures_and_Services/iptables-save-{b}")
      for a, b in [("2015-05-13_10-53-20", "2015-05-15_14-14-46"), ("2015-05-15_14-14-46", "2015-09-03_15-56-50"),
                   ("2015-09-03_15-56-50", "2016-03-16_13-53-28"), ("2016-03-16_13-53-28", "2016-06-27_16-29-01")]],
]  # fmt: skip


def corpus_dir() -> Path:
    from corpus import CORPUS

    return CORPUS


def equiv_request(v1: Path, v2: Path, chain: str) -> tuple[Json, str]:
    """The `equiv` request about two files, and a note on the rules that the frontend skipped."""
    from lean_diff_proof.frontends import firewall

    note = ""
    try:
        irs = [firewall.parse_iptables(p, chain=chain) for p in (v1, v2)]
    except firewall.UnsupportedFirewallRuleError as exc:
        irs = [firewall.parse_iptables(p, allow_skip=True, chain=chain) for p in (v1, v2)]
        skipped = sum(len(ir.skipped_rules) for ir in irs)
        note = f"strict parse fails ({str(exc)[:70]}...); {skipped} rules skipped by both sides"
    ids = firewall.environment_table(*irs)
    depth = max(ir.depth for ir in irs)
    request = {"kind": "firewall", "mode": "equiv", "main": chain,
               "old": firewall.ruleset_to_json(irs[0], depth, ids), "new": firewall.ruleset_to_json(irs[1], depth, ids)}  # fmt: skip
    return request, note


def checker_answer(request: Json, timeout_s: float) -> tuple[Json, float]:
    """The first supported kind, as `symbolic.check` does."""
    from lean_diff_proof import symbolic

    start = time.perf_counter()
    answer: Json = {}
    for kind in ("firewall", "firewall_stateful"):
        request["kind"] = kind
        answer = symbolic.run_checker(request, timeout_s)
        if answer["status"] != "unsupported" or "no answer" in answer.get("reason", ""):
            break
    return answer, (time.perf_counter() - start) * 1000


def run_real(timeout_s: float = 300.0, infer: bool = True) -> list[Json]:
    from lean_diff_proof import cli, symbolic

    base = corpus_dir()
    rows = []
    for a, b in CORPUS_PAIRS:
        v1, v2 = base / a, base / b
        if not (v1.is_file() and v2.is_file()):
            print(f"missing: {a} or {b}", file=sys.stderr)
            continue
        for chain in ("INPUT", "FORWARD"):
            label = f"{Path(a).name} -> {Path(b).name} {chain}"
            print(f"== {label}", file=sys.stderr, flush=True)
            try:
                request, note = equiv_request(v1, v2, chain)
            except Exception as exc:  # noqa: BLE001
                rows.append({"label": label, "mode": "equiv", "error": f"frontend: {exc}"})
                continue
            answer, wall = checker_answer(request, timeout_s)
            smt = _in_child(request, timeout_s)
            row = compare(request, answer, smt)
            row.update(label=label, mode="equiv", kind=request["kind"], note=note, checker_wall_ms=wall,
                       rules=sum(len(c["rules"]) for v in ("old", "new") for c in request[v]["chains"]))  # fmt: skip
            rows.append(row)
            print(json.dumps(row), file=sys.stderr, flush=True)
            if not infer or note or row["checker"] == "certified":
                continue
            # The intent that `infer` proposes, then the requests of its verification
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / "intent.yaml"
                with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                    code = cli.main(["infer", "firewall", "--chain", chain, "--time-limit", str(timeout_s),
                                     str(v1), str(v2), "-o", str(out)])  # fmt: skip
                if code != 0 or not out.is_file():
                    rows.append({"label": label, "mode": "evolution", "error": f"infer gave no intent (exit {code})"})
                    continue
                spy = Spy(label, timeout_s)
                with spy.installed():
                    symbolic.check(symbolic.load("firewall", v1, v2, out))
                for r in spy.rows:
                    r["rules"] = row["rules"]
                    print(json.dumps(r), file=sys.stderr, flush=True)
                rows += spy.rows
    return rows


def _child(request: Json, timeout_s: float, queue: Any) -> None:
    queue.put(smt_answer(request, timeout_s))


def _in_child(request: Json, timeout_s: float) -> Json:
    """`smt_answer` in a child process, stopped after `timeout_s` with the encoding included."""
    ctx = multiprocessing.get_context("fork")
    queue = ctx.Queue()
    start = time.perf_counter()
    proc = ctx.Process(target=_child, args=(request, timeout_s, queue))
    proc.start()
    try:
        answer = queue.get(timeout=timeout_s + 5)
    except Exception:  # noqa: BLE001
        answer = {"status": "unsupported", "reason": f"no answer in {timeout_s:g} s"}
    proc.kill()
    proc.join()
    answer["wall_ms"] = (time.perf_counter() - start) * 1000
    answer.setdefault("elapsed_ms", answer["wall_ms"])
    return answer


# --- Scaling on random rulesets -------------------------------------------------------------------


def random_rule(rng: random.Random, targets: list[list[Any]]) -> Json:
    conds = []
    if rng.random() < 0.8:
        bits = rng.choice([8, 16, 24, 32])
        net = rng.choice([10, 172, 192]) << 24 | rng.getrandbits(24)
        lo = net >> (32 - bits) << (32 - bits)
        conds.append(["src" if rng.random() < 0.6 else "dst", lo, lo + 2 ** (32 - bits) - 1])
    if rng.random() < 0.7:
        conds.append(["proto", rng.choice([6, 17])])
        if rng.random() < 0.8:
            port = rng.choice([22, 25, 53, 80, 443, 3306, 8080, rng.randrange(1024, 65536)])
            conds.append(["dport", [[port, port + rng.choice([0, 0, 0, 10])]]])
    if rng.random() < 0.3:
        conds.append(["in_iface", rng.choice(["eth0", "eth1", "wg0"]), False])
    if rng.random() < 0.2:
        conds.append(["state", rng.sample(["new", "established", "related", "invalid"], rng.randint(1, 2))])
    return {"conds": [{"test": c} for c in conds], "target": rng.choice(targets)}


def random_pair(size: int, seed: int, chains: int, change: bool) -> Json:
    """
    An `equiv` request: V1 has `size` rules, in INPUT or, with `chains`, spread over user chains that
    INPUT calls; V2 adds one rule. With `change`, the added rule, first in its chain, matches TCP port 4444
    from one new source, and gives a decision that V1 does not give, so that some decisions change (a jump of INPUT may skip the chain for some
    packets, not for all); otherwise it repeats, in the middle, the rule that follows it, so that no
    decision changes.
    """
    rng = random.Random(seed)
    verdicts = [["accept"], ["drop"], ["reject"]]
    if chains:
        per = size // chains
        names = [f"c{i}" for i in range(chains)]
        bodies = [[random_rule(rng, [*verdicts, ["return"]]) for _ in range(per)] for _ in names]
        main = [{"conds": [{"test": ["proto", rng.choice([6, 17])]}] * (i % 2), "target": ["jump", n]}
                for i, n in enumerate(names)]  # fmt: skip
        old = {"policy": "drop", "depth": 1, "chains": [{"name": "INPUT", "rules": main},
                                                        *({"name": n, "rules": b} for n, b in zip(names, bodies))]}  # fmt: skip
    else:
        rules = [random_rule(rng, verdicts) for _ in range(size)]
        old = {"policy": "drop", "depth": 0, "chains": [{"name": "INPUT", "rules": rules}]}
    new = json.loads(json.dumps(old))
    where = new["chains"][1 + chains // 2 if chains else 0]["rules"]
    position = 0 if change else len(where) // 2
    if change:
        address = rng.getrandbits(32)
        # A decision that V1 does not give to one packet of the rule
        probe = {"src_ip": address, "dst_ip": 0, "src_port": 0, "dst_port": 4444, "proto": 6, "in_iface": "",
                 "out_iface": "", "conn_state": "new", "tcp_flags": 0, "icmp_type": 0, "icmp_code": 0,
                 "src_mac": None, "mark": 0, "connmark": 0, "attributes": {}}  # fmt: skip
        before = concrete_eval(old, "INPUT", probe)
        added = {"conds": [{"test": ["src", address, address]}, {"test": ["proto", 6]}, {"test": ["dport", [[4444, 4444]]]}],
                 "target": ["accept" if before != "accept" else "reject"]}  # fmt: skip
    else:
        added = json.loads(json.dumps(where[position]))
    where.insert(position, added)
    return {"kind": "firewall", "mode": "equiv", "main": "INPUT", "old": old, "new": new}


def run_scale(sizes: list[int], timeout_s: float = 300.0) -> list[Json]:
    rows = []
    for size in sizes:
        for chains in (0, 10):
            for change in (False, True):
                request = random_pair(size, seed=size * 7 + chains + change, chains=chains, change=change)
                label = f"{size} rules, {'flat' if not chains else f'{chains} user chains'}, " + \
                    ("new rule that changes decisions" if change else "duplicated rule")
                print(f"== {label}", file=sys.stderr, flush=True)
                answer, wall = checker_answer(request, timeout_s)
                smt = _in_child(request, timeout_s)
                row = compare(request, answer, smt)
                row.update(label=label, size=size, chains=chains, change=change, checker_wall_ms=wall,
                           smt_wall_ms=smt.get("wall_ms"), smt_encode_ms=smt.get("encode_ms"))  # fmt: skip
                rows.append(row)
                print(json.dumps(row), file=sys.stderr, flush=True)
    return rows


def random_test(rng: random.Random, stateful: bool) -> list[Any]:
    """A test over few classes of values, so that random rulesets interact."""
    choices: list[Callable[[], list[Any]]] = [
        lambda: ["src", *sorted(rng.sample([0, 5, 9, 10, 20, U32 - 1], 2))],
        lambda: ["dst", 0, rng.choice([0, 7, U32 - 1])],
        lambda: ["proto", rng.choice([1, 6, 17])],
        lambda: ["dport", [[22, 22], [80, 443]][: rng.randint(1, 2)]],
        lambda: ["ports", [[rng.choice([22, 53]), 53]]],
        lambda: ["in_iface", rng.choice(["eth0", "eth1", "lo"]), False],
        lambda: ["state", rng.sample(STATES[:4], rng.randint(1, 2))],
        lambda: ["tcp_flags", 18, rng.choice([2, 16, 18])],
        lambda: ["icmp", 8, rng.choice([None, 0])],
        lambda: ["has_src_mac"],
    ]
    if stateful:
        choices += [
            lambda: ["mark", rng.choice([1, 3, 255]), rng.choice([0, 1, 3])],
            lambda: ["connmark", rng.choice([1, 2]), rng.choice([0, 2])],
            lambda: ["limit", rng.choice([0, 1])],
            lambda: ["recent", rng.choice(["check", "set", "update", "remove"]), 0, False, U32 - 1,
                     rng.choice([None, 60, 600]), rng.randint(1, 3), rng.random() < 0.3],
        ]  # fmt: skip
    return rng.choice(choices)()


def random_request(rng: random.Random, stateful: bool = True) -> Json:
    """A small evolution request with user chains, marks, buckets and a `recent` list."""

    def ruleset() -> Json:
        names = ["INPUT", "a", "b"]
        chains = []
        for i, name in enumerate(names):
            rules = []
            for _ in range(rng.randint(0, 5)):
                conds = [{"test": random_test(rng, stateful), "negated": rng.random() < 0.2}
                         for _ in range(rng.randint(0, 2))]  # fmt: skip
                targets = [["accept"], ["drop"], ["reject"], ["continue"], *([["return"]] if i else [])]
                targets += [[kind, callee] for callee in names[i + 1:] for kind in ("jump", "goto")]
                if stateful:
                    targets += [["update", u] for u in (["mark", 0, rng.choice([1, 3])], ["connmark", 1, 2],
                                                        ["save_mark", 0, 3], ["restore_mark", 0, 255])]  # fmt: skip
                rules.append({"conds": conds, "target": rng.choice(targets)})
            chains.append({"name": name, "rules": rules})
        return {"policy": rng.choice(ACTIONS), "depth": 2, "chains": chains}

    old = ruleset()
    new = json.loads(json.dumps(old)) if rng.random() < 0.5 else ruleset()
    if new == old:      # a small edit
        rules = new["chains"][rng.randrange(3)]["rules"]
        rules.insert(rng.randint(0, len(rules)), {"conds": [{"test": random_test(rng, False)}],
                                                  "target": [rng.choice(ACTIONS)]})  # fmt: skip
    region = lambda: ["and", random_test(rng, False), *([["not", random_test(rng, False)]] * rng.randint(0, 1))]  # noqa: E731
    return {
        "kind": "firewall_stateful", "mode": "evolution", "main": "INPUT", "old": old, "new": new,
        "delta": rng.choice([["all"], ["none"], region()]), "witness_region": rng.choice([["all"], region()]),
        "safety": [{"region": region(), "allowed": rng.sample(ACTIONS, rng.randint(1, 2))}],
    }  # fmt: skip


# Two ip sets for the extended requests: `src` for the first, `dst,src` (address, then port) for the second
_SET_FLAGS = {0: [True], 1: [False, True]}


def _with_sets(rng: random.Random, ruleset: Json) -> None:
    """Some `set` tests and SET targets, in place."""
    for chain in ruleset["chains"]:
        for rule in chain["rules"]:
            if rng.random() < 0.25:
                n = rng.choice(sorted(_SET_FLAGS))
                rule["conds"].append({"test": ["in_set", n, _SET_FLAGS[n]], "negated": rng.random() < 0.2})
            if rng.random() < 0.2:
                n = rng.choice(sorted(_SET_FLAGS))
                rule["target"] = ["update", ["set_member", n, _SET_FLAGS[n], rng.random() < 0.6]]


def _random_fields(rng: random.Random) -> Json:
    """Some fields of a change, among the values of `random_test`."""
    choices = {
        "source_cidr": lambda: [sorted(rng.sample([0, 5, 9, 10, 20], 2))],
        "proto": lambda: rng.choice([6, 17]),
        "dst_port": lambda: [[22, 22], [80, 443]][: rng.randint(1, 2)],
        "in_interface": lambda: rng.choice(["eth0", "eth1"]),
        "state": lambda: rng.sample(STATES[:4], rng.randint(1, 2)),
    }
    return {key: choices[key]() for key in rng.sample(sorted(choices), rng.randint(1, 3))}


def random_intent_request(rng: random.Random) -> Json:
    """A request `firewall_intent` about two random rulesets: a `delta` or some `changes`."""
    base = random_request(rng, stateful=True)
    _with_sets(rng, base["new"])
    intent: Json = {"state_changes": rng.choice(["allowed", "kept"])}
    if rng.random() < 0.4:
        intent["security_invariants"] = [{"dst_port": rng.choice([22, 80]), "proto": 6, "must_be": rng.choice(ACTIONS),
                                          "except_source_cidr": rng.choice([None, [0, 9]])}]  # fmt: skip
    if rng.random() < 0.5:
        lo = rng.choice([0, 5, 10])
        delta: Json = {"source_cidr": [lo, lo + rng.choice([0, 10, U32 - 1 - lo])], "dst_port": rng.choice([22, 80]),
                       "proto": rng.choice([6, 17]), "expected_action": rng.choice(ACTIONS)}  # fmt: skip
        if rng.random() < 0.3:
            delta["witness_ip"] = lo
        if rng.random() < 0.2:
            delta |= {"limit": rng.choice([0, 1]), "over_limit_action": rng.choice(ACTIONS)}
        elif rng.random() < 0.3:
            # A change in one chain, with the same policy, as `preserve_earlier_rules` requires
            delta["preserve_earlier_rules"] = True
            base["new"] = json.loads(json.dumps(base["old"]))
            rules = rng.choice(base["new"]["chains"])["rules"]
            rules.insert(rng.randint(0, len(rules)), {"conds": [{"test": random_test(rng, False)}],
                                                      "target": [rng.choice(ACTIONS)]})  # fmt: skip
        intent["delta"] = delta
    else:
        changes = []
        for _ in range(rng.randint(1, 2)):
            change = _random_fields(rng) | {"from": rng.sample(ACTIONS, rng.randint(1, 2)),
                                            "to": rng.sample(ACTIONS, rng.randint(1, 2))}  # fmt: skip
            if rng.random() < 0.2:
                change["except"] = [_random_fields(rng)]
            if rng.random() < 0.2:
                change["partial"] = True
            changes.append(change)
        intent["changes"] = changes
    return {"kind": "firewall_intent", "stateful": True, "main": "INPUT", "old": base["old"], "new": base["new"],
            "intent": intent}  # fmt: skip


def extended_request(rng: random.Random, number: int) -> Json:
    """The requests of `random --extended`: ip sets, `compare: decisions`, `state_changes`, intents."""
    if number % 3 == 2:
        return random_intent_request(rng)
    request = random_request(rng, stateful=True)
    for version in ("old", "new"):
        _with_sets(rng, request[version])
    if number % 3 == 0:
        return {k: request[k] for k in ("kind", "mode", "main", "old", "new")} | {"mode": "equiv"}
    if rng.random() < 0.25:
        request["compare"] = "decisions"
    if rng.random() < 0.3:
        request["state_changes"] = True
    return request


def run_random(count: int, seed: int = 1, extended: bool = False) -> list[Json]:
    from lean_diff_proof import symbolic

    rng = random.Random(seed)
    rows = []
    for number in range(count):
        if extended:
            request = extended_request(rng, number)
        else:
            request = random_request(rng, stateful=number % 4 != 0)
            if number % 3 == 0:
                request = {k: request[k] for k in ("kind", "mode", "main", "old", "new")} | {"mode": "equiv"}
        try:
            checker = symbolic.run_checker(request, 60)
        except symbolic.SymbolicEngineError as exc:       # a malformed request, such as a misplaced
            checker = {"status": "error", "reason": str(exc)}      # `preserve_earlier_rules`
        row = compare(request, checker, smt_answer(request, 60))
        row.update(label=f"random {seed}/{number}", kind=request["kind"], mode=request.get("mode", "intent"))
        if not row["agree"] or row["replay_problems"]:
            row["request"] = request
        rows.append(row)
    return rows


# --- Report ---------------------------------------------------------------------------------------


def _ms(x: Any) -> str:
    return "-" if x is None else f"{x / 1000:.2f} s" if x >= 1000 else f"{x:.0f} ms"


def summary(rows: list[Json]) -> str:
    counts = Counter()
    lines = []
    for r in rows:
        if "error" in r:
            counts["errors"] += 1
            continue
        counts["requests"] += 1
        counts["both supported" if r["both_supported"] else "not both supported"] += 1
        if r["both_supported"]:
            counts["agree" if r["agree"] else "DISAGREE"] += 1
        if r["replay_problems"]:
            counts["replay problems"] += 1
        if not r["agree"] or r["replay_problems"]:
            lines.append(json.dumps(r))
    return json.dumps(dict(counts)) + "\n" + "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("what", choices=["fixtures", "random", "real", "scale"])
    parser.add_argument("--count", type=int, default=500, help="random: number of requests")
    parser.add_argument("--seed", type=int, default=1, help="random: the seed")
    parser.add_argument("--extended", action="store_true",
                        help="random: with ip sets, `compare: decisions`, `state_changes` and intents")
    parser.add_argument("--timeout", type=float, default=300.0, help="seconds for each request and each side")
    parser.add_argument("--sizes", default="100,500,1000,5000")
    parser.add_argument("--no-infer", action="store_true", help="real pairs: only the `equiv` requests")
    parser.add_argument("--json", type=Path, help="write the rows to this file")
    args = parser.parse_args(argv)
    if z3 is None:
        print("skipped: the z3 module is not installed (pip install z3-solver)")
        return 0
    if args.what == "fixtures":
        rows = run_fixtures()
    elif args.what == "random":
        rows = run_random(args.count, args.seed, args.extended)
    elif args.what == "real":
        rows = run_real(args.timeout, infer=not args.no_infer)
    else:
        rows = run_scale([int(s) for s in args.sizes.split(",")], args.timeout)
    if args.json:
        args.json.write_text(json.dumps(rows, indent=1), encoding="utf-8")
    print(summary(rows))
    return 0


@unittest.skipIf(z3 is None, "the z3 module is not installed")
class TestSmtBaseline(unittest.TestCase):
    """The SMT baseline agrees with the checker on the first fixtures and on small random pairs."""

    def test_fixtures(self) -> None:
        rows = run_fixtures(limit=20)
        self.assertGreater(len(rows), 10)
        for row in rows:
            self.assertEqual(row["replay_problems"], [], row)
            if row["both_supported"]:
                self.assertTrue(row["agree"], row)

    def test_random_state_and_intents(self) -> None:
        """Decisions and persistent state, ip sets, `compare: decisions`, `state_changes` and intents."""
        rows = run_random(45, seed=3, extended=True)
        self.assertEqual({row["kind"] for row in rows}, {"firewall_stateful", "firewall_intent"})
        for row in rows:
            self.assertEqual(row["replay_problems"], [], row)
            self.assertTrue(row["agree"], row)

    def test_random_pairs(self) -> None:
        from lean_diff_proof import symbolic

        for seed in range(6):
            request = random_pair(30, seed, chains=3 * (seed % 2), change=seed % 3 != 0)
            row = compare(request, symbolic.run_checker(request, 60), smt_answer(request, 60))
            self.assertTrue(row["agree"], row)
            self.assertEqual(row["replay_problems"], [], row)


if __name__ == "__main__":
    sys.exit(main())

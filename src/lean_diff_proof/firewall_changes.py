"""
Firewall intents with several changes: schema, verification and inference (`docs/firewall-intent.md`).

A change is a set of packet headers, less its exceptions, with the decision of V1 and the one of V2.
`ChangesProblem` verifies a list of them with the verified checker `diffprove-check`: V1 decides `from`
and V2 decides `to` in the region of each change, and nothing changes outside their union. The intent is
sent as the request `firewall_intent`, with its values resolved to numbers (`intent_json`); the claims
and their translation to searches are in Lean (`Intent.lean`, `Cli.firewallIntent_complete`). Each
example of the checker is evaluated again with the reference evaluator, as in `symbolic.py`.

`infer_intent` proposes such a list from two rulesets. Nothing in the inference is trusted: it asks the
checker for a packet that changes outside the regions found so far, generalises it, and goes on until
there is none. The result is returned only if `ChangesProblem` certifies it.

The packets that count are those that the hook of the analysed chain can see: an input interface in
INPUT and FORWARD, an output interface in FORWARD and OUTPUT, and no other one.
"""

from __future__ import annotations

import collections
import contextlib
import copy
import hashlib
import ipaddress
import itertools
import json
import os
import re
import threading
import time
from collections.abc import Callable, Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any

import yaml

from lean_diff_proof import symbolic
from lean_diff_proof.frontends import firewall
from lean_diff_proof.frontends.firewall import ACTIONS, MAX_IP, MAX_PORT, STATES, Condition, FirewallIR, FwRule, Packet
from lean_diff_proof.runner import TIMEOUT_ENV_VAR, ObligationResult

BASELINE = "Stage 0 (Baseline)"
DEFAULT_MAX_CHANGES = 40
DEFAULT_TIME_LIMIT_S = 600.0        # for the inference
_LANES = max(2, min(6, os.cpu_count() or 2))     # checkers that search at the same time, with large rulesets
_MAX_EXCEPTIONS = 120               # for one change, in the inference
_SUMMARISED_RULES = 8               # rules of the other version for which one change of a whole chain may stand
_MAX_RULE_EXCEPTIONS = 40           # for a change that stands for all the packets that one chain decides
_MAX_QUESTIONS = 2000               # to the checker, for the exceptions of one change, before a wider claim is tried
_MAX_QUESTIONS_MANY = 400           # the same, when many rules may decide in the region
_MAX_QUERIES_MANY = 4000           # and the regions that these questions may be about: one question has several
_MAX_NESTED_EXCEPTIONS = 3          # exceptions found while another one is being described
_SHARED_QUERIES = 24                # in one question, from which several checkers answer, with large rulesets
_KEPT_PACKETS = 100_000             # whose decisions are kept, for the next time they are asked
_KEPT_LANES = 8                     # pairs of rulesets whose parts keep their checker, see `Evolution._lane`
_SPLIT_RULES = 500                  # rules in V1 and V2 from which the search for a change is made for each interface
_LISTED_VALUES = 6                  # values of a field shown on one line
_LISTED_RULES = 3                  # rules named for each version in the comment of a change

# Key of the intent -> kind of `Condition`
FIELDS = {
    "source_cidr": "src", "destination_cidr": "dst", "proto": "proto", "dst_port": "dport", "src_port": "sport",
    "in_interface": "in_iface", "out_interface": "out_iface", "state": "state", "icmp_type": "icmp",
    "tcp_flags": "tcp_flags", "source_mac": "src_mac",
}  # fmt: skip
NO_MAC = -1                         # the value of `source_mac` for a packet without source MAC address
_OTHER_KEYS = ("from", "to", "except", "partial")
_INTENT_KEYS = ("chain", "changes", "security_invariants", "state_changes")

# A value for each tested field; the others may be anything. The values are those of `Condition`: ranges
# of addresses or ports, a number, a name, states, (type, code or None), (mask, value) of the TCP flags,
# and a MAC address or `NO_MAC`.
Header = dict[str, Any]
Allowed = tuple[str, ...]


# --- Headers ----------------------------------------------------------------------------------


def _leaf(name: str, value: Any) -> symbolic.Region:
    match FIELDS[name]:
        case "src" | "dst" as kind:
            leaves = [[kind, lo, hi] for lo, hi in value]
            return leaves[0] if len(leaves) == 1 else ["or", *leaves]
        case "icmp":
            return ["icmp", *value]
        case "in_iface" | "out_iface" as kind:
            return [kind, value, False]
        case "tcp_flags":
            return ["tcp_flags", *value]
        case "src_mac":
            return ["not", ["has_src_mac"]] if value == NO_MAC else ["src_mac", value]
        case kind:
            return [kind, value]


def header_region(header: Header) -> symbolic.Region:
    """The region, as the checker reads it."""
    return ["and", *(_leaf(name, value) for name, value in header.items())]


def _outside(headers: Iterable[Header]) -> list[symbolic.Region]:
    return [["not", header_region(header)] for header in headers]


def _in_order(header: Header) -> Header:
    return {name: header[name] for name in FIELDS if name in header}


def _union(*ranges: firewall.Ranges) -> firewall.Ranges:
    """The same ports or addresses, in order, with adjacent ranges joined."""
    out: list[tuple[int, int]] = []
    for lo, hi in sorted(itertools.chain(*ranges)):
        if out and lo <= out[-1][1] + 1:
            out[-1] = (out[-1][0], max(hi, out[-1][1]))
        else:
            out.append((lo, hi))
    return tuple(out)


def _meet(name: str, a: Any, b: Any) -> Any:
    """The values in both tests of a field, or None if there is none."""
    match FIELDS[name]:
        case "src" | "dst" | "dport" | "sport":
            common = ((max(r[0], s[0]), min(r[1], s[1])) for r in a for s in b)
            return _union(tuple(r for r in common if r[0] <= r[1])) or None
        case "state":
            return tuple(state for state in a if state in b) or None
        case "icmp":
            if a[0] != b[0] or (a[1] != b[1] and None not in (a[1], b[1])):
                return None
            return a if b[1] is None else b
        case "tcp_flags":
            # The flags that both tests look at have the same value
            return None if (a[1] ^ b[1]) & a[0] & b[0] else (a[0] | b[0], a[1] | b[1])
    return a if a == b else None


def intersection(a: Header, b: Header) -> Header | None:
    """The packets of both headers, or None if there is none."""
    out = dict(a)
    for name, value in b.items():
        out[name] = value if name not in a else _meet(name, a[name], value)
        if out[name] is None:
            return None
    return _in_order(out)


def _join(name: str, a: Any, b: Any) -> Any:
    """A test for exactly the values of `a` and `b`, or None if a field cannot hold one."""
    match FIELDS[name]:
        case "src" | "dst" | "dport" | "sport":
            return _union(a, b)
        case "state":
            return tuple(state for state in STATES if state in (*a, *b))
    return None


def merge_headers(a: Header, b: Header) -> Header | None:
    """A header for exactly the packets of `a` and `b`, or None if there is no simple one."""
    common = intersection(a, b)
    if common == _in_order(b):
        return a
    if common == _in_order(a):
        return b
    different = [name for name in FIELDS if a.get(name) != b.get(name)]
    if len(different) != 1 or different[0] not in a or different[0] not in b:
        return None
    name = different[0]
    joined = _join(name, a[name], b[name])
    return None if joined is None else _in_order({**a, name: joined})


def _merge_all(items: list[Any], merge: Callable[[Any, Any], Any]) -> list[Any]:
    """Merge the items two by two, until no two of them can be merged."""
    out: list[Any] = []
    queue = list(items)
    while queue:
        item = queue.pop(0)
        for index, other in enumerate(out):
            merged = merge(other, item)
            if merged is not None:
                del out[index]
                queue.insert(0, merged)
                break
        else:
            out.append(item)
    return out


# --- Changes ----------------------------------------------------------------------------------


@dataclass(frozen=True)
class Change:
    header: Header
    before: str                     # the decision of V1
    after: str                      # the decision of V2
    exceptions: tuple[Header, ...] = ()
    partial: bool = False           # some packets may keep their decision
    witnesses: tuple[Packet, ...] = field(default=(), compare=False)        # packets that the inference started from
    # Other decisions that V1 and V2 take in the region, with another kernel state
    also_before: Allowed = ()
    also_after: Allowed = ()

    @property
    def allowed1(self) -> Allowed:
        return (self.before, *self.also_before)

    @property
    def allowed2(self) -> Allowed:
        return (self.after, *self.also_after)

    @property
    def mixed(self) -> bool:
        """Whether a version takes several decisions in the region: then some packets may keep theirs."""
        return bool(self.also_before or self.also_after)

    def region(self) -> symbolic.Region:
        return [*header_region(self.header), *_outside(self.exceptions)]

    def describe(self) -> str:
        """One line, such as `tcp traffic, destination port 443, except (source 10.0.0.0/8)`."""
        text = describe_header(self.header) or "all traffic"
        shown = [describe_header(header) for header in self.exceptions[:_LISTED_RULES]]
        if len(self.exceptions) > len(shown):
            shown.append(f"{len(self.exceptions) - len(shown)} more")
        return text + (f", except ({'), ('.join(shown)})" if shown else "")

    def decisions_text(self) -> str:
        before, after = (" or ".join(d.upper() for d in allowed) for allowed in (self.allowed1, self.allowed2))
        return f"{before} -> {after}" + (" for some packets" if self.partial else "")


def _merge_changes(a: Change, b: Change) -> Change | None:
    """One change for the packets of both, with the exceptions of both."""
    same = (a.allowed1, a.allowed2, a.partial, a.exceptions) == (b.allowed1, b.allowed2, b.partial, b.exceptions)
    header = merge_headers(a.header, b.header) if same else None
    return None if header is None else replace(a, header=header, witnesses=(*a.witnesses, *b.witnesses))


# --- Text of the fields -----------------------------------------------------------------------


_SERVICES: dict[int, str] = {}
for _name, _port in firewall.SERVICE_PORTS.items():
    _SERVICES.setdefault(_port, _name)


def field_value(name: str, value: Any) -> Any:
    """The value as an intent file holds it."""
    match FIELDS[name]:
        case "src" | "dst":
            blocks = [
                str(block)
                for lo, hi in value
                for block in ipaddress.summarize_address_range(ipaddress.IPv4Address(lo), ipaddress.IPv4Address(hi))
            ]
            return blocks[0] if len(blocks) == 1 else blocks
        case "dport" | "sport":
            items = [lo if lo == hi else f"{lo}-{hi}" for lo, hi in value]
            return items[0] if len(items) == 1 else items
        case "proto":
            text = firewall._proto_text(value)
            return int(text) if text.isdigit() else text
        case "state":
            return list(value)
        case "icmp":
            return value[0] if value[1] is None else f"{value[0]}/{value[1]}"
        case "tcp_flags":
            # As `--tcp-flags` of iptables: the flags that are looked at, then those that are set
            return f"{firewall._flags_text(value[0])} {firewall._flags_text(value[1])}"
        case "src_mac":
            return "none" if value == NO_MAC else firewall._mac_text(value)
    return value


def describe_header(header: Header) -> str:
    labels = {
        "source_cidr": "from {}", "destination_cidr": "to {}", "proto": "protocol {}", "dst_port": "destination port {}",
        "src_port": "source port {}", "in_interface": "in {}", "out_interface": "out {}", "state": "state {}",
        "icmp_type": "icmp type {}", "tcp_flags": "TCP flags {}", "source_mac": "source MAC {}",
    }  # fmt: skip
    parts = []
    for name, value in _in_order(header).items():
        shown = field_value(name, value)
        if isinstance(shown, list):
            more = len(shown) - _LISTED_VALUES
            shown = ",".join(map(str, shown[:_LISTED_VALUES])) + (f" and {more} more" if more > 0 else "")
        parts.append(labels[name].format(shown))
    return ", ".join(parts)


# --- Intent files -----------------------------------------------------------------------------


def has_changes(path: Path) -> bool:
    """Whether an intent file uses `changes`, so that this module verifies it."""
    raw = yaml.safe_load(path.read_text(encoding="utf-8"))
    return isinstance(raw, dict) and "changes" in raw


def _parse_cidrs(value: Any) -> firewall.Ranges:
    items = value if isinstance(value, list) else [value]
    try:
        if not items or not all(isinstance(item, str) for item in items):
            raise ValueError
        return _union(tuple(firewall.cidr_to_range(item) for item in items))
    except ValueError:
        raise ValueError("an IPv4 CIDR, or a list of them") from None


def _parse_ports(value: Any) -> firewall.Ranges:
    expected = f"a port, a range such as 1024-65535, or a list of them, in 0..{MAX_PORT}"
    ranges = []
    for item in value if isinstance(value, list) else [value]:
        lo, _, hi = item.partition("-") if isinstance(item, str) else (str(item), "", "")
        if isinstance(item, bool) or not all(re.fullmatch(r"[0-9]{1,5}", text) for text in (lo, hi or lo)):
            raise ValueError(expected)
        ranges.append((int(lo), int(hi or lo)))
    if not ranges or any(not lo <= hi <= MAX_PORT for lo, hi in ranges):
        raise ValueError(expected)
    return _union(tuple(ranges))


def _parse_proto(value: Any) -> int:
    number = firewall.PROTO_NUMBERS.get(value.lower()) if isinstance(value, str) else value
    if type(number) is not int or not 0 <= number <= 255:
        raise ValueError("a protocol, such as tcp, udp, icmp or a number in 0..255")
    return number


def _parse_interface(value: Any) -> str:
    if not isinstance(value, str) or not value or value.endswith("+") or any(c.isspace() for c in value):
        raise ValueError("the full name of an interface, without wildcard")
    return value


def _parse_states(value: Any) -> tuple[str, ...]:
    states = [item.lower() if isinstance(item, str) else item for item in value] if isinstance(value, list) else []
    if not states or any(state not in STATES for state in states):
        raise ValueError(f"a non-empty list among {', '.join(STATES)}")
    return tuple(state for state in STATES if state in states)


def _parse_icmp(value: Any) -> tuple[int, int | None]:
    if isinstance(value, str) and value in firewall.ICMP_TYPES:
        return firewall.ICMP_TYPES[value]
    match = re.fullmatch(r"([0-9]{1,3})(?:/([0-9]{1,3}))?", str(value))
    if match is None or any(int(text) > 255 for text in match.groups("0")):
        raise ValueError("an ICMP type such as 8, 3/1 or echo-request")
    return int(match[1]), int(match[2]) if match[2] else None


def _parse_flags(value: Any) -> tuple[int, int]:
    expected = "the TCP flags to look at, then those that are set among them, such as `FIN,SYN,RST,ACK SYN`"
    masks = []
    for text in value.split() if isinstance(value, str) else []:
        names = text.upper().split(",")
        if any(name not in (*firewall.TCP_FLAGS, "ALL", "NONE") for name in names):
            raise ValueError(expected)
        every = sum(firewall.TCP_FLAGS.values())
        masks.append(sum({every if name == "ALL" else firewall.TCP_FLAGS.get(name, 0) for name in names}) & every)
    if len(masks) != 2 or not masks[0] or masks[1] & ~masks[0]:
        raise ValueError(expected)
    return masks[0], masks[1]


def _parse_mac(value: Any) -> int:
    if isinstance(value, str) and value.lower() == "none":
        return NO_MAC
    if not isinstance(value, str) or not re.fullmatch(r"[0-9A-Fa-f]{2}(:[0-9A-Fa-f]{2}){5}", value):
        raise ValueError("a MAC address such as 02:00:00:00:00:01, or `none` for a packet without one")
    return int(value.replace(":", ""), 16)


_PARSERS: dict[str, Callable[[Any], Any]] = {
    "src": _parse_cidrs, "dst": _parse_cidrs, "proto": _parse_proto, "dport": _parse_ports, "sport": _parse_ports,
    "in_iface": _parse_interface, "out_iface": _parse_interface, "state": _parse_states, "icmp": _parse_icmp,
    "tcp_flags": _parse_flags, "src_mac": _parse_mac,
}  # fmt: skip


def _check_keys(entry: Any, where: str, known: Iterable[str]) -> None:
    if not isinstance(entry, dict):
        raise ValueError(f"Intent field `{where}` must be a mapping")
    if unknown := [key for key in entry if key not in known]:
        raise ValueError(f"Intent field `{where}` has the unknown key `{unknown[0]}`; known keys: {', '.join(known)}")


def _parse_header(entry: dict[str, Any], where: str) -> Header:
    header = {}
    for name in FIELDS:
        if name in entry:
            try:
                header[name] = _PARSERS[FIELDS[name]](entry[name])
            except ValueError as exc:
                raise ValueError(f"Intent field `{where}.{name}` must be {exc}; got {entry[name]!r}") from None
    return header


def _parse_change(entry: Any, where: str) -> Change:
    _check_keys(entry, where, (*FIELDS, *_OTHER_KEYS))
    decisions = []
    for key in ("from", "to"):
        value = entry.get(key)
        values = value if isinstance(value, list) else [value]
        if not values or not all(isinstance(item, str) and item.lower() in ACTIONS for item in values):
            raise ValueError(
                f"Intent field `{where}.{key}` must be one of {', '.join(ACTIONS)}, or a list of them; got {value!r}"
            )
        values = [item.lower() for item in values]
        if len({*values}) != len(values):
            raise ValueError(f"Intent field `{where}.{key}` has the same decision twice; got {value!r}")
        decisions.append(tuple(values))
    if decisions[0] == decisions[1] and len(decisions[0]) == 1:
        raise ValueError(f"Intent field `{where}` changes nothing: `from` and `to` are both {decisions[0][0]}")
    exceptions = entry.get("except", [])
    if not isinstance(exceptions, list):
        raise ValueError(f"Intent field `{where}.except` must be a list")
    headers = []
    for index, item in enumerate(exceptions):
        _check_keys(item, f"{where}.except[{index}]", tuple(FIELDS))
        if not item:
            raise ValueError(f"Intent field `{where}.except[{index}]` must test at least one field")
        headers.append(_parse_header(item, f"{where}.except[{index}]"))
    partial = entry.get("partial", False)
    if not isinstance(partial, bool):
        raise ValueError(f"Intent field `{where}.partial` must be true or false; got {partial!r}")
    (before, *also_before), (after, *also_after) = decisions
    if partial and (also_before or also_after):
        raise ValueError(f"Intent field `{where}.partial` cannot be true when `from` or `to` is a list")
    return Change(
        _parse_header(entry, where), before, after, tuple(headers), partial,
        also_before=tuple(also_before), also_after=tuple(also_after),
    )  # fmt: skip


@dataclass(frozen=True)
class Intent:
    chain: str
    changes: tuple[Change, ...]
    invariants: tuple[dict[str, Any], ...] = ()
    state_changes: str | None = None    # `allowed` or `kept`, see `symbolic.state_changes_key`


def parse_intent(raw: dict[str, Any]) -> Intent:
    """Validate an intent with `changes`. Raises `ValueError` naming the invalid field."""
    if "delta" in raw:
        raise ValueError("An intent has either `delta` or `changes`, not both")
    _check_keys(raw, "intent", _INTENT_KEYS)
    chain = raw.get("chain", "INPUT")
    if chain not in firewall.BUILTIN_CHAINS:
        raise ValueError(f"Intent field `chain` must be one of {', '.join(firewall.BUILTIN_CHAINS)}; got {chain!r}")
    changes = raw["changes"]
    if not isinstance(changes, list) or not changes:
        raise ValueError("Intent field `changes` must be a non-empty list")
    invariants = raw.get("security_invariants") or []
    if not isinstance(invariants, list):
        raise ValueError("Intent field `security_invariants` must be a list")
    return Intent(
        chain,
        tuple(_parse_change(entry, f"changes[{index}]") for index, entry in enumerate(changes)),
        tuple(
            firewall._validate_intent_entry(
                entry, f"security_invariants[{index}]", "must_be", "except_source_cidr", cidr_required=False
            )
            for index, entry in enumerate(invariants)
        ),
        symbolic.state_changes_key(raw),
    )


# --- Two rulesets, and the questions about them -----------------------------------------------


_PART_LANES: dict[str, dict[int, int]] = {}     # for a digest of two rulesets, the checker of each part


class OutOfTime(Exception):
    """The time allowed to the inference is over."""


class OutsideFragment(Exception):
    """No checker covers these rulesets."""


@dataclass(frozen=True)
class Query:
    """Whether V1, or V2, always takes one of some decisions in a region."""

    region: symbolic.Region
    allowed: Allowed
    of_v1: bool = False


def _usual_rule(rule: FwRule) -> FwRule | None:
    """
    The rule as a packet meets it in the usual kernel state: no `recent` list holds an address of the
    packet, and every token bucket has tokens. None if the rule then never matches.
    """
    kept = []
    for cond in rule.conditions:
        if cond.kind not in ("limit", "recent"):
            kept.append(cond)
        elif (cond.kind == "limit" or cond.args[0] == "set") == cond.negated:
            return None
    return rule if len(kept) == len(rule.conditions) else replace(rule, conditions=tuple(kept))


class Evolution:
    """Two versions of one chain. Every answer about them comes from the checker."""

    def __init__(self, v1: Path, v2: Path, chain: str, allow_skip: bool = False) -> None:
        self.ir1 = firewall.parse_iptables(v1, allow_skip=allow_skip, chain=chain)
        self.ir2 = firewall.parse_iptables(v2, allow_skip=allow_skip, chain=chain)
        firewall._align_occurrences(self.ir1, self.ir2)
        self.chain = chain
        self.ids = firewall.environment_table(self.ir1, self.ir2)
        depth = max(self.ir1.depth, self.ir2.depth)
        # Each ruleset is written once: every request sends the same text, and a live checker gets it once
        self._old, self._new = (
            symbolic.JsonText.of(firewall.ruleset_to_json(ir, depth, self.ids)) for ir in (self.ir1, self.ir2)
        )
        self._full = (self._old, self._new)
        # The stateful checker first: its search for a change looks only at the rules that meet the region
        self._kinds = symbolic.FirewallProblem.kinds[::-1]
        self.questions = 0          # asked to the checker
        self.queries = 0            # the regions that the questions were about
        self.deadline: float | None = None      # of `time.monotonic`, after which `ask` raises `OutOfTime`
        self._usual_tokens: tuple[tuple[Any, int], ...] | None = None    # of `usual`, found once
        self._evaluated: dict[Packet, Any] = {}     # see `evaluated`
        self._lanes: dict[int, int] | None = None       # the checker of each part, see `_lane`
        self._busy = collections.Counter()      # the questions that each checker has, asked or waiting
        self._lanes_lock = threading.Lock()
        no_input, no_output = ["in_iface", "", False], ["out_iface", "", False]
        self.possible = [
            "and",
            no_input if chain == "OUTPUT" else ["not", no_input],
            no_output if chain == "INPUT" else ["not", no_output],
        ]
        # The packets, split by the interfaces that the rules test: a part for each input name, or output
        # name for OUTPUT, and for the other interfaces. On FORWARD, the last one is split again by the
        # output interface, because a question about many interface names at once is slow.
        def split(name: str) -> list[tuple[Header, symbolic.Region]]:
            names = sorted({
                cond.args[0]
                for ir in (self.ir1, self.ir2) for rule in ir.modeled_rules for cond in rule.conditions
                if cond.kind == FIELDS[name] and not cond.args[1]
            })  # fmt: skip
            leaves = [_leaf(name, value) for value in names]
            others = ["and", *(["not", leaf] for leaf in leaves)]
            return [*(({name: value}, leaf) for value, leaf in zip(names, leaves)), ({name: None}, others)]

        *named, (rest, others) = split("out_interface" if chain == "OUTPUT" else "in_interface")
        last = [(rest, others)]
        if chain == "FORWARD":
            last = [({**rest, **tests}, ["and", others, region]) for tests, region in split("out_interface")]
        self.parts: list[tuple[Header, symbolic.Region]] = [*named, *last]
        rules = sum(len(chain) for ir in (self.ir1, self.ir2) for chain in ir.modeled_chains.values())
        self.split = rules >= _SPLIT_RULES

    def in_usual_state(self) -> Evolution:
        """
        The same versions for the packets that find the usual kernel state (`_usual_rule`), or `self`
        if no rule looks at a `recent` list or a token bucket. The inference starts from it: what it
        finds there is then stated, and verified, for every state.
        """
        versions = (self.ir1, self.ir2)
        if all(_usual_rule(rule) is rule for ir in versions for rules in ir.chains.values() for rule in rules):
            return self
        irs = [
            replace(ir, chains={
                name: [usual for usual in map(_usual_rule, rules) if usual is not None]
                for name, rules in ir.chains.items()
            })
            for ir in versions
        ]  # fmt: skip
        other = copy.copy(self)
        other.ir1, other.ir2 = irs
        other._usual_tokens, other._evaluated = None, {}
        depth = max(self.ir1.depth, self.ir2.depth)
        other._old, other._new = (symbolic.JsonText.of(firewall.ruleset_to_json(ir, depth, self.ids)) for ir in irs)
        other._full = (other._old, other._new)
        other._kinds = symbolic.FirewallProblem.kinds[::-1]
        return other

    def usual(self, packet: Packet) -> Packet:
        """The packet, in the usual kernel state."""
        if self._usual_tokens is None:
            limits = {
                cond.args
                for ir in (self.ir1, self.ir2) for rule in ir.modeled_rules for cond in rule.conditions
                if cond.kind == "limit"
            }  # fmt: skip
            # Enough tokens for every rule that takes one
            count = sum(len([*ir.modeled_rules]) for ir in (self.ir1, self.ir2))
            self._usual_tokens = tuple(sorted((key, count) for key in self.ids if key in limits))
        return replace(packet, recent=(), tokens=self._usual_tokens)

    def leave_out_silent_rules(self, leave_out: bool) -> None:
        """
        Ask about the rulesets without the rules that neither decide nor change the state, such as
        those that only count packets. The inference does, to save time; the verification never does.
        """
        self._old, self._new = self._full
        if leave_out:
            self._old, self._new = (
                symbolic.JsonText.of({**ruleset, "chains": [
                    {**chain, "rules": [
                        as_json for as_json, rule in zip(chain["rules"], ir.modeled_chains[chain["name"]], strict=True)
                        if rule.action != "continue" or rule.writes
                    ]}
                    for chain in ruleset["chains"]
                ]})
                for ruleset, ir in ((self._old.value(), self.ir1), (self._new.value(), self.ir2))
            )  # fmt: skip

    def decisions(self, packet: Packet) -> tuple[str, str]:
        (before, _), (after, _) = self.evaluated(packet)
        return before, after

    def evaluated(self, packet: Packet) -> tuple[tuple[str, FwRule | None], tuple[str, FwRule | None]]:
        """The decisions of V1 and V2 for `packet`, each with the rule that takes it (None for the policy)."""
        known = self._evaluated.get(packet)
        if known is None:
            if len(self._evaluated) >= _KEPT_PACKETS:
                self._evaluated.clear()
            known = self._evaluated[packet] = (self.ir1.evaluate(packet), self.ir2.evaluate(packet))
        return known

    def describe(self, packet: Packet) -> str:
        """The packet, with the tokens of every bucket that V1 or V2 looks at, even if it has none."""
        for ir in (self.ir1, self.ir2):
            for bucket in ir.traverse(packet)[2].consulted:
                packet = packet.with_tokens(bucket, dict(packet.tokens).get(bucket, 0))
        return packet.describe()

    def decider(self, packet: Packet, of_v1: bool = False) -> str:
        rule = self.evaluated(packet)[0 if of_v1 else 1][1]
        return f"rule `{rule.text}`" if rule else f"the {self.chain} policy"

    def ask(
        self,
        delta: symbolic.Region,
        safety: list[tuple[symbolic.Region, Allowed]] | None = None,
        of_v1: bool = False,
        timeout_s: float | None = None,
        within: symbolic.Region | None = None,
        full: bool = False,
        lane: int = 0,
    ) -> symbolic.Answer:
        """
        The answer of the checker, with V1 in the part of V2 if `of_v1`, about all the packets that the
        hook can see, or only those of `within`. With `full`, the question is about the rulesets with
        all their rules, even after `leave_out_silent_rules`. Raises `OutsideFragment`, and `OutOfTime`
        after the deadline.
        """
        # A question that several checkers share counts once
        self.questions += lane == 0 or safety is None
        self.queries += max(1, len(safety or ()))
        if self.deadline is not None:
            left = self.deadline - time.monotonic()
            if left <= 0:
                raise OutOfTime
            timeout_s = min(symbolic._resolve_timeout(timeout_s), left)
        old, new = self._full if full else (self._old, self._new)
        if of_v1:
            old, new = new, old
        valid = self.possible if within is None else ["and", self.possible, within]
        # The inference is about decisions: `find_state_change` looks at the persistent state apart
        request = {
            "mode": "evolution", "main": self.chain, "old": old, "new": new, "valid": valid, "delta": delta,
            "safety": [{"region": region, "allowed": list(allowed)} for region, allowed in safety or []],
            "compare": "decisions",
        }  # fmt: skip
        for kind in self._kinds:
            answer = symbolic.run_checker({"kind": kind, **request}, timeout_s, keep=True, lane=lane)
            if answer["status"] != "unsupported":
                self._kinds = (kind,)
                return answer
            if symbolic.is_no_answer(answer):
                break
        if self.deadline is not None and time.monotonic() >= self.deadline:
            raise OutOfTime
        raise OutsideFragment(answer["reason"])

    def example(self, entry: symbolic.Answer, of_v1: bool = False) -> Packet:
        """The packet of an answer, if the reference evaluator agrees with its two decisions."""
        packet = symbolic.decode_packet(entry["packet"], self.ids)
        decisions = (entry["new"], entry["old"]) if of_v1 else (entry["old"], entry["new"])
        if (
            not packet.is_valid()
            or not symbolic.is_packet_in_region(self.possible, packet)
            or self.decisions(packet) != decisions
        ):
            raise symbolic.SymbolicEngineError(
                f"internal error: the reference evaluator does not confirm the checker on {packet.describe()}: the "
                f"checker has V1={decisions[0]}, V2={decisions[1]}, and the evaluator {self.decisions(packet)}"
            )
        return packet

    def find(self, queries: list[Query], timeout_s: float | None = None) -> list[Packet | None]:
        """For each query, a packet of the region with another decision, or None when there is none."""
        out: list[Packet | None] = [None] * len(queries)

        sides = len({query.of_v1 for query in queries})

        def run(of_v1: bool) -> None:
            chosen = [(index, query) for index, query in enumerate(queries) if query.of_v1 == of_v1]
            if not chosen:
                return
            # With large rulesets, many queries are shared between the checkers
            lanes = max(1, _LANES // sides) if self.split and len(chosen) >= _SHARED_QUERIES else 1
            shares = [chosen[lane::lanes] for lane in range(lanes)]
            with ThreadPoolExecutor(lanes) as pool:
                answers = pool.map(lambda lane: asked(of_v1, shares[lane], lane), range(lanes))
                for share, entries in zip(shares, answers):
                    read(of_v1, share, entries)

        def asked(of_v1: bool, chosen: list[tuple[int, Query]], lane: int) -> list[symbolic.Answer]:
            # Nothing is outside this delta, so the checker only looks for a witness and at the queries
            regions = [(query.region, query.allowed) for _, query in chosen]
            return self.ask(["all"], regions, of_v1, timeout_s, lane=lane)["obligations"]["safety"]

        def read(of_v1: bool, chosen: list[tuple[int, Query]], entries: list[symbolic.Answer]) -> None:
            for (index, query), entry in zip(chosen, entries, strict=True):
                if not entry["holds"]:
                    packet = self.example(entry, of_v1)
                    decision = self.decisions(packet)[0 if of_v1 else 1]
                    if decision in query.allowed or not symbolic.is_packet_in_region(query.region, packet):
                        raise symbolic.SymbolicEngineError(
                            f"internal error: {packet.describe()} is no answer to the question of the checker"
                        )
                    out[index] = packet

        with ThreadPoolExecutor(2) as pool:
            list(pool.map(run, (True, False)))
        return out

    def find_change(
        self, region: symbolic.Region, inside: bool, timeout_s: float | None = None,
        within: symbolic.Region | None = None, full: bool = False, lane: int = 0,
    ) -> Packet | None:  # fmt: skip
        """A packet inside, or outside, a region whose decision changes, among those of `within` if given."""
        delta = ["not", region] if inside else region
        answer = self.ask(delta, timeout_s=timeout_s, within=within, full=full, lane=lane)
        entry = answer["obligations"]["non_regression"]
        if entry["holds"]:
            return None
        packet = self.example(entry)
        if symbolic.is_packet_in_region(region, packet) != inside or len({*self.decisions(packet)}) == 1:
            raise symbolic.SymbolicEngineError(f"internal error: {packet.describe()} shows no change of this region")
        return packet

    def find_state_change(self, changes: list[Change], inside: bool) -> symbolic.Answer | None:
        """
        With the stateful checker, a packet whose persistent state changes: outside the regions of
        `changes` (where its decision may change too), or with `inside`, in them. None when there is
        none, or without the stateful checker, whose rules change no persistent state.
        """
        if "firewall_stateful" not in self._kinds:
            return None
        old, new = self._full
        region = _any_of(change.region() for change in changes)
        # Inside: every valid packet of the changes is in the delta, so that only their persistent state
        # is compared, and nothing is outside it
        valid, delta = (["and", self.possible, region], ["all"]) if inside else (self.possible, region)
        request = {
            "kind": "firewall_stateful", "mode": "evolution", "main": self.chain, "old": old, "new": new,
            "valid": valid, "delta": delta, "safety": [], "state_changes": not inside,
        }  # fmt: skip
        answer = symbolic.run_checker(request, None, keep=True)
        if answer["status"] == "unsupported":
            return None
        entry = answer["obligations"]["non_regression"]
        return None if entry["holds"] else entry

    def state_text(self, entry: symbolic.Answer) -> str:
        """A packet whose persistent state changes, and how, evaluated again (`evaluate_full`)."""
        return symbolic.describe_state_change(self, self.ids, entry)

    def find_change_outside(
        self, changes: list[Change], timeout_s: float | None = None, done: set[int] | None = None,
        full: bool = False,
    ) -> Packet | None:  # fmt: skip
        """A packet outside the regions of `changes` whose decision changes: the first of `find_changes_outside`."""
        return next(self.find_changes_outside(changes, timeout_s, done, full), None)

    def find_changes_outside(
        self, changes: list[Change], timeout_s: float | None = None, done: set[int] | None = None,
        full: bool = False,
    ) -> Iterator[Packet]:  # fmt: skip
        """
        Packets outside the regions of `changes` whose decision changes; none when there is no such
        packet. With large rulesets, the packets of each interface are searched apart, with the changes
        that may concern them, so that each question stays small, several of them at a time: there is
        then at most one packet for each part, in the order of the parts whatever the order of the
        answers, and a packet may be in a change that the caller makes from an earlier one. `done`
        holds the parts where nothing was found: they are not searched again, which is right as long
        as the changes only grow.
        """
        changes = [*changes]
        if not self.split:
            packet = self.find_change(_any_of(change.region() for change in changes), False, timeout_s, full=full)
            if packet is not None:
                yield packet
            return

        todo = [index for index in range(len(self.parts)) if done is None or index not in done]
        pool = ThreadPoolExecutor(_LANES)
        try:
            found = pool.map(lambda index: self._find_in_part(index, changes, timeout_s, full), todo)
            for index, packet in zip(todo, found):
                if packet is not None:
                    yield packet
                elif done is not None:
                    done.add(index)
        finally:
            # The caller may stop at the first packet
            pool.shutdown(cancel_futures=True)

    def _find_in_part(self, index: int, changes: list[Change], timeout_s: float | None, full: bool) -> Packet | None:
        tests, part = self.parts[index]
        # The changes that test another interface have no packet in this part
        regions = [
            change.region() for change in changes
            if all(change.header.get(name) in (None, value) for name, value in tests.items())
        ]  # fmt: skip
        with self._lane(index) as lane:
            return self.find_change(_any_of(regions), False, timeout_s, part, full, lane=lane)

    @contextlib.contextmanager
    def _lane(self, index: int) -> Iterator[int]:
        """
        The checker of a part: always the same one, which remembers its answers, chosen at the first
        question among those that have the least to do. Lane 0 is left to the other questions.
        """
        with self._lanes_lock:
            if self._lanes is None:
                # The same checkers for the same rulesets, as the verification that comes after an inference
                text = "\n".join([self.chain, *(ruleset.text for ruleset in self._full)])
                name = hashlib.sha256(text.encode()).hexdigest()
                if name not in _PART_LANES and len(_PART_LANES) >= _KEPT_LANES:
                    _PART_LANES.clear()
                self._lanes = _PART_LANES.setdefault(name, {})
            lane = self._lanes.get(index)
            if lane is None:
                lane = self._lanes[index] = min(range(1, _LANES + 1), key=lambda lane: self._busy[lane])
            self._busy[lane] += 1
        try:
            yield lane
        finally:
            with self._lanes_lock:
                self._busy[lane] -= 1


# --- Verification -----------------------------------------------------------------------------


def _any_of(regions: Iterable[symbolic.Region]) -> symbolic.Region:
    return ["or", *regions]


def _exclusive(a: Change, b: Change) -> bool:
    """Whether no packet can be in both changes: they share no decision of V1, or none of V2."""
    return not ({*a.allowed1} & {*b.allowed1} and {*a.allowed2} & {*b.allowed2})


def header_json(header: Header) -> dict[str, Any]:
    """The fields of a change, as the request `firewall_intent` holds them."""
    out: dict[str, Any] = {}
    for name, value in header.items():
        match FIELDS[name]:
            case "src" | "dst" | "dport" | "sport" | "icmp" | "tcp_flags" | "state":
                out[name] = json.loads(json.dumps(value))
            case "src_mac":
                out[name] = None if value == NO_MAC else value
            case _:
                out[name] = value
    return out


def intent_json(intent: Intent) -> dict[str, Any]:
    """The intent, with its values resolved to numbers (`Cli.firewallIntent`)."""
    return {
        "chain": intent.chain,
        "changes": [
            {
                **header_json(change.header), "from": list(change.allowed1), "to": list(change.allowed2),
                "except": [header_json(header) for header in change.exceptions], "partial": change.partial,
            }
            for change in intent.changes
        ],
        "security_invariants": [symbolic.invariant_json(inv) for inv in intent.invariants],
        **({"state_changes": intent.state_changes} if intent.state_changes is not None else {}),
    }  # fmt: skip


class ChangesProblem(symbolic.Problem):
    """An intent with `changes`. `symbolic.check` calls `verify`, since one request is not enough."""

    writes_lean = True      # `verify` takes the path of the Lean file of the kernel engine

    domain = prefix = "firewall"

    def __init__(self, v1: Path, v2: Path, intent: Path, allow_skip: bool = False) -> None:
        self.intent = parse_intent(yaml.safe_load(intent.read_text(encoding="utf-8")))
        self.evo = Evolution(v1, v2, self.intent.chain, allow_skip)
        self.claims = []
        # The answer of the checker when the only regression is a change of the persistent state
        self.state_regression: symbolic.Answer | None = None
        # Why the checker gave no answer (out of time, or stopped), if it gave none
        self.no_answer: str | None = None

    @classmethod
    def of(cls, evo: Evolution, intent: Intent) -> ChangesProblem:
        problem = cls.__new__(cls)
        problem.evo, problem.intent, problem.claims = evo, intent, []
        problem.state_regression = None
        problem.no_answer = None
        return problem

    def verify(
        self, engine: str, timeout_s: float | None = None, keep_lean: Path | None = None
    ) -> symbolic.SymbolicReport:
        """
        The report of the checker: compiled, or with `symbolic.KERNEL` evaluated by the Lean kernel
        (`symbolic.kernel_answer`), whose counterexamples the kernel checks too (`counterexample_theorems`).
        """
        started = time.perf_counter()
        runs: list[symbolic.KernelAnswer] = []

        def ask(request: dict[str, Any]) -> symbolic.Answer:
            if engine != symbolic.KERNEL:
                return symbolic.run_checker(request, timeout_s, keep=True)
            run = symbolic.kernel_answer(self.domain, request, timeout_s, keep_lean, self.counterexample_theorems)
            runs.append(run)
            return run.answer

        try:
            results = self._obligations(ask)
        except (OutsideFragment, symbolic.KernelTimeout) as exc:
            elapsed_ms = (time.perf_counter() - started) * 1000.0
            return symbolic._unsupported_report(self, engine, str(exc), elapsed_ms)
        elapsed_ms = (time.perf_counter() - started) * 1000.0
        passed = all(result.passed for result in results)
        report = symbolic.SymbolicReport(self.domain, passed, elapsed_ms, results, engine=engine)
        if runs:
            symbolic.with_kernel_run(report, runs[-1], self.kernel_names)
        return report

    def request(self, stateful: bool) -> dict[str, Any]:
        """The request `firewall_intent`: the intent, with its values resolved to numbers."""
        old, new = self.evo._full
        return {
            "kind": "firewall_intent", "stateful": stateful, "main": self.evo.chain, "old": old, "new": new,
            "intent": intent_json(self.intent),
        }  # fmt: skip

    def counterexample_theorems(self, answer: symbolic.Answer) -> list[tuple[str, str, str]]:
        """
        For an answer of the checker, a theorem for each packet that shows a rejected obligation:
        `KernelRun.FwCounterexample`, proved by the kernel on the concrete packet. Their names are those
        of the obligations of the report, with `_counterexample` (`kernel_names` maps them back).
        """
        obligations = answer.get("obligations", [])
        count = len(self.intent.changes)
        theorems: list[tuple[str, str, str]] = []
        self.kernel_names: dict[str, str] = {}
        for index, entry in enumerate(obligations):
            if entry.get("holds", True) or "packet" not in entry or entry["name"] == "overlap":
                continue
            if 1 <= index <= 3 * count:
                change, part = divmod(index - 1, 3)
                if part == 2:
                    continue
                key = ("baseline", "safety")[part]
                allowed = ", ".join(f"Action.{action}" for action in entry["allowed"])
                obligation, claim = f"firewall_change_{change + 1}_{key}", f"(.{key} {change} [{allowed}])"
            elif entry["name"] == "invariant":
                number = index - 1 - 3 * count
                obligation, claim = f"firewall_invariant_{number + 1}", f"(.invariant {number})"
            elif entry["name"] in ("non_regression", "state"):
                obligation = "firewall_non_regression"
                claim = ".regression" if entry["name"] == "non_regression" else ".state"
                if obligation in self.kernel_names.values():
                    continue
            else:
                continue
            packet = symbolic.decode_packet(entry["packet"], self.evo.ids)
            name = f"{obligation}_counterexample"
            self.kernel_names[name] = obligation
            source = "\n".join([
                f"noncomputable def {name}_packet : Packet :=",
                f"  {firewall._packet_to_lean(packet, self.evo.ids)}",
                "",
                f"theorem {name} : FwCounterexample req {claim} {name}_packet :=",
                f"  fwCounterexample_of {firewall._witness_is_valid(packet)} (by decide +kernel)",
            ])  # fmt: skip
            theorems.append((name, source, f"The packet of {obligation}, checked by the kernel"))
        return theorems

    def _obligations(self, ask: Callable[[dict[str, Any]], symbolic.Answer]) -> list[ObligationResult]:
        """
        The obligations that the checker answers, in the order of `CliSpec.firewallIntent_complete`:
        the overlaps, the baseline, safety and effect of each change, the invariants, the regression.
        Each packet is evaluated again with the reference evaluator.
        """
        evo, changes = self.evo, self.intent.changes
        # The stateful checker first: its search for a change looks only at the rules that meet the region
        for stateful in (True, False):
            answer = ask(self.request(stateful))
            # Without an answer of the stateful checker, the stateless one would only add its own reason
            if answer["status"] != "unsupported" or symbolic.is_no_answer(answer):
                break
        if answer["status"] == "unsupported":
            if symbolic.is_no_answer(answer):
                self.no_answer = answer["reason"]
            raise OutsideFragment(answer["reason"])
        overlap, *entries = symbolic.fold_state(answer["obligations"])
        per_change = [entries[3 * index : 3 * index + 3] for index in range(len(changes))]
        invariants = entries[3 * len(changes) : -1]
        regression = entries[-1]
        regions = [change.region() for change in changes]

        def confirmed(entry: symbolic.Answer, holds: Callable[[Packet], bool]) -> Packet:
            packet = evo.example(entry)
            if not holds(packet):
                raise symbolic.SymbolicEngineError(
                    f"internal error: {packet.describe()} is no answer to the question of the checker"
                )
            return packet

        if not overlap["holds"]:
            packet = evo.example(overlap)
            for (i, a), (j, b) in itertools.combinations(enumerate(changes, start=1), 2):
                if _exclusive(a, b) and all(symbolic.is_packet_in_region(regions[k - 1], packet) for k in (i, j)):
                    raise ValueError(
                        f"Changes {i} and {j} of the intent overlap and give other decisions, for example to "
                        f"Packet({packet.describe()})"
                    )
            raise symbolic.SymbolicEngineError(f"internal error: {packet.describe()} is in no two changes")
        results: list[ObligationResult] = []

        def add(name: str, stage: str, description: str, passed: bool, example: str = "", detail: str = "") -> None:
            results.append(ObligationResult(name, stage, description, passed, "" if passed else detail, example))

        def violation(entry: symbolic.Answer, region: symbolic.Region, expected: Allowed, of_v1: bool) -> str:
            if entry["holds"]:
                return ""
            side = 0 if of_v1 else 1
            packet = confirmed(entry, lambda packet: (
                symbolic.is_packet_in_region(region, packet) and evo.decisions(packet)[side] not in expected
            ))  # fmt: skip
            version, decision = ("V1", evo.decisions(packet)[0]) if of_v1 else ("V2", evo.decisions(packet)[1])
            wanted = " or ".join(expected).upper().replace(" OR ", " or ")
            return (
                f"Packet({evo.describe(packet)}) -> {version}={decision.upper()} (expected {wanted}), "
                f"by {evo.decider(packet, of_v1)}"
            )

        for index, (change, region, (baseline, safety, effect)) in enumerate(
            zip(changes, regions, per_change, strict=True), start=1
        ):
            name, text = f"firewall_change_{index}", f"Change {index}, {change.describe()}"
            for suffix, stage, version, entry, of_v1 in (
                ("baseline", BASELINE, "V1", baseline, True),
                ("safety", symbolic.SAFETY, "V2", safety, False),
            ):
                allowed = tuple(entry["allowed"])
                decision = " or ".join(action.upper() for action in allowed)
                add(
                    f"{name}_{suffix}", stage, f"{text}: {version} decides {decision}", entry["holds"],
                    violation(entry, region, allowed, of_v1), "violated",
                )  # fmt: skip
            stage = symbolic.EFFECTIVENESS
            if effect["holds"]:
                witness = confirmed(effect, lambda packet, region=region: (
                    symbolic.is_packet_in_region(region, packet) and len({*evo.decisions(packet)}) == 2
                ))  # fmt: skip
                before, after = (decision.upper() for decision in evo.decisions(witness))
                example = f"Packet({evo.describe(witness)}) -> V1={before}, V2={after}"
                add(f"{name}_effectiveness", stage, f"Change {index} has an effect: {example}", True)
            else:
                detail = "no packet is in the region" if effect["empty"] else "no packet of the region changes"
                add(f"{name}_effectiveness", stage, f"Change {index} has an effect", False, detail=detail)

        for index, (inv, entry) in enumerate(zip(self.intent.invariants, invariants, strict=True), start=1):
            scope = f"outside {inv['except_source_cidr']}" if inv.get("except_source_cidr") else "for all addresses"
            region = firewall._invariant_region(inv).to_json()
            add(
                f"firewall_invariant_{index}", symbolic.SAFETY,
                f"Port {inv['dst_port']}/{inv['proto']} always gets {inv['must_be'].upper()} {scope}", entry["holds"],
                violation(entry, region, (inv["must_be"],), False), "violated",
            )  # fmt: skip

        example = ""
        if not regression["holds"] and regression.get("state_only"):
            self.state_regression = regression
            example = f"{evo.state_text(regression)} (unintended change of the persistent state)"
        elif not regression["holds"]:
            packet = confirmed(regression, lambda packet: (
                not any(symbolic.is_packet_in_region(region, packet) for region in regions)
                and len({*evo.decisions(packet)}) == 2
            ))  # fmt: skip
            before, after = (decision.upper() for decision in evo.decisions(packet))
            example = f"Packet({evo.describe(packet)}) -> V1={before}, V2={after} (unintended change)"
        add(
            "firewall_non_regression", symbolic.NON_REGRESSION,
            "Every packet outside the changes keeps its decision, for all addresses, ports, protocols, interfaces "
            "and states, and no packet changes the persistent state unless `state_changes: allowed`, outside the "
            "changes", regression["holds"], example, "violated",
        )  # fmt: skip
        return results

    # `verify` does without the other parts of `Problem`
    def replay(self, entry: symbolic.Answer) -> symbolic.Example:
        raise NotImplementedError

    def in_region(self, region: symbolic.Region, value: Any) -> bool:
        raise NotImplementedError

    def decision_text(self, decision: symbolic.Decision) -> str:
        raise NotImplementedError

    def lean_source(self, kind: str) -> str:
        raise NotImplementedError


# --- Inference --------------------------------------------------------------------------------


def _test_of(cond: Condition, packet: Packet) -> tuple[str, Any] | None:
    """
    The field of an intent that says what a condition says, for the values around those of `packet`,
    which satisfies it. None if an intent cannot say it in a positive way.
    """
    a = cond.args
    if cond.kind == "state":
        return "state", tuple(state for state in STATES if (state in a[0]) != cond.negated)
    if cond.negated:
        return None
    match cond.kind:
        case "src" | "dst":
            address = packet.src_ip if cond.kind == "src" else packet.dst_ip
            blocks = ipaddress.summarize_address_range(*map(ipaddress.IPv4Address, a))
            block = next(b for b in blocks if int(b.network_address) <= address <= int(b.broadcast_address))
            name = "source_cidr" if cond.kind == "src" else "destination_cidr"
            return name, ((int(block.network_address), int(block.broadcast_address)),)
        case "proto":
            return "proto", a[0]
        case "dport" | "sport":
            return ("dst_port" if cond.kind == "dport" else "src_port"), _union(a[0])
        case "ports":
            return ("dst_port" if firewall._in_ranges(a[0], packet.dst_port) else "src_port"), _union(a[0])
        case "in_iface" | "out_iface" if not a[1]:
            return ("in_interface" if cond.kind == "in_iface" else "out_interface"), a[0]
        case "icmp":
            return "icmp_type", a
        case "tcp_flags":
            return "tcp_flags", a
        case "src_mac":
            return "source_mac", a[0]
    return None


def _point(packet: Packet) -> Header:
    header = {
        "source_cidr": ((packet.src_ip, packet.src_ip),),
        "destination_cidr": ((packet.dst_ip, packet.dst_ip),),
        "proto": packet.proto,
        "dst_port": ((packet.dst_port, packet.dst_port),),
        "src_port": ((packet.src_port, packet.src_port),),
        "in_interface": packet.in_iface,
        "out_interface": packet.out_iface,
        "state": (packet.conn_state,),
        "icmp_type": (packet.icmp_type, packet.icmp_code),
        "tcp_flags": (sum(firewall.TCP_FLAGS.values()), packet.tcp_flags),
        "source_mac": NO_MAC if packet.src_mac is None else packet.src_mac,
    }
    if packet.proto != firewall.PROTO_NUMBERS["tcp"]:
        del header["tcp_flags"]
    return {name: value for name, value in header.items() if value != ""}


def deciding_rules(ir: FirewallIR, packet: Packet) -> list[FwRule]:
    """The rule that decides for `packet`, after the calls that lead to it; nothing for the policy."""
    path = ir.trace(packet)[1]
    if not path or path[-1].action not in ACTIONS:
        return []
    homes = {id(rule): name for name, rules in ir.modeled_chains.items() for rule in rules}
    out = [path[-1]]
    for rule in reversed(path[:-1]):
        if rule.callee and rule.callee == homes[id(out[0])]:
            out.insert(0, rule)
    return out


def _tests(rules: Iterable[FwRule], packet: Packet, inside: Header | None = None) -> Header:
    """What an intent can say of the conditions of rules that match `packet`, within `inside`."""
    header = inside or {}
    for rule in rules:
        for cond in rule.conditions:
            if test := _test_of(cond, packet):
                header = intersection(header, dict([test])) or header
    return header


def rule_header(ir: FirewallIR, packet: Packet, inside: Header | None = None) -> Header:
    """What an intent can say of the conditions of the rule that decides for `packet`, within `inside`."""
    return _tests(deciding_rules(ir, packet), packet, inside)


def _changes_text(changes: Iterable[Change]) -> str:
    return "; ".join(
        f"({index}) {change.describe()}: {change.decisions_text()}"
        for index, change in enumerate(_sorted_changes(changes), start=1)
    )


def _hidden_fields(a: Packet, b: Packet) -> list[str]:
    """What differs between two packets that an intent cannot test, such as the content of a `recent` list."""
    out = []
    tokens = (dict(a.tokens), dict(b.tokens))
    for key in dict.fromkeys([*tokens[0], *tokens[1]]):
        if tokens[0].get(key, 0) != tokens[1].get(key, 0):
            out.append(f"number of tokens of `{firewall._key_label(key)}`")
    recent = (dict(a.recent), dict(b.recent))
    for key in dict.fromkeys([*recent[0], *recent[1]]):     # a list and an address
        if recent[0].get(key) != recent[1].get(key):
            out.append(f"content of `{firewall._key_label(key[0])}`")
    attributes = (dict(a.attributes), dict(b.attributes))
    for name in dict.fromkeys([*attributes[0], *attributes[1]]):
        if a.attribute(name) != b.attribute(name):
            out.append(firewall._attribute_label(name))
    out += [name for name in ("mark", "connmark") if getattr(a, name) != getattr(b, name)]
    for key in dict.fromkeys(key for key, _ in sorted(a.ip_sets ^ b.ip_sets)):
        out.append(f"content of `{firewall._key_label(key)}`")
    if a.true_opaque != b.true_opaque:
        out.append("result of an opaque match")
    return list(dict.fromkeys(out))


class _Inference:
    # A test that comes first is dropped first, when either of two could be
    _WIDENING_ORDER = (
        "tcp_flags", "source_mac", "icmp_type", "src_port", "out_interface", "in_interface", "source_cidr", "destination_cidr", "state",
        "dst_port", "proto",
    )  # fmt: skip

    def __init__(self, evo: Evolution, max_changes: int, usual: _Inference | None = None) -> None:
        self.evo = evo
        self.max_changes = max_changes
        # The inference for the usual kernel state, where a packet is generalised first if it changes there
        self.usual = usual
        self.changes: list[Change] = []
        conditions = [cond for ir in (evo.ir1, evo.ir2) for rule in ir.modeled_rules for cond in rule.conditions]
        self._ports = {}
        for name, kind in (("dst_port", "dport"), ("src_port", "sport")):
            cuts = {0, MAX_PORT + 1}
            for cond in conditions:
                if cond.kind in (kind, "ports"):
                    cuts |= {cut for lo, hi in cond.args[0] for cut in (lo, hi + 1)}
            self._ports[name] = [((lo, hi - 1),) for lo, hi in itertools.pairwise(sorted(cuts))]
        # The tests of the TCP flags that the rules make, those that look at fewer flags first
        flags = {cond.args for cond in conditions if cond.kind == "tcp_flags"}
        self._flags = sorted(flags, key=lambda test: (test[0].bit_count(), test))
        self._macs = {cond.args[0] for cond in conditions if cond.kind == "src_mac"}
        # For each chain, the number of rules that only one version has
        self._differing: dict[str, int] = {}
        for name in {*evo.ir1.modeled_chains, *evo.ir2.modeled_chains}:
            old, new = (
                collections.Counter(rule.text for rule in ir.modeled_chains.get(name, ()))
                for ir in (evo.ir1, evo.ir2)
            )
            self._differing[name] = sum(((old - new) + (new - old)).values())
        self._last_question, self._last_query = 0, None
        self._not_one_rule: set[tuple[bool, str]] = set()       # headers that `_decided_by_one_rule` gave up

    def run(self) -> list[Change]:
        done: set[int] = set()
        while True:
            # About all the rules, as the verification asks: the checker then remembers its answers.
            # With large rulesets, the packets come one for each part, while the other parts are searched
            found = False
            for packet in self.evo.find_changes_outside(self.changes, done=done, full=True):
                found = True
                if any(symbolic.is_packet_in_region(change.region(), packet) for change in self.changes):
                    # In a change made from a packet of another part
                    continue
                self.changes = _merge_all([*self.changes, self._change_of(packet)], _merge_changes)
                if len(self.changes) > self.max_changes:
                    # One of them may be covered by the others
                    self._drop_redundant()
                if len(self.changes) > self.max_changes:
                    raise ValueError(
                        f"The difference needs more than {self.max_changes} changes, so no intent is written. Raise "
                        f"`--max-changes`, or compare versions that are closer. Changes found so far: "
                        f"{_changes_text(self.changes)}"
                    )
            if not found:
                break
        self._drop_redundant()
        return _sorted_changes(map(_without_repeated_tests, self.changes))

    def _change_of(self, packet: Packet) -> Change:
        """
        A change that holds `packet`. If the packet with the same header also changes in the usual kernel
        state, the change is found for that state, where the rules say more, then stated for every state.
        """
        if self.usual is not None:
            usual = self.usual.evo.usual(packet)
            if len({*self.usual.evo.decisions(usual)}) == 2:
                return self._for_every_state(self.usual._generalise(usual))
        return self._generalise(packet)

    def _for_every_state(self, change: Change) -> Change:
        """A change found in the usual kernel state, with all the decisions that V1 and V2 take in its region."""
        assert self.usual is not None
        region = change.region()
        seen = (dict.fromkeys(change.allowed1), dict.fromkeys(change.allowed2))
        todo = [0, 1]
        while todo:
            queries = [Query(region, tuple(seen[side]), of_v1=side == 0) for side in todo]
            again = []
            for side, packet in zip(todo, self.evo.find(queries)):
                if packet is not None:
                    seen[side][self.evo.decisions(packet)[side]] = None
                    if len(seen[side]) < len(ACTIONS):
                        again.append(side)
            todo = again
        others = [
            tuple(action for action in ACTIONS if action in side and action != usual_one)
            for side, usual_one in zip(seen, (change.before, change.after))
        ]
        # One constant decision, and the two decisions of the change on the other side: a partial change
        partial = others in ([(), (change.before,)], [(change.after,), ()])
        return replace(
            change, partial=partial, witnesses=tuple(self.usual.evo.usual(packet) for packet in change.witnesses),
            also_before=() if partial else others[0], also_after=() if partial else others[1],
        )  # fmt: skip

    def _drop_redundant(self) -> None:
        """Remove the changes whose packets are all in the other ones."""

        def redundant(candidates: list[int]) -> list[int]:
            regions = [change.region() for change in self.changes]
            headers = [change.header for change in self.changes]
            queries = [
                Query(["and", regions[i], *(
                    ["not", region] for j, region in enumerate(regions)
                    if j != i and intersection(headers[i], headers[j]) is not None
                )], ())
                for i in candidates
            ]  # fmt: skip
            return [i for i, packet in zip(candidates, self.evo.find(queries)) if packet is None]

        candidates = redundant(list(range(len(self.changes))))
        while candidates:
            # The most specific one first; a partial change never stands for a complete one
            loose = [change.partial or change.mixed for change in self.changes]
            index = max(candidates, key=lambda i: (loose[i], len(self.changes[i].header)))
            if not loose[index] and any(loose):
                return
            del self.changes[index]
            candidates = redundant([i - (i > index) for i in candidates if i != index])

    def _leaving(self, ir: FirewallIR, packet: Packet, header: Header, chains: set[str]) -> Header:
        """
        What tells `packet` from the packets that a rule decides in `header`: the tests of the RETURN
        rule that takes it out of one of the chains of this rule, with the rules of the same form
        beside it, or else those of the rule that decides for it, or else its own header. The tests
        that `header` already makes are left out.
        """
        homes = {id(rule): name for name, rules in ir.modeled_chains.items() for rule in rules}
        path = ir.trace(packet)[1]
        left = [rule for rule in path if rule.action == "return" and homes[id(rule)] in chains]
        tests = [self._with_siblings(ir, left[-1:], packet, homes), _tests(left[-1:], packet)] if left else []
        for found in (*tests, _tests(deciding_rules(ir, packet), packet)):
            found = {name: value for name, value in found.items() if header.get(name) != value}
            if found:
                return _in_order(found)
        return {name: value for name, value in _point(packet).items() if header.get(name) != value}

    @staticmethod
    def _with_siblings(ir: FirewallIR, rules: list[FwRule], packet: Packet, homes: dict[int, str]) -> Header:
        """
        The tests of the rule that decides for `packet`, joined with those of the rules of its chain
        that have the same target and test the same fields, such as the other hosts of a list. Empty
        if there is no single header for them.
        """
        *calls, last = rules
        form = [(cond.kind, cond.negated) for cond in last.conditions]
        headers = []
        for rule in ir.modeled_chains[homes[id(last)]]:
            if rule.action != last.action or [(cond.kind, cond.negated) for cond in rule.conditions] != form:
                continue
            other = packet if rule is last else _packet_for(rule, packet)
            if all(cond.negated or cond.holds(other) for path_rule in (*calls, rule) for cond in path_rule.conditions):
                headers.append(_in_order(_tests((*calls, rule), other)))
        merged = _merge_all(headers, merge_headers)
        return merged[0] if len(merged) == 1 and len(headers) > 1 else {}

    def _whole_chain(self, packet: Packet, of_v1: bool) -> Change | None:
        """
        When `packet` gets its decision in a chain where many rules differ between the versions, a
        change for all the packets that the call of this chain tests, with all the decisions that V1
        and V2 take for them: there would be about one change for each rule that differs.
        """
        ir = self.evo.ir1 if of_v1 else self.evo.ir2
        rules = deciding_rules(ir, packet)
        homes = {id(rule): name for name, chain in ir.modeled_chains.items() for rule in chain}
        for count in range(1, len(rules)):
            if self._differing.get(homes[id(rules[count])], 0) < _SUMMARISED_RULES:
                continue
            header = _in_order(_tests(rules[:count], packet))
            if not header:
                continue
            before, after = self.evo.decisions(packet)
            seen = self._decisions(header_region(header), packet)
            allowed1, allowed2 = (
                (first, *(action for action in ACTIONS if action in seen[side] and action != first))
                for side, first in ((True, before), (False, after))
            )
            return Change(header, before, after, (), False, (packet,), allowed1[1:], allowed2[1:])
        return None

    def _decided_by_one_rule(self, packet: Packet, of_v1: bool) -> Change | None:
        """
        A change for all the packets that get the decision of `packet` in one version from the same
        chain, or else from the same rule, when many rules of the other version may decide for them,
        and take at least two other decisions: one change then stands for what would be one change
        for each of these rules. The exceptions are the packets that leave the chain or get a decision
        before it.
        """
        ir, other_ir = (self.evo.ir1, self.evo.ir2) if of_v1 else (self.evo.ir2, self.evo.ir1)
        deciding = [rule for rule in other_ir.modeled_rules if rule.action in ACTIONS]
        decision = self.evo.decisions(packet)[0 if of_v1 else 1]
        rules = deciding_rules(ir, packet)
        if not rules:
            return None
        homes = {id(rule): name for name, rules in ir.modeled_chains.items() for rule in rules}
        chains = {homes[id(rule)] for rule in rules}
        # The rules of the same form in the chain first, then the tests of the calls, which hold the
        # packets of the whole chain, then the rule alone
        headers = [self._with_siblings(ir, rules, packet, homes)]
        for count in range(1, len(rules) + 1):
            header = _in_order(_tests(rules[:count], packet))
            if header not in headers:
                headers.append(header)
        for header in headers:
            if not header or (of_v1, repr(header)) in self._not_one_rule:
                continue
            self._not_one_rule.add((of_v1, repr(header)))
            may_decide = (rule for rule in deciding if rule.action != decision and _rule_may_meet(rule, header, packet))
            if len([*itertools.islice(may_decide, _SUMMARISED_RULES)]) < _SUMMARISED_RULES:
                continue
            # At least two other decisions in the whole header, or there are not two with the exceptions
            wide = self._decisions(header_region(header), packet)[not of_v1]
            if len([other for other in wide if other != decision]) < 2:
                continue
            exceptions: list[Header] | None = []
            for count in itertools.count():
                region = [*header_region(header), *_outside(exceptions)]
                (other,) = self.evo.find([Query(region, (decision,), of_v1)])
                if other is None:
                    break
                exceptions = _merge_all([*exceptions, self._leaving(ir, other, header, chains)], merge_headers)
                # Exceptions that merge are counted too: each one is a question to the checker
                if len(exceptions) > _MAX_RULE_EXCEPTIONS or count >= 3 * _MAX_RULE_EXCEPTIONS:
                    exceptions = None
                    break
            if exceptions is None or not symbolic.is_packet_in_region(region, packet):
                continue
            seen = self._decisions(region, packet)[not of_v1]
            if len([other for other in seen if other != decision]) < 2:
                continue
            before, after = self.evo.decisions(packet)
            others = tuple(action for action in ACTIONS if action in seen and action != tuple(seen)[0])
            self._not_one_rule.discard((of_v1, repr(header)))
            return Change(
                header, before, after, tuple(exceptions), False, (packet,),
                also_before=() if of_v1 else others, also_after=others if of_v1 else (),
            )  # fmt: skip
        return None

    def _generalise(self, packet: Packet) -> Change:
        """A change that holds `packet`, as simple as possible."""
        before, after = self.evo.decisions(packet)
        for of_v1 in (False, True):
            if change := self._whole_chain(packet, of_v1):
                return change
        for of_v1 in (False, True):
            if change := self._decided_by_one_rule(packet, of_v1):
                return change
        wide = rule_header(self.evo.ir2, packet, rule_header(self.evo.ir1, packet))
        both = (before, after)
        # With many rules for what the deciding rules test, a region with one decision in each version
        # is a small one, and there are many of them: one change with lists of decisions comes before
        deciding = [rule for ir in (self.evo.ir1, self.evo.ir2) for rule in ir.modeled_rules if rule.action in ACTIONS]
        may_decide = (rule for rule in deciding if _rule_may_meet(rule, wide, packet))
        many = len([*itertools.islice(may_decide, _SUMMARISED_RULES)]) == _SUMMARISED_RULES
        # Past this, the search for exceptions stops: a change with lists of decisions is tried
        self._last_question = self.evo.questions + (_MAX_QUESTIONS_MANY if many else _MAX_QUESTIONS)
        self._last_query = self.evo.queries + _MAX_QUERIES_MANY if many else None
        for index, (header, allowed1, allowed2) in enumerate((
            (wide, (before,), (after,)),
            (_point(packet), (before,), (after,)),
            # The decision also depends on something that an intent does not describe
            (wide, (before,), both), (wide, both, (after,)),
            (_point(packet), (before,), both), (_point(packet), both, (after,)),
        )):  # fmt: skip
            if index == 1 and many and (change := self._several_decisions(wide, packet, wide)):
                return change
            exceptions = self._exceptions(header, allowed1, allowed2)
            if exceptions is None:
                continue
            for exception in [e for e in exceptions if [*e] == ["state"]]:
                # The other states are as short to write, and easier to read
                states = header.get("state", STATES)
                header = {**header, "state": tuple(s for s in states if s not in exception["state"])}
                exceptions.remove(exception)
            exceptions = [e for e in exceptions if intersection(header, e) is not None]
            partial = both in (allowed1, allowed2)
            # A partial change is widened no further than what the deciding rules test: beyond that, it
            # would also be true where nothing changes
            header = self._widen(header, {}, exceptions, allowed1, allowed2, wide if partial else None)
            if self._arbitrary(header):
                continue
            return Change(_in_order(header), before, after, tuple(exceptions), partial, (packet,))
        # No region has one decision in a version, even with exceptions: all the decisions that each
        # version takes for what the deciding rules test, or else for the header of the packet
        for header in (wide, _point(packet)):
            if change := self._several_decisions(header, packet, wide):
                return change
        found = ""
        if self.changes:
            found = f" Changes found before it: {_changes_text(self.changes)}"
        raise ValueError(
            f"Cannot infer an intent: no description of the change was found for Packet({self.evo.describe(packet)}), "
            f"V1={before.upper()} by {self.evo.decider(packet, True)}, V2={after.upper()} by {self.evo.decider(packet)}."
            f"{self._hidden_split(packet)}{found}"
        )

    def _several_decisions(self, header: Header, packet: Packet, wide: Header) -> Change | None:
        """A change with all the decisions that V1 and V2 take in `header`, unless both take every one."""
        before, after = self.evo.decisions(packet)
        seen = self._decisions(header_region(header), packet)
        allowed1, allowed2 = (
            (first, *(action for action in ACTIONS if action in seen[of_v1] and action != first))
            for of_v1, first in ((True, before), (False, after))
        )
        if not header or len(allowed1) == len(allowed2) == len(ACTIONS):
            return None
        header = self._widen(header, {}, [], allowed1, allowed2, wide)
        return Change(header, before, after, (), False, (packet,), allowed1[1:], allowed2[1:])

    def _decisions(self, region: symbolic.Region, packet: Packet) -> dict[bool, dict[str, Packet]]:
        """The decisions that V1 (True) and V2 take in a region, those of `packet` first, each with a packet."""
        seen: dict[bool, dict[str, Packet]] = {
            of_v1: {self.evo.decisions(packet)[0 if of_v1 else 1]: packet} for of_v1 in (True, False)
        }
        while True:
            queries = [Query(region, tuple(seen[of_v1]), of_v1) for of_v1 in seen if len(seen[of_v1]) < len(ACTIONS)]
            new = [(query, other) for query, other in zip(queries, self.evo.find(queries)) if other is not None]
            if not new:
                return seen
            for query, other in new:
                seen[query.of_v1][self.evo.decisions(other)[0 if query.of_v1 else 1]] = other

    def _hidden_split(self, packet: Packet) -> str:
        """
        Why no change describes `packet`, when its header alone does not fix the decisions: the other
        decisions that each version takes for the same header, and what else differs in those packets.
        """
        seen = self._decisions(header_region(_point(packet)), packet)
        if all(len(decisions) == 1 for decisions in seen.values()):
            return ""
        texts, hidden = [], []
        for of_v1, decisions in seen.items():
            parts = [next(iter(decisions)).upper()]
            for decision, other in itertools.islice(decisions.items(), 1, None):
                fields = _hidden_fields(packet, other)
                hidden += [name for name in fields if name not in hidden]
                parts.append(
                    f"{decision.upper()} by {self.evo.decider(other, of_v1)} with another {' and '.join(fields)}"
                    if fields else f"{decision.upper()} by {self.evo.decider(other, of_v1)}"
                )
            texts.append(f"{'V1' if of_v1 else 'V2'} decides {', or '.join(parts)}")
        names = [f"the {name}" for name in hidden]
        what = " and ".join([", ".join(names[:-1]), names[-1]] if len(names) > 1 else names) or "other fields"
        return (
            f" For the same header (addresses, ports, protocol, interfaces, state, TCP flags and source MAC "
            f"address), {'; '.join(texts)}. The decisions "
            f"depend on {what}, which an intent cannot test, so no change with exceptions holds this packet."
        )

    def _arbitrary(self, header: Header) -> bool:
        """
        Whether the header keeps a MAC address or TCP flags that no rule tests: they are those of one
        packet, and the next packet would have other ones.
        """
        mac, flags = header.get("source_mac"), header.get("tcp_flags")
        return (mac is not None and mac not in self._macs) or (flags is not None and flags not in self._flags)

    def _spent(self) -> bool:
        """Whether the search for one change has asked the checker all that it may."""
        return self.evo.questions > self._last_question or (
            self._last_query is not None and self.evo.queries > self._last_query
        )

    def _exceptions(self, header: Header, allowed1: Allowed, allowed2: Allowed) -> list[Header] | None:
        """The headers to remove from `header` so that V1 and V2 only take these decisions, if there are such."""
        exceptions: list[Header] = []
        while len(exceptions) <= _MAX_EXCEPTIONS and not self._spent():
            region = [*header_region(header), *_outside(exceptions)]
            found = self.evo.find([Query(region, allowed1, of_v1=True), Query(region, allowed2)])
            packet = next((p for p in found if p is not None), None)
            if packet is None:
                return exceptions
            extended = self._with_exception(packet, header, exceptions, allowed1, allowed2)
            if extended is None:
                return None
            exceptions = extended
        return None

    def _with_exception(
        self, packet: Packet, inside: Header, exceptions: list[Header], allowed1: Allowed, allowed2: Allowed,
        depth: int = 0,
    ) -> list[Header] | None:  # fmt: skip
        """
        `exceptions`, with one more that holds `packet`: besides the packets of the other ones, those
        for which V1, or V2, never takes one of these decisions.
        """
        before, after = self.evo.decisions(packet)
        anything = tuple(ACTIONS)
        others = []
        if before not in allowed1:
            others.append((True, tuple(a for a in ACTIONS if a not in allowed1)))
        if after not in allowed2:
            others.append((False, tuple(a for a in ACTIONS if a not in allowed2)))
        # The conditions of a rule come before the header of the packet alone
        starts = [
            (rule_header(self.evo.ir1 if of_v1 else self.evo.ir2, packet, inside), of_v1, allowed)
            for of_v1, allowed in others
        ]
        starts = [start for start in starts if start[0] != _in_order(inside)]
        starts += [(_point(packet), of_v1, allowed) for of_v1, allowed in others]
        for header, of_v1, allowed in starts:
            extended: list[Header] | None = exceptions
            while extended is not None and len(extended) <= _MAX_EXCEPTIONS:
                if self._spent():
                    return None
                region = [*header_region(header), *_outside(extended)]
                (other,) = self.evo.find([Query(region, allowed, of_v1)])
                if other is None:
                    limits = (allowed, anything) if of_v1 else (anything, allowed)
                    wider = self._widen(header, inside, extended, *limits)
                    if self._arbitrary(wider):
                        # One exception for each MAC address or set of flags: there is no end to them
                        return None
                    return _merge_all([*extended, wider], merge_headers)
                decisions = self.evo.decisions(other)
                if (decisions[0] in allowed1 and decisions[1] in allowed2) or depth == _MAX_NESTED_EXCEPTIONS:
                    break
                # This packet has to be excluded too, for another reason, such as an earlier rule
                extended = self._with_exception(other, inside, extended, allowed1, allowed2, depth + 1)
        return None

    def _candidates(self, header: Header, name: str) -> list[Any]:
        """Wider tests of a field, the best one first; None is no test. Ports and states are to be added."""
        value = header[name]
        match FIELDS[name]:
            case "src" | "dst" if len(value) == 1:
                ((lo, hi),) = value
                sizes = [1 << (32 - length) for length in range(1, 32 - (hi - lo).bit_length())]
                return [None, *(((lo // size * size, lo // size * size + size - 1),) for size in sizes)]
            case "dport" | "sport":
                return [None, *(atom for atom in self._ports[name] if _union(value, atom) != value)]
            case "state":
                return [None, *((state,) for state in STATES if state not in value)]
            case "icmp" if value[1] is not None:
                return [None, (value[0], None)]
            case "tcp_flags":
                mask, flags = value
                weaker = [t for t in self._flags if t[0] & ~mask == 0 and flags & t[0] == t[1] and t != value]
                return [None, *weaker]
        return [None]

    def _widen(
        self, header: Header, inside: Header, exceptions: list[Header], allowed1: Allowed, allowed2: Allowed,
        within: Header | None = None,
    ) -> Header:  # fmt: skip
        """
        Widen one field after the other, as long as V1 and V2 only take these decisions in `inside`. With
        `within`, a header that holds `header`, a field that `within` tests only gets that test.
        """
        rest = [*header_region(inside)[1:], *_outside(exceptions)]
        todo = {name: self._candidates(header, name) for name in self._WIDENING_ORDER if name in header}
        bounds = within or {}
        todo = {name: [bounds[name]] if name in bounds else values for name, values in todo.items()}
        todo = {name: values for name, values in todo.items() if values != [header[name]]}
        # Past the limit on the questions, the header stays as wide as it is
        while todo and not self._spent():
            tries = [(name, value) for name, values in todo.items() for value in values]
            queries = []
            for name, value in tries:
                wider = {key: old for key, old in header.items() if key != name}
                if value is not None:
                    wider[name] = value
                region = [*header_region(wider), *rest]
                queries += [Query(region, allowed1, of_v1=True), Query(region, allowed2)]
            needed = [query for query in queries if len(query.allowed) < len(ACTIONS)]
            answers = iter(self.evo.find(needed))
            holds = [len(query.allowed) == len(ACTIONS) or next(answers) is None for query in queries]
            # What fails for this header also fails for a wider one
            kept: dict[str, list[Any]] = {}
            for (name, value), ok1, ok2 in zip(tries, holds[::2], holds[1::2]):
                if ok1 and ok2:
                    kept.setdefault(name, []).append(value)
            if not kept:
                break
            name, values = next(iter(kept.items()))
            if values[0] is None:
                header = {key: old for key, old in header.items() if key != name}
            elif name in bounds:
                header = {**header, name: values[0]}
            elif FIELDS[name] in ("dport", "sport"):
                header = {**header, name: _union(header[name], *values)}
            elif name == "state":
                header = {**header, name: tuple(s for s in STATES if s in header[name] or (s,) in values)}
            else:
                header = {**header, name: values[0]}
            del kept[name]
            todo = kept
        return _in_order(header)


def _without_repeated_tests(change: Change) -> Change:
    """The change, where an exception does not say again what the change says."""
    exceptions = []
    for exception in change.exceptions:
        short = {name: value for name, value in exception.items() if change.header.get(name) != value}
        exceptions.append(short or exception)
    return replace(change, exceptions=tuple(exceptions))


def _sorted_changes(changes: Iterable[Change]) -> list[Change]:
    """Openings first, then related changes next to each other."""

    def key(change: Change) -> tuple[Any, ...]:
        header = change.header
        return (
            change.after != "accept", change.before != "accept", change.before, change.after,
            header.get("in_interface", ""), header.get("out_interface", ""),
            [STATES.index(state) for state in header.get("state", ())], header.get("proto", -1),
            header.get("dst_port", ()), header.get("src_port", ()), header.get("icmp_type", (-1,))[0],
            header.get("source_cidr", ((-1, MAX_IP),)), header.get("destination_cidr", ((-1, MAX_IP),)),
            repr((header, change.exceptions)),
        )  # fmt: skip

    def exception_key(header: Header) -> tuple[Any, ...]:
        return [name in header for name in FIELDS], repr(list(header.values())) if len(header) > 1 else "", (
            [*header.values()] if len(header) == 1 else []
        )

    ordered = [replace(c, exceptions=tuple(sorted(c.exceptions, key=exception_key))) for c in changes]
    return sorted(ordered, key=key)


# --- What a reviewer reads --------------------------------------------------------------------


class InferredIntent(dict[str, Any]):
    """An intent ready to dump as YAML, with the remarks and the comments that its file should carry."""

    nothing = "No changed decision"

    def __init__(self, data: dict[str, Any], notes: Iterable[str] = (), body: str = "") -> None:
        super().__init__(data)
        self.notes = list(notes)
        self.body = body            # the YAML text, with a comment for each change


def _packet_for(rule: FwRule, packet: Packet) -> Packet:
    """`packet`, changed to satisfy the conditions that an intent can express, where it does not."""
    for cond in rule.conditions:
        if cond.negated or cond.holds(packet):
            continue
        match cond.kind:
            case "src":
                packet = replace(packet, src_ip=cond.args[0])
            case "dst":
                packet = replace(packet, dst_ip=cond.args[0])
            case "dport" | "ports" if cond.args[0]:
                packet = replace(packet, dst_port=cond.args[0][0][0])
            case "sport" if cond.args[0]:
                packet = replace(packet, src_port=cond.args[0][0][0])
            case "proto":
                packet = replace(packet, proto=cond.args[0])
            case "in_iface":
                packet = replace(packet, in_iface=cond.args[0])
            case "out_iface":
                packet = replace(packet, out_iface=cond.args[0])
            case "state":
                packet = replace(packet, conn_state=cond.args[0][0])
            case "icmp":
                packet = replace(packet, icmp_type=cond.args[0], icmp_code=cond.args[1] or 0)
            case "tcp_flags":
                packet = replace(packet, tcp_flags=packet.tcp_flags & ~cond.args[0] | cond.args[1])
            case "src_mac":
                packet = replace(packet, src_mac=cond.args[0])
    return packet


def _rule_may_meet(rule: FwRule, header: Header, packet: Packet) -> bool:
    met = _packet_for(rule, packet)
    tests = (_test_of(c, met) for c in rule.conditions if c.kind != "state" or not c.negated)
    return all(test is None or intersection(header, dict([test])) is not None for test in tests)


def _samples(evo: Evolution, change: Change) -> list[Packet]:
    """Packets of the change whose decision changes, with one for each rule that may decide, if it is easy to find."""
    region = ["and", evo.possible, change.region()]
    start = change.witnesses[0]
    packets = dict.fromkeys(change.witnesses)
    for ir, decision in ((evo.ir1, change.before), (evo.ir2, change.after)):
        for rule in ir.modeled_rules:
            if rule.action == decision and _rule_may_meet(rule, change.header, start):
                packets[_packet_for(rule, start)] = None
    return [p for p in packets if symbolic.is_packet_in_region(region, p) and len({*evo.decisions(p)}) == 2]


def _deciders(evo: Evolution, of_v1: bool, packets: list[Packet]) -> list[FwRule | None]:
    """The rules that decide for the packets, in the order of the file; None stands for the policy."""
    rules = [*(evo.ir1 if of_v1 else evo.ir2).modeled_rules]
    places = {id(rule): index for index, rule in enumerate(rules)}
    found = {places.get(id(evo.evaluated(packet)[0 if of_v1 else 1][1]), len(rules)) for packet in packets}
    return [rules[index] if index < len(rules) else None for index in sorted(found)]


def _deciders_text(evo: Evolution, rules: list[FwRule | None], of_v1: bool) -> str:
    policy = (evo.ir1 if of_v1 else evo.ir2).default_policy.upper()
    texts = [f"`{rule.text}`" if rule else f"the {evo.chain} policy ({policy})" for rule in rules]
    more = len(texts) - _LISTED_RULES
    return ", ".join(texts[:_LISTED_RULES]) + (f" and {more} more rule{'s' if more > 1 else ''}" if more > 0 else "")


def _bypassed(evo: Evolution, packets: list[Packet]) -> bool:
    """
    Whether a blocking rule of V1 is still in V2 and no longer decides, because another rule now comes
    first. An opening that is only an exception to a wider blocking rule is the normal case, so it
    does not count, unless its rule was already in V1: then one of the two has moved.
    """
    for packet in packets:
        (_, old), (_, new) = evo.evaluated(packet)
        if old is None or old not in [*evo.ir2.modeled_rules]:
            continue
        accepted, blocked = rule_header(evo.ir2, packet), rule_header(evo.ir1, packet)
        if (new is not None and new in [*evo.ir1.modeled_rules]) or intersection(accepted, blocked) != accepted:
            return True
    return False


def _unchanged_text(evo: Evolution, change: Change) -> str:
    """Why some packets of a partial change keep their decision."""
    text = "Partial: some packets of this region keep their decision, for a reason that no field shows"
    region = change.region()
    for packet in evo.find([Query(region, (change.before,), of_v1=True), Query(region, (change.after,))]):
        if packet is not None and len({*evo.decisions(packet)}) == 1:
            return f"{text}. V1 then decides by {evo.decider(packet, of_v1=True)}, V2 by {evo.decider(packet)}"
    return text


def _state_text(evo: Evolution, change: Change) -> str:
    """What else the decisions of a change with several of them depend on."""
    region, start = change.region(), change.witnesses[0]
    hidden: list[str] = []
    for of_v1, allowed in ((True, change.allowed1), (False, change.allowed2)):
        # A packet for each of the other decisions
        queries = [Query(region, tuple(a for a in ACTIONS if a != other), of_v1) for other in allowed[1:]]
        for packet in evo.find(queries):
            if packet is not None:
                hidden += [name for name in _hidden_fields(start, packet) if name not in hidden]
    names = [f"the {name}" for name in hidden]
    if not names:
        return (
            "One change for the whole region: each version takes one of the decisions listed, according to "
            "fields that the change does not test, and some packets may keep their decision"
        )
    what = " and ".join([", ".join(names[:-1]), names[-1]] if len(names) > 1 else names)
    return (
        f"The decisions of this region also depend on {what}, which no field shows: each version takes one of "
        "the decisions listed, and some packets may keep their decision"
    )


def _scalar(value: Any) -> str:
    """A value on one line of YAML."""
    return yaml.safe_dump(value, default_flow_style=True, width=float("inf"), allow_unicode=True).split("\n")[0]


def _services(header: Header) -> str:
    """The names of the well-known ports of a header."""
    ports = [
        lo for name in ("dst_port", "src_port") for lo, hi in header.get(name, ()) if lo == hi and lo in _SERVICES
    ]
    if len(ports) == 1:
        return _SERVICES[ports[0]]
    return ", ".join(f"{port} {_SERVICES[port]}" for port in dict.fromkeys(ports))


def _comment(text: str) -> str:
    # A remark stays on one line, so that none of its text can leave the comment
    return f"# {' '.join(text.split())}"


def _named_ports(header: Header) -> str:
    return f"  {_comment(names)}" if (names := _services(header)) else ""


def _header_data(header: Header) -> dict[str, Any]:
    return {name: field_value(name, value) for name, value in header.items()}


def _change_data(change: Change) -> dict[str, Any]:
    decisions = [allowed[0] if len(allowed) == 1 else list(allowed) for allowed in (change.allowed1, change.allowed2)]
    data = {**_header_data(change.header), "from": decisions[0], "to": decisions[1]}
    if change.partial:
        data["partial"] = True
    if change.exceptions:
        data["except"] = [_header_data(header) for header in change.exceptions]
    return data


def _block(name: str, value: Any) -> list[str]:
    """A field, on one line, or with one value per line when there are many."""
    if isinstance(value, list) and len(value) > _LISTED_VALUES:
        return [f"{name}:", *(f"  - {_scalar(item)}" for item in value)]
    return [f"{name}: {_scalar(value)}"]


def _exception_text(header: Header) -> list[str]:
    data = _header_data(header)
    if all(len(_block(name, value)) == 1 for name, value in data.items()):
        return [f"  - {_scalar(data)}{_named_ports(header)}"]
    first, *lines = [line for name, value in data.items() for line in _block(name, value)]
    return [f"  - {first}", *(f"    {line}" for line in lines)]


def _change_text(change: Change, comments: list[str]) -> str:
    lines = [f"  {_comment(text)}" for text in comments]
    fields = []
    for name, value in change.header.items():
        first, *more = _block(name, field_value(name, value))
        names = _named_ports({name: value}) if name in ("dst_port", "src_port") else ""
        fields += [first + names, *more]
    data = _change_data(change)
    fields += [f"from: {_scalar(data['from'])}", f"to: {_scalar(data['to'])}"]
    if change.partial:
        fields.append("partial: true")
    if change.exceptions:
        fields.append("except:")
        fields += [line for header in change.exceptions for line in _exception_text(header)]
    return "\n".join([*lines, f"  - {fields[0]}", *(f"    {text}" for text in fields[1:])]) + "\n"


def _numbers(indices: list[int]) -> str:
    """Such as `change 2` or `changes 1, 3 to 7`."""
    groups: list[list[int]] = []
    for index in indices:
        if groups and index == groups[-1][1] + 1:
            groups[-1][1] = index
        else:
            groups.append([index, index])
    texts = [str(lo) if lo == hi else f"{lo} to {hi}" for lo, hi in groups]
    return f"change{'s' if len(indices) > 1 else ''} {', '.join(texts)}"


def _render(
    evo: Evolution, changes: list[Change], notes: list[str], state_changes: str | None = None
) -> InferredIntent:
    """The intent as a reviewer reads it."""
    moved: list[int] = []
    open_to_all: list[int] = []
    blocks = []
    for index, change in enumerate(changes, start=1):
        samples = _samples(evo, change)
        old, new = (_deciders(evo, of_v1, samples) for of_v1 in (True, False))
        comments = [f"{index}. V1: {_deciders_text(evo, old, True)}", f"V2: {_deciders_text(evo, new, False)}"]
        if change.after == "accept":
            if _bypassed(evo, samples):
                moved.append(index)
                comments.append("WARNING: the blocking rule of V1 is still in V2, but another rule decides before it")
            if "source_cidr" not in change.header and "new" in change.header.get("state", ("new",)):
                open_to_all.append(index)
        if change.partial:
            comments.append(_unchanged_text(evo, change))
        if change.mixed:
            comments.append(_state_text(evo, change))
        blocks.append(_change_text(change, comments))
    warnings = []
    if moved:
        warnings.append(
            f"WARNING: {_numbers(moved)}: traffic becomes accepted although the rule that blocked it is still in V2, "
            "because another rule now decides before it"
        )
    if open_to_all:
        warnings.append(f"WARNING: {_numbers(open_to_all)}: new connections become accepted from any source address")
    data: dict[str, Any] = {"chain": evo.chain, "changes": [_change_data(change) for change in changes]}
    state = ""
    if state_changes is not None:
        data["state_changes"] = state_changes
        state = f"\nstate_changes: {state_changes}\n"
    return InferredIntent(
        data, [*warnings, *notes], f"chain: {evo.chain}\n\nchanges:\n" + "\n".join(blocks) + state
    )


def _other_chains(v1: Path, v2: Path, chain: str) -> Iterator[str]:
    """Remarks on the built-in chains that the intent says nothing about."""
    text = v1.read_text(encoding="utf-8") + v2.read_text(encoding="utf-8")
    for other in firewall.BUILTIN_CHAINS:
        if other == chain or not re.search(rf"\b{other}\b", text):
            continue
        try:
            packet = Evolution(v1, v2, other).find_change(["none"], inside=False)
        except (ValueError, OutsideFragment) as exc:
            yield f"The chain {other} was not compared: {exc}"
            continue
        if packet is not None:
            yield f"Decisions of the chain {other} also change. This file does not describe them: use `--chain {other}`"


def infer_intent(
    v1: Path, v2: Path, chain: str = "INPUT", max_changes: int = DEFAULT_MAX_CHANGES,
    time_limit_s: float | None = DEFAULT_TIME_LIMIT_S,
) -> InferredIntent:  # fmt: skip
    """
    The changes between two rulesets, as an intent for a developer to review. It is empty when no
    decision changes. Raises `ValueError` when no certified intent is found, or none within
    `time_limit_s` seconds of inference; the verification of the result comes after.
    """
    if max_changes < 1:
        raise ValueError(f"The limit on the number of changes must be at least 1; got {max_changes}")
    if time_limit_s is not None and time_limit_s <= 0:
        raise ValueError(f"The time limit must be more than 0 seconds; got {time_limit_s:g}")
    evo = Evolution(v1, v2, chain)
    evo.leave_out_silent_rules(True)
    usual = evo.in_usual_state()
    if usual is not evo:
        usual.leave_out_silent_rules(True)
    if time_limit_s is not None:
        evo.deadline = usual.deadline = time.monotonic() + time_limit_s
    inference = _Inference(evo, max_changes, None if usual is evo else _Inference(usual, max_changes))
    # The other chains meanwhile: most of the time of the inference is the checker's
    pool = ThreadPoolExecutor(1)
    other_chains = pool.submit(lambda: list(_other_chains(v1, v2, chain)))
    pool.shutdown(wait=False)
    try:
        changes = inference.run()
    except OutsideFragment as exc:
        raise ValueError(f"Cannot infer an intent, because the symbolic checker does not cover the input: {exc}") from None
    except OutOfTime:
        found = f" Changes found so far: {_changes_text(inference.changes)}" if inference.changes else ""
        raise ValueError(
            f"No intent was found in {time_limit_s:g} s, so none is written. Raise `--time-limit`, or compare "
            f"versions that are closer.{found}"
        ) from None
    evo.deadline = None
    notes = other_chains.result()
    # Verify what the file says about the whole rulesets, not what the inference holds. The checker
    # works on it while the comments of the file are written
    whole = copy.copy(evo)
    whole.leave_out_silent_rules(False)
    if not changes:
        if (changed := whole.find_state_change([], inside=False)) is not None:
            notes = [*notes, f"No decision changes, but the persistent state does: {whole.state_text(changed)}"]
        return InferredIntent({}, notes)
    data: dict[str, Any] = {"chain": evo.chain, "changes": [_change_data(change) for change in changes]}
    # The persistent state: a change inside the changes is allowed by the intent; one outside them is
    # found by the verification, which compares the persistent state there, and stops the inference
    if (inside := whole.find_state_change(changes, inside=True)) is not None:
        data["state_changes"] = "allowed"
        text = whole.state_text(inside)
        notes = [*notes, f"The persistent state changes in the changes (`state_changes: allowed`): {text}"]
    with ThreadPoolExecutor(1) as pool:
        problem = ChangesProblem.of(whole, parse_intent(copy.deepcopy(data)))
        verified = pool.submit(problem.verify, symbolic.COMPILED)
        intent = _render(evo, changes, notes, data.get("state_changes"))
        report = verified.result()
    if yaml.safe_load(intent.body) != data:
        raise symbolic.SymbolicEngineError("internal error: the file of the intent does not say what was verified")
    if problem.no_answer is not None:
        raise ValueError(
            f"The inferred intent could not be verified, so it is not written: {problem.no_answer}. Raise the "
            f"time limit of the checker with the environment variable {TIMEOUT_ENV_VAR} (in seconds), or "
            "compare versions that are closer."
        )
    if not report.passed and problem.state_regression is not None:
        raise ValueError(
            f"Some packets keep their decision but change the persistent state, so no intent with `changes` "
            f"describes the difference: {whole.state_text(problem.state_regression)}"
        )
    if not report.passed:
        failed = "; ".join(f"{o.description}: {o.counterexample or o.error_detail}" for o in report.obligations if not o.passed)
        raise ValueError(f"The inferred intent is not certified, so it is not written. {failed}")
    return intent

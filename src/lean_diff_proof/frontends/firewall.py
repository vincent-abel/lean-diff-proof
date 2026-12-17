"""
Frontend 2: Real iptables & nftables Firewall Rules -> Human YAML Spec + Lean 4 Proofs.

Conditions of an iptables rule (`supported_matches` lists every module with its status):
  - exact: a function of the fields of the packet, of its connection or of its socket;
  - environment: a function of the kernel state that the packet finds (marks, token buckets,
    `recent` lists, connection counts, address classes). This state is unknown: the proofs hold for
    every value, the same in V1 and V2. Evaluation updates it as the kernel does, so a rule sees
    what the earlier ones changed (a token taken, an address recorded, a mark set);
  - opaque: a module that the model does not know. Its result is an unknown truth value, over which
    the proofs quantify, the same in V1 and V2. A module whose result can change from one
    evaluation to the next gets a new value each time.
  Conditions keep the order in which the kernel evaluates them wherever it matters: the protocol,
  addresses and interfaces first, then the match modules as written.
  Packets are whole datagrams: connection tracking reassembles fragments before the chain.

Token buckets:
  Each `limit` rule has its own bucket, identified by the text of the match and its occurrence
  number in the ruleset. `hashlimit` matches with the same `--hashlimit-name` share one bucket.

Targets:
  ACCEPT, DROP and REJECT decide. `-j <chain>` evaluates a user-defined chain, then goes on with the
  next rule if that chain gives no verdict; `-g <chain>` evaluates it in place of the rest of the
  calling chain. RETURN leaves a user-defined chain, and applies the policy in a built-in chain. LOG,
  MARK and the other targets of `CONTINUE_TARGETS` give no verdict: evaluation goes on. So does a
  rule without a target, whose matches still act on the state.

Chains:
  One built-in chain of the filter table is analysed: INPUT, or the `chain` of the intent file. The
  model holds this chain and the user-defined chains that it can reach. iptables lines about other
  chains or other tables cannot change its decision and are ignored.
  The Lean file contains the chains as written; jumps are evaluated in Lean, never unfolded here.
  A loop of calls raises in both modes (iptables refuses it too), because it has no call depth. Lean
  checks that the computed depth covers every call, so a wrong depth fails instead of passing.

Fail-closed parsing:
  By default, any rule of these chains that the model cannot represent raises
  `UnsupportedFirewallRuleError`: jumps to chains that do not exist, QUEUE and NAT targets, unknown
  flags, IPv6 addresses, and commands that edit a chain in place (`-I`, `-D`, `-R`, `-F`).
  With `allow_skip=True` (for example to audit a real-world dump), the whole rule is left out
  of the model and recorded in `ir.skipped_rules`; any result then holds only for the modeled
  subset. A rule is never modeled with part of its conditions removed.

  The policy of the analysed chain must be explicit in the file; a missing policy raises in both modes.

nftables chain scoping:
  Only the base chain declared `type filter hook input` in an `ip` or `inet` table feeds the
  model. Every other chain is outside the INPUT model and ignored. Two input-hook filter chains,
  or an nftables input chain mixed with iptables INPUT rules, raise in both modes.

Safety claim:
  Every packet of the delta gets the expected action in V2. A rule ahead of the change that decides
  otherwise makes this claim fail, with a counterexample that names the rule. With
  `preserve_earlier_rules: true` in the `delta` of the intent, the claim is about the packets that
  reach the change; those that an earlier rule decides, or that no call brings to the changed
  chain, keep their V1 decision. This needs a change in a single chain.
  With `limit: <rate>` and `over_limit_action: <action>` in the `delta`, the expected action is the
  one of the packets that find a token in the bucket of the changed `limit` or `hashlimit` rule that
  has this rate; the other packets get `over_limit_action`.

Every generated Lean file instantiates `DiffProve.DiffContract` and proves
`DiffProve.CertifiedEvolution`. In compositional mode each proof first tries a linear-time
decidable check of `DiffProve.Network`, then `grind` on the rules that matter. A change that writes a
part of the state is checked against the rules that read it later; if there are any, the proof
evaluates the whole chains, which is tried only on small rulesets.
  - `evalChain_same_outside`, `evalChain_same_outside_ordered`, `evalChain_window_congr` (Stage 2)
  - `evalChain_always` / `evalChain_skip_unmatched_prefix` (Stage 1a)
  - `evalChain_invariant_decide` (security invariants)
"""

from __future__ import annotations

import ipaddress
import itertools
import re
import shlex
from collections import Counter, deque
from collections.abc import Callable, Container, Iterable, Iterator
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any

import yaml


PROTOCOLS = ("tcp", "udp", "icmp")      # protocols accepted in an intent file
ACTIONS = ("accept", "drop", "reject")
BUILTIN_CHAINS = ("INPUT", "FORWARD", "OUTPUT")     # of the filter table
STATES = ("new", "established", "related", "invalid", "untracked")
MAX_PORT = 65535
MAX_IP = 0xFFFFFFFF

# Names that iptables resolves by itself or through /etc/protocols; the first name of a number is the
# one shown. The pseudo protocols of number 0 mean any protocol.
PROTO_NUMBERS = {
    "icmp": 1, "igmp": 2, "ggp": 3, "ipencap": 4, "ip-encap": 4, "st": 5, "tcp": 6, "egp": 8, "igp": 9,
    "pup": 12, "udp": 17, "hmp": 20, "xns-idp": 22, "rdp": 27, "iso-tp4": 29, "dccp": 33, "xtp": 36,
    "ddp": 37, "idpr-cmtp": 38, "ipv6": 41, "ipv6-route": 43, "ipv6-frag": 44, "idrp": 45, "rsvp": 46,
    "gre": 47, "esp": 50, "ipsec-esp": 50, "ah": 51, "ipsec-ah": 51, "skip": 57, "ipv6-icmp": 58,
    "icmpv6": 58, "ipv6-nonxt": 59, "ipv6-opts": 60, "rspf": 73, "cphb": 73, "vmtp": 81, "eigrp": 88,
    "ospf": 89, "ospfigp": 89, "ax.25": 93, "ipip": 94, "etherip": 97, "encap": 98, "pim": 103,
    "ipcomp": 108, "vrrp": 112, "l2tp": 115, "isis": 124, "sctp": 132, "fc": 133, "mobility-header": 135,
    "ipv6-mh": 135, "mh": 135, "udplite": 136, "mpls-in-ip": 137, "manet": 138, "hip": 139, "shim6": 140,
    "wesp": 141, "rohc": 142, "ethernet": 143,
}  # fmt: skip
ANY_PROTOCOL = ("all", "ip", "hopopt", "0")
TCP_FLAGS = {"FIN": 1, "SYN": 2, "RST": 4, "PSH": 8, "ACK": 16, "URG": 32}
# ICMP type names of iptables -> (type, code); no code means any code
ICMP_TYPES: dict[str, tuple[int, int | None]] = {
    "echo-reply": (0, None), "pong": (0, None),
    "destination-unreachable": (3, None), "network-unreachable": (3, 0), "host-unreachable": (3, 1),
    "protocol-unreachable": (3, 2), "port-unreachable": (3, 3), "fragmentation-needed": (3, 4),
    "source-route-failed": (3, 5), "network-unknown": (3, 6), "host-unknown": (3, 7),
    "network-prohibited": (3, 9), "host-prohibited": (3, 10), "tos-network-unreachable": (3, 11),
    "tos-host-unreachable": (3, 12), "communication-prohibited": (3, 13),
    "host-precedence-violation": (3, 14), "precedence-cutoff": (3, 15),
    "source-quench": (4, None),
    "redirect": (5, None), "network-redirect": (5, 0), "host-redirect": (5, 1),
    "tos-network-redirect": (5, 2), "tos-host-redirect": (5, 3),
    "echo-request": (8, None), "ping": (8, None),
    "router-advertisement": (9, None), "router-solicitation": (10, None),
    "time-exceeded": (11, None), "ttl-exceeded": (11, None), "ttl-zero-during-transit": (11, 0),
    "ttl-zero-during-reassembly": (11, 1),
    "parameter-problem": (12, None), "ip-header-bad": (12, 0), "required-option-missing": (12, 1),
    "timestamp-request": (13, None), "timestamp-reply": (14, None),
    "address-mask-request": (17, None), "address-mask-reply": (18, None),
}  # fmt: skip
# IANA service names that iptables accepts as ports. Names whose port depends on the protocol are
# left out, so that the table does not need the `-p` of the rule.
SERVICE_PORTS = {
    "ftp-data": 20, "ftp": 21, "ssh": 22, "telnet": 23, "smtp": 25, "domain": 53, "bootps": 67, "bootpc": 68,
    "tftp": 69, "http": 80, "www": 80, "kerberos": 88, "pop3": 110, "sunrpc": 111, "ntp": 123, "netbios-ns": 137,
    "netbios-dgm": 138, "netbios-ssn": 139, "imap": 143, "imap2": 143, "snmp": 161, "snmp-trap": 162,
    "snmptrap": 162, "bgp": 179, "ldap": 389, "https": 443, "microsoft-ds": 445, "isakmp": 500, "submission": 587,
    "ipp": 631, "ldaps": 636, "domain-s": 853, "rsync": 873, "ftps-data": 989, "ftps": 990, "imaps": 993,
    "pop3s": 995, "openvpn": 1194, "ms-sql-s": 1433, "ms-sql-m": 1434, "nfs": 2049, "mysql": 3306,
    "ipsec-nat-t": 4500, "sip": 5060, "sip-tls": 5061, "mdns": 5353, "postgresql": 5432,
}  # fmt: skip


class UnsupportedFirewallRuleError(ValueError):
    """Raised when a firewall file contains a construct that the model cannot represent."""


Ranges = tuple[tuple[int, int], ...]
# A part of the environment: canonical text of the match, occurrence number in the ruleset
MatchKey = tuple[str, int]
# The changes made so far to what an opaque match reads; mirrors `State.version`
History = tuple[str, ...]
RecentEntry = tuple[tuple[int, ...], bool]      # age of each hit in seconds; whether the TTL is the same
SetElement = tuple[int, ...]                    # an element of an ip set: addresses and ports

MAX_U32 = 0xFFFFFFFF
NO_OWNER = MAX_U32 + 1                  # `uid` and `gid` of a packet without a socket owner
ADDRESS_TYPES = (
    "UNSPEC", "UNICAST", "LOCAL", "BROADCAST", "ANYCAST", "MULTICAST", "BLACKHOLE", "UNREACHABLE", "PROHIBIT",
    "THROW", "NAT", "XRESOLVE",
)  # fmt: skip
PACKET_TYPES = {"unicast": 0, "host": 0, "broadcast": 1, "bcast": 1, "multicast": 2, "mcast": 2}
CT_STATUS = {"NONE": 0, "EXPECTED": 1, "SEEN_REPLY": 2, "ASSURED": 4, "CONFIRMED": 8}
CT_NAT_STATES = {"snat": 16, "dnat": 32}        # bits of the same status

# Attribute of the packet, of its connection or of its socket -> largest value, label. The names are
# those of `DiffProve.Network.Field`, which has the same bounds.
ATTRIBUTES: dict[str, tuple[int, str]] = {
    "length": (65535, "length"), "ttl": (255, "ttl"), "tos": (255, "tos"), "pktType": (7, "packet_type"),
    "srcType": (11, "source_type"), "dstType": (11, "destination_type"),
    "srcTypeIn": (11, "source_type_on_input"), "dstTypeIn": (11, "destination_type_on_input"),
    "srcTypeOut": (11, "source_type_on_output"), "dstTypeOut": (11, "destination_type_on_output"),
    "socket": (1, "socket"), "uid": (NO_OWNER, "uid_owner"), "gid": (NO_OWNER, "gid_owner"),
    "ctReply": (1, "conn_reply"), "ctStatus": (MAX_U32, "conn_status"), "ctProto": (255, "conn_proto"),
    "ctOrigSrc": (MAX_IP, "conn_original_source"), "ctOrigDst": (MAX_IP, "conn_original_destination"),
    "ctOrigSrcPort": (MAX_PORT, "conn_original_src_port"), "ctOrigDstPort": (MAX_PORT, "conn_original_dst_port"),
    "ctReplSrc": (MAX_IP, "conn_reply_source"), "ctReplDst": (MAX_IP, "conn_reply_destination"),
    "ctReplSrcPort": (MAX_PORT, "conn_reply_src_port"), "ctReplDstPort": (MAX_PORT, "conn_reply_dst_port"),
    "ctExpire": (MAX_U32, "conn_expires_in"),
}  # fmt: skip
# Mirrors `Field.default`; the other attributes are 0
_ATTRIBUTE_DEFAULTS = {
    "length": 60, "ttl": 64, "uid": NO_OWNER, "gid": NO_OWNER,
    **dict.fromkeys(("srcType", "dstType", "srcTypeIn", "dstTypeIn", "srcTypeOut", "dstTypeOut"), 1),
}  # fmt: skip


def _attribute_label(name: str) -> str:
    kind, _, prefix = name.partition(" ")       # `connsFrom 24` and `connsTo 24` have a prefix length
    if prefix:
        return f"connections_{'from' if kind == 'connsFrom' else 'to'}_the_same_/{prefix}"
    return ATTRIBUTES[name][1]


def _attribute_text(name: str, value: int) -> str:
    if name in ("uid", "gid") and value == NO_OWNER:
        return "none"
    if name in ("ctOrigSrc", "ctOrigDst", "ctReplSrc", "ctReplDst"):
        return str(ipaddress.IPv4Address(value))
    if "Type" in name and name != "pktType" and value < len(ADDRESS_TYPES):
        return ADDRESS_TYPES[value]
    return str(value)


@dataclass(frozen=True)
class Packet:
    """
    A packet as a filter chain sees it, and the kernel state that it finds. Mirrors
    `DiffProve.Network.Packet`. The tables hold sorted (key, value) pairs; a value that is not
    there is the default one: `_ATTRIBUTE_DEFAULTS`, an empty bucket, no entry.
    """

    src_ip: int
    dst_port: int
    proto: int
    dst_ip: int = 0
    src_port: int = 40000
    in_iface: str = "eth0"
    out_iface: str = ""                 # the INPUT hook has no output interface
    conn_state: str = "new"
    tcp_flags: int = TCP_FLAGS["SYN"]
    icmp_type: int = 8
    icmp_code: int = 0
    src_mac: int | None = None
    attributes: tuple[tuple[str, int], ...] = ()
    mark: int = 0
    connmark: int = 0
    tokens: tuple[tuple[MatchKey, int], ...] = ()       # how many packets like this one each bucket can pay
    recent: tuple[tuple[tuple[MatchKey, int], RecentEntry], ...] = ()       # by list and address
    # The elements that the ip sets hold, by set; mirrors `Packet.sets`
    ip_sets: frozenset[tuple[MatchKey, SetElement]] = frozenset()
    # The kinds of the dimensions of the elements of a set, True for a port; mirrors `Packet.setPorts`
    set_ports: tuple[tuple[MatchKey, tuple[bool, ...]], ...] = ()
    # The opaque matches that hold, with the changes made so far to what they read
    true_opaque: frozenset[tuple[MatchKey, History]] = frozenset()

    @property
    def tracked(self) -> bool:
        return self.conn_state not in ("invalid", "untracked")

    def attribute(self, name: str) -> int:
        return dict(self.attributes).get(name, _ATTRIBUTE_DEFAULTS.get(name, 0))

    def with_attribute(self, name: str, value: int) -> Packet:
        """The packet with another attribute, and the ones that this value implies (see `is_valid`)."""
        values = {**dict(self.attributes), name: value}
        state = self.conn_state
        if name in ("uid", "gid"):
            other = "gid" if name == "uid" else "uid"
            if value == NO_OWNER:
                values[other] = NO_OWNER
            else:
                values["socket"] = 1
                if values.get(other, NO_OWNER) == NO_OWNER:
                    values[other] = 0
        elif name == "socket" and not value:
            values["uid"] = values["gid"] = NO_OWNER
        elif name == "ctReply" and value and state == "new":
            state = "established"
        kept = ((key, v) for key, v in values.items() if v != _ATTRIBUTE_DEFAULTS.get(key, 0))
        return replace(self, conn_state=state, attributes=tuple(sorted(kept)))

    def with_tokens(self, bucket: MatchKey, count: int) -> Packet:
        return replace(self, tokens=tuple(sorted({**dict(self.tokens), bucket: count}.items())))

    def with_recent(self, recent_list: MatchKey, address: int, ages: Iterable[int], same_ttl: bool = True) -> Packet:
        """The packet with an entry of a `recent` list: the age of each hit, and whether the TTL is the same."""
        ages = tuple(sorted(ages))
        entries = {**dict(self.recent), (recent_list, address): (ages, same_ttl and bool(ages))}
        return replace(self, recent=tuple(sorted((key, entry) for key, entry in entries.items() if entry[0])))

    def set_port(self, src: bool) -> int:
        """The port part of an element of an ip set. Mirrors `Packet.setPort`."""
        if self.proto == 1:
            port = self.icmp_type * 256 + self.icmp_code
        elif self.proto in (6, 17, 132, 136):
            port = self.src_port if src else self.dst_port
        else:
            port = 0
        return self.proto * 65536 + port

    def set_key(self, ip_set: MatchKey, dims: tuple[bool, ...]) -> SetElement:
        """The element of the packet in a set, read with the flags `dims` (True for `src`). Mirrors `Packet.setKey`."""
        kinds = dict(self.set_ports).get(ip_set, (False,))
        flags = [*dims, *[False] * len(kinds)]          # never read when `set_dims_ok` fails
        return tuple(
            self.set_port(src) if port else self.src_ip if src else self.dst_ip for port, src in zip(kinds, flags)
        )

    def set_dims_ok(self, ip_set: MatchKey, dims: tuple[bool, ...]) -> bool:
        """Whether the flags give at least as many dimensions as the set has; with fewer, the kernel
        (`ip_set_test`, `ip_set_add`, `ip_set_del`) fails the test and SET changes nothing. The flags
        count as 1 to 6, the numbers that iptables accepts. Mirrors `Packet.setDimsOk`."""
        kinds = dict(self.set_ports).get(ip_set, (False,))
        return len(kinds) <= min(max(len(dims), 1), 6)

    def with_set_member(self, ip_set: MatchKey, element: SetElement, member: bool) -> Packet:
        """The packet whose set `ip_set` holds `element`, or not."""
        members = self.ip_sets | {(ip_set, element)} if member else self.ip_sets - {(ip_set, element)}
        return replace(self, ip_sets=members)

    def is_valid(self) -> bool:
        """Mirrors the relations of `Packet.attrValid`; the bounds hold by construction."""
        uid, gid = self.attribute("uid"), self.attribute("gid")
        return (
            (uid == NO_OWNER) == (gid == NO_OWNER)
            and (uid == NO_OWNER or self.attribute("socket") == 1)
            and not (self.conn_state == "new" and self.attribute("ctReply"))
        )

    def describe(self) -> str:
        """Readable text: the address, port and protocol, then the fields that are not the default."""
        extras = []
        if self.dst_ip:
            extras.append(f"dst={ipaddress.IPv4Address(self.dst_ip)}")
        default = Packet(self.src_ip, self.dst_port, self.proto)
        for name, label in _DESCRIBED_FIELDS.items():
            if getattr(self, name) != getattr(default, name):
                value = getattr(self, name)
                extras.append(f"{label}={'none' if value == '' else value}")
        if self.src_mac is not None:
            extras.append(f"mac={_mac_text(self.src_mac)}")
        extras += [f"{_attribute_label(name)}={_attribute_text(name, value)}" for name, value in self.attributes]
        extras += [f"{name}={value:#x}" for name, value in (("mark", self.mark), ("connmark", self.connmark)) if value]
        for key, count in self.tokens:
            extras.append(f"`{_key_label(key)}` has {count} token{'s' if count != 1 else ''}")
        for (key, address), (ages, same_ttl) in self.recent:
            hits = f"{len(ages)} hit{'s' if len(ages) != 1 else ''}, {', '.join(map(str, ages))} s ago"
            other_ttl = "" if same_ttl else ", with another TTL"
            extras.append(f"`{_key_label(key)}` has {ipaddress.IPv4Address(address)} ({hits}{other_ttl})")
        for key, element in sorted(self.ip_sets):
            kinds = dict(self.set_ports).get(key, (False,))
            extras.append(f"`{_key_label(key)}` holds {_element_text(element, kinds)}")
        for key, kinds in self.set_ports:
            extras.append(f"`{_key_label(key)}` has elements ({', '.join('port' if k else 'address' for k in kinds)})")
        for key, history in sorted(self.true_opaque):
            when = f" (evaluation {len(history) + 1})" if history and not any(history) else ""
            when = when or (f" after {', '.join(f'`{change}`' for change in history)}" if history else "")
            extras.append(f"`{_key_label(key)}` holds{when}")
        text =f"{ipaddress.IPv4Address(self.src_ip)}:{self.dst_port}/{_proto_text(self.proto)}"
        return ", ".join([text, *extras])


_DESCRIBED_FIELDS = {
    "src_port": "sport", "in_iface": "in", "out_iface": "out", "conn_state": "state",
    "tcp_flags": "tcp-flags", "icmp_type": "icmp-type", "icmp_code": "icmp-code",
}  # fmt: skip


def _element_text(element: SetElement, kinds: tuple[bool, ...]) -> str:
    """An element of an ip set: addresses, and ports as `protocol:port`."""
    return ",".join(
        f"{_proto_text(v // 65536)}:{v % 65536}" if port else str(ipaddress.IPv4Address(v))
        for v, port in zip(element, kinds)
    )


def _proto_text(number: int) -> str:
    return next((name for name, n in PROTO_NUMBERS.items() if n == number), str(number))


def _mac_text(address: int) -> str:
    return ":".join(f"{byte:02x}" for byte in address.to_bytes(6, "big"))


def _key_label(key: MatchKey) -> str:
    text, occurrence = key
    return text if occurrence == 1 else f"{text} (occurrence {occurrence})"


@dataclass
class TraversalState:
    """What the rules can change while a packet goes through them. Mirrors `DiffProve.Network.State`."""

    mark: int
    connmark: int
    tokens: dict[MatchKey, int]
    recent: dict[tuple[MatchKey, int], RecentEntry]
    sets: set[tuple[MatchKey, SetElement]] = field(default_factory=set)
    histories: dict[MatchKey, History] = field(default_factory=dict)
    consulted: dict[MatchKey, None] = field(default_factory=dict)       # the buckets read, in order

    @classmethod
    def initial(cls, p: Packet) -> TraversalState:
        return cls(p.mark, p.connmark, dict(p.tokens), dict(p.recent), set(p.ip_sets))


# The connection mark, the token buckets, the `recent` entries and the elements of the ip sets; mirrors
# `DiffProve.Network.Persistent`
Persistent = tuple[
    int, tuple[tuple[MatchKey, int], ...], tuple[tuple[tuple[MatchKey, int], RecentEntry], ...],
    tuple[tuple[MatchKey, SetElement], ...],
]


def persistent_state(state: TraversalState) -> Persistent:
    """
    The part of the final state that the next packets find: the mark of the connection, the buckets, the
    `recent` lists and the ip sets. The packet mark does not persist. Mirrors `DiffProve.Network.State.persistent`:
    a bucket without tokens and an entry without hits nor TTL are the default values, and the order of
    the hits does not count.
    """
    tokens = tuple(sorted(((key, count) for key, count in state.tokens.items() if count), key=repr))
    recent = tuple(sorted(
        ((key, (tuple(sorted(ages)), same_ttl)) for key, (ages, same_ttl) in state.recent.items() if ages or same_ttl),
        key=repr,
    ))  # fmt: skip
    return state.connmark, tokens, recent, tuple(sorted(state.sets))


def _range_text(lo: int, hi: int) -> str:
    """An address range as a CIDR when it is one, else as `first-last`."""
    first, last = ipaddress.IPv4Address(lo), ipaddress.IPv4Address(hi)
    networks = list(ipaddress.summarize_address_range(first, last))
    return str(networks[0]) if len(networks) == 1 else f"{first}-{last}"


def _ports_text(ranges: Ranges) -> str:
    return ",".join(str(lo) if lo == hi else f"{lo}:{hi}" for lo, hi in ranges)


def _in_ranges(ranges: Ranges, value: int) -> bool:
    return any(lo <= value <= hi for lo, hi in ranges)


def _flags_text(mask: int) -> str:
    return ",".join(name for name, bit in TCP_FLAGS.items() if mask & bit) or "NONE"


def _lean_ranges(ranges: Ranges) -> str:
    return "[" + ", ".join(f"⟨{lo}, {hi}⟩" for lo, hi in ranges) + "]"


def _lean_bools(values: Iterable[bool]) -> str:
    return "[" + ", ".join(str(v).lower() for v in values) + "]"


def _flags_text_of_set(dims: tuple[bool, ...]) -> str:
    """The flags of `--match-set` and of SET, such as `src,dst`."""
    return ",".join("src" if src else "dst" for src in dims)


def _lean_chars(text: str) -> str:
    return "[" + ", ".join("'\\{}'".format(c) if c in "'\\" else f"'{c}'" for c in text) + "]"


def _iface_matches(name: str, wildcard: bool, iface: str) -> bool:
    return iface.startswith(name) if wildcard else iface == name


def _attribute_to_lean(name: str) -> str:
    return f"(.{name})" if " " in name else f".{name}"


# Opaque modules whose result depends only on the packet and on settings that no rule changes. Any
# other one gets a new truth value each time it is evaluated.
# `owner` is opaque only for a user or a group given by name, whose number is not in the file.
# The IPv6 modules (`icmp6`, `rt`, `frag`, `hbh`, `dst`, `ipv6header`, `mh`) read the headers of the
# packet, which the filter table never changes.
_STABLE_MODULES = (
    "-f", "ah", "ecn", "esp", "helper", "owner", "physdev", "policy", "realm", "sctp", "string", "tcp", "tcpmss", "u32",
    "icmp6", "rt", "frag", "hbh", "dst", "ipv6header", "mh",
)  # fmt: skip


def _opaque_mode(text: str) -> str:
    """
    What the result of an opaque match depends on: "once" (the same for the whole traversal), or "each"
    (a new one each time). A `set` match with counters is opaque, and its counters change at each
    evaluation.
    """
    module = text.split()[0]
    return "once" if module in _STABLE_MODULES else "each"


# Kind of condition -> arguments. The order is the canonical order of conditions that can be swapped.
CONDITION_KINDS = (
    "src",          # lo, hi
    "dst",          # lo, hi
    "proto",        # number
    "sport",        # ranges
    "dport",        # ranges
    "ports",        # ranges; the source port or the destination port is in them
    "in_iface",     # name, wildcard
    "out_iface",    # name, wildcard
    "state",        # states
    "state_or_nat",     # states, status bits; SNAT and DNAT are bits of the status of the connection
    "tcp_flags",    # mask, comp
    "icmp",         # type, code or None
    "has_src_mac",  # no argument
    "src_mac",      # address
    "attr_in",      # attribute, ranges
    "attr_bits",    # attribute, mask, value
    "attr_any_bit",     # attribute, mask
    "mark",         # mask, value
    "connmark",     # mask, value
    "limit",        # text, occurrence; takes a token from this bucket
    "recent",       # operation, list, destination side, address mask, window or None, hits, TTL check
    "in_set",       # set, flags (True for the source); the element of the packet is in the ip set
    "opaque",       # text, occurrence
)
_Cell = tuple[Any, ...]                 # a part of the state; mirrors `DiffProve.Network.Cell`


@dataclass(frozen=True)
class Condition:
    """One match of a rule. Mirrors `DiffProve.Network.Cond`."""

    kind: str
    args: tuple[Any, ...] = ()
    negated: bool = False

    @property
    def is_counted(self) -> bool:
        """Whether each occurrence of the same text is a match of its own."""
        if self.kind == "limit":
            return not self.args[0].startswith("hashlimit")
        return self.kind == "opaque" and _opaque_mode(self.args[0]) == "each"

    @property
    def key(self) -> MatchKey | None:
        """The part of the environment that this match reads, unless it is an attribute or a mark."""
        if self.kind in ("limit", "opaque"):
            return self.args
        return self.args[1] if self.kind == "recent" else self.args[0] if self.kind == "in_set" else None

    @property
    def reads(self) -> tuple[_Cell, ...]:
        """The parts of the state that decide the result. Mirrors `Cond.reads`."""
        match self.kind:
            case "mark" | "connmark":
                return ((self.kind,),)
            case "limit":
                return (("tokens", self.args),)
            case "recent" if self.args[0] != "set":
                return (("recent", self.args[1]),)
            case "in_set":
                return (("set", self.args[0]),)
            case "opaque":
                return () if _opaque_mode(self.args[0]) == "once" else (("version", self.args),)
        return ()

    @property
    def writes(self) -> tuple[_Cell, ...]:
        """The parts of the state that the evaluation may change. Mirrors `Cond.writes`."""
        if self.kind == "limit":
            return (("tokens", self.args),)
        if self.kind == "recent" and self.args[0] != "check":
            return (("recent", self.args[1]),)
        if self.kind == "opaque" and _opaque_mode(self.args[0]) == "each":
            return (("version", self.args),)
        return ()

    def recent_key(self, p: Packet) -> tuple[MatchKey, int]:
        _, recent_list, dst, mask, *_ = self.args
        return recent_list, (p.dst_ip if dst else p.src_ip) & mask

    def opaque_history(self, state: TraversalState) -> History:
        return () if _opaque_mode(self.args[0]) == "once" else state.histories.get(self.args, ())

    def _test(self, p: Packet, s: TraversalState) -> bool:
        a = self.args
        match self.kind:
            case "src":
                return a[0] <= p.src_ip <= a[1]
            case "dst":
                return a[0] <= p.dst_ip <= a[1]
            case "proto":
                return p.proto == a[0]
            case "sport":
                return _in_ranges(a[0], p.src_port)
            case "dport":
                return _in_ranges(a[0], p.dst_port)
            case "ports":
                return _in_ranges(a[0], p.src_port) or _in_ranges(a[0], p.dst_port)
            case "in_iface":
                return _iface_matches(*a, p.in_iface)
            case "out_iface":
                return _iface_matches(*a, p.out_iface)
            case "state":
                return p.conn_state in a[0]
            case "state_or_nat":
                return p.conn_state in a[0] or (p.tracked and p.attribute("ctStatus") & a[1] != 0)
            case "tcp_flags":
                return p.tcp_flags & a[0] == a[1]
            case "icmp":
                return p.icmp_type == a[0] and a[1] in (None, p.icmp_code)
            case "has_src_mac":
                return p.src_mac is not None
            case "src_mac":
                return p.src_mac == a[0]
            case "attr_in":
                return _in_ranges(a[1], p.attribute(a[0]))
            case "attr_bits":
                return p.attribute(a[0]) & a[1] == a[2]
            case "attr_any_bit":
                return p.attribute(a[0]) & a[1] != 0
            case "mark":
                return s.mark & a[0] == a[1]
            case "connmark":
                return s.connmark & a[0] == a[1]
            case "limit":
                return s.tokens.get(a, 0) > 0
            case "recent":
                operation, *_, window, count, check_ttl = a
                ages, same_ttl = s.recent.get(self.recent_key(p), ((), False))
                hits = sum(window is None or age <= window for age in ages)
                return operation == "set" or (hits >= count and (same_ttl or not check_ttl))
            case "in_set":
                return p.set_dims_ok(*a) and (a[0], p.set_key(*a)) in s.sets
            case "opaque":
                return (a, self.opaque_history(s)) in p.true_opaque
        raise ValueError(f"unknown condition kind {self.kind!r}")

    def holds(self, p: Packet, state: TraversalState | None = None) -> bool:
        """Whether the condition holds in `state`, by default the one that the packet finds."""
        return self._test(p, state or TraversalState.initial(p)) != self.negated

    def evaluate(self, p: Packet, s: TraversalState) -> bool:
        """The result of the condition, after its effect on the state. Mirrors `Cond.holds` and `Cond.after`."""
        result = self.holds(p, s)
        if self.kind == "limit":
            s.consulted[self.args] = None
            s.tokens[self.args] = max(s.tokens.get(self.args, 0) - 1, 0)
        elif self.kind == "recent":
            operation, check_ttl = self.args[0], self.args[-1]
            key = self.recent_key(p)
            ages, same_ttl = s.recent.get(key, ((), False))
            found = bool(ages) and (same_ttl or not check_ttl)
            if operation == "set" or (operation == "update" and result and found):
                s.recent[key] = ((0, *ages), True)
            elif operation == "remove" and found:
                del s.recent[key]
        elif self.kind == "opaque" and _opaque_mode(self.args[0]) == "each":
            s.histories[self.args] = (*s.histories.get(self.args, ()), "")
        return result

    def to_lean(self, ids: dict[MatchKey, int]) -> str:
        a = self.args
        match self.kind:
            case "src" | "dst":
                test = f".{self.kind}Range ⟨{a[0]}, {a[1]}⟩"
            case "proto":
                test = f".proto {a[0]}"
            case "sport" | "dport" | "ports":
                name = {"sport": "srcPorts", "dport": "dstPorts", "ports": "eitherPorts"}[self.kind]
                test = f".{name} {_lean_ranges(a[0])}"
            case "in_iface" | "out_iface":
                name = "inIface" if self.kind == "in_iface" else "outIface"
                test = f".{name} {_lean_chars(a[0])} {str(a[1]).lower()}"
            case "state":
                test = f".states [{', '.join(f'.{s}' for s in a[0])}]"
            case "state_or_nat":
                test = f".statesOrStatus [{', '.join(f'.{s}' for s in a[0])}] {a[1]}"
            case "attr_in":
                test = f".attrIn {_attribute_to_lean(a[0])} {_lean_ranges(a[1])}"
            case "attr_bits" | "attr_any_bit":
                name = "attrBits" if self.kind == "attr_bits" else "attrAnyBit"
                test = f".{name} {_attribute_to_lean(a[0])} {' '.join(map(str, a[1:]))}"
            case "mark" | "connmark":
                test = f".{self.kind} {a[0]} {a[1]}"
            case "limit":
                test = f".limit {ids[a]}"
            case "recent":
                operation, recent_list, dst, mask, window, count, check_ttl = a
                seconds = "none" if window is None else f"(some {window})"
                test = (
                    f".recent .{operation} {ids[recent_list]} {str(dst).lower()} {mask} {seconds} {count} "
                    f"{str(check_ttl).lower()}"
                )
            case "tcp_flags":
                test = f".tcpFlags {a[0]} {a[1]}"
            case "icmp":
                test = f".icmp {a[0]} " + ("none" if a[1] is None else f"(some {a[1]})")
            case "has_src_mac":
                test = ".hasSrcMac"
            case "src_mac":
                test = f".srcMac {a[0]}"
            case "in_set":
                test = f".inSet {ids[a[0]]} {_lean_bools(a[1])}"
            case "opaque":
                test = f".{'opaque' if _opaque_mode(a[0]) == 'once' else 'opaqueEach'} {ids[a]}"
            case _:
                raise ValueError(f"unknown condition kind {self.kind!r}")
        return f"⟨{str(self.negated).lower()}, {test}⟩"

    def to_json(self, ids: dict[MatchKey, int]) -> dict[str, Any]:
        """The same term as `to_lean`, for the protocol of `diffprove-check`."""
        kind, args = self.kind, list(self.args)
        if kind == "limit":
            args = [ids[self.args]]
        elif kind == "recent":
            args[1] = ids[args[1]]
        elif kind == "in_set":
            args = [ids[args[0]], list(args[1])]
        elif kind == "opaque":
            kind = "opaque" if _opaque_mode(args[0]) == "once" else "opaque_each"
            args = [ids[self.args]]
        return {"negated": self.negated, "test": [kind, *args]}

    def describe(self) -> tuple[str, str]:
        """Field name and value of this condition in the YAML specification."""
        a = self.args
        match self.kind:
            case "src" | "dst":
                name, text = ("source" if self.kind == "src" else "destination"), _range_text(*a)
            case "proto":
                name, text = "proto", _proto_text(a[0])
            case "sport" | "dport" | "ports":
                name, text = {"sport": "src_port", "dport": "dst_port", "ports": "port"}[self.kind], _ports_text(a[0])
            case "in_iface" | "out_iface":
                name = "in_interface" if self.kind == "in_iface" else "out_interface"
                text = a[0] + ("+" if a[1] else "")
            case "state":
                name, text = "conn_state", ",".join(a[0]).upper()
            case "state_or_nat":
                nat = [state for state, bit in CT_NAT_STATES.items() if a[1] & bit]
                name, text = "conn_state", ",".join([*a[0], *nat]).upper()
            case "attr_in":
                values = [
                    _attribute_text(a[0], lo) + (f"-{_attribute_text(a[0], hi)}" if lo != hi else "") for lo, hi in a[1]
                ]
                name, text = _attribute_label(a[0]), ",".join(values) or "nothing"
            case "attr_bits":
                name, text = _attribute_label(a[0]), f"{a[2]:#x}/{a[1]:#x}"
            case "attr_any_bit":
                flags = [flag for flag, bit in CT_STATUS.items() if a[1] & bit]
                name, text = _attribute_label(a[0]), ",".join(flags) or "NONE"
            case "mark" | "connmark":
                name, text = self.kind, f"{a[1]:#x}/{a[0]:#x}"
            case "limit":
                name, text = "limit", _key_label(a)
            case "recent":
                operation, recent_list, dst, _, window, count, check_ttl = a
                name, text = "recent", f"{operation} {'destination' if dst else 'source'} in `{_key_label(recent_list)}`"
                if operation in ("check", "update"):
                    text += f", {count} hits or more" + ("" if window is None else f" in {window} s")
                if check_ttl:
                    text += ", same TTL"
            case "tcp_flags":
                name, text = "tcp_flags", f"{_flags_text(a[0])} {_flags_text(a[1])}"
            case "icmp":
                name, text = "icmp_type", str(a[0]) if a[1] is None else f"{a[0]}/{a[1]}"
            case "has_src_mac":
                name, text = "source_mac", "any"
            case "src_mac":
                name, text = "source_mac", _mac_text(a[0])
            case "in_set":
                name, text = "ip_set", f"{_flags_text_of_set(a[1])} in `{_key_label(a[0])}`"
            case "opaque":
                name, text = "opaque", _key_label(a)
            case _:
                raise ValueError(f"unknown condition kind {self.kind!r}")
        return name, f"!{text}" if self.negated else text


def _canonical_order(conditions: Iterable[Condition]) -> tuple[Condition, ...]:
    """
    Sort the conditions by kind, without moving any across one that changes the state: the kernel
    evaluates them in order and stops at the first that is false.
    """
    out: list[Condition] = []
    movable: list[Condition] = []
    for cond in conditions:
        if cond.writes:
            out += [*sorted(movable, key=lambda c: CONDITION_KINDS.index(c.kind)), cond]
            movable = []
        else:
            movable.append(cond)
    return (*out, *sorted(movable, key=lambda c: CONDITION_KINDS.index(c.kind)))


# Change of the state by a target. Mirrors `DiffProve.Network.Update`:
#   ("mark" | "connmark", bits kept, value), ("save_mark" | "restore_mark", bits kept, bits copied),
#   ("set_member", set, flags, True to add the element of the packet or False to delete it)
Effect = tuple[Any, ...]


@dataclass
class FwRule:
    """
    A rule: all its conditions must hold. The properties give the simple view of a rule that has
    at most one condition of a kind; `conditions` is the only complete description.
    """

    conditions: tuple[Condition, ...] = ()
    action: str = "drop"                # one of ACTIONS, "return", "jump", "goto", or "continue" for no verdict
    target: str = field(default="", compare=False)      # name as written, such as "LOG"
    callee: str = ""                    # the chain that a "jump" or a "goto" evaluates
    text: str = field(default="", compare=False)        # the line of the file
    effect: Effect = ()                 # what a "continue" rule changes in the state

    def __post_init__(self) -> None:
        self.conditions = _canonical_order(self.conditions)
        self.target = self.target or self.action.upper()

    def matches(self, packet: Packet, state: TraversalState | None = None) -> bool:
        """Whether the rule matches in `state`, which its conditions change; by default the initial state."""
        state = state or TraversalState.initial(packet)
        return all(c.evaluate(packet, state) for c in self.conditions)

    def apply(self, packet: Packet, state: TraversalState) -> None:
        """Change the state as the target does. Mirrors `Update.apply`."""
        match self.effect:
            case ("mark", keep, value):
                state.mark = state.mark & keep ^ value
            case ("connmark", keep, value) if packet.tracked:
                state.connmark = state.connmark & keep ^ value
            case ("save_mark", keep, mask) if packet.tracked:
                state.connmark = state.connmark & keep ^ (state.mark & mask)
            case ("restore_mark", keep, mask) if packet.tracked:
                state.mark = state.mark & keep ^ (state.connmark & mask)
            case ("set_member", ip_set, dims, add) if packet.set_dims_ok(ip_set, dims):
                element = (ip_set, packet.set_key(ip_set, dims))
                if add:
                    state.sets.add(element)
                else:
                    state.sets.discard(element)

    @property
    def guard(self) -> tuple[Condition, ...]:
        """The conditions ahead of the first one that changes the state. Mirrors `Rule.guard`."""
        return tuple(itertools.takewhile(lambda c: not c.writes, self.conditions))

    @property
    def effect_cells(self) -> tuple[tuple[_Cell, ...], tuple[_Cell, ...]]:
        """The cells that the target reads to write others, and those that it writes."""
        mark, connmark = ("mark",), ("connmark",)
        match self.effect:
            case ("mark", *_):
                return (), (mark,)
            case ("connmark", *_):
                return (), (connmark,)
            case ("save_mark", *_):
                return (mark,), (connmark,)
            case ("restore_mark", *_):
                return (connmark,), (mark,)
            case ("set_member", ip_set, *_):
                return (), (("set", ip_set),)
        return (), ()

    @property
    def writes(self) -> set[_Cell]:
        """The parts of the state that the rule itself may change. Mirrors `Rule.writes`."""
        return {*self.effect_cells[1], *(cell for c in self.conditions for cell in c.writes)}

    def reads_among(self, cells: set[_Cell]) -> set[_Cell]:
        """The cells of `cells` that matter to the rule; none when `Rule.clean` holds."""
        found = {cell for c in self.conditions for cell in c.reads} & cells
        reads, writes = self.effect_cells
        return found if cells.issuperset(writes) else found | (cells & {*reads})

    def _first(self, kind: str) -> Condition | None:
        return next((c for c in self.conditions if c.kind == kind), None)

    def _range(self, kind: str) -> tuple[int, int] | tuple[None, None]:
        cond = self._first(kind)
        return cond.args if cond else (None, None)

    @property
    def src_lo(self) -> int | None:
        return self._range("src")[0]

    @property
    def src_hi(self) -> int | None:
        return self._range("src")[1]

    @property
    def src_cidr(self) -> str | None:
        return _range_text(*self._first("src").args) if self._first("src") else None

    @property
    def src_negated(self) -> bool:
        cond = self._first("src")
        return cond is not None and cond.negated

    @property
    def dst_lo(self) -> int | None:
        return self._range("dst")[0]

    @property
    def dst_hi(self) -> int | None:
        return self._range("dst")[1]

    @property
    def dst_cidr(self) -> str | None:
        return _range_text(*self._first("dst").args) if self._first("dst") else None

    @property
    def dst_port(self) -> int | None:
        """The destination port when the rule names exactly one."""
        cond = self._first("dport")
        if cond is None or cond.negated or len(cond.args[0]) != 1:
            return None
        lo, hi = cond.args[0][0]
        return lo if lo == hi else None

    @property
    def proto(self) -> str | None:
        cond = self._first("proto")
        return _proto_text(cond.args[0]) if cond and not cond.negated else None

    @property
    def conn_state(self) -> str | None:
        """The connection state when the rule names exactly one."""
        cond = self._first("state")
        return cond.args[0][0] if cond and not cond.negated and len(cond.args[0]) == 1 else None


@dataclass
class FirewallIR:
    """
    The filter chains of one file, and the analysed built-in chain. Only the analysed chain and the
    chains it can reach (`called`) are complete: rules that the model cannot represent are left
    out of the other ones, whose content does not matter here.
    """

    chain: str = "INPUT"
    policies: dict[str, str] = field(default_factory=dict)      # explicit policies of the built-in chains
    chains: dict[str, list[FwRule]] = field(default_factory=dict)
    called: tuple[str, ...] = ()        # user-defined chains that `chain` can reach, in order of first call
    depth: int = 0                      # largest number of nested calls
    skipped_rules: list[str] = field(default_factory=list)

    @property
    def default_policy(self) -> str:
        """The policy of the analysed chain, empty until the parser reads an explicit one."""
        return self.policies.get(self.chain, "")

    @property
    def rules(self) -> list[FwRule]:
        """The rules of the analysed chain."""
        return self.chains.setdefault(self.chain, [])

    @property
    def modeled_chains(self) -> dict[str, list[FwRule]]:
        """The rules of the analysed chain and of the chains it can reach."""
        return {name: self.chains.get(name, []) for name in (self.chain, *self.called)}

    @property
    def modeled_rules(self) -> Iterator[FwRule]:
        return itertools.chain.from_iterable(self.modeled_chains.values())

    def _run(self, name: str, packet: Packet, state: TraversalState, path: list[FwRule]) -> str | None:
        """The verdict of one chain, if any. Mirrors `evalCalled`; `path` gets the rules that matter."""
        for rule in self.chains.get(name, ()):
            if not rule.matches(packet, state):
                continue
            if rule.action == "continue":
                if rule.writes:
                    path.append(rule)
                    rule.apply(packet, state)
                continue
            path.append(rule)
            if rule.action == "return":
                return None
            if not rule.callee:
                return rule.action
            verdict = self._run(rule.callee, packet, state, path)
            if verdict or rule.action == "goto":
                return verdict
        return None

    def traverse(self, packet: Packet) -> tuple[str, list[FwRule], TraversalState]:
        """The decision for `packet`, the matching rules that lead to it, in order, and the final state."""
        path: list[FwRule] = []
        state = TraversalState.initial(packet)
        return self._run(self.chain, packet, state, path) or self.default_policy, path, state

    def trace(self, packet: Packet) -> tuple[str, list[FwRule]]:
        """The decision for `packet`, and the matching rules that lead to it, in order."""
        return self.traverse(packet)[:2]

    def evaluate(self, packet: Packet) -> tuple[str, FwRule | None]:
        """The decision for `packet` and the rule that takes it (`None` for the policy)."""
        decision, path = self.trace(packet)
        return decision, path[-1] if path and path[-1].action in ACTIONS else None

    def evaluate_full(self, packet: Packet) -> tuple[str, Persistent]:
        """The decision for `packet` and the persistent state it leaves. Mirrors `evalRulesetFull`."""
        decision, _, state = self.traverse(packet)
        return decision, persistent_state(state)

    def eval_packet(
        self, src_ip: int, dst_port: int, proto: str | int, dst_ip: int = 0, conn_state: str = "new", **fields: Any
    ) -> str:
        """The decision for one packet; `fields` sets the other fields of `Packet`."""
        number = PROTO_NUMBERS[proto] if isinstance(proto, str) else proto
        return self.evaluate(Packet(src_ip, dst_port, number, dst_ip=dst_ip, conn_state=conn_state, **fields))[0]


def cidr_to_range(cidr: str) -> tuple[int, int]:
    net = ipaddress.IPv4Network(cidr, strict=False)
    return int(net.network_address), int(net.broadcast_address)


def _reject_ipv6(address: str) -> None:
    if ":" in address:
        raise UnsupportedFirewallRuleError(f"IPv6 address {address}: only IPv4 rules are modeled")


def _rule_cidr(cidr: str) -> tuple[int, int]:
    _reject_ipv6(cidr)
    _, _, mask = cidr.partition("/")
    try:
        # ipaddress reads 0.0.0.255 as a host mask, iptables as a non-contiguous network mask
        if "." in mask and int(ipaddress.IPv4Address(mask)) not in (MAX_IP << n & MAX_IP for n in range(33)):
            raise ValueError
        return cidr_to_range(cidr)
    except ValueError:
        raise UnsupportedFirewallRuleError(f"invalid/anonymized CIDR {cidr}") from None


def _rule_port(text: str) -> int:
    if text in SERVICE_PORTS:
        return SERVICE_PORTS[text]
    if not (text.isascii() and text.isdigit() and int(text) <= MAX_PORT):
        raise UnsupportedFirewallRuleError(f"unsupported port {text}")
    return int(text)


def _parse_nftables_line(line: str, ir: FirewallIR) -> None:
    """Parse the body of one nftables input rule into `ir`, or raise on unsupported tokens."""
    m_act = re.search(r"\b(accept|drop|reject)\s*$", line, re.I)
    if not m_act:
        raise UnsupportedFirewallRuleError("unsupported nftables syntax")

    conditions: list[Condition] = []
    rem = line[: m_act.start()].strip()

    # Consume only recognized clauses; fail-closed if unknown tokens remain
    patterns = [
        (r"\bip\s+saddr\s+(!=)?\s*([0-9./]+)", "saddr"),
        (r"\bip\s+daddr\s+([0-9./]+)", "daddr"),
        (r"\b(tcp|udp)\s+dport\s+(\d+)", "proto_port"),
        (r"\bip\s+protocol\s+(tcp|udp|icmp)", "proto"),
        (r"\bct\s+state\s+(new|established|related)", "ctstate"),
    ]
    for pat, kind in patterns:
        m = re.search(pat, rem)
        if m:
            if kind == "saddr":
                conditions.append(Condition("src", _rule_cidr(m.group(2)), negated=m.group(1) == "!="))
            elif kind == "daddr":
                conditions.append(Condition("dst", _rule_cidr(m.group(1))))
            elif kind == "proto_port":
                port = _rule_port(m.group(2))
                conditions.append(Condition("proto", (PROTO_NUMBERS[m.group(1)],)))
                conditions.append(Condition("dport", (((port, port),),)))
            elif kind == "proto":
                conditions.append(Condition("proto", (PROTO_NUMBERS[m.group(1)],)))
            elif kind == "ctstate":
                conditions.append(Condition("state", ((m.group(1),),)))
            rem = (rem[: m.start()] + " " + rem[m.end() :]).strip()

    if rem:
        raise UnsupportedFirewallRuleError(f"unsupported nftables clause `{rem}`")
    ir.rules.append(FwRule(tuple(conditions), m_act.group(1).lower(), text=line))


_NFT_FAMILIES = ("ip", "ip6", "inet", "arp", "bridge", "netdev")
# Quoted strings and comments are single tokens, so a brace inside them never opens a block.
_NFT_TOKEN_RE = re.compile(r'"[^"]*"|#.*|[{};]|[^"#{};]+|"')
_NFT_HEADER_RE = re.compile(r"^(?:(?:add|create)\s+)?(table|chain)\s+(.+)$")
_NFT_TABLE_ITEM_RE = re.compile(
    r"^(?:chain|set|map|flowtable|counter|quota|limit|secmark|synproxy|ct\s+(?:helper|timeout|expectation))\s+\S+$"
)
_NFT_HOOK_RE = re.compile(r"^type\s+(\S+)\s+hook\s+(\S+)\s+(?:devices?\s+.+\s+)?priority\s+.+$")

_NftChainKey = tuple[str, str, str]       # family, table, chain
# Chain of a `type ... hook ...; policy ...;` line written outside any block
_NFT_UNNAMED_CHAIN: _NftChainKey = ("", "", "")


@dataclass
class _NftChain:
    in_block: bool = False                # declared with a `chain` block, not only named by `add rule`
    hook: tuple[str, str] | None = None   # (type, hook) of a base chain
    policy: str = ""
    rules: list[tuple[str, str]] = field(default_factory=list)  # (full statement, rule body)


def _nft_names(text: str, count: int) -> tuple[tuple[str, ...], str]:
    """Split `[family] name...` into the family (default `ip`) plus `count` names, and the rest."""
    words = text.split()
    family = words.pop(0) if words[0] in _NFT_FAMILIES else "ip"
    if len(words) < count:
        raise UnsupportedFirewallRuleError(f"incomplete nftables name `{text}`")
    return (family, *(w.strip('"') for w in words[:count])), " ".join(words[count:])


class _NftReader:
    """
    Assign each nftables statement to its table and chain, then feed the input chain to the model.

    The chains are resolved only at the end of the file, because a chain may be reopened or
    filled by `add rule` before the statement that declares its hook.
    """

    def __init__(self, reject: Callable[[str, UnsupportedFirewallRuleError], None]) -> None:
        self._reject = reject             # raises, or records the statement as skipped
        self._chains: dict[tuple[str, ...], _NftChain] = {}
        # Open blocks: ("table", (family, table)), ("chain", key) or ("object", ())
        self._blocks: list[tuple[str, tuple[str, ...]]] = []
        self._text = ""                   # current unfinished statement
        self._inline_depth = 0            # braces open inside the statement, such as `{ 80, 443 }`
        self._continued = False           # the previous line ended with a backslash

    @property
    def at_top_level(self) -> bool:
        return not (self._blocks or self._inline_depth or self._continued)

    def feed(self, line: str) -> None:
        tokens = [t for t in _NFT_TOKEN_RE.findall(line) if t.strip() and not t.startswith("#")]
        # A block header may have its `{` on the next line; anything else ends with its line.
        if tokens and tokens[0] != "{" and not self._inline_depth and not self._continued:
            self._end_statement()
        self._continued = bool(tokens) and tokens[-1].rstrip().endswith("\\")
        if self._continued:
            tokens[-1] = tokens[-1].rstrip()[:-1]

        for tok in tokens:
            if self._inline_depth:
                self._text += tok
                if tok in ("{", "}"):
                    self._inline_depth += 1 if tok == "{" else -1
            elif tok == "{":
                self._open_block()
            elif tok == "}":
                self._end_statement()
                if not self._blocks:
                    raise UnsupportedFirewallRuleError("unbalanced `}` in nftables syntax")
                self._blocks.pop()
            elif tok == ";":
                self._end_statement()
            else:
                self._text += tok

        self._text += " "
        if not self._inline_depth and not self._continued and not self._is_block_header():
            self._end_statement()

    def finish(self, ir: FirewallIR) -> None:
        """Check that every block is closed and copy the input chain, if any, into `ir`."""
        if self._blocks or self._inline_depth:
            raise UnsupportedFirewallRuleError("unclosed `{` in nftables syntax")
        self._end_statement()

        inputs = {key: chain for key, chain in self._chains.items() if self._is_input(key, chain)}
        if not inputs:
            return
        if _NFT_UNNAMED_CHAIN in inputs and len(inputs) == 2:
            # The unnamed declaration gives the policy of the only `add rule` input chain
            named = next(chain for key, chain in inputs.items() if key != _NFT_UNNAMED_CHAIN)
            if named.hook is None:
                named.policy = inputs.pop(_NFT_UNNAMED_CHAIN).policy
        if len(inputs) > 1:
            names = ", ".join(" ".join(key).strip() or "(unnamed)" for key in inputs)
            raise UnsupportedFirewallRuleError(f"more than one nftables input-hook filter chain: {names}")
        if ir.chain != "INPUT":
            raise UnsupportedFirewallRuleError(f"the {ir.chain} chain of an nftables file is not modeled, only INPUT is")
        if ir.default_policy or ir.rules:
            raise UnsupportedFirewallRuleError("iptables INPUT rules mixed with an nftables input chain")

        key, chain = next(iter(inputs.items()))
        if chain.policy not in ("", "accept", "drop"):
            raise UnsupportedFirewallRuleError(f"unsupported nftables input policy `{chain.policy}`")
        ir.policies[ir.chain] = chain.policy
        for statement, body in chain.rules:
            try:
                if statement != body and key[2] not in ("input", "INPUT"):
                    raise UnsupportedFirewallRuleError(f"`add rule` on input-hook chain `{key[2]}`")
                _parse_nftables_line(body, ir)
            except UnsupportedFirewallRuleError as exc:
                self._reject(statement, exc)

    @staticmethod
    def _is_input(key: tuple[str, ...], chain: _NftChain) -> bool:
        if key != _NFT_UNNAMED_CHAIN:
            if key[0] not in ("ip", "inet"):
                return False
            if chain.hook is None and not chain.in_block:
                return key[2] in ("input", "INPUT")  # Known only from `add rule`: rely on its name
        return chain.hook == ("filter", "input")

    def _is_block_header(self) -> bool:
        context = self._blocks[-1][0] if self._blocks else ""
        pattern = {"": _NFT_HEADER_RE, "table": _NFT_TABLE_ITEM_RE}.get(context)
        return pattern is not None and pattern.match(self._text.strip()) is not None

    def _open_block(self) -> None:
        header = " ".join(self._text.split())
        context, names = self._blocks[-1] if self._blocks else ("", ())
        if context == "object":
            self._text = ""
            self._blocks.append(("object", ()))
            return
        if not header:
            raise UnsupportedFirewallRuleError("unexpected `{` in nftables syntax")
        if not self._is_block_header():
            self._text += "{"             # a set or a map inside a rule
            self._inline_depth = 1
            return

        self._text = ""
        match = _NFT_HEADER_RE.match(header)
        if match is None:
            self._blocks.append(("object", ()))  # a set, a map, ...: it holds no rule
            return
        kind, rest = match.groups()
        if context == "table":
            names = (*names, rest.strip('"'))
        else:
            names, rest = _nft_names(rest, 1 if kind == "table" else 2)
            if rest:
                raise UnsupportedFirewallRuleError(f"unsupported nftables block `{header}`")
        if kind == "chain":
            self._chain(names).in_block = True
        self._blocks.append((kind, names))

    def _chain(self, key: tuple[str, ...]) -> _NftChain:
        return self._chains.setdefault(key, _NftChain())

    def _end_statement(self) -> None:
        statement, self._text = " ".join(self._text.split()), ""
        context, names = self._blocks[-1] if self._blocks else ("", ())
        if not statement or context == "object":
            return
        if context == "chain":
            chain = self._chain(names)
            if not self._declare(chain, statement):
                chain.rules.append((statement, statement))
            return
        if not context:
            if _NFT_HEADER_RE.match(statement):
                return                    # `add table ...` or `add chain ...` without a block
            if statement.startswith("type ") or (
                statement.startswith("policy ") and _NFT_UNNAMED_CHAIN in self._chains
            ):
                self._declare(self._chain(_NFT_UNNAMED_CHAIN), statement)
                return
        try:
            if context or not statement.startswith("add rule "):
                raise UnsupportedFirewallRuleError("nftables statement outside any chain")
            names, body = _nft_names(statement.removeprefix("add rule "), 2)
            self._chain(names).rules.append((statement, body))
        except UnsupportedFirewallRuleError as exc:
            self._reject(statement, exc)

    @staticmethod
    def _declare(chain: _NftChain, statement: str) -> bool:
        """Apply a `type ... hook ...` or `policy ...` statement; return False for a rule."""
        if statement.startswith("type "):
            match = _NFT_HOOK_RE.match(statement)
            if match is None:
                raise UnsupportedFirewallRuleError(f"unsupported nftables chain declaration `{statement}`")
            hook = (match.group(1), match.group(2))
            if chain.hook not in (None, hook):
                raise UnsupportedFirewallRuleError(f"conflicting nftables chain declaration `{statement}`")
            chain.hook = hook
            return True
        if statement.startswith("policy "):
            policy = statement.removeprefix("policy ").lower()
            if chain.policy not in ("", policy):
                raise UnsupportedFirewallRuleError(f"conflicting nftables chain policy `{statement}`")
            chain.policy = policy
            return True
        return False


class _Token(str):
    """A shell word that remembers whether it was quoted: a quoted word is never an option."""

    quoted = False

    @property
    def is_bang(self) -> bool:
        return self == "!" and not self.quoted

    @property
    def is_option(self) -> bool:
        return self.startswith("-") and len(self) > 1 and not self.quoted


_SHELL_WORD_RE = re.compile(r"""(?:[^\s"'\\]|\\.|"(?:[^"\\]|\\.)*"|'[^']*')+""")


def _tokenize(line: str) -> list[_Token]:
    try:
        words = shlex.split(line)
    except ValueError as exc:
        raise UnsupportedFirewallRuleError(f"cannot tokenize ({exc})") from None
    raw = _SHELL_WORD_RE.findall(line)
    if len(raw) != len(words):
        raise UnsupportedFirewallRuleError("cannot tokenize (ambiguous quoting)")
    tokens = [_Token(word) for word in words]
    for token, text in zip(tokens, raw):
        token.quoted = text[0] in "\"'"
    return tokens


# Targets that give no verdict -> number of arguments of each of their options. None of these
# options changes the decision for the packet.
CONTINUE_TARGETS: dict[str, dict[str, int]] = {
    "LOG": {
        "--log-prefix": 1, "--log-level": 1, "--log-tcp-sequence": 0, "--log-tcp-options": 0,
        "--log-ip-options": 0, "--log-uid": 0, "--log-macdecode": 0,
    },
    "NFLOG": {
        "--nflog-group": 1, "--nflog-prefix": 1, "--nflog-range": 1, "--nflog-size": 1, "--nflog-threshold": 1,
    },
    "ULOG": {"--ulog-nlgroup": 1, "--ulog-prefix": 1, "--ulog-cprange": 1, "--ulog-qthreshold": 1},
    "MARK": {"--set-mark": 1, "--set-xmark": 1, "--and-mark": 1, "--or-mark": 1, "--xor-mark": 1},
    "CONNMARK": {
        "--set-mark": 1, "--set-xmark": 1, "--and-mark": 1, "--or-mark": 1, "--xor-mark": 1,
        "--save-mark": 0, "--restore-mark": 0, "--mask": 1, "--nfmask": 1, "--ctmask": 1,
    },
    "TCPMSS": {"--set-mss": 1, "--clamp-mss-to-pmtu": 0},
    "CLASSIFY": {"--set-class": 1},
    "SET": {"--add-set": 2, "--del-set": 2, "--map-set": 2, "--exist": 0, "--timeout": 1},
    "AUDIT": {"--type": 1},
    "TRACE": {},
    "NOTRACK": {},
    "CT": {"--notrack": 0, "--helper": 1, "--ctevents": 1, "--expevents": 1, "--zone": 1, "--timeout": 1},
}  # fmt: skip
_TARGET_OPTIONS = {**CONTINUE_TARGETS, "REJECT": {"--reject-with": 1}}
_QUEUE_TARGETS = ("QUEUE", "NFQUEUE")
_NAT_TARGETS = ("SNAT", "DNAT", "MASQUERADE", "REDIRECT", "NETMAP", "SAME", "TPROXY")
_TARGETS = ("ACCEPT", "DROP", "REJECT", "RETURN", *CONTINUE_TARGETS, *_QUEUE_TARGETS, *_NAT_TARGETS)

# Modules of one protocol, and the other ones whose options have a handler in `_RuleParser`
_PROTO_MODULES = ("tcp", "udp", "sctp", "icmp", "dccp", "udplite")
_PORT_PROTOCOLS = ("tcp", "udp", "sctp", "dccp", "udplite")
_HANDLED_MODULES = (*_PROTO_MODULES, "multiport", "state", "iprange", "mac", "comment")
# Modules read as a whole, by the method `_build_<module>` -> number of arguments of each option
_MODULE_OPTIONS: dict[str, dict[str, int]] = {
    "limit": {"--limit": 1, "--limit-burst": 1},
    "hashlimit": {
        "--hashlimit": 1, "--hashlimit-upto": 1, "--hashlimit-above": 1, "--hashlimit-burst": 1, "--hashlimit-mode": 1,
        "--hashlimit-srcmask": 1, "--hashlimit-dstmask": 1, "--hashlimit-name": 1, "--hashlimit-htable-size": 1,
        "--hashlimit-htable-max": 1, "--hashlimit-htable-expire": 1, "--hashlimit-htable-gcinterval": 1,
    },
    "recent": {
        "--set": 0, "--rcheck": 0, "--update": 0, "--remove": 0, "--seconds": 1, "--hitcount": 1, "--rttl": 0,
        "--name": 1, "--rsource": 0, "--rdest": 0, "--mask": 1,
    },
    "connlimit": {
        "--connlimit-above": 1, "--connlimit-upto": 1, "--connlimit-mask": 1, "--connlimit-saddr": 0,
        "--connlimit-daddr": 0,
    },
    "owner": {"--uid-owner": 1, "--gid-owner": 1, "--socket-exists": 0},
    "mark": {"--mark": 1},
    "connmark": {"--mark": 1},
    "length": {"--length": 1},
    "ttl": {"--ttl-eq": 1, "--ttl-gt": 1, "--ttl-lt": 1},
    "hl": {"--hl-eq": 1, "--hl-gt": 1, "--hl-lt": 1},
    "dscp": {"--dscp": 1, "--dscp-class": 1},
    "tos": {"--tos": 1},
    "addrtype": {"--src-type": 1, "--dst-type": 1, "--limit-iface-in": 0, "--limit-iface-out": 0},
    "pkttype": {"--pkt-type": 1},
    "set": {
        "--match-set": 2, "--set": 2, "--return-nomatch": 0, "--update-counters": 0, "--update-subcounters": 0,
        "--packets-eq": 1, "--packets-lt": 1, "--packets-gt": 1, "--bytes-eq": 1, "--bytes-lt": 1, "--bytes-gt": 1,
    },
    "conntrack": {
        "--ctstate": 1, "--ctproto": 1, "--ctorigsrc": 1, "--ctorigdst": 1, "--ctreplsrc": 1, "--ctrepldst": 1,
        "--ctorigsrcport": 1, "--ctorigdstport": 1, "--ctreplsrcport": 1, "--ctrepldstport": 1, "--ctstatus": 1,
        "--ctexpire": 1, "--ctdir": 1,
    },
}  # fmt: skip
_MODELED_MODULES = (*_HANDLED_MODULES, *_MODULE_OPTIONS)
# Options of these modules that a `!` may negate
_NEGATABLE_OPTIONS = frozenset({
    "--hashlimit", "--hashlimit-upto", "--hashlimit-above", "--set", "--rcheck", "--update", "--remove",
    "--connlimit-above", "--connlimit-upto", "--ttl-eq", "--hl-eq",
    *(option for module in ("owner", "mark", "length", "dscp", "tos", "pkttype", "conntrack")
      for option in _MODULE_OPTIONS[module]),
    "--src-type", "--dst-type",
    "--match-set", "--update-counters", "--update-subcounters", "--packets-eq", "--bytes-eq",
})  # fmt: skip
# Opaque modules that are meaningful without any option; the others need at least one
_OPTIONLESS_MODULES = ("socket", "rpfilter", "time", "ah", "esp", "eui64", "unclean")
# Options of opaque modules that always take a value, even one that looks like an option
_FREE_TEXT_OPTIONS = ("--string", "--hex-string", "--u32", "--bytecode")

_RATE_UNITS = ("sec", "min", "hour", "day")
_DSCP_CLASSES = {
    **{f"CS{n}": 8 * n for n in range(8)}, "BE": 0, "EF": 46,
    **{f"AF{c}{d}": 8 * c + 2 * d for c in range(1, 5) for d in range(1, 4)},
}  # fmt: skip
_TOS_NAMES = {
    "minimize-delay": 0x10, "maximize-throughput": 0x08, "maximize-reliability": 0x04, "minimize-cost": 0x02,
    "normal-service": 0x00,
}  # fmt: skip


@dataclass(frozen=True)
class Coverage:
    """How the model represents one match module or one target."""

    kind: str               # "match" or "target"
    status: str             # "exact", "environment" or "opaque"
    description: str


_MATCH_COVERAGE: dict[str, tuple[str, str]] = {
    "tcp": ("exact", "ports, flags; `--tcp-option` is opaque"),
    "udp": ("exact", "ports"),
    "udplite": ("exact", "ports"),
    "dccp": ("exact", "ports"),
    "sctp": ("exact", "ports; `--chunk-types` is opaque"),
    "icmp": ("exact", "type and code"),
    "multiport": ("exact", "lists of source or destination ports"),
    "state": ("exact", "connection state"),
    "conntrack": ("exact", "state, NAT states, status, direction, original and reply tuples, expiry of the connection"),
    "iprange": ("exact", "address ranges"),
    "mac": ("exact", "source MAC address"),
    "comment": ("exact", "no effect"),
    "length": ("exact", "length of the packet"),
    "ttl": ("exact", "time to live"),
    "hl": ("exact", "hop limit, read as the time to live"),
    "dscp": ("exact", "DSCP, the upper bits of the TOS byte"),
    "tos": ("exact", "TOS byte"),
    "pkttype": ("exact", "link-layer packet type"),
    "owner": ("exact", "user, group and existence of the local socket; a user or group name is opaque"),
    "mark": ("environment", "mark of the packet, updated by MARK and CONNMARK"),
    "connmark": ("environment", "mark of the connection, updated by CONNMARK"),
    "limit": ("environment", "tokens in the bucket of the rule; a match takes one"),
    "hashlimit": ("environment", "tokens in the bucket of the packet in the named table; a match takes one"),
    "recent": ("environment", "hits of the address in the named list, updated by `--set`, `--update` and `--remove`"),
    "connlimit": ("environment", "number of connections of the network of the address"),
    "addrtype": ("environment", "route type of the two addresses"),
    "set": ("environment", "membership of the address, or address and port, of the packet in the named ip set, updated by SET; with counters or `--return-nomatch`, opaque at each evaluation"),
    "-f": ("opaque", "fragments"),
    "ah": ("opaque", "IPsec AH header"),
    "ecn": ("opaque", "ECN bits"),
    "esp": ("opaque", "IPsec ESP header"),
    "eui64": ("opaque", "EUI-64 part of an address"),
    "helper": ("opaque", "conntrack helper of the connection"),
    "physdev": ("opaque", "bridge port"),
    "policy": ("opaque", "IPsec policy"),
    "realm": ("opaque", "routing realm"),
    "rpfilter": ("opaque", "reverse path filter, unknown at each evaluation"),
    "socket": ("opaque", "socket lookup, unknown at each evaluation"),
    "string": ("opaque", "content of the packet"),
    "tcpmss": ("opaque", "TCP maximum segment size"),
    "time": ("opaque", "date and time, unknown at each evaluation"),
    "u32": ("opaque", "bytes of the packet"),
    "icmp6": ("opaque", "ICMPv6 type and code"),
    "rt": ("opaque", "IPv6 routing header"),
    "frag": ("opaque", "IPv6 fragment header"),
    "hbh": ("opaque", "IPv6 hop-by-hop options header"),
    "dst": ("opaque", "IPv6 destination options header"),
    "ipv6header": ("opaque", "IPv6 extension headers of the packet"),
    "mh": ("opaque", "IPv6 mobility header"),
    "unclean": ("opaque", "malformed packets, unknown at each evaluation"),
}
_TARGET_COVERAGE: dict[str, tuple[str, str]] = {
    "ACCEPT": ("exact", "verdict"),
    "DROP": ("exact", "verdict"),
    "REJECT": ("exact", "verdict; the kind of answer is not modeled"),
    "RETURN": ("exact", "back to the calling chain, or the policy of a built-in chain"),
    "MARK": ("exact", "changes the mark of the packet"),
    "CONNMARK": ("exact", "changes the mark of the connection, or copies it from or to the packet"),
    "SET": ("exact", "no verdict; adds the element of the packet to an ip set, or deletes it"),
    "LOG": ("exact", "no verdict"),
    "NFLOG": ("exact", "no verdict"),
    "ULOG": ("exact", "no verdict"),
    "TCPMSS": ("exact", "no verdict; the new segment size is not modeled"),
    "CLASSIFY": ("exact", "no verdict"),
    "AUDIT": ("exact", "no verdict"),
    "TRACE": ("exact", "no verdict"),
    "NOTRACK": ("exact", "no verdict; valid only in the raw table"),
    "CT": ("exact", "no verdict; valid only in the raw table"),
}


def supported_matches() -> dict[str, Coverage]:
    """
    Every match module and target that the frontend knows, by name. A module that is not listed is
    accepted as opaque, unknown at each evaluation; a target that is not listed is refused.
    """
    return {
        name: Coverage(kind, *entry)
        for kind, table in (("match", _MATCH_COVERAGE), ("target", _TARGET_COVERAGE))
        for name, entry in table.items()
    }


def _rule_number(text: str, option: str, largest: int, smallest: int = 0) -> int:
    """A decimal, octal (`010`) or hexadecimal (`0x8`) number, as iptables reads it."""
    digits = text.lower()
    base = 16 if digits.startswith("0x") else 8 if digits.startswith("0") and len(digits) > 1 else 10
    if re.fullmatch({16: "0x[0-9a-f]+", 8: "[0-7]+", 10: "[0-9]+"}[base], digits):
        value = int(digits, base)
        if smallest <= value <= largest:
            return value
    raise UnsupportedFirewallRuleError(f"unsupported value `{text}` of `{option}`")


def _number_range(text: str, option: str, largest: int, separator: str = ":") -> tuple[int, int]:
    """`n`, `n:m`, `n:` or `:m`."""
    first, found, last = text.partition(separator)
    if not found:
        value = _rule_number(text, option, largest)
        return value, value
    lo = _rule_number(first or "0", option, largest)
    hi = _rule_number(last or str(largest), option, largest)
    if lo > hi or not (first or last):
        raise UnsupportedFirewallRuleError(f"unsupported value `{text}` of `{option}`")
    return lo, hi


def _masked_number(text: str, option: str, largest: int = MAX_U32) -> tuple[int, int]:
    """`value` or `value/mask`."""
    value, slash, mask = text.partition("/")
    return _rule_number(value, option, largest), _rule_number(mask, option, largest) if slash else largest


def _rate_text(text: str, option: str) -> str:
    """The canonical text of a rate, such as `5/min` for `5/minute`."""
    number, slash, unit = text.lower().partition("/")
    if number.isascii() and number.isdigit() and int(number):
        names = {"sec": "second", "min": "minute", "hour": "hour", "day": "day"}
        for short in _RATE_UNITS:
            if not slash or (unit and names[short].startswith(unit)):
                return f"{int(number)}/{short}"
    elif option.startswith("--hashlimit") and re.fullmatch(r"[1-9][0-9]*[kmg]?b/s(ec(ond)?)?", text.lower()):
        return f"{number}/s"
    raise UnsupportedFirewallRuleError(f"unsupported rate `{text}`")


def _set_key(name: str) -> MatchKey:
    """The part of the environment that an ip set is."""
    if not name or len(name) > 31 or not name.isprintable():
        raise UnsupportedFirewallRuleError(f"invalid ip set name `{name}`")
    return (f"ip set {name}", 1)


def _set_flags(text: str) -> tuple[bool, ...]:
    """The flags `src,dst,...` of an ip set match or of SET: True for the source."""
    words = text.split(",")
    if not 1 <= len(words) <= 6 or any(word not in ("src", "dst") for word in words):
        raise UnsupportedFirewallRuleError(f"invalid ip set flags `{text}`")
    return tuple(word == "src" for word in words)


def _rate_of(bucket: MatchKey) -> str:
    """The rate in the canonical text of a `limit` or `hashlimit` match."""
    words = shlex.split(bucket[0])
    return next(value for word, value in zip(words, words[1:]) if word in ("--limit", "--hashlimit-upto"))


def _bucket_size(bucket: MatchKey) -> int:
    """The largest number of tokens of a bucket, from the canonical text of the match."""
    words = shlex.split(bucket[0])
    return next((int(value) for word, value in zip(words, words[1:]) if word.endswith("-burst")), 5)


class _RuleParser:
    """Parse the options that follow `-A <chain>`, or raise on anything the model cannot represent."""

    def __init__(self, tokens: list[_Token], user_chains: Container[str]) -> None:
        self._tokens = deque(tokens)
        self._user_chains = user_chains
        self._header: list[Condition] = []          # conditions outside any module, evaluated first
        self._slots: list[tuple[str, list[Condition]]] = []     # the modules with their conditions, in order
        self._addresses: dict[str, list[Condition]] = {}        # alternatives given by `-s` and `-d`
        self._protocol: int | None = None           # positive `-p` of the rule
        self._needs: list[tuple[str, tuple[str, ...]]] = []     # (what, protocols that allow it)
        self._once: set[str] = set()                # matches that a rule may hold only once
        self._module = ""                           # the last `-m` module
        self._module_used = True                    # whether that module got an option
        self._opaque_words: list[str] = []          # shell words of that module kept as opaque text
        self._options: dict[str, tuple[str, bool]] = {}         # options of that module: value, negation
        self._action = ""
        self._target = ""
        self._target_options: dict[str, list[str]] = {}
        self._callee = ""

    def parse(self, text: str) -> list[FwRule]:
        """The rules of the line `text`: one for each pair of a `-s` and a `-d` address, as iptables does."""
        while self._tokens:
            self._parse_option()
        self._close_module()
        for what, protocols in self._needs:
            if self._protocol not in [PROTO_NUMBERS[p] for p in protocols]:
                raise UnsupportedFirewallRuleError(f"`{what}` needs `-p` with one of: {', '.join(protocols)}")
        if not self._action:                        # a counter rule: its matches still act on the state
            self._action, self._target = "continue", "(no target)"
        effect = self._effect()
        conditions = [*self._header, *(cond for _, slot in self._slots for cond in slot)]
        addresses = itertools.product(*(self._addresses[kind] for kind in ("src", "dst") if kind in self._addresses))
        return [
            FwRule((*pair, *conditions), self._action, self._target, self._callee, text, effect) for pair in addresses
        ]

    def _effect(self) -> Effect:
        """What the target changes in the state."""
        if self._target == "SET":
            changes = [option for option in ("--add-set", "--del-set", "--map-set") if option in self._target_options]
            if changes != ["--add-set"] and changes != ["--del-set"]:
                raise UnsupportedFirewallRuleError(
                    "SET needs exactly one of `--add-set` and `--del-set` (`--map-set` changes the mark, which is not modeled)"
                )
            name, flags = self._target_options[changes[0]]
            return ("set_member", _set_key(name), _set_flags(flags), changes[0] == "--add-set")
        if self._target not in ("MARK", "CONNMARK"):
            return ()
        options = {option: values[0] if values else "" for option, values in self._target_options.items()}
        masks = {name: options.pop(name) for name in ("--mask", "--nfmask", "--ctmask") if name in options}
        if len(options) != 1:
            raise UnsupportedFirewallRuleError(f"target {self._target} needs exactly one operation")
        ((option, text),) = options.items()
        if option in ("--save-mark", "--restore-mark"):
            both = masks.pop("--mask", None)
            if both is not None and masks:
                raise UnsupportedFirewallRuleError("`--mask` with `--nfmask` or `--ctmask`")
            nfmask, ctmask = (
                MAX_U32 if value is None else _rule_number(value, name, MAX_U32)
                for name, value in (("--nfmask", masks.get("--nfmask", both)), ("--ctmask", masks.get("--ctmask", both)))
            )
            if option == "--save-mark":
                return ("save_mark", MAX_U32 ^ ctmask, nfmask)
            return ("restore_mark", MAX_U32 ^ nfmask, ctmask)
        if masks:
            raise UnsupportedFirewallRuleError(f"`{min(masks)}` with `{option}`")
        kind = self._target.lower()
        if option in ("--set-mark", "--set-xmark"):
            value, mask = _masked_number(text, option)
            return (kind, MAX_U32 ^ (mask | value if option == "--set-mark" else mask), value)
        bits = _rule_number(text, option, MAX_U32)
        return (kind, *{"--and-mark": (bits, 0), "--or-mark": (MAX_U32 ^ bits, bits), "--xor-mark": (MAX_U32, bits)}[option])

    def _parse_option(self) -> None:
        token = self._tokens.popleft()
        negated = token.is_bang
        if negated:
            if not self._tokens:
                raise UnsupportedFirewallRuleError("`!` without an option")
            token = self._tokens.popleft()
        if not token.is_option:
            raise UnsupportedFirewallRuleError(f"unexpected argument `{token}`")
        option: str = token
        if token.startswith("--") and "=" in token:
            option, _, value = token.partition("=")
            word = _Token(value)
            word.quoted = True
            self._tokens.appendleft(word)

        arity = _TARGET_OPTIONS.get(self._target, {}).get(option)
        if arity is not None:
            if negated:
                raise UnsupportedFirewallRuleError(f"unsupported negation `! {option}`")
            if option in self._target_options:
                raise UnsupportedFirewallRuleError(f"repeated `{option}`")
            self._target_options[option] = [str(self._next(option)) for _ in range(arity)]
            return

        arity = _MODULE_OPTIONS.get(self._module, {}).get(option)
        if arity is not None:
            self._module_option(option, negated, arity)
            return

        opaque = self._module and self._module not in _MODELED_MODULES
        # `policy --proto` is an option of the module, not a short form of `--protocol`
        handler = None if opaque and (self._module, option) == ("policy", "--proto") else self._HANDLERS.get(option)
        if handler is not None:
            handler(self, option, negated)
        elif opaque and option.startswith("--"):
            self._opaque_option(option, negated)
        else:
            raise UnsupportedFirewallRuleError(f"unmodeled flag `{option}`")

    # --- Arguments ---

    def _next(self, option: str) -> _Token:
        if not self._tokens:
            raise UnsupportedFirewallRuleError(f"`{option}` without a value")
        return self._tokens.popleft()

    def _value(self, option: str, negated: bool) -> tuple[_Token, bool]:
        """The value of an option, with the negation written before or (old syntax) after it."""
        value = self._next(option)
        if value.is_bang:
            if negated:
                raise UnsupportedFirewallRuleError(f"double negation of `{option}`")
            return self._next(option), True
        return value, negated

    def _slot(self, *modules: str) -> list[Condition]:
        """
        The conditions of the last of these modules. An option without its `-m` loads the module
        where it stands, as iptables does.
        """
        for name, conditions in reversed(self._slots):
            if name in modules:
                return conditions
        self._slots.append((modules[0], []))
        return self._slots[-1][1]

    def _add(self, kind: str, *args: Any, negated: bool = False, to: list[Condition] | None = None) -> None:
        """Add a condition to a module, by default the current one."""
        (self._slots[-1][1] if to is None else to).append(Condition(kind, args, negated))

    def _only_once(self, what: str) -> None:
        if what in self._once:
            raise UnsupportedFirewallRuleError(f"repeated {what} match")
        self._once.add(what)

    # --- Match modules ---

    def _belongs_to(self, *modules: str) -> None:
        """Record that the current module got an option, if the option is one of its own."""
        if self._module in modules:
            self._module_used = True

    def _close_module(self) -> None:
        """Finish the current module: its options, or its opaque words, become conditions."""
        slot = self._slot(self._module) if self._module else []
        if self._options or self._module == "limit":
            getattr(self, f"_build_{self._module}")(slot)
        elif self._opaque_words:
            self._add("opaque", " ".join([self._module, *self._opaque_words]), 1, to=slot)
        elif self._module and not self._module_used:
            if self._module not in _OPTIONLESS_MODULES:
                raise UnsupportedFirewallRuleError(f"match module `-m {self._module}` without options")
            self._add("opaque", self._module, 1, to=slot)
        self._module, self._module_used, self._opaque_words, self._options = "", True, [], {}

    def _match_module(self, option: str, negated: bool) -> None:
        if negated:
            raise UnsupportedFirewallRuleError(f"unsupported negation `! {option}`")
        self._close_module()
        self._module = str(self._next(option))
        self._slots.append((self._module, []))
        if self._module in _PROTO_MODULES:
            self._needs.append((f"-m {self._module}", (self._module,)))
        self._module_used = self._module in (*_PROTO_MODULES, "comment")
        self._once -= {"state", "multiport"}        # a new occurrence may use these options again

    # --- Modules read as a whole: `_build_<module>` turns `self._options` into conditions ---

    def _module_option(self, option: str, negated: bool, arity: int) -> None:
        value = ""
        if arity:
            word, negated = self._value(option, negated)
            value = " ".join([str(word), *(str(self._next(option)) for _ in range(arity - 1))])
        if negated and option not in _NEGATABLE_OPTIONS:
            raise UnsupportedFirewallRuleError(f"unsupported negation `! {option}`")
        if option in self._options:
            raise UnsupportedFirewallRuleError(f"repeated `{option}`")
        self._options[option] = (value, negated)

    def _one_of(self, *options: str) -> tuple[str, str, bool]:
        """The only one of these options that the module has: name, value, negation."""
        found = [option for option in options if option in self._options]
        if len(found) != 1:
            raise UnsupportedFirewallRuleError(f"`-m {self._module}` needs exactly one of: {', '.join(options)}")
        return (found[0], *self._options[found[0]])

    def _option(self, option: str, default: str) -> str:
        return self._options.get(option, (default, False))[0]

    def _build_limit(self, slot: list[Condition]) -> None:
        text = f"limit --limit {_rate_text(self._option('--limit', '3/hour'), '--limit')}"
        burst = _rule_number(self._option("--limit-burst", "5"), "--limit-burst", 10000, smallest=1)
        self._add("limit", text + (f" --limit-burst {burst}" if burst != 5 else ""), 1, to=slot)

    def _build_hashlimit(self, slot: list[Condition]) -> None:
        option, rate, negated = self._one_of("--hashlimit-upto", "--hashlimit", "--hashlimit-above")
        if "--hashlimit-name" not in self._options:
            raise UnsupportedFirewallRuleError("`-m hashlimit` needs `--hashlimit-name`")
        words = ["hashlimit", "--hashlimit-upto", _rate_text(rate, option)]
        for other in _MODULE_OPTIONS["hashlimit"]:
            value = self._option(other, "")
            if other.endswith("-burst") and value:
                value = str(_rule_number(value, other, MAX_U32, smallest=1))
            if value and other not in ("--hashlimit-upto", "--hashlimit", "--hashlimit-above"):
                words += [other, value]
        # `--hashlimit-above` is the negation of `--hashlimit-upto`: both take a token if there is one
        self._add("limit", shlex.join(words), 1, negated=negated != (option == "--hashlimit-above"), to=slot)

    def _build_recent(self, slot: list[Condition]) -> None:
        option, _, negated = self._one_of("--set", "--rcheck", "--update", "--remove")
        operation = {"--set": "set", "--rcheck": "check", "--update": "update", "--remove": "remove"}[option]
        window, count, check_ttl = None, 1, "--rttl" in self._options
        if operation in ("check", "update"):
            if "--seconds" in self._options:
                window = _rule_number(self._option("--seconds", ""), "--seconds", MAX_U32, smallest=1)
            count = max(1, _rule_number(self._option("--hitcount", "1"), "--hitcount", 65535))
        elif "--seconds" in self._options or "--hitcount" in self._options:
            raise UnsupportedFirewallRuleError(f"`--seconds` and `--hitcount` need --rcheck or --update, not {option}")
        elif operation == "set" and check_ttl:
            raise UnsupportedFirewallRuleError("`--set` with `--rttl` may record an address twice, which is not modeled")
        if "--rsource" in self._options and "--rdest" in self._options:
            raise UnsupportedFirewallRuleError("`--rsource` with `--rdest`")
        try:
            mask = int(ipaddress.IPv4Address(self._option("--mask", "255.255.255.255")))
        except ValueError:
            raise UnsupportedFirewallRuleError(f"invalid `--mask` {self._option('--mask', '')}") from None
        text = shlex.join(["recent", "--name", self._option("--name", "DEFAULT")])
        if mask != MAX_IP:
            text += f" --mask {ipaddress.IPv4Address(mask)}"
        args = (operation, (text, 1), "--rdest" in self._options, mask, window, count, check_ttl)
        self._add("recent", *args, negated=negated, to=slot)

    def _build_set(self, slot: list[Condition]) -> None:
        # `-m recent` has `--set` too; `-m set --set` is the old name of `--match-set`
        option, value, negated = self._one_of("--match-set", "--set")
        name, flags = value.split(" ")
        ip_set, dims = _set_key(name), _set_flags(flags)
        counters = [other for other in self._options if other not in (option, "--update-counters", "--update-subcounters")]
        if not counters:
            self._add("in_set", ip_set, dims, negated=negated, to=slot)
            return
        # `--return-nomatch` and the counters of the element: an unknown result at each evaluation
        words = ["set", "--match-set", name, flags]
        for other in counters:
            other_value, other_negated = self._options[other]
            words += [*(["!"] if other_negated else []), other, *([other_value] if other_value else [])]
        self._add("opaque", shlex.join(words), 1, negated=negated, to=slot)

    def _build_connlimit(self, slot: list[Condition]) -> None:
        option, value, negated = self._one_of("--connlimit-upto", "--connlimit-above")
        if "--connlimit-saddr" in self._options and "--connlimit-daddr" in self._options:
            raise UnsupportedFirewallRuleError("`--connlimit-saddr` with `--connlimit-daddr`")
        prefix = _rule_number(self._option("--connlimit-mask", "32"), "--connlimit-mask", 32)
        counted = f"{'connsTo' if '--connlimit-daddr' in self._options else 'connsFrom'} {prefix}"
        ranges = ((0, _rule_number(value, option, MAX_U32)),)
        self._add("attr_in", counted, ranges, negated=negated != (option == "--connlimit-above"), to=slot)

    def _build_owner(self, slot: list[Condition]) -> None:
        for option, (value, negated) in self._options.items():
            if option == "--socket-exists":
                self._add("attr_in", "socket", ((1, 1),), negated=negated, to=slot)
                continue
            value = "0" if value == "root" else value
            if not value[:1].isdigit():             # the number of this name is not in the file
                self._add("opaque", shlex.join(["owner", option, value]), 1, negated=negated, to=slot)
                continue
            first, dash, last = value.partition("-")
            lo = _rule_number(first, option, MAX_U32 - 1)
            hi = _rule_number(last, option, MAX_U32 - 1, smallest=lo) if dash else lo
            self._add("attr_in", option[2:5], ((lo, hi),), negated=negated, to=slot)

    def _build_mark(self, slot: list[Condition]) -> None:
        text, negated = self._options["--mark"]
        value, mask = _masked_number(text, "--mark")
        self._add(self._module, mask, value, negated=negated, to=slot)

    def _build_connmark(self, slot: list[Condition]) -> None:
        self._needs_connection(slot)
        self._build_mark(slot)

    def _never(self, slot: list[Condition], negated: bool = False) -> None:
        """A match that no packet satisfies, or every packet when negated."""
        self._add("attr_in", "length", (), negated=negated, to=slot)

    def _needs_connection(self, slot: list[Condition]) -> None:
        """Without a connection, the match is false, even when negated."""
        self._add("state", ("invalid", "untracked"), negated=True, to=slot)

    def _build_length(self, slot: list[Condition]) -> None:
        text, negated = self._options["--length"]
        self._add("attr_in", "length", (_number_range(text, "--length", 65535),), negated=negated, to=slot)

    def _build_ttl(self, slot: list[Condition]) -> None:
        options = tuple(_MODULE_OPTIONS[self._module])
        option, text, negated = self._one_of(*options)
        value = _rule_number(text, option, 255)
        lo, hi = {"eq": (value, value), "gt": (value + 1, 255), "lt": (0, value - 1)}[option[-2:]]
        self._add("attr_in", "ttl", ((lo, hi),) if lo <= hi else (), negated=negated, to=slot)

    _build_hl = _build_ttl

    def _build_dscp(self, slot: list[Condition]) -> None:
        option, text, negated = self._one_of("--dscp", "--dscp-class")
        if option == "--dscp":
            value = _rule_number(text, option, 63)
        elif text.upper() in _DSCP_CLASSES:
            value = _DSCP_CLASSES[text.upper()]
        else:
            raise UnsupportedFirewallRuleError(f"unsupported DSCP class `{text}`")
        self._add("attr_bits", "tos", 0xFC, value << 2, negated=negated, to=slot)

    def _build_tos(self, slot: list[Condition]) -> None:
        text, negated = self._options["--tos"]
        if text.lower() in _TOS_NAMES:
            value, mask = _TOS_NAMES[text.lower()], 0x3F
        else:
            value, mask = _masked_number(text, "--tos", 0xFF)
        self._add("attr_bits", "tos", mask, value, negated=negated, to=slot)

    def _build_addrtype(self, slot: list[Condition]) -> None:
        if "--limit-iface-in" in self._options and "--limit-iface-out" in self._options:
            raise UnsupportedFirewallRuleError("`--limit-iface-in` with `--limit-iface-out`")
        scope = "In" if "--limit-iface-in" in self._options else "Out" if "--limit-iface-out" in self._options else ""
        sides = [side for side in ("src", "dst") if f"--{side}-type" in self._options]
        if not sides:
            raise UnsupportedFirewallRuleError("`-m addrtype` needs --src-type or --dst-type")
        for side in sides:
            text, negated = self._options[f"--{side}-type"]
            names = text.upper().split(",")
            if not {*names} <= {*ADDRESS_TYPES}:
                raise UnsupportedFirewallRuleError(f"unsupported address type `{text}`")
            ranges = tuple((n, n) for n, name in enumerate(ADDRESS_TYPES) if name in names)
            self._add("attr_in", f"{side}Type{scope}", ranges, negated=negated, to=slot)

    def _build_pkttype(self, slot: list[Condition]) -> None:
        text, negated = self._options["--pkt-type"]
        if text.lower() not in PACKET_TYPES:
            raise UnsupportedFirewallRuleError(f"unsupported packet type `{text}`")
        value = PACKET_TYPES[text.lower()]
        self._add("attr_in", "pktType", ((value, value),), negated=negated, to=slot)

    def _build_conntrack(self, slot: list[Condition]) -> None:
        options = dict(self._options)
        if "--ctstate" in options:
            text, negated = options.pop("--ctstate")
            self._state(text, negated, slot, allow_nat=True)
            # The kernel accepts a packet without a connection once its state matches, whatever the
            # other options say
            admitted = any((state in slot[-1].args[0]) != negated for state in ("invalid", "untracked"))
            if options and admitted:
                raise UnsupportedFirewallRuleError(
                    f"`--ctstate {text}` matches packets without a connection, for which `{next(iter(options))}` "
                    "is ignored"
                )
        else:
            self._needs_connection(slot)
        for option, (text, negated) in options.items():
            self._add(*self._connection_match(option, text), negated=negated, to=slot)

    @staticmethod
    def _connection_match(option: str, text: str) -> tuple[Any, ...]:
        """Kind and arguments of the condition for one option of `conntrack`, except the state."""
        if option == "--ctstatus":
            names = text.upper().split(",")
            if not {*names} <= {*CT_STATUS}:
                raise UnsupportedFirewallRuleError(f"unsupported conntrack status `{text}`")
            return "attr_any_bit", "ctStatus", sum({CT_STATUS[name] for name in names})
        if option == "--ctdir":
            if text.upper() not in ("ORIGINAL", "REPLY"):
                raise UnsupportedFirewallRuleError(f"unsupported conntrack direction `{text}`")
            reply = int(text.upper() == "REPLY")
            return "attr_in", "ctReply", ((reply, reply),)
        if option == "--ctproto":
            number = PROTO_NUMBERS.get(text.lower())
            number = _rule_number(text, option, 255) if number is None else number
            return "attr_in", "ctProto", ((number, number),)
        if option == "--ctexpire":
            return "attr_in", "ctExpire", (_number_range(text, option, MAX_U32),)
        side = "Orig" if option.startswith("--ctorig") else "Repl"
        end = "Src" if "src" in option else "Dst"
        if option.endswith("port"):
            return "attr_in", f"ct{side}{end}Port", tuple(r for r in (_RuleParser._port_range(text),) if r[0] <= r[1])
        return "attr_in", f"ct{side}{end}", (_rule_cidr(text),)

    def _opaque_option(self, option: str, negated: bool) -> None:
        """Keep an option of an opaque module, with its arguments, as text."""
        self._opaque_words += ["!", option] if negated else [option]
        if option in _FREE_TEXT_OPTIONS:
            self._opaque_words.append(shlex.quote(self._next(option)))
        while self._tokens and not self._tokens[0].is_option:
            if self._tokens[0].is_bang and (len(self._tokens) < 2 or self._tokens[1].is_option):
                break                               # this `!` negates the next option
            word = self._tokens.popleft()
            self._opaque_words.append("!" if word.is_bang else shlex.quote(word))

    def _proto_opaque(self, option: str, negated: bool) -> None:
        """An option of a protocol module that has no exact model."""
        protocol = "tcp" if option == "--tcp-option" else "sctp"
        self._needs.append((option, (protocol,)))
        count = 2 if protocol == "sctp" else 1      # `--chunk-types all INIT,DATA`
        words = [str(self._next(option)) for _ in range(count)]
        if "!" in words:
            raise UnsupportedFirewallRuleError(f"unsupported negation of `{option}`")
        text = shlex.join([protocol, option, *words])
        self._add("opaque", text, 1, negated=negated, to=self._slot(protocol))

    # --- Modeled options ---

    def _jump(self, option: str, negated: bool) -> None:
        if negated:
            raise UnsupportedFirewallRuleError(f"unsupported negation `! {option}`")
        # Target names are case-sensitive: `-j drop` jumps to a custom chain named `drop`.
        target = str(self._next(option))
        self._only_once("target")
        self._close_module()
        if target in ("ACCEPT", "DROP", "REJECT", "RETURN"):
            self._action = target.lower()
        elif target in CONTINUE_TARGETS:
            self._action = "continue"
        elif target in _QUEUE_TARGETS:
            raise UnsupportedFirewallRuleError(f"target {target} leaves the decision to a user-space program")
        elif target in _NAT_TARGETS:
            raise UnsupportedFirewallRuleError(f"target {target} is not valid in the filter table")
        elif target in self._user_chains:
            self._action, self._callee = "jump", target
        else:
            raise UnsupportedFirewallRuleError(f"non-terminal/custom jump {target}: no such user-defined chain")
        self._target = target

    def _goto(self, option: str, negated: bool) -> None:
        if negated:
            raise UnsupportedFirewallRuleError(f"unsupported negation `! {option}`")
        target = str(self._next(option))
        self._only_once("target")
        self._close_module()
        if target not in self._user_chains:
            raise UnsupportedFirewallRuleError(f"goto {target}: no such user-defined chain")
        self._action, self._callee, self._target = "goto", target, target

    def _address(self, option: str, negated: bool) -> None:
        kind = "src" if option in ("-s", "--source", "--src") else "dst"
        value, negated = self._value(option, negated)
        self._only_once(f"`{'-s' if kind == 'src' else '-d'}`")
        ranges = [_rule_cidr(item) for item in value.split(",")]
        if negated and len(ranges) > 1:
            raise UnsupportedFirewallRuleError(f"unsupported negation of the address list {value}")
        self._addresses[kind] = [Condition(kind, args, negated) for args in ranges]

    def _address_range(self, option: str, negated: bool) -> None:
        self._belongs_to("iprange")
        value, negated = self._value(option, negated)
        _reject_ipv6(value)
        first, _, last = value.partition("-")
        try:
            lo, hi = int(ipaddress.IPv4Address(first)), int(ipaddress.IPv4Address(last or first))
        except ValueError:
            raise UnsupportedFirewallRuleError(f"invalid address range {value}") from None
        if lo > hi:                                 # iptables warns that it never matches, and keeps the rule
            self._never(self._slot("iprange"), negated)
            return
        self._add("src" if option == "--src-range" else "dst", lo, hi, negated=negated, to=self._slot("iprange"))

    def _proto(self, option: str, negated: bool) -> None:
        value, negated = self._value(option, negated)
        self._only_once("protocol")
        name = value.lower()
        number = PROTO_NUMBERS.get(name)
        if name in ANY_PROTOCOL:
            number = 0
        elif name.isascii() and name.isdigit() and int(name) < 256:
            number = int(name)
        if number is None or (number == 0 and negated):
            raise UnsupportedFirewallRuleError(f"unsupported protocol {'! ' if negated else ''}{value}")
        if number == 0:
            return                                  # any protocol
        if not negated:
            self._protocol = number
        self._add("proto", number, negated=negated, to=self._header)

    def _interface(self, option: str, negated: bool) -> None:
        kind = "in_iface" if option in ("-i", "--in-interface") else "out_iface"
        value, negated = self._value(option, negated)
        self._only_once(f"`{'-i' if kind == 'in_iface' else '-o'}`")
        if not value or len(value) > 15 or not (value.isascii() and value.isprintable()) or " " in value:
            raise UnsupportedFirewallRuleError(f"invalid interface name `{value}`")
        wildcard = value.endswith("+")
        self._add(kind, str(value[:-1] if wildcard else value), wildcard, negated=negated, to=self._header)

    def _fragment(self, option: str, negated: bool) -> None:
        self._add("opaque", "-f", 1, negated=negated, to=self._header)

    def _ports(self, option: str, negated: bool) -> None:
        if option == "--ports":
            kind = "ports"
        else:
            kind = "sport" if option in ("--sport", "--source-port", "--sports", "--source-ports") else "dport"
        self._belongs_to("multiport")
        self._needs.append((option, _PORT_PROTOCOLS))
        value, negated = self._value(option, negated)
        # `-m multiport --dport 80,443` is a short form of `--dports`
        multiport = option.endswith("s") or (self._module == "multiport" and "," in value)
        self._only_once("multiport" if multiport else kind)
        items = value.split(",") if multiport else [value]
        slot = self._slot("multiport") if multiport else self._slot(*_PROTO_MODULES)
        self._add(kind, tuple(r for r in map(self._port_range, items) if r[0] <= r[1]), negated=negated, to=slot)

    @staticmethod
    def _port_range(text: str) -> tuple[int, int]:
        first, colon, last = text.partition(":")
        if not colon:
            return _rule_port(text), _rule_port(text)
        if not first and not last:
            raise UnsupportedFirewallRuleError(f"unsupported port {text}")
        # min > max is kept by iptables and never matches; the callers drop it
        return _rule_port(first or "0"), _rule_port(last or str(MAX_PORT))

    def _states(self, option: str, negated: bool) -> None:
        value, negated = self._value(option, negated)
        self._belongs_to("state")
        self._only_once("state")
        self._state(value, negated, self._slot("state"), allow_nat=option == "--ctstate")

    def _state(self, value: str, negated: bool, slot: list[Condition], allow_nat: bool) -> None:
        names = value.lower().split(",")
        if not {*names} <= {*STATES, *(CT_NAT_STATES if allow_nat else ())}:
            raise UnsupportedFirewallRuleError(f"unsupported conntrack state `{value}`")
        states = tuple(s for s in STATES if s in names)
        if bits := sum(bit for name, bit in CT_NAT_STATES.items() if name in names):
            self._add("state_or_nat", states, bits, negated=negated, to=slot)
        else:
            self._add("state", states, negated=negated, to=slot)

    def _tcp_flags(self, option: str, negated: bool) -> None:
        self._needs.append((option, ("tcp",)))
        if option == "--syn":
            mask, comp = "FIN,SYN,RST,ACK", "SYN"
        else:
            mask, negated = self._value(option, negated)
            comp = self._next(option)
        slot = self._slot(*_PROTO_MODULES)
        self._add("tcp_flags", self._flag_mask(mask), self._flag_mask(comp), negated=negated, to=slot)

    @staticmethod
    def _flag_mask(text: str) -> int:
        mask = 0
        for name in text.upper().split(","):
            if name not in (*TCP_FLAGS, "ALL", "NONE"):
                raise UnsupportedFirewallRuleError(f"unsupported TCP flag `{text}`")
            mask |= sum(TCP_FLAGS.values()) if name == "ALL" else TCP_FLAGS.get(name, 0)
        return mask

    def _icmp_type(self, option: str, negated: bool) -> None:
        self._needs.append((option, ("icmp",)))
        value, negated = self._value(option, negated)
        parts = value.split("/")
        if value.lower() in ICMP_TYPES:
            icmp_type, code = ICMP_TYPES[value.lower()]
        elif len(parts) <= 2 and all(p.isascii() and p.isdigit() and int(p) < 256 for p in parts):
            icmp_type, code = int(parts[0]), int(parts[1]) if len(parts) == 2 else None
        elif value.lower() == "any":
            icmp_type, code = 255, None
        else:
            raise UnsupportedFirewallRuleError(f"unsupported ICMP type {value}")
        if icmp_type != 255:
            self._add("icmp", icmp_type, code, negated=negated, to=self._slot(*_PROTO_MODULES))
        elif negated:                               # the kernel reads type 255 as any type
            self._never(self._slot(*_PROTO_MODULES))

    def _mac_source(self, option: str, negated: bool) -> None:
        self._belongs_to("mac")
        value, negated = self._value(option, negated)
        if not re.fullmatch(r"[0-9A-Fa-f]{1,2}(:[0-9A-Fa-f]{1,2}){5}", value):
            raise UnsupportedFirewallRuleError(f"invalid MAC address {value}")
        address = 0
        for byte in value.split(":"):
            address = address << 8 | int(byte, 16)
        slot = self._slot("mac")
        if negated:
            self._add("has_src_mac", to=slot)       # the module never matches without an Ethernet header
        self._add("src_mac", address, negated=negated, to=slot)

    def _ignore(self, option: str, negated: bool) -> None:
        """Options without effect on the decision: comments, counters, the IPv4 family."""
        if negated:
            raise UnsupportedFirewallRuleError(f"unsupported negation `! {option}`")
        for _ in range({"--comment": 1, "-c": 2, "--set-counters": 2}.get(option, 0)):
            self._next(option)

    _HANDLERS: dict[str, Callable[[_RuleParser, str, bool], None]] = {
        **dict.fromkeys(("-j", "--jump"), _jump),
        **dict.fromkeys(("-g", "--goto"), _goto),
        **dict.fromkeys(("-m", "--match"), _match_module),
        **dict.fromkeys(("-s", "--source", "--src", "-d", "--destination", "--dst"), _address),
        **dict.fromkeys(("--src-range", "--dst-range"), _address_range),
        **dict.fromkeys(("-p", "--protocol", "--proto"), _proto),
        **dict.fromkeys(("-i", "--in-interface", "-o", "--out-interface"), _interface),
        **dict.fromkeys(("-f", "--fragment"), _fragment),
        **dict.fromkeys(("--sport", "--source-port", "--dport", "--destination-port"), _ports),
        **dict.fromkeys(("--sports", "--source-ports", "--dports", "--destination-ports", "--ports"), _ports),
        **dict.fromkeys(("--state", "--ctstate"), _states),
        **dict.fromkeys(("--syn", "--tcp-flags"), _tcp_flags),
        **dict.fromkeys(("--tcp-option", "--chunk-types"), _proto_opaque),
        "--icmp-type": _icmp_type,
        "--mac-source": _mac_source,
        **dict.fromkeys(("--comment", "-c", "--set-counters", "-4", "--ipv4"), _ignore),
    }


def _follow_calls(chains: dict[str, list[FwRule]], main: str) -> tuple[tuple[str, ...], int]:
    """The chains that `main` can reach, in order of first call, and the largest number of nested calls."""
    called: list[str] = []
    depth: dict[str, int] = {}          # finished chains, callees first
    active: list[str] = []

    def visit(name: str) -> int:
        if name in active:
            loop = " -> ".join([*active[active.index(name) :], name])
            raise UnsupportedFirewallRuleError(f"loop of chain calls: {loop}")
        if name not in depth:
            called.append(name)
            active.append(name)
            depth[name] = max((1 + visit(rule.callee) for rule in chains.get(name, ()) if rule.callee), default=0)
            active.pop()
        return depth[name]

    largest = visit(main)
    return tuple(called[1:]), largest


def _check_shared_names(ir: FirewallIR) -> None:
    """
    Raise if matches that share a `hashlimit` table or a `recent` list give it different settings:
    the kernel keeps those of the rule that it loads first.
    """
    seen: dict[tuple[str, str], str] = {}
    for rule in ir.modeled_rules:
        for cond in rule.conditions:
            if cond.key is None or cond.kind not in ("limit", "recent") or cond.is_counted:
                continue
            text = cond.key[0]
            words = shlex.split(text)
            name = words[words.index("--name" if cond.kind == "recent" else "--hashlimit-name") + 1]
            if seen.setdefault((words[0], name), text) != text:
                raise UnsupportedFirewallRuleError(
                    f"the {words[0]} matches named `{name}` have different settings, in rule: {rule.text}"
                )


def _renumber(rules: Iterable[FwRule], number: Callable[[str], int]) -> list[FwRule]:
    """Give each condition that has a state of its own the occurrence `number(text)`."""
    out = []
    for rule in rules:
        conditions = [
            replace(c, args=(c.args[0], number(c.args[0]))) if c.is_counted else c for c in rule.conditions
        ]
        out.append(replace(rule, conditions=tuple(conditions)))
    return out


def _number_occurrences(ir: FirewallIR) -> None:
    """Number the occurrences of each match that has a state of its own from 1, chain after chain."""
    seen: Counter[str] = Counter()

    def number(text: str) -> int:
        seen[text] += 1
        return seen[text]

    for name, rules in ir.modeled_chains.items():
        ir.chains[name] = _renumber(rules, number)


def _align_occurrences(ir1: FirewallIR, ir2: FirewallIR) -> None:
    """
    Renumber the occurrences of `ir2` so that a rule kept from `ir1` keeps its token bucket and its
    truth values: in each chain, rules before and after the change pair with their counterpart, and
    the k-th occurrence of a text inside the change pairs with the k-th one it replaces.
    """
    modeled1 = ir1.modeled_chains
    total: Counter[str] = Counter()
    for rules in modeled1.values():
        for rule in rules:
            for cond in rule.conditions:
                if cond.is_counted:
                    total[cond.args[0]] = max(total[cond.args[0]], cond.args[1])

    for name, rules2 in ir2.modeled_chains.items():
        rules1 = modeled1.get(name, [])
        plain1, plain2 = (_renumber(rules, lambda text: 1) for rules in (rules1, rules2))
        pre, _, mid2, suf = _detect_window_diff(plain1, plain2)
        start, end = len(pre), len(rules1) - len(suf)
        available: dict[str, deque[int]] = {}
        for rule in rules1[start:end]:
            for cond in rule.conditions:
                if cond.is_counted:
                    available.setdefault(cond.args[0], deque()).append(cond.args[1])

        def number(text: str) -> int:
            if available.get(text):
                return available[text].popleft()
            total[text] += 1
            return total[text]

        ir2.chains[name] = rules1[:start] + _renumber(mid2, number) + rules1[end:]


_LONG_COMMANDS = {
    "--policy": "-P",
    "--new-chain": "-N",
    "--append": "-A",
    "--insert": "-I",
    "--delete": "-D",
    "--replace": "-R",
    "--flush": "-F",
}


class _IptablesReader:
    """Collect the filter chains of an iptables script or of an iptables-save dump."""

    def __init__(self) -> None:
        self.policies: dict[str, str] = {}
        self.chains: dict[str, list[FwRule]] = {name: [] for name in BUILTIN_CHAINS}
        self._user_chains: set[str] = set()
        # Lines that the model cannot represent, with the chain they change (`None` when unknown)
        self._rejected: list[tuple[str | None, str, UnsupportedFirewallRuleError]] = []
        self._chain: str | None = None              # the chain that the current line changes

    def feed(self, line: str) -> None:
        self._chain = None
        try:
            if line.startswith(":"):
                self._declare(line[1:].split())
            else:
                tokens = _tokenize(line)
                self._command(tokens[1:] if tokens[0] == "iptables" else tokens, line)
        except UnsupportedFirewallRuleError as exc:
            self._rejected.append((self._chain, line, exc))

    def rejected(self, chains: Container[str]) -> Iterator[tuple[str, UnsupportedFirewallRuleError]]:
        """The rejected lines that may change one of `chains`."""
        return ((line, exc) for name, line, exc in self._rejected if name is None or name in chains)

    def _declare(self, words: list[str]) -> None:
        """A `:<chain> <policy> [<counters>]` line."""
        if not words:
            raise UnsupportedFirewallRuleError("chain declaration without a name")
        if words[0] in BUILTIN_CHAINS:
            self._set_policy(words[0], words[1] if len(words) >= 2 else "")
        else:
            self._new_chain(words[0])

    def _set_policy(self, chain: str, policy: str) -> None:
        self._chain = chain
        if policy.lower() not in ("accept", "drop"):
            raise UnsupportedFirewallRuleError(f"unsupported {chain} policy `{policy}`")
        self.policies[chain] = policy.lower()

    def _new_chain(self, name: str) -> None:
        if name in self.chains:
            raise UnsupportedFirewallRuleError(f"chain {name} declared twice")
        if name in _TARGETS:
            raise UnsupportedFirewallRuleError(f"chain {name} has the name of a target")
        if not name.isascii() or not name.isprintable() or set(name) & set(" \"'\\"):
            raise UnsupportedFirewallRuleError(f"unsupported chain name `{name}`")
        self.chains[name] = []
        self._user_chains.add(name)

    def _command(self, tokens: list[_Token], line: str) -> None:
        if len(tokens) >= 2 and tokens[0] in ("-t", "--table"):
            if tokens[1] != "filter":
                return
            tokens = tokens[2:]
        if not tokens:
            raise UnsupportedFirewallRuleError("empty iptables command")

        cmd = _LONG_COMMANDS.get(tokens[0], tokens[0])
        chain = str(tokens[1]) if len(tokens) >= 2 and not tokens[1].startswith("-") else None
        if cmd == "-N" and chain and len(tokens) == 2:
            self._new_chain(chain)
            return
        if cmd in ("-P", "-A", "-I", "-D", "-R", "-F"):
            self._chain = chain
        if cmd == "-P" and chain in BUILTIN_CHAINS and len(tokens) == 3:
            self._set_policy(chain, tokens[2])
        elif cmd == "-A" and chain in self.chains:
            self.chains[chain] += _RuleParser(tokens[2:], self._user_chains).parse(line)
        elif cmd == "-A" and chain:
            raise UnsupportedFirewallRuleError(f"no chain {chain}")
        else:
            raise UnsupportedFirewallRuleError(f"unsupported iptables command `{' '.join(tokens[:2])}`")


def parse_iptables(path: Path, allow_skip: bool = False, chain: str = "INPUT") -> FirewallIR:
    """
    Parse an iptables, iptables-save, or nftables rule file into FirewallIR, to analyse `chain`.

    A rule that the model cannot represent raises `UnsupportedFirewallRuleError`, or, with
    `allow_skip=True`, is recorded in full in `ir.skipped_rules`, if `chain` can reach it. A file
    without an explicit policy for `chain`, with a loop of chain calls, with an ambiguous nftables
    input chain, or with one `hashlimit` or `recent` name used with different settings, raises in
    both cases.
    """
    if chain not in BUILTIN_CHAINS:
        raise ValueError(f"The analysed chain must be one of {', '.join(BUILTIN_CHAINS)}; got {chain!r}")
    ir = FirewallIR(chain)

    def reject(rule: str, exc: UnsupportedFirewallRuleError) -> None:
        if not allow_skip:
            raise UnsupportedFirewallRuleError(f"{exc} in rule: {rule}") from None
        ir.skipped_rules.append(f"{rule}  [{exc}]")

    iptables = _IptablesReader()
    nft = _NftReader(reject)
    current_table = "filter"
    for raw_line in path.read_text(encoding="utf-8").splitlines():
        # `iptables-save -c` prefixes each rule with its packet and byte counters
        line = re.sub(r"^\[\d+:\d+\]\s*", "", raw_line.strip())
        if not line or line.startswith("#"):
            continue
        is_iptables = line.startswith((":", "-", "*")) or line.split()[0] in ("iptables", "COMMIT")
        if not (is_iptables and nft.at_top_level):
            nft.feed(line)
        elif line.startswith("*"):
            current_table = line[1:].strip().lower()
        elif line != "COMMIT" and current_table == "filter":
            iptables.feed(line)

    ir.policies, ir.chains = iptables.policies, iptables.chains
    ir.called, ir.depth = _follow_calls(ir.chains, chain)
    for line, exc in iptables.rejected(ir.modeled_chains):
        reject(line, exc)
    nft.finish(ir)

    if not ir.default_policy:
        raise UnsupportedFirewallRuleError(
            f"No explicit {chain} policy in {path.name} "
            f"(expected `-P {chain} <policy>`, `:{chain} <policy>`, or nftables `policy <policy>`)"
        )
    _check_shared_names(ir)
    _number_occurrences(ir)
    return ir


def list_skipped_rules(path: Path, chain: str | None = None) -> list[str]:
    """
    Return the rules of `path` that `allow_skip=True` leaves out of the model of `chain`.

    Without `chain`, the list covers every built-in chain that can be analysed, so it may name rules
    that do not concern the analysed one, but it never misses any.
    """
    if chain is not None:
        return parse_iptables(path, allow_skip=True, chain=chain).skipped_rules
    skipped: Counter[str] = Counter()
    errors = []
    for name in BUILTIN_CHAINS:
        try:
            skipped |= Counter(list_skipped_rules(path, name))
        except UnsupportedFirewallRuleError as exc:
            errors.append(exc)              # for example, no policy for this chain
    if len(errors) == len(BUILTIN_CHAINS):
        raise errors[0]
    return list(skipped.elements())



def environment_table(*irs: FirewallIR) -> dict[MatchKey, int]:
    """
    Number the parts of the environment that the rules use, in order of appearance: token buckets,
    `recent` lists, ip sets and opaque matches. Equal ones share a number.
    """
    table: dict[MatchKey, int] = {}
    for ir in irs:
        for rule in ir.modeled_rules:
            for cond in rule.conditions:
                if cond.key is not None:
                    table.setdefault(cond.key, len(table))
            if rule.effect[:1] == ("set_member",):
                table.setdefault(rule.effect[1], len(table))
    return table


def _effect_text(effect: Effect) -> str:
    name, *args = effect
    if name == "set_member":
        ip_set, dims, add = args
        return f"{'add' if add else 'delete'} {_flags_text_of_set(dims)} {'to' if add else 'from'} `{_key_label(ip_set)}`"
    keep, value = args
    changed, copied = {"save_mark": ("connmark", "mark"), "restore_mark": ("mark", "connmark")}.get(name, (name, ""))
    new = f"({copied} & {value:#x})" if copied else f"{value:#x}"
    return f"{changed} = {new}" if keep == 0 else f"{changed} = ({changed} & {keep:#x}) ^ {new}"


def _rule_spec(order: int, rule: FwRule) -> dict[str, Any]:
    entry: dict[str, Any] = {"order": order, "action": rule.action.upper() if rule.callee else rule.target}
    if rule.callee:
        entry["chain"] = rule.callee
    if rule.action == "continue":
        entry["verdict"] = "none"
    if rule.effect:
        entry["effect"] = _effect_text(rule.effect)
    values: dict[str, list[str | int]] = {}
    for cond in rule.conditions:
        name, text = cond.describe()
        values.setdefault(name, []).append(text)
    if rule.dst_port is not None:
        values["dst_port"][0] = rule.dst_port
    values = {"proto": values.pop("proto", []), "source": ["0.0.0.0/0"], "dst_port": ["any"], **values}
    for name, items in values.items():
        if items:
            entry[name] = items if name == "opaque" or len(items) > 1 else items[0]
    return entry


def extract_human_spec(path: Path, allow_skip: bool = False, chain: str = "INPUT") -> dict[str, Any]:
    """
    Generate a sysadmin-readable YAML specification of a firewall ruleset.

    `chain` and `rules` are the analysed chain; `called_chains` holds the user-defined chains that
    it can reach, as written.
    """
    ir = parse_iptables(path, allow_skip=allow_skip, chain=chain)
    rules, *called = (
        [_rule_spec(order, rule) for order, rule in enumerate(rules, start=1)] for rules in ir.modeled_chains.values()
    )
    spec: dict[str, Any] = {
        "domain": "firewall",
        "source": path.name,
        "chain": ir.chain,
        "default_policy": ir.default_policy.upper(),
        "rules": rules,
    }
    if called:
        spec["called_chains"] = dict(zip(ir.called, called))
    table = environment_table(ir)
    opaque = {cond.args for rule in ir.modeled_rules for cond in rule.conditions if cond.kind == "opaque"}
    for name, keys in (("environment", table.keys() - opaque), ("opaque_matches", opaque)):
        if keys:
            spec[name] = {number: _key_label(key) for key, number in table.items() if key in keys}
    if ir.skipped_rules:
        spec["skipped_unmodeled_rules"] = len(ir.skipped_rules)
    return spec


def infer_intent(
    v1_path: Path, v2_path: Path, chain: str = "INPUT", max_changes: int = 40, time_limit_s: float | None = 600.0
) -> dict[str, Any]:
    """The changes of decisions from V1 to V2, as an intent to review. See `firewall_changes.infer_intent`."""
    from lean_diff_proof import firewall_changes        # it imports this module

    return firewall_changes.infer_intent(v1_path, v2_path, chain, max_changes, time_limit_s)


def _effect_to_lean(effect: Effect, ids: dict[MatchKey, int]) -> str:
    name, *args = effect
    if name == "set_member":
        return f".setMember {ids[args[0]]} {_lean_bools(args[1])} {str(args[2]).lower()}"
    name = {"save_mark": "saveMark", "restore_mark": "restoreMark"}.get(name, name)
    return f".{name} {args[0]} {args[1]}"


def _rule_to_lean(r: FwRule, ids: dict[MatchKey, int]) -> str:
    conditions = ", ".join(c.to_lean(ids) for c in r.conditions)
    target = f".{r.action}" + (f' "{r.callee}"' if r.callee else "")
    if r.effect:
        target = f".update ({_effect_to_lean(r.effect, ids)})"
    return f"{{ conds := [{conditions}], target := {target} }}"


def _rule_to_json(r: FwRule, ids: dict[MatchKey, int]) -> dict[str, Any]:
    """The same term as `_rule_to_lean`."""
    target: list[Any] = [r.action, *([r.callee] if r.callee else [])]
    if r.effect:
        name, *args = r.effect
        if name == "set_member":
            args = [ids[args[0]], list(args[1]), args[2]]
        target = ["update", [name, *args]]
    return {"conds": [c.to_json(ids) for c in r.conditions], "target": target}


def ruleset_to_json(ir: FirewallIR, depth: int, ids: dict[MatchKey, int]) -> dict[str, Any]:
    """The analysed chain and those that it can reach, for the protocol of `diffprove-check`."""
    chains = [
        {"name": name, "rules": [_rule_to_json(r, ids) for r in rules]} for name, rules in ir.modeled_chains.items()
    ]
    return {"policy": ir.default_policy, "depth": depth, "chains": chains}


def _cells_to_lean(cells: Iterable[_Cell], ids: dict[MatchKey, int]) -> str:
    texts = [f".{name} {ids[key[0]]}" if key else f".{name}" for name, *key in cells]
    return f"[{', '.join(sorted(texts))}]"


def _emit_rule_list(name: str, rules: list[FwRule], ids: dict[MatchKey, int]) -> str:
    if not rules:
        return f"def {name} : List Rule := []\n"
    items = ",\n  ".join(_rule_to_lean(r, ids) for r in rules)
    # `noncomputable` skips the code generator, which overflows on long lists and serves no proof
    return f"noncomputable def {name} : List Rule := [\n  {items}\n]\n"


def _detect_window_diff(
    r1: list[FwRule], r2: list[FwRule]
) -> tuple[list[FwRule], list[FwRule], list[FwRule], list[FwRule]]:
    """Decompose r1 = pre ++ mid1 ++ suf and r2 = pre ++ mid2 ++ suf."""
    i = 0
    while i < len(r1) and i < len(r2) and r1[i] == r2[i]:
        i += 1
    j = 0
    while j < (len(r1) - i) and j < (len(r2) - i) and r1[len(r1) - 1 - j] == r2[len(r2) - 1 - j]:
        j += 1
    pre = r1[:i]
    suf = r1[len(r1) - j :] if j > 0 else []
    mid1 = r1[i : len(r1) - j] if j > 0 else r1[i:]
    mid2 = r2[i : len(r2) - j] if j > 0 else r2[i:]
    return pre, mid1, mid2, suf


def _validate_intent_entry(
    entry: Any, where: str, action_key: str, cidr_key: str, cidr_required: bool
) -> dict[str, Any]:
    """Validate the fields of one intent entry; they are written verbatim into the Lean file."""
    if not isinstance(entry, dict):
        raise ValueError(f"Intent field `{where}` must be a mapping")
    out = dict(entry)

    for key, allowed in (("proto", PROTOCOLS), (action_key, ACTIONS)):
        val = out.get(key)
        if not isinstance(val, str) or val.lower() not in allowed:
            raise ValueError(f"Intent field `{where}.{key}` must be one of {', '.join(allowed)}; got {val!r}")
        out[key] = val.lower()

    port = out.get("dst_port")
    if type(port) is not int or not 0 <= port <= MAX_PORT:
        raise ValueError(f"Intent field `{where}.dst_port` must be an integer in 0..{MAX_PORT}; got {port!r}")

    cidr = out.get(cidr_key)
    if cidr is not None or cidr_required:
        try:
            # Check the type first: ipaddress also accepts plain integers
            if not isinstance(cidr, str):
                raise ValueError
            cidr_to_range(cidr)
        except ValueError:
            raise ValueError(f"Intent field `{where}.{cidr_key}` must be an IPv4 CIDR; got {cidr!r}") from None
    return out


def _load_intent(path: Path) -> dict[str, Any]:
    """Load and validate a firewall intent file. Raises `ValueError` naming the invalid field."""
    raw = yaml.safe_load(path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise ValueError("Intent file must be a mapping with a `delta` entry")
    if "changes" in raw:
        raise ValueError("No proof is generated for an intent with `changes`: the compiled checker verifies it")
    intent = dict(raw)
    intent["chain"] = raw.get("chain", "INPUT")
    if intent["chain"] not in BUILTIN_CHAINS:
        raise ValueError(f"Intent field `chain` must be one of {', '.join(BUILTIN_CHAINS)}; got {raw['chain']!r}")

    delta = _validate_intent_entry(raw.get("delta"), "delta", "expected_action", "source_cidr", cidr_required=True)
    if delta.get("witness_ip"):
        try:
            ipaddress.IPv4Address(str(delta["witness_ip"]))
        except ValueError:
            raise ValueError(
                f"Intent field `delta.witness_ip` must be an IPv4 address; got {delta['witness_ip']!r}"
            ) from None
    limit, over_limit = delta.get("limit"), delta.get("over_limit_action")
    if limit is not None or over_limit is not None:
        if not isinstance(over_limit, str) or over_limit.lower() not in ACTIONS:
            raise ValueError(
                f"Intent field `delta.over_limit_action` must be one of {', '.join(ACTIONS)} when there is a "
                f"`limit`; got {over_limit!r}"
            )
        if delta.get("preserve_earlier_rules"):
            raise ValueError("Intent field `delta.limit` cannot be used with `preserve_earlier_rules`")
        try:
            delta["limit"] = _rate_text(str(limit), "--hashlimit-upto")
        except UnsupportedFirewallRuleError:
            raise ValueError(f"Intent field `delta.limit` must be a rate such as 10/min; got {limit!r}") from None
        delta["over_limit_action"] = over_limit.lower()
    intent["delta"] = delta

    invariants = raw.get("security_invariants") or []
    if not isinstance(invariants, list):
        raise ValueError("Intent field `security_invariants` must be a list")
    intent["security_invariants"] = [
        _validate_intent_entry(
            inv, f"security_invariants[{idx}]", "must_be", "except_source_cidr", cidr_required=False
        )
        for idx, inv in enumerate(invariants)
    ]
    return intent




# --- The evolution to verify ------------------------------------------------------------------


@dataclass(frozen=True)
class _Region:
    """Packets of one protocol, to one port, from a source range. Mirrors `DiffProve.Network.Region`."""

    src: tuple[int, int]
    port: int
    proto: int
    excluded: tuple[int, int] | None = None

    def contains(self, p: Packet) -> bool:
        return (
            self.src[0] <= p.src_ip <= self.src[1]
            and not (self.excluded and self.excluded[0] <= p.src_ip <= self.excluded[1])
            and p.dst_port == self.port
            and p.proto == self.proto
        )

    def to_lean(self) -> str:
        excluded = f"except := some ⟨{self.excluded[0]}, {self.excluded[1]}⟩, " if self.excluded else ""
        return f"{{ src := ⟨{self.src[0]}, {self.src[1]}⟩, {excluded}port := {self.port}, proto := {self.proto} }}"

    def to_json(self) -> list[Any]:
        """The region, for the protocol of `diffprove-check`."""
        excluded = [["not", ["src", *self.excluded]]] if self.excluded else []
        return ["and", ["src", *self.src], *excluded, ["dport", [[self.port, self.port]]], ["proto", self.proto]]

    def _cannot_hold(self, cond: Condition) -> bool:
        """Mirrors `Cond.cannotHold`."""
        a = cond.args
        match cond.kind, cond.negated:
            case "src", False:
                inside_excluded = self.excluded is not None and self.excluded[0] <= a[0] and a[1] <= self.excluded[1]
                return a[1] < self.src[0] or self.src[1] < a[0] or a[1] < a[0] or inside_excluded
            case "src", True:
                return a[0] <= self.src[0] and self.src[1] <= a[1]
            case "dport", negated:
                return _in_ranges(a[0], self.port) == negated
            case "ports", True:
                return _in_ranges(a[0], self.port)
            case "proto", negated:
                return (self.proto == a[0]) == negated
            case "recent", True:
                return a[0] == "set"
        return False

    def relevant(self, chains: dict[str, list[FwRule]]) -> tuple[set[_Cell], dict[str, list[FwRule]]]:
        """
        The rules that matter for a packet of the region, and the cells that only the other ones
        change. Mirrors `Chains.relevant`.
        """
        stopped = {  # the rules that the guard stops, or that cannot decide
            name: [
                (any(map(self._cannot_hold, r.guard)), r.action == "continue" or any(map(self._cannot_hold, r.conditions)))
                for r in rules
            ]
            for name, rules in chains.items()
        }
        rules_with_state = [
            (r, flags) for name, rules in chains.items() for r, flags in zip(rules, stopped[name]) if not flags[0]
        ]
        ignored = {cell for r, (_, silent) in rules_with_state if silent for cell in r.writes}
        while True:
            kept = {
                name: [
                    r for r, (guarded, silent) in zip(rules, stopped[name])
                    if not (guarded or (silent and r.writes <= ignored))
                ]
                for name, rules in chains.items()
            }  # fmt: skip
            read = {cell for rules in kept.values() for r in rules for cell in r.reads_among(ignored)}
            if not read:
                return ignored, kept
            ignored -= read

    def holds_conditions(self, conditions: Iterable[Condition]) -> bool:
        """Whether the conditions hold together only inside the region. Mirrors `onlyInside`."""
        positive = [c for c in conditions if not c.negated]
        return (
            any(c.kind == "src" and self.src[0] <= c.args[0] and c.args[1] <= self.src[1] for c in positive)
            and any(c.kind == "dport" and all(r == (self.port, self.port) for r in c.args[0]) for c in positive)
            and any(c.kind == "proto" and c.args[0] == self.proto for c in positive)
        )

    def active_outside(
        self, chains: dict[str, list[FwRule]], rules: list[FwRule], ignored: set[_Cell]
    ) -> list[FwRule]:
        """
        The rules that may have an effect outside the region, except on the cells `ignored`. Mirrors
        `Rule.quietOutside`.
        """

        def is_quiet(r: FwRule) -> bool:
            if self.holds_conditions(r.guard):
                return True
            return r.writes <= ignored and (
                r.action == "continue"
                or self.holds_conditions(r.conditions)
                or (r.action == "jump" and not self.active_outside(chains, chains.get(r.callee, []), ignored))
            )

        return [r for r in rules if not is_quiet(r)]


def _invariant_region(invariant: dict[str, Any]) -> _Region:
    """The packets that a security invariant of the intent is about."""
    excluded = invariant.get("except_source_cidr")
    return _Region(
        (0, MAX_IP),
        invariant["dst_port"],
        PROTO_NUMBERS[invariant["proto"]],
        cidr_to_range(excluded) if excluded else None,
    )


@dataclass(frozen=True)
class _Patch:
    """One chain in V1 (`pre + old + post`) and V2 (`pre + new + post`). Mirrors `ChainPatch`."""

    name: str
    pre: list[FwRule]
    old: list[FwRule]
    new: list[FwRule]
    post: list[FwRule]

    @property
    def changed(self) -> bool:
        return bool(self.old or self.new)


_MAX_CALL_PATHS = 4                 # paths of calls tried for each chain in a search


@dataclass
class _Evolution:
    """Two rulesets with aligned opaque matches, the intent, and the window that changed in each chain."""

    ir1: FirewallIR
    ir2: FirewallIR
    intent: dict[str, Any]
    compositional: bool = True

    def __post_init__(self) -> None:
        _align_occurrences(self.ir1, self.ir2)
        delta = self.intent["delta"]
        self.region = _Region(cidr_to_range(delta["source_cidr"]), delta["dst_port"], PROTO_NUMBERS[delta["proto"]])
        self.expected: str = delta["expected_action"]

        self.chain = self.ir1.chain
        self.depth = max(self.ir1.depth, self.ir2.depth)
        before, after = self.ir1.modeled_chains, self.ir2.modeled_chains
        self.patches = [
            _Patch(name, *_detect_window_diff(before.get(name, []), after.get(name, [])))
            for name in dict.fromkeys([*before, *after])
        ]
        self.changed_patches = [patch for patch in self.patches if patch.changed]
        same_policy = self.ir1.default_policy == self.ir2.default_policy
        self.windowed = self.compositional and same_policy
        self.over_limit: str = delta.get("over_limit_action", "")
        self.bucket = self._declared_bucket(delta["limit"]) if self.over_limit else None

        # Chain whose window the packets must reach to be concerned by the expected action
        self.preserved_chain = ""
        self._probes: dict[str, FirewallIR] = {}
        if delta.get("preserve_earlier_rules") and self.changed_patches:
            if len(self.changed_patches) > 1 or not same_policy:
                raise ValueError(
                    "Intent field `delta.preserve_earlier_rules` needs a change in a single chain, with the same "
                    f"policy; changed chains: {', '.join(patch.name for patch in self.changed_patches)}"
                )
            (patch,) = self.changed_patches
            self.preserved_chain = patch.name
            for action in ACTIONS:
                probing = [*patch.pre, FwRule((), action), *patch.post]
                self._probes[action] = replace(self.ir2, chains={**self.ir2.chains, patch.name: probing})

    def _declared_bucket(self, rate: str) -> MatchKey:
        """The bucket of the changed rule of V2 that has the rate declared in the intent."""
        buckets = dict.fromkeys(
            c.args for patch in self.patches for r in patch.new for c in r.conditions if c.kind == "limit"
        )
        found = [bucket for bucket in buckets if _rate_of(bucket) == rate]
        if len(found) != 1:
            raise ValueError(
                f"Intent field `delta.limit` must be the rate of exactly one token bucket of the changed rules of V2; "
                f"got {rate}, changed rules have: {', '.join(map(_key_label, buckets)) or 'none'}"
            )
        return found[0]

    def ignored_cells(self, ordered: bool = False) -> set[_Cell]:
        """
        The parts of the state that only rules without another effect outside the delta change, and
        that no other rule reads: V1 and V2 may leave them different (see `windowsAgree`). With
        `ordered`, the rules ahead of the changes may read them (see `orderedChain`).
        """
        before, after = self.ir1.modeled_chains, self.ir2.modeled_chains
        ignored = {cell for p in self.patches for r in (*p.old, *p.new) for cell in r.writes}
        while True:
            kept = [
                rule
                for patch in self.patches
                for rules in (
                    () if ordered else patch.pre, patch.post, self.region.active_outside(before, patch.old, ignored),
                    self.region.active_outside(after, patch.new, ignored),
                )
                for rule in rules
            ]  # fmt: skip
            read = {cell for rule in kept for cell in rule.reads_among(ignored)}
            if not read:
                return ignored
            ignored -= read

    def expected_for(self, p: Packet) -> str:
        """The action that the intent gives to a packet of the delta."""
        return self.expected if self.bucket is None or dict(p.tokens).get(self.bucket) else self.over_limit

    def describe(self, p: Packet) -> str:
        """The packet, with the tokens of every bucket that V1 or V2 looks at, even if it has none."""
        for ir in (self.ir1, self.ir2):
            for bucket in ir.traverse(p)[2].consulted:
                p = p.with_tokens(bucket, dict(p.tokens).get(bucket, 0))
        return p.describe()

    def decisions(self, p: Packet) -> tuple[str, str]:
        return self.ir1.evaluate(p)[0], self.ir2.evaluate(p)[0]

    def changed(self, p: Packet) -> bool:
        before, after = self.decisions(p)
        return before != after

    def breaks_safety(self, p: Packet) -> bool:
        """Whether a packet of the delta violates the specification of V2."""
        if self.ir2.evaluate(p)[0] == self.expected_for(p):
            return False
        # With `preserve_earlier_rules`, a packet that does not reach the window keeps its V1 decision
        return all(probe.evaluate(p)[0] == action for action, probe in self._probes.items())

    def packet(self, src_ip: int, port: int, proto: int) -> Packet:
        """A packet with the interfaces that the hook of the analysed chain sees."""
        in_iface, out_iface = {"INPUT": ("eth0", ""), "FORWARD": ("eth0", "eth1"), "OUTPUT": ("", "eth0")}[self.chain]
        return Packet(src_ip, port, proto, in_iface=in_iface, out_iface=out_iface)

    def is_possible(self, p: Packet) -> bool:
        """Whether the hook of the analysed chain can see the interfaces of the packet."""
        return (p.in_iface == "") == (self.chain == "OUTPUT") and (p.out_iface == "") == (self.chain == "INPUT")

    def decider(self, p: Packet) -> str:
        """What takes the V2 decision for `p`."""
        rule = self.ir2.evaluate(p)[1]
        return f"rule `{rule.text}`" if rule else f"the {self.chain} policy"

    @staticmethod
    def rules_in_context(ir: FirewallIR, rules: dict[str, list[FwRule]]) -> list[FwRule]:
        """The rules of each chain, with the conditions of the calls that lead to it added to their own."""
        paths: dict[str, list[tuple[Condition, ...]]] = {}

        def walk(name: str, path: tuple[Condition, ...]) -> None:
            known = paths.setdefault(name, [])
            if len(known) < _MAX_CALL_PATHS:
                known.append(path)
                for rule in ir.chains.get(name, ()):
                    if rule.callee:
                        walk(rule.callee, (*path, *rule.conditions))

        walk(ir.chain, ())
        return [
            replace(rule, conditions=(*path, *rule.conditions))
            for name, chain_rules in rules.items()
            for rule in chain_rules
            for path in paths.get(name, ())
        ]

    def changed_rules(self) -> list[FwRule]:
        return [
            *self.rules_in_context(self.ir2, {patch.name: patch.new for patch in self.patches}),
            *self.rules_in_context(self.ir1, {patch.name: patch.old for patch in self.patches}),
        ]

    def rules_against(self, action: str) -> list[FwRule]:
        """The V2 rules that may give another decision than `action`."""
        others = {
            name: [r for r in rules if r.action in (*ACTIONS, "return") and r.action != action]
            for name, rules in self.ir2.modeled_chains.items()
        }
        return self.rules_in_context(self.ir2, others)


def _load_evolution(
    v1_path: Path, v2_path: Path, intent_path: Path, compositional: bool = True, allow_skip: bool = False
) -> _Evolution:
    intent = _load_intent(intent_path)
    ir1 = parse_iptables(v1_path, allow_skip=allow_skip, chain=intent["chain"])
    ir2 = parse_iptables(v2_path, allow_skip=allow_skip, chain=intent["chain"])
    return _Evolution(ir1, ir2, intent, compositional)


# --- Search for witnesses and counterexamples -------------------------------------------------

_SEARCH_BUDGET = 1500               # packets evaluated per search
_SEARCH_SEED_RULES = 50
_CONDITION_FIELDS = {
    "src": ("src_ip",), "dst": ("dst_ip",), "proto": ("proto",), "sport": ("src_port",), "dport": ("dst_port",),
    "ports": ("dst_port", "src_port"), "in_iface": ("in_iface",), "out_iface": ("out_iface",),
    "state": ("conn_state",), "tcp_flags": ("tcp_flags",), "has_src_mac": ("src_mac",), "src_mac": ("src_mac",),
    "mark": ("mark", "connmark"), "connmark": ("connmark", "mark"),     # CONNMARK copies one to the other
}  # fmt: skip
_MAX_SEARCHED_HITS = 8              # hits of a `recent` list given to a packet beyond the count of the rule


class _PacketSearch:
    """
    Look for a packet with a given property among the packets accepted by `allowed`.

    The search starts from packets that satisfy the rules of interest. While the property does not
    hold, it changes one field at a time so that the rules that decide no longer match.
    Field values come from the conditions of the two rule lists.
    """

    def __init__(self, evo: _Evolution, allowed: Callable[[Packet], bool], src_ips: Iterable[int] = ()) -> None:
        self._evo = evo
        self._allowed = allowed
        self._values: dict[str, list[Any]] = {
            "src_ip": [*src_ips],
            "dst_ip": [0, int(ipaddress.IPv4Address("192.0.2.1"))],
            "proto": [evo.region.proto, 6, 17, 1, 253],
            "src_port": [40000, 53],
            "dst_port": [evo.region.port, 80, 8080],
            "in_iface": ["eth0", "lo", "dummy0"],
            "out_iface": ["", "eth0", "eth1"],
            "conn_state": [*STATES],
            "tcp_flags": [2, 16, 0, 1, 63],
            "icmp": [(8, 0), (0, 0), (3, 1)],
            "src_mac": [None, 0x020000000001, 0x020000000002],
            "mark": [0],
            "connmark": [0],
        }
        rules = [r for ir in (evo.ir1, evo.ir2) for r in ir.modeled_rules]
        conditions = dict.fromkeys(c for r in rules for c in r.conditions)
        for cond in conditions:
            self._add_values(cond)
        self._values = {name: list(dict.fromkeys(values)) for name, values in self._values.items()}
        # The conditions that read the state, except those of rules such as a LOG with a limit, which
        # change nothing that another rule reads
        self._stateful = list(dict.fromkeys(
            c for r in rules for c in r.conditions
            if c.reads and not (r.action == "continue" and not r.effect and c.is_counted)
        ))  # fmt: skip

    def _add_values(self, cond: Condition) -> None:
        a = cond.args
        match cond.kind:
            case "src" | "dst":
                around = (a[0], a[1], a[0] - 1, a[1] + 1)
                self._values[f"{cond.kind}_ip"] += [ip for ip in around if 0 <= ip <= MAX_IP]
            case "sport" | "dport" | "ports":
                around = [n for lo, hi in a[0] for n in (lo, hi, lo - 1, hi + 1) if 0 <= n <= MAX_PORT]
                for name in _CONDITION_FIELDS[cond.kind]:
                    self._values[name] += around
            case "in_iface" | "out_iface":
                self._values[cond.kind] += [a[0] + "0", a[0]] if a[1] else [a[0]]
            case "tcp_flags":
                self._values["tcp_flags"] += [a[1] & 63, a[1] ^ (a[0] & -a[0])]
            case "icmp":
                code = a[1] or 0
                self._values["icmp"] += [(a[0], code), (a[0], (code + 1) % 256)]
            case "proto" | "src_mac":
                self._values[cond.kind].append(a[0])
            case "mark" | "connmark":
                for name in ("mark", "connmark"):
                    self._values[name] += [a[1], a[1] ^ (a[0] & -a[0])]
            case "attr_in" | "attr_bits" | "attr_any_bit":
                largest = ATTRIBUTES.get(a[0], (MAX_U32, ""))[0]
                if cond.kind == "attr_in":
                    around = [n for lo, hi in a[1] for n in (lo, hi, lo - 1, hi + 1)]
                elif cond.kind == "attr_bits":
                    around = [a[2], a[2] ^ (a[1] & -a[1])]
                else:
                    around = [a[1] & -a[1]]
                values = self._values.setdefault(a[0], [_ATTRIBUTE_DEFAULTS.get(a[0], 0), 0])
                values += [n for n in around if 0 <= n <= largest]
            case "state_or_nat":
                self._values.setdefault("ctStatus", [0]).append(a[1] & -a[1])

    def _candidates(self, p: Packet, cond: Condition) -> Iterator[Packet]:
        """Packets that differ from `p` in what `cond` looks at."""
        a = cond.args
        match cond.kind:
            case "icmp":
                yield from (replace(p, icmp_type=t, icmp_code=c) for t, c in self._values["icmp"])
            case "attr_in" | "attr_bits" | "attr_any_bit":
                yield from (p.with_attribute(a[0], v) for v in self._values[a[0]])
            case "state_or_nat":
                yield from (replace(p, conn_state=state) for state in STATES)
                tracked = p if p.tracked else replace(p, conn_state="established")
                yield from (tracked.with_attribute("ctStatus", v) for v in self._values["ctStatus"])
            case "limit":
                yield from (p.with_tokens(a, n) for n in range(min(_bucket_size(a), 3) + 1))
            case "recent":
                _, recent_list, _, _, window, count, _ = a
                _, address = cond.recent_key(p)
                inside, outside = (0, 1) if window is None else (window, window + 1)
                for hits in dict.fromkeys((count, count - 1, 0, *range(1, min(count, _MAX_SEARCHED_HITS)))):
                    yield p.with_recent(recent_list, address, [inside] * hits)
                yield p.with_recent(recent_list, address, [outside] * count)
                yield p.with_recent(recent_list, address, [inside] * count, same_ttl=False)
            case "in_set":
                element = p.set_key(*a)
                yield p.with_set_member(a[0], element, (a[0], element) not in p.ip_sets)
            case "opaque":
                histories = {()}
                if cond.reads:
                    ends = [ir.traverse(p)[2].histories for ir in (self._evo.ir1, self._evo.ir2)]
                    ends = [end.get(a, ()) for end in ends]
                    histories |= {end[:length] for end in ends for length in range(len(end) + 1)}
                for history in sorted(histories):
                    yield replace(p, true_opaque=p.true_opaque ^ {(a, history)})
            case _:
                fields = _CONDITION_FIELDS[cond.kind]
                yield from (replace(p, **{name: v}) for name in fields for v in self._values[name])

    def _variants(self, p: Packet, cond: Condition, want: bool) -> Iterator[Packet]:
        """
        Allowed packets that differ from `p` in one field and for which `cond` is `want` when the
        packet arrives.
        """
        return (q for q in self._candidates(p, cond) if cond.holds(q) == want and q.is_valid() and self._allowed(q))

    def _other_states(self, p: Packet) -> Iterator[Packet]:
        """The same packet in other environments: earlier rules may hide what a condition reads on arrival."""
        for cond in self._stateful:
            yield from (q for q in self._candidates(p, cond) if q != p and q.is_valid() and self._allowed(q))

    def _fit(self, p: Packet, rule: FwRule) -> Packet | None:
        """Change `p` so that `rule` matches it."""
        for index, cond in enumerate(rule.conditions):
            if not cond.holds(p):
                settled = rule.conditions[:index]
                variants = self._variants(p, cond, True)
                fitted = next((q for q in variants if all(c.holds(q) for c in settled)), None)
                if fitted is None:
                    return None
                p = fitted
        return p

    def find(self, goal: Callable[[Packet], bool], bases: list[Packet], rules: list[FwRule]) -> Packet | None:
        bases = [p for p in bases if self._allowed(p)]
        fitted = [self._fit(p, rule) for rule in rules[:_SEARCH_SEED_RULES] for p in bases]
        queue = deque(dict.fromkeys([*bases, *(p for p in fitted if p is not None)]))
        seen = set(queue)
        for _ in range(_SEARCH_BUDGET):
            if not queue:
                return None
            p = queue.popleft()
            if goal(p):
                return p
            for q in itertools.chain(self._without_path(p), self._other_states(p)):
                if q not in seen:
                    seen.add(q)
                    queue.append(q)
        return None

    def _without_path(self, p: Packet) -> Iterator[Packet]:
        """Variants of `p` that a rule on its way no longer matches."""
        for ir in (self._evo.ir1, self._evo.ir2):
            _, path = ir.trace(p)
            for cond in dict.fromkeys(cond for rule in path for cond in rule.conditions):
                # All the values of an attribute are tried: there are few, and V1 and V2 may differ on one
                limit = None if cond.kind.startswith("attr") else 3
                yield from itertools.islice(self._variants(p, cond, False), limit)


def _delta_search(evo: _Evolution) -> tuple[_PacketSearch, Packet]:
    """A search restricted to the delta (and to `witness_ip`, when the intent gives one)."""
    witness_ip = evo.intent["delta"].get("witness_ip")
    if witness_ip:
        src_ips = [int(ipaddress.IPv4Address(str(witness_ip)))]
        search = _PacketSearch(evo, lambda p: evo.region.contains(p) and p.src_ip == src_ips[0], src_ips)
    else:
        src_lo, src_hi = evo.region.src
        first = min(src_lo + 1, src_hi)
        src_ips = list(range(first, min(first + 64, src_hi + 1)))
        search = _PacketSearch(evo, evo.region.contains, src_ips)
    return search, evo.packet(src_ips[0], evo.region.port, evo.region.proto)


def _find_witness(evo: _Evolution) -> Packet | None:
    search, base = _delta_search(evo)
    return search.find(lambda p: evo.is_possible(p) and evo.changed(p), [base], evo.changed_rules())


# --- Lean generation --------------------------------------------------------------------------

# Definitions that reduce the evaluation of literal rules to conditions on the packet fields and on
# the state that the packet finds
_UNFOLD_RULES = (
    "evalTail_nil, evalTail_verdict_cons, evalTail_state_cons, Target.resumes, Target.result, Rule.matches, Rule.after, "
    "condsHold, condsAfter, Cond.holds, Cond.after, Match.holds, Interval.contains, ifaceMatches, Packet.tracked, "
    "Packet.recentKey, State.setRecent, State.hasEntry, RecentEntry.touch, Update.apply, State.mark_ite, "
    "State.connmark_ite, State.tokens_ite, State.recent_ite, State.version_ite, RecentEntry.hits_ite, "
    "RecentEntry.sameTtl_ite, List.any_cons, List.any_nil, List.cons_append, List.nil_append, Option.all_some, "
    "Option.all_none, Option.none_or, Option.some_or, Option.isSome_some, Option.isSome_none, Nat.and_zero, "
    "Nat.and_assoc, Nat.zero_xor, Nat.xor_zero, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.not_true, "
    "Bool.not_false, Bool.true_or, Bool.or_true, Bool.or_false, Bool.false_or, true_and, and_true, false_and, and_false, "
    "ite_self, Bool.false_eq_true, ↓reduceIte"
)
# The same for the evaluation of a ruleset whose chains are literal
_UNFOLD_CHAINS = (
    "evalRuleset, evalChain, evalCalled, Packet.initial, Chains.rules, List.lookup_cons, List.lookup_nil, "
    f"String.reduceBEq, Option.getD_some, Option.getD_none, {_UNFOLD_RULES}"
)
# Gives `grind` the bounds of the packet fields
_FIELD_BOUNDS = "  have ⟨_, _, _, _, _, _, _, _⟩ : Packet.headerValid p := hValid.1\n"
_MAX_GRIND_WINDOW = 6               # changed rules; above, `grind` gets the whole chains
_MAX_GRIND_RULES = 30               # rules that matter in a region; above, only the decidable check is tried


def _first_of(*alternatives: list[str], indent: str = "  ") -> str:
    """A `first` block: each alternative is a sequence of tactics, the next one is tried if it fails."""
    if len(alternatives) == 1:
        return "".join(f"{indent}{line}\n" for line in alternatives[0])
    return f"{indent}first\n" + "".join(
        f"{indent}| (" + f"\n{indent}   ".join(lines) + ")\n" for lines in alternatives
    )


def _for_each_patch(proofs: Iterable[str]) -> str:
    """A term for `∀ c ∈ patches, ...` from one proof for each chain, in order."""
    terms = "".join(f"List.forall_mem_cons.2 ⟨{proof}, " for proof in proofs)
    return f"{terms}fun _ h => absurd h List.not_mem_nil{'⟩' * terms.count('⟨')}"


def _environment_facts(rules: Iterable[FwRule], ids: dict[MatchKey, int]) -> str:
    """What `Packet.valid` says about the attributes and the `recent` windows that the rules use."""
    attributes: set[str] = set()
    windows: dict[tuple[int, bool, int], set[int]] = {}         # by list, side and mask
    for cond in (cond for rule in rules for cond in rule.conditions):
        if cond.kind.startswith("attr"):
            attributes.add(cond.args[0])
        elif cond.kind == "recent":
            _, recent_list, dst, mask, window, *_ = cond.args
            windows.setdefault((ids[recent_list], dst, mask), set()).update(() if window is None else (window,))
    facts = [f"hValid.attr_le .{name} {ATTRIBUTES[name][0]} (by decide)" for name in sorted(attributes & ATTRIBUTES.keys())]
    if attributes & {"uid", "gid", "socket"}:
        facts.append("hValid.owner")
    if "ctReply" in attributes:
        facts.append("hValid.direction")
    for (number, dst, mask), used in sorted(windows.items()):
        address = f"({'p.dstIp' if dst else 'p.srcIp'} &&& {mask})"
        seconds = sorted(used)
        facts += [
            f"hValid.hits_le {number} {address} {short} {long} (by decide)" for short, long in zip(seconds, seconds[1:])
        ]
        facts += [f"hValid.hits_le_all {number} {address} {window}" for window in seconds[-1:]]
    return "".join(f"  have _ := {fact}\n" for fact in facts)


def _emit_patches(evo: _Evolution, ids: dict[MatchKey, int]) -> tuple[list[str], list[str]]:
    """
    The Lean definitions of the chains, up to `v1Chains` and `v2Chains`, and the names of those that
    hold rules. The rules that V1 and V2 share are written once.
    """
    parts: list[str] = []
    names: list[str] = []
    patches: list[str] = []
    for index, patch in enumerate(evo.patches, start=1):
        notes = ["analysed"] if patch.name == evo.chain else []
        notes += [f"not called in {v}" for v, ir in (("V1", evo.ir1), ("V2", evo.ir2)) if patch.name not in ir.modeled_chains]
        parts.append(f"-- Chain {patch.name}" + (f" ({', '.join(notes)})" if notes else ""))
        fields = [f'name := "{patch.name}"']
        for part in ("pre", "old", "new", "post"):
            if rules := getattr(patch, part):
                names.append(f"chain{index}{part.capitalize()}")
                parts.append(_emit_rule_list(names[-1], rules, ids))
                fields.append(f"{part} := {names[-1]}")
        patches.append(f"{{ {', '.join(fields)} }}")
    parts += [
        "noncomputable def patches : List ChainPatch := [\n  " + ",\n  ".join(patches) + "\n]\n",
        "noncomputable def v1Chains : Chains := chainsBefore patches",
        "noncomputable def v2Chains : Chains := chainsAfter patches\n",
    ]
    return parts, names


def _version_number(history: History, ids: dict[MatchKey, int]) -> int:
    """The version that `Cond.after` and `Update.apply` give after these changes."""
    version = 0
    for change in history:
        version = version * 1000000 + ids[change, 1] + 1 if change else version + 1
    return version


def _packet_to_lean(p: Packet, ids: dict[MatchKey, int]) -> str:
    """The packet, with the part of its environment that has a number in `ids`."""
    attributes = [f"({_attribute_to_lean(name)}, {value})" for name, value in p.attributes]
    tokens = [f"({ids[key]}, {count})" for key, count in p.tokens if key in ids]
    recent = [
        f"(({ids[key]}, {address}), ({list(ages)}, {str(same_ttl).lower()}))"
        for (key, address), (ages, same_ttl) in p.recent
        if key in ids
    ]
    oracle = [f"({ids[key]}, {_version_number(history, ids)})" for key, history in sorted(p.true_opaque) if key in ids]
    sets = [f"({ids[key]}, {list(element)})" for key, element in sorted(p.ip_sets) if key in ids]
    set_ports = [f"({ids[key]}, {_lean_bools(kinds)})" for key, kinds in p.set_ports if key in ids and kinds != (False,)]
    environment = [
        (attributes, "attr := attrsOf [{}]"),
        ([str(p.mark)] if p.mark else [], "mark := {}"),
        ([str(p.connmark)] if p.connmark else [], "connmark := {}"),
        (tokens, "tokens := valuesOf [{}]"),
        (recent, "recent := recentOf [{}]"),
        (oracle, "oracle := fun i v => ([{}] : List (Nat × Nat)).contains (i, v)"),
        (sets, "sets := fun i k => ([{}] : List (Nat × List Nat)).contains (i, k)"),
        (set_ports, "setPorts := fun i => (([{}] : List (Nat × List Bool)).lookup i).getD [false]"),
    ]
    return (
        f"{{ srcIp := {p.src_ip}, dstIp := {p.dst_ip}, srcPort := {p.src_port}, dstPort := {p.dst_port}, "
        f"proto := {p.proto},\n      inIface := {_lean_chars(p.in_iface)}, outIface := {_lean_chars(p.out_iface)}, "
        f"connState := .{p.conn_state}, tcpFlags := {p.tcp_flags},\n      icmpType := {p.icmp_type}, "
        f"icmpCode := {p.icmp_code}, srcMac := {'none' if p.src_mac is None else f'some {p.src_mac}'}"
        + "".join(f",\n      {text.format(', '.join(items))}" for items, text in environment if items)
        + " }"
    )


def _witness_is_valid(p: Packet) -> str:
    """A proof of `Packet.valid witness`."""
    lists = "recentOf_valid _" if p.recent else "recentOf_valid []"
    return f"⟨by decide +kernel, by decide +kernel, {lists}⟩"


def generate_lean_proof(
    v1_path: Path,
    v2_path: Path,
    intent_path: Path,
    compositional: bool = True,
    allow_skip: bool = False,
) -> tuple[str, list[tuple[str, str, str]]]:
    """
    Generate a complete Lean 4 proof instantiating `DiffProve.DiffContract` and
    certifying `DiffProve.CertifiedEvolution` for firewall rule evolution.
    """
    evo = _load_evolution(v1_path, v2_path, intent_path, compositional, allow_skip)
    ir1, ir2 = evo.ir1, evo.ir2
    delta = evo.intent["delta"]
    proto_name = delta["proto"].upper()
    expected = evo.expected
    policy1, policy2 = f"Action.{ir1.default_policy}", f"Action.{ir2.default_policy}"
    ids = environment_table(ir1, ir2)
    facts = _FIELD_BOUNDS + _environment_facts([*ir1.modeled_rules, *ir2.modeled_rules], ids)
    region = evo.region
    (src_lo, src_hi), port, proto = region.src, region.port, region.proto

    mode = "window" if evo.windowed else "direct"
    changed = ", ".join(patch.name for patch in evo.changed_patches) or "none"
    lean_parts = [
        "import DiffProve.Core",
        "import DiffProve.Network",
        "open DiffProve DiffProve.Network",
        "set_option maxRecDepth 8192",
        "set_option linter.unusedSimpArgs false",
        "",
        "-- Auto-generated by lean-diff-proof (Frontend: firewall)",
        f"-- V1: {v1_path.name} ({len(list(ir1.modeled_rules))} rules) | "
        f"V2: {v2_path.name} ({len(list(ir2.modeled_rules))} rules)",
        f"-- Mode: {mode} | Changed chains: {changed}",
        "-- Protocol numbers: 1 icmp, 6 tcp, 17 udp",
    ]
    if ids:
        lean_parts.append("-- Token buckets, `recent` lists and opaque matches (the proofs hold for every state):")
        lean_parts += [f"--   {number}: {_key_label(key)}" for key, number in ids.items()]
    lean_parts.append("")

    definitions, rule_lists = _emit_patches(evo, ids)
    lean_parts += definitions
    # Names to unfold to reach the literal rules of V1 and V2
    whole_chains = ", ".join([
        "v1Chains", "v2Chains", "chainsBefore", "chainsAfter", "chainsWith", "patches", "List.map_cons",
        "List.map_nil", *rule_lists, _UNFOLD_CHAINS,
    ])  # fmt: skip

    ruleset = f'{evo.depth} "{evo.chain}"'          # arguments shared by the statements about rulesets
    v1_eval = f"evalRuleset v1Chains {ruleset} {policy1}"
    v2_eval = f"evalRuleset v2Chains {ruleset} {policy2}"
    if len(evo.patches) > 1:
        lean_parts.append(
            f"-- Every called chain exists, and no path has more than {evo.depth} nested calls: the fuel of\n"
            "-- `evalRuleset` does not matter (`evalRuleset_depth`).\n"
            "theorem chain_calls_checked :\n"
            f'    callsOk v1Chains {evo.depth} (v1Chains.rules "{evo.chain}") = true ∧\n'
            f'    callsOk v2Chains {evo.depth} (v2Chains.rules "{evo.chain}") = true := by\n'
            "  decide +kernel\n"
        )

    in_delta = f"{src_lo} ≤ p.srcIp ∧ p.srcIp ≤ {src_hi} ∧ p.dstPort = {port} ∧ p.proto = {proto}"
    spec_body = f"a = Action.{expected}"
    if evo.preserved_chain:
        lean_parts += [
            "-- No earlier rule keeps the packet away from the change",
            "def reached (p : Packet) : Prop :=",
            f'  reachesWindow patches "{evo.preserved_chain}" {ruleset} {policy2} p',
            "",
        ]
        spec_body = f"(reached p → {spec_body}) ∧ (¬ reached p → a = v1Eval p)"
    safety_goal = f"{v2_eval} p = Action.{expected}"
    if evo.bucket is not None:
        parts = [f"(0 < p.tokens {ids[evo.bucket]} → {{}} = Action.{expected})",
                 f"(p.tokens {ids[evo.bucket]} = 0 → {{}} = Action.{evo.over_limit})"]  # fmt: skip
        spec_body, safety_goal = (" ∧ ".join(parts).replace("{}", value) for value in ("a", f"{v2_eval} p"))
    lean_parts += [
        f"noncomputable def v1Eval (p : Packet) : Action := {v1_eval} p",
        f"noncomputable def v2Eval (p : Packet) : Action := {v2_eval} p",
        "",
        "def inDelta (p : Packet) : Prop :=",
        f"  {in_delta}",
        "",
        "def deltaRegion : Region :=",
        f"  {region.to_lean()}",
        "",
        "noncomputable def fwContract : DiffContract Packet Action where",
        "  v1         := v1Eval",
        "  v2         := v2Eval",
        "  validInput := Packet.valid",
        "  inDelta    := inDelta",
        f"  specV2     := fun p a => inDelta p → {spec_body}",
        "",
    ]

    def by_relevant_rules(name: str, region_name: str, region: _Region) -> list[list[str]]:
        """
        Leave out the rules of V2 without effect in the region (Lean checks which), then run `grind`.
        The rules that remain are added to the Lean file. Gives no alternative when there are too many.
        """
        ignored, chains = region.relevant(
            {patch.name: [*patch.pre, *patch.new, *patch.post] for patch in evo.patches}
        )
        if sum(map(len, chains.values())) > _MAX_GRIND_RULES:
            return []
        literal = ",\n  ".join(
            f'("{chain}", [' + ",\n    ".join(_rule_to_lean(r, ids) for r in rules) + "])"
            for chain, rules in chains.items()
        )
        lean_parts.append(f"def {name} : Chains := [\n  {literal}\n]\n")
        cells = _cells_to_lean(ignored, ids)
        return [[
            f"have hRelevant : v2Chains.relevant {region_name} {cells} = {name} := by decide +kernel",
            f"rw [evalRuleset_relevant v2Chains {ruleset} {policy2} {region_name} {cells} p hMem (by decide +kernel),",
            "  hRelevant]",
            f"simp only [{name}, {_UNFOLD_CHAINS}, hPort, hProto] <;> grind",
        ]]

    by_whole_chains = [f"simp only [{whole_chains}, hPort, hProto] <;> grind"]
    obligations: list[tuple[str, str, str]] = []

    # Stage 1a: Safety
    thm_delta_safety = "firewall_delta_safety"
    traffic = f"All {proto_name} traffic from {delta['source_cidr']} to port {port}"
    if evo.preserved_chain:
        description = (
            f"{traffic} that reaches the change in {evo.preserved_chain} gets {expected.upper()}; "
            "the rest keeps its V1 decision"
        )
    elif evo.bucket is not None:
        description = (
            f"{traffic} gets {expected.upper()} while `{_key_label(evo.bucket)}` has a token, else "
            f"{evo.over_limit.upper()}"
        )
    else:
        description = f"{traffic} gets {expected.upper()}"
    obligations.append((thm_delta_safety, "Stage 1a (Safety)", description))

    header = (
        f"theorem {thm_delta_safety} : Safety fwContract := by\n"
        f"  intro p hValid hDelta\n"
        f"{facts}"
        f"  have hDelta : {in_delta} := hDelta\n"
        f"  obtain ⟨hLo, hHi, hPort, hProto⟩ := hDelta\n"
        f"  have hMem : deltaRegion.mem p := ⟨⟨hLo, hHi⟩, by simp [deltaRegion], hPort, hProto⟩\n"
    )
    if evo.preserved_chain:
        window = f'"{evo.preserved_chain}"'
        windows = _for_each_patch(
            "fun _ call tail s => ?_" if patch.name == evo.preserved_chain else "fun h => absurd h (by simp)"
            for patch in evo.patches
        )
        attempts = [
            [f"refine windowAlways_sound patches {window} Action.{expected} deltaRegion p ?_ hMem", "decide +kernel"],
            [
                "unfold windowDecides patches",
                f"refine {windows}",
                f"simp only [{', '.join([*rule_lists, _UNFOLD_RULES])}, hPort, hProto] <;> grind",
            ],
        ]
        lean_parts.append(
            f"{header}"
            f"  have hWindow : windowDecides patches {window} ChainPatch.new p Action.{expected} := by\n"
            + _first_of(*attempts, indent="    ")
            + f"  exact ⟨fun hReach =>\n"
            f"    evalChain_skip_unmatched_prefix patches {window} {ruleset} {policy2} Action.{expected} p hReach hWindow,\n"
            f"    fun hMiss =>\n"
            f"    evalChain_prefix_matched_preserved patches {window} {ruleset} {policy2} p hMiss (by decide +kernel)⟩\n"
        )
    else:
        if compositional:
            always = [
                f"refine evalChain_always v2Chains {ruleset} {policy2} Action.{expected} deltaRegion p ?_ hMem",
                "decide +kernel",
            ]
            # An action that depends on the tokens is out of reach of the linear-time check
            attempts = [] if evo.bucket is not None else [always]
            attempts += by_relevant_rules("deltaChains", "deltaRegion", region)
        else:
            attempts = []
        lean_parts.append(f"{header}  show {safety_goal}\n" + _first_of(*(attempts or [by_whole_chains])))

    # Global security invariants
    invariants: list[tuple[str, str]] = []  # (theorem name, universally quantified statement)
    for idx, inv in enumerate(evo.intent["security_invariants"], start=1):
        inv_region, inv_action = _invariant_region(inv), inv["must_be"]
        inv_port, inv_proto = inv_region.port, inv_region.proto
        thm_inv = f"firewall_invariant_{idx}"
        if inv_region.excluded:
            e_lo, e_hi = inv_region.excluded
            scope = f"outside {inv['except_source_cidr']}"
            excl_lean = f"(some ⟨{e_lo}, {e_hi}⟩ : Option Interval)"
            cond = f"¬ ({e_lo} ≤ p.srcIp ∧ p.srcIp ≤ {e_hi})"
            excl_proof = f"intro e he; cases (show {excl_lean} = some e from he); exact hSrc"
        else:
            scope = "for all addresses"
            excl_lean = "(none : Option Interval)"
            cond = "True"
            excl_proof = f"intro e he; cases (show {excl_lean} = some e from he)"
        obligations.append((
            thm_inv,
            "Stage 1a (Safety)",
            f"Port {inv_port}/{inv['proto']} always gets {inv_action.upper()} {scope}",
        ))
        invariants.append((
            thm_inv,
            f"∀ p : Packet, p.valid → p.dstPort = {inv_port} → p.proto = {inv_proto} → "
            f"{cond} → v2Eval p = Action.{inv_action}",
        ))
        checked = [
            f"refine evalChain_invariant_decide v2Chains {ruleset} {policy2} Action.{inv_action} {inv_port} {inv_proto}",
            f"  {excl_lean} p hValid hPort hProto ?_ ?_",
            f"· {excl_proof}",
            "· decide +kernel",
        ]
        if compositional:
            member = (
                f"have hMem : Region.mem {inv_region.to_lean()} p :=\n"
                f"       ⟨⟨Nat.zero_le _, Nat.le_of_lt_succ hValid.1.1⟩, (by {excl_proof}), hPort, hProto⟩"
            )
            by_grind = by_relevant_rules(f"invariant{idx}Chains", inv_region.to_lean(), inv_region)
            attempts = [checked, *([member, *lines] for lines in by_grind)]
        else:
            attempts = [by_whole_chains]
        lean_parts.append(
            f"theorem {thm_inv} (p : Packet) (hValid : p.valid)\n"
            f"    (hPort : p.dstPort = {inv_port}) (hProto : p.proto = {inv_proto}) (hSrc : {cond}) :\n"
            f"    v2Eval p = Action.{inv_action} := by\n"
            f"{facts}"
            f"  show {v2_eval} p = Action.{inv_action}\n" + _first_of(*attempts)
        )

    # Stage 1b: Effectiveness (Witness)
    thm_witness = "firewall_effectiveness"
    witness = _find_witness(evo) or _delta_search(evo)[1]
    obligations.append((
        thm_witness,
        "Stage 1b (Effectiveness)",
        f"The decision for the witness packet {evo.describe(witness)} changes (the rule is not shadowed)",
    ))
    lean_parts.append(
        f"def witness : Packet :=\n"
        f"    {_packet_to_lean(witness, ids)}\n\n"
        f"theorem {thm_witness} : Effectiveness fwContract := by\n"
        f"  refine ⟨witness, ?_, ?_, ?_⟩\n"
        f"  · show Packet.valid witness\n"
        f"    exact {_witness_is_valid(witness)}\n"
        f"  · show {in_delta.replace('p.', 'witness.')}\n"
        f"    decide +kernel\n"
        f"  · show {v1_eval} witness ≠ {v2_eval} witness\n"
        f"    decide +kernel\n"
    )

    # Stage 2: Non-regression for every packet outside the delta
    thm_nr = "firewall_non_regression"
    obligations.append((
        thm_nr,
        "Stage 2 (Non-Regression)",
        "Every other packet keeps its decision, for all addresses, ports, protocols, interfaces and states",
    ))
    by_whole_chains = [f"simp only [{whole_chains}] <;> grind"]
    if evo.windowed:
        before, after = ir1.modeled_chains, ir2.modeled_chains
        ignored = evo.ignored_cells()
        # Chains that differ outside the delta, but that only packets of the delta may reach
        skipped = [
            patch.name
            for patch in evo.changed_patches
            if patch.name != evo.chain
            and region.active_outside(before, patch.old, ignored) != region.active_outside(after, patch.new, ignored)
        ]
        skip = "[" + ", ".join(f'"{name}"' for name in skipped) + "]"
        attempts = [[
            f"refine evalChain_same_outside patches {skip} {_cells_to_lean(ignored, ids)} {evo.depth} {ruleset} {policy1} "
            f"⟨{src_lo}, {src_hi}⟩ {port} {proto} p hOut ?_ ?_ <;> decide +kernel"
        ]]
        changed_rules = [rule for patch in evo.changed_patches for rule in (*patch.old, *patch.new)]
        if {cell for rule in changed_rules for cell in rule.writes} - ignored:
            # Another rule reads what the change writes: this is safe if it comes before the change
            cells = _cells_to_lean(evo.ignored_cells(ordered=True), ids)
            attempts.append([
                f"refine evalChain_same_outside_ordered patches {cells} {evo.depth + 1} {ruleset} {policy1}",
                f"  ⟨{src_lo}, {src_hi}⟩ {port} {proto} p hOut ?_",
                "decide +kernel",
            ])
        if len(changed_rules) <= _MAX_GRIND_WINDOW:
            windows = _for_each_patch(
                "fun call tail s => ?_" if patch.changed else "fun _ _ _ => rfl" for patch in evo.patches
            )
            attempts.append([
                f"refine evalChain_window_congr patches {ruleset} {policy1} p ?_",
                "unfold patches",
                f"refine {windows} <;> refine Prod.ext ?_ ?_ <;>",
                f"  simp only [{', '.join([*rule_lists, _UNFOLD_RULES])}] <;> grind",
            ])
            # A change that writes or reads the state may depend on the rules around it
            stateful = any(rule.writes or any(c.reads for c in rule.conditions) for rule in changed_rules)
            if (stateful or len(evo.changed_patches) > 1) and len(list(ir2.modeled_rules)) <= _MAX_GRIND_RULES:
                attempts.append(by_whole_chains)
        else:
            attempts.append(by_whole_chains)
    else:
        attempts = [by_whole_chains]
    lean_parts.append(
        f"theorem {thm_nr} : NonRegression fwContract := by\n"
        f"  intro p hValid hOut\n"
        f"{facts}"
        f"  have hOut : ¬ ({in_delta}) := hOut\n"
        f"  show {v1_eval} p = {v2_eval} p\n" + _first_of(*attempts)
    )

    # CertifiedEvolution bundle (instantiates DiffProve.Core)
    lean_parts.append(
        "theorem evolution_certified : CertifiedEvolution fwContract :=\n"
        f"  ⟨{thm_delta_safety}, {thm_witness}, {thm_nr}⟩\n"
    )
    if invariants:
        statements = "".join(f" ∧\n    ({statement})" for _, statement in invariants)
        proofs = ", ".join(["evolution_certified", *(name for name, _ in invariants)])
        lean_parts.append(
            "theorem evolution_certified_with_invariants :\n"
            f"    CertifiedEvolution fwContract{statements} :=\n"
            f"  ⟨{proofs}⟩\n"
        )

    return "\n".join(lean_parts), obligations


def find_counterexamples(
    v1_path: Path,
    v2_path: Path,
    intent_path: Path,
    failed_theorems: set[str],
) -> dict[str, str]:
    """Find concrete human-readable counterexample packets for failed firewall obligations."""
    if not failed_theorems:
        return {}
    evo = _load_evolution(v1_path, v2_path, intent_path, allow_skip=True)
    (src_lo, src_hi), port, proto = evo.region.src, evo.region.port, evo.region.proto
    cex: dict[str, str] = {}

    if "firewall_delta_safety" in failed_theorems:
        search, base = _delta_search(evo)
        suspects = evo.rules_against(evo.expected)
        if evo.over_limit:
            suspects += evo.rules_against(evo.over_limit)
        if p := search.find(evo.breaks_safety, [base], suspects):
            after = evo.decisions(p)[1].upper()
            cex["firewall_delta_safety"] = (
                f"Packet({evo.describe(p)}) -> V2={after} (expected {evo.expected_for(p).upper()}), by {evo.decider(p)}"
            )

    if "firewall_effectiveness" in failed_theorems and _find_witness(evo) is None:
        base = _delta_search(evo)[1]
        before, after = evo.decisions(base)
        cex["firewall_effectiveness"] = (
            f"Packet({evo.describe(base)}) -> V1={before.upper()}, V2={after.upper()} (unchanged: the rule is shadowed)"
        )

    if "firewall_non_regression" in failed_theorems:
        outside_ip = src_hi + 1 if src_hi < MAX_IP else max(src_lo - 1, 0)
        inside_ip = min(src_lo + 1, src_hi)
        bases = [
            evo.packet(outside_ip, port, proto),
            *(evo.packet(inside_ip, other, proto) for other in (80, 8080)),
            *(evo.packet(inside_ip, port, other) for other in (6, 17)),
        ]
        search = _PacketSearch(evo, lambda p: not evo.region.contains(p), [outside_ip, inside_ip])
        if p := search.find(evo.changed, bases, evo.changed_rules()):
            before, after = evo.decisions(p)
            cex["firewall_non_regression"] = (
                f"Packet({evo.describe(p)}) -> V1={before.upper()}, V2={after.upper()} (unintended change)"
            )

    for idx, inv in enumerate(evo.intent["security_invariants"], start=1):
        name = f"firewall_invariant_{idx}"
        if name not in failed_theorems:
            continue
        must_be = inv["must_be"]
        scope = _invariant_region(inv)
        after_excluded = scope.excluded[1] + 1 if scope.excluded else 0
        sources = [ip for ip in (int(ipaddress.IPv4Address("198.51.100.1")), after_excluded) if ip <= MAX_IP]
        bases = [evo.packet(ip, scope.port, scope.proto) for ip in sources]
        search = _PacketSearch(evo, scope.contains, sources)
        if p := search.find(lambda p: evo.decisions(p)[1] != must_be, bases, evo.rules_against(must_be)):
            after = evo.decisions(p)[1].upper()
            cex[name] = f"Packet({evo.describe(p)}) -> V2={after} (must be {must_be.upper()}), by {evo.decider(p)}"

    return cex

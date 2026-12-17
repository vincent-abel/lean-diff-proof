"""Random filter tables, packets aimed at their rules, and the bytes of these packets."""

from __future__ import annotations

import hashlib
import ipaddress
import random
import socket
import struct
from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass, field, replace

from lean_diff_proof.frontends.firewall import TCP_FLAGS

MACS = ("02:00:00:00:00:10", "02:00:00:00:00:11")       # of eth0 and eth1
# The networks of the test. The kernel refuses some packets before the filter table (a local source
# for instance), so each role has its own addresses.
LOCAL = ("10.0.0.0/8",)
BEHIND_ETH1 = ("198.18.0.0/15",)
OUTSIDE = ("172.16.0.0/12", "192.0.2.0/24", "203.0.113.0/24")
UNTRACKED_PORT = 9
BURST = 2               # of every `limit` and `hashlimit`; the rate is so slow that no token comes back
WINDOW_S = 100_000      # of every `recent`, longer than any test
OTHER_PROTOCOLS = (2, 50, 89)
# The ip sets that a table can use, by name: the type, and the kinds of the dimensions of an element
# (True for a port), as `Packet.set_ports` has them. The ports of an element are `proto * 65536 + port`.
SET_TYPES = {"s": ("hash:ip", (False,)), "t": ("hash:ip,port", (False, True))}
SET_PORTS = (22, 53, 80, 443)
_SET_PROTOCOLS = {6: "tcp", 17: "udp", 132: "sctp", 136: "udplite", 1: "icmp"}
# The names that ipset prints for ICMP types and codes (`lib/icmp.c`); the first one of a pair wins
_ICMP_NAMES = {
    "echo-reply": (0, 0), "pong": (0, 0), "network-unreachable": (3, 0), "host-unreachable": (3, 1),
    "protocol-unreachable": (3, 2), "port-unreachable": (3, 3), "fragmentation-needed": (3, 4),
    "source-route-failed": (3, 5), "network-unknown": (3, 6), "host-unknown": (3, 7),
    "network-prohibited": (3, 9), "host-prohibited": (3, 10), "TOS-network-unreachable": (3, 11),
    "TOS-host-unreachable": (3, 12), "communication-prohibited": (3, 13), "host-precedence-violation": (3, 14),
    "precedence-cutoff": (3, 15), "source-quench": (4, 0), "network-redirect": (5, 0), "host-redirect": (5, 1),
    "TOS-network-redirect": (5, 2), "TOS-host-redirect": (5, 3), "echo-request": (8, 0), "ping": (8, 0),
    "router-advertisement": (9, 0), "router-solicitation": (10, 0), "ttl-zero-during-transit": (11, 0),
    "ttl-zero-during-reassembly": (11, 1), "ip-header-bad": (12, 0), "required-option-missing": (12, 1),
    "timestamp-request": (13, 0), "timestamp-reply": (14, 0), "address-mask-request": (17, 0),
    "address-mask-reply": (18, 0),
}  # fmt: skip

_ICMP_QUERIES = {8: 0, 13: 14, 17: 18}      # type -> type of the reply
_HOOK_ROLES = {"INPUT": (OUTSIDE, LOCAL), "FORWARD": (OUTSIDE, BEHIND_ETH1), "OUTPUT": (LOCAL, OUTSIDE)}


def _address(text: str) -> int:
    return int(ipaddress.IPv4Address(text))


def _text(address: int) -> str:
    return str(ipaddress.IPv4Address(address))


def _in(address: int, networks: Iterable[str]) -> bool:
    return any(ipaddress.IPv4Address(address) in ipaddress.IPv4Network(network) for network in networks)


@dataclass(frozen=True)
class Probe:
    """One packet to send, as it is when it arrives at the tested chain."""

    src: int
    dst: int
    proto: int = 6
    sport: int = 40000
    dport: int = 80
    flags: int = TCP_FLAGS["SYN"]
    icmp_type: int = 8
    icmp_code: int = 0
    length: int = 60
    ttl: int = 64
    tos: int = 0
    mac: int = 0x020000000099
    in_iface: str = "eth0"
    broadcast: bool = False     # in a broadcast frame
    number: int = 1             # ICMP identifier
    # "": nothing happened before; "reply": it answers a packet sent the other way; "error": an ICMP
    # error about a UDP packet sent the other way
    history: str = ""

    @property
    def flow(self) -> tuple[int, ...]:
        """What connection tracking reads, the same in both directions."""
        ends = [(self.src, self.sport), (self.dst, self.dport)]
        if self.proto == 1:
            return (1, self.number)
        if self.proto not in (6, 17):
            ends = [(self.src, 0), (self.dst, 0)]
        return (self.proto, *(value for end in sorted(ends) for value in end))


# --- Bytes


def _checksum(data: bytes) -> int:
    total = sum(struct.unpack(f"!{(len(data) + 1) // 2}H", data + b"\0" * (len(data) % 2)))
    while total >> 16:
        total = (total & 0xFFFF) + (total >> 16)
    return ~total & 0xFFFF


def _ip(src: int, dst: int, proto: int, payload: bytes, *, ttl: int = 64, tos: int = 0) -> bytes:
    def header(checksum: int) -> bytes:
        return struct.pack("!BBHHHBBHII", 0x45, tos, 20 + len(payload), 1, 0, ttl, proto, checksum, src, dst)

    return header(_checksum(header(0))) + payload


def _transport(p: Probe) -> bytes:
    """The part after the IP header, with the length that the probe asks for if it is long enough."""
    if p.proto == 6:
        body = struct.pack("!HHIIBBHHH", p.sport, p.dport, 1000, 1001, 5 << 4, p.flags, 8192, 0, 0)
    elif p.proto == 17:
        body = struct.pack("!HHHH", p.sport, p.dport, max(p.length - 20, 8), 0)
    elif p.proto == 1:
        body = struct.pack("!BBHHH", p.icmp_type, p.icmp_code, 0, p.number if p.history != "error" else 0, 1)
        if p.history == "error":
            body += _ip(p.dst, p.src, 17, struct.pack("!HHHH", p.dport, p.sport, 8, 0))
    else:
        body = b"\0" * 8
    body = body.ljust(p.length - 20, b"\0")
    if p.proto == 1:
        return body[:2] + struct.pack("!H", _checksum(body)) + body[4:]
    if p.proto in (6, 17):
        pseudo = struct.pack("!IIHH", p.src, p.dst, p.proto, len(body))
        at = 16 if p.proto == 6 else 6
        return body[:at] + struct.pack("!H", _checksum(pseudo + body) or 0xFFFF) + body[at + 2 :]
    return body


def packet_length(p: Probe) -> int:
    return 20 + len(_transport(p))


def iface_mac(iface: str) -> str:
    """The MAC address of an interface of the firewall side: `MACS` for eth0 and eth1, and for the
    other interfaces a job may ask for (see `iptables_real.set_up_network`), one derived from the name."""
    if iface in ("eth0", "eth1"):
        return MACS[int(iface[-1])]
    digest = hashlib.sha1(iface.encode()).digest()
    return "02:01:" + ":".join(f"{byte:02x}" for byte in digest[:4])


def _frame(p: Probe, data: bytes, iface: str) -> dict[str, str]:
    to = b"\xff" * 6 if p.broadcast else bytes.fromhex(iface_mac(iface).replace(":", ""))
    return {"from": iface, "data": (to + p.mac.to_bytes(6, "big") + b"\x08\x00" + data).hex()}


def to_send(p: Probe, hook: str) -> dict[str, str]:
    """The packet and where it comes from. A router has already taken one from the TTL that `FORWARD` sees."""
    data = _ip(p.src, p.dst, p.proto, _transport(p), ttl=p.ttl + (hook == "FORWARD"), tos=p.tos)
    return {"from": "self", "data": data.hex()} if hook == "OUTPUT" else _frame(p, data, p.in_iface)


def opening(p: Probe, hook: str, routes: dict[str, list[str]] | None = None) -> dict[str, str] | None:
    """The packet in the other direction that comes first, if the probe has a history. `routes` are
    the networks of the extra interfaces of the job, as `out_iface` reads them."""
    if not p.history:
        return None
    other = replace(p, src=p.dst, dst=p.src, sport=p.dport, dport=p.sport, flags=TCP_FLAGS["SYN"], length=60)
    other = replace(other, history="", broadcast=False, in_iface=out_iface(p, hook, routes) or "eth0")
    if p.history == "error":
        other = replace(other, proto=17, length=28)
    elif p.proto == 1:
        other = replace(other, icmp_type=next(t for t, reply in _ICMP_QUERIES.items() if reply == p.icmp_type))
    hook = {"INPUT": "OUTPUT", "OUTPUT": "INPUT"}.get(hook, hook)
    return {**to_send(replace(other, ttl=64), hook), "arrival": f"{hook}.arrived"}


def connection_state(p: Probe) -> str:
    """The state that connection tracking gives the probe, lower case, as the model names it."""
    if p.history:
        return "related" if p.history == "error" else "established"
    if p.proto == 17 and p.sport == UNTRACKED_PORT:
        return "untracked"
    if p.proto == 1:
        return "new" if p.icmp_type in _ICMP_QUERIES else "invalid"
    if p.proto == 6:
        # A first packet with a valid set of flags (PSH aside): SYN alone, or ACK (loose pickup),
        # either with URG. SYN-ACK, RST and FIN do not open a connection.
        return "new" if p.flags & ~TCP_FLAGS["PSH"] in (2, 34, 16, 48) else "invalid"
    return "new"


def out_iface(p: Probe, hook: str, routes: dict[str, list[str]] | None = None) -> str:
    """The interface a packet leaves by: the longest route of `routes` (extra interface -> networks)
    that holds its destination, else eth1 for the networks behind it, else the default route."""
    if hook == "INPUT":
        return ""
    best: tuple[int, str] | None = None
    for name, networks in (routes or {}).items():
        for network in networks:
            net = ipaddress.IPv4Network(network)
            if ipaddress.IPv4Address(p.dst) in net and (best is None or net.prefixlen > best[0]):
                best = (net.prefixlen, name)
    if best is not None:
        return best[1]
    return "eth1" if _in(p.dst, BEHIND_ETH1) else "eth0"


# --- Ip sets

SetElement = tuple[int, ...]


def set_element_text(kind: str, element: SetElement) -> str:
    """An element as `ipset restore` reads it, numbers only."""
    address = _text(element[0])
    if kind == "hash:ip":
        return address
    proto, port = divmod(element[1], 65536)
    if proto == 1:
        return f"{address},icmp:{port >> 8}/{port & 0xFF}"
    return f"{address},{_SET_PROTOCOLS.get(proto, proto)}:{port}"


def parse_set_element(kind: str, text: str) -> SetElement:
    """An element as `ipset save` prints it: the inverse of `set_element_text`, with the names of ipset."""
    if kind == "hash:ip":
        return (_address(text),)
    address, _, rest = text.partition(",")
    name, _, port_text = rest.rpartition(":")
    protocols = {value: key for key, value in _SET_PROTOCOLS.items()}
    if name in protocols:
        proto = protocols[name]
    elif name.isdigit():
        proto = int(name)
    else:
        proto = socket.getprotobyname(name)
    if proto == 1:
        icmp_type, code = _ICMP_NAMES[port_text] if port_text in _ICMP_NAMES else map(int, port_text.split("/"))
        port = icmp_type << 8 | code
    else:
        port = int(port_text)
    return (_address(address), proto * 65536 + port)


def parse_ipset_save(text: str) -> dict[str, set[SetElement]]:
    """The elements of each set of the output of `ipset save`."""
    kinds: dict[str, str] = {}
    found: dict[str, set[SetElement]] = {}
    for line in text.splitlines():
        words = line.split()
        if words[:1] == ["create"]:
            kinds[words[1]] = words[2]
            found[words[1]] = set()
        elif words[:1] == ["add"]:
            found[words[1]].add(parse_set_element(kinds[words[1]], words[2]))
    return found


# --- Rules

Hint = dict[str, object]        # fields of a probe that satisfy a match, or come close


@dataclass
class _Match:
    text: str
    hint: Hint = field(default_factory=dict)


@dataclass
class Case:
    """One filter table, the chain under test and the probes."""

    hook: str
    rules: str
    probes: list[Probe]
    # The ip sets that the rules name, with their initial elements
    sets: dict[str, frozenset[SetElement]] = field(default_factory=dict)

    def set_lines(self) -> list[str]:
        """The sets as `ipset restore` reads them."""
        lines = []
        for name, elements in sorted(self.sets.items()):
            kind = SET_TYPES[name][0]
            lines += [f"create {name} {kind}", *(f"add {name} {set_element_text(kind, e)}" for e in sorted(elements))]
        return lines


class _Generator:
    def __init__(self, rng: random.Random, hook: str) -> None:
        self.rng, self.hook = rng, hook
        self.sources, self.destinations = _HOOK_ROLES[hook]
        self.hints: dict[str, list[Hint]] = {}
        self.values: dict[str, set[int]] = {}       # the bounds that the rules name, and their neighbours
        self.lists = 0
        # Half of the tables have one subject. The packets then come from few addresses and the rules
        # write what the others read: a state that nothing writes, or reads, would test nothing.
        self.theme = rng.choice(("", "", "", "recent", "marks", "connection", "bits", "sets"))
        self.hosts = rng.sample((1, 2, 3, 129, 254), {"recent": 1, "sets": 2}.get(self.theme, 5))
        self.used_sets: set[str] = set()
        self.set_contents = self._initial_sets()

    def _not(self, chance: float = 0.2) -> str:
        return "! " if self.rng.random() < chance else ""

    def _bounds(self, name: str, *values: int) -> None:
        self.values.setdefault(name, set()).update(v + step for v in values for step in (-1, 0, 1))

    def address(self, networks: Iterable[str]) -> int:
        networks = tuple(networks)
        net = ipaddress.IPv4Network(networks[0] if self.theme == "recent" else self.rng.choice(networks))
        # A small number of hosts, so that rules and packets meet
        return int(net.network_address) + self.rng.choice(self.hosts)

    def _range(self, largest: int) -> tuple[int, int]:
        lo = self.rng.randint(0, largest)
        return lo, self.rng.choice((lo, min(lo + 1, largest), min(lo + 40, largest), largest))

    # Each method gives one match of a kind

    def _cidr(self, option: str, name: str, networks: Iterable[str]) -> _Match:
        net = ipaddress.IPv4Network((self.address(networks), self.rng.choice((8, 12, 24, 25, 30, 31, 32))), False)
        lo, hi = int(net.network_address), int(net.broadcast_address)
        self._bounds(name, lo, hi)
        mask = self.rng.choice((net.prefixlen, net.netmask))
        return _Match(f"{self._not()}{option} {net.network_address}/{mask}", {name: self.rng.choice((lo, hi))})

    def src(self) -> _Match:
        return self._cidr("-s", "src", self.sources)

    def dst(self) -> _Match:
        return self._cidr("-d", "dst", self.destinations)

    def iprange(self) -> _Match:
        option, name, networks = self.rng.choice(
            (("--src-range", "src", self.sources), ("--dst-range", "dst", self.destinations))
        )
        lo = self.address(networks)
        hi = lo + self.rng.choice((0, 1, 60))
        if self.rng.random() < 0.1:
            lo, hi = hi, lo         # iptables only warns
        self._bounds(name, lo, hi)
        return _Match(f"-m iprange {self._not()}{option} {_text(lo)}-{_text(hi)}", {name: lo})

    # Exact names and wildcards (`eth+` is every name that starts with `eth`): some match both
    # interfaces of the test, one of them, or none
    IN_NAMES = ("eth0", "eth1", "eth+", "lo", "e+", "eth1+", "+", "wlan+", "lo+")
    OUT_NAMES = ("eth0", "eth1", "eth+", "lo", "et+", "eth0+", "+", "tun+")

    def iface(self) -> _Match:
        if self.hook == "INPUT" or (self.hook == "FORWARD" and self.rng.random() < 0.5):
            name = self.rng.choice(self.IN_NAMES)
            # The interfaces of the test that the name matches
            matched = [i for i in ("eth0", "eth1") if i == name or (name.endswith("+") and i.startswith(name[:-1]))]
            hint: Hint = {"in_iface": self.rng.choice(matched)} if matched else {}
            return _Match(f"{self._not()}-i {name}", hint)
        return _Match(f"{self._not()}-o {self.rng.choice(self.OUT_NAMES)}")

    def ports(self) -> _Match:
        proto = self.rng.choice((6, 17))
        text = f"-p {self.rng.choice(({6: 'tcp', 17: 'udp'}[proto], proto))}"
        low = self.rng.choice((0, 22, 80, 1024, 40000, 65000))
        lo, hi = low, low + self.rng.choice((0, 0, 1, 100, 535))
        side = self.rng.choice(("dport", "dport", "sport", "ports"))
        name = "sport" if side == "sport" else "dport"
        self._bounds(name, lo, hi)
        ports = str(lo) if lo == hi else f"{lo}:{hi}"
        if side == "ports" or self.rng.random() < 0.4:
            other = self.rng.choice((53, 443, 8080))
            self._bounds(name, other)
            option = "--ports" if side == "ports" else f"--{side}s"
            return _Match(f"{text} -m multiport {self._not()}{option} {other},{ports}", {"proto": proto, name: lo})
        if lo != hi:
            ports = self.rng.choice((ports, f":{hi}" if not lo else ports, f"{lo}:" if hi == 65535 else ports))
        module = "" if text[-1].isalpha() else f" -m {'tcp' if proto == 6 else 'udp'}"
        return _Match(f"{text}{module} {self._not()}--{side} {ports}", {"proto": proto, name: lo})

    def proto(self) -> _Match:
        proto = self.rng.choice((1, 6, 17, *OTHER_PROTOCOLS))
        return _Match(f"{self._not()}-p {proto}", {"proto": proto})

    def tcp_flags(self) -> _Match:
        if self.rng.random() < 0.4:
            return _Match(f"-p tcp {self._not()}--syn", {"proto": 6, "flags": TCP_FLAGS["SYN"]})
        mask = self.rng.sample(sorted(TCP_FLAGS), self.rng.randint(1, 6))
        comp = [name for name in mask if self.rng.random() < 0.4]
        text = f"-p tcp {self._not()}--tcp-flags {','.join(mask)} {','.join(comp) or 'NONE'}"
        return _Match(text, {"proto": 6, "flags": sum(TCP_FLAGS[name] for name in comp)})

    def icmp(self) -> _Match:
        text, kind, code = self.rng.choice(
            (("echo-request", 8, 0), ("8", 8, 0), ("0", 0, 0), ("3/3", 3, 3), ("destination-unreachable", 3, 1),
             ("time-exceeded", 11, 0), ("13", 13, 0), ("any", 8, 0))
        )  # fmt: skip
        return _Match(f"-p icmp -m icmp {self._not()}--icmp-type {text}",
                      {"proto": 1, "icmp_type": kind, "icmp_code": code})

    def mac(self) -> _Match:
        mac = self.rng.choice((0x020000000099, 0x020000000098))
        text = ":".join(f"{byte:02x}" for byte in mac.to_bytes(6, "big"))
        return _Match(f"-m mac {self._not()}--mac-source {text}", {"mac": mac})

    def length(self) -> _Match:
        lo, hi = self.rng.choice(((0, 60), (60, 60), (61, 200), (200, 65535), (100, 100)))
        self._bounds("length", lo, hi)
        return _Match(f"-m length {self._not()}--length {lo if lo == hi else f'{lo}:{hi}'}", {"length": lo})

    def ttl(self) -> _Match:
        value = 64 if self.theme == "recent" else self.rng.choice((1, 5, 64, 128, 200))
        self._bounds("ttl", value)
        option = self.rng.choice(("--ttl-eq", "--ttl-lt", "--ttl-gt"))
        text = f"{self._not()}{option}" if option == "--ttl-eq" else option
        return _Match(f"-m ttl {text} {value}", {"ttl": value})

    def tos(self) -> _Match:
        if self.rng.random() < 0.5:
            value = self.rng.choice((0, 10, 46))
            return _Match(f"-m dscp {self._not()}--dscp {value}", {"tos": value << 2 | self.rng.randrange(4)})
        value, mask = self.rng.choice(((0x10, 0xFF), (0x08, 0x3F), (0, 0x1C), (0xB8, 0xFF)))
        return _Match(f"-m tos {self._not()}--tos {value:#x}/{mask:#x}", {"tos": value ^ self.rng.choice((0, 0, 1, 0x40))})

    def pkttype(self) -> _Match:
        kind = self.rng.choice(("unicast", "broadcast", "multicast"))
        return _Match(f"-m pkttype {self._not()}--pkt-type {kind}", {"broadcast": kind == "broadcast"})

    def addrtype(self) -> _Match:
        side, kind = self.rng.choice(("src", "dst")), self.rng.choice(("LOCAL", "UNICAST", "LOCAL,UNICAST", "BROADCAST"))
        return _Match(f"-m addrtype {self._not()}--{side}-type {kind}")

    def owner(self) -> _Match:
        return _Match(f"-m owner {self._not()}--{self.rng.choice(('uid', 'gid'))}-owner {self.rng.choice(('0', '1000', '0-5'))}")

    def state(self) -> _Match:
        names = self.rng.sample(("NEW", "ESTABLISHED", "RELATED", "INVALID", "UNTRACKED"), self.rng.randint(1, 3))
        module = self.rng.choice(("-m state {}--state", "-m conntrack {}--ctstate"))
        hint: Hint = {
            "ESTABLISHED": {"history": "reply"}, "RELATED": {"history": "error"}, "INVALID": {"proto": 6, "flags": 1},
            "UNTRACKED": {"proto": 17, "sport": UNTRACKED_PORT},
        }.get(names[0], {})  # fmt: skip
        return _Match(f"{module.format(self._not())} {','.join(names)}", hint)

    def conntrack(self) -> _Match:
        kind = self.rng.randrange(5)
        if kind == 0:
            direction = self.rng.choice(("ORIGINAL", "REPLY"))
            return _Match(f"-m conntrack --ctdir {direction}", {"history": "reply"} if direction == "REPLY" else {})
        if kind == 1:
            status = self.rng.choice(("NONE", "SEEN_REPLY", "CONFIRMED", "ASSURED", "SEEN_REPLY,CONFIRMED"))
            return _Match(f"-m conntrack {self._not()}--ctstatus {status}", {"history": self.rng.choice(("", "reply"))})
        if kind == 2:
            proto = self.rng.choice((1, 6, 17))
            return _Match(f"-m conntrack {self._not()}--ctproto {proto}", {"proto": proto})
        if kind == 3:
            side = self.rng.choice(("orig", "repl"))
            end = self.rng.choice(("src", "dst"))
            net = ipaddress.IPv4Network((self.address((*self.sources, *self.destinations)), 24), False)
            return _Match(f"-m conntrack {self._not()}--ct{side}{end} {net}", {"history": self.rng.choice(("", "reply", "error"))})
        option = self.rng.choice(("--ctorigsrcport", "--ctorigdstport", "--ctreplsrcport", "--ctrepldstport"))
        return _Match(f"-m conntrack {self._not()}{option} {self.rng.choice(('80', '1:1024', '30000:65535', '8:13'))}",
                      {"history": self.rng.choice(("", "", "reply", "error"))})

    def mark(self) -> _Match:
        kind = self.rng.choice(("mark", "mark", "connmark"))
        return _Match(f"-m {kind} {self._not(0.4)}--mark {self.rng.choice(('1', '2', '3', '0', '1/1', '0x2/0x2', '0x2/0x3'))}")

    def limit(self) -> _Match:
        if self.rng.random() < 0.6:
            return _Match(f"-m limit --limit 1/hour --limit-burst {BURST}")
        self.lists += 1
        option = self.rng.choice(("--hashlimit-upto", "--hashlimit-above"))
        return _Match(
            f"-m hashlimit {option} 1/hour --hashlimit-burst {BURST} --hashlimit-mode srcip "
            f"--hashlimit-name h{self.lists}"
        )

    def recent(self) -> _Match:
        operation = self.rng.choice(("--set", "--set", "--rcheck", "--update", "--remove"))
        text = f"-m recent --name {self.rng.choice('ab')} {self._not(0.1)}{operation}"
        if operation in ("--rcheck", "--update"):
            text += self.rng.choice(("", f" --seconds {WINDOW_S}", f" --seconds {WINDOW_S} --hitcount 2", " --hitcount 3"))
            text += self.rng.choice(("", "", " --rttl"))
        return _Match(text)

    def _initial_sets(self) -> dict[str, frozenset[SetElement]]:
        """Random initial elements: some of the addresses of the test, with a port for `t`."""
        addresses = sorted(
            int(ipaddress.IPv4Network(network).network_address) + host
            for network in {*self.sources, *self.destinations} for host in self.hosts
        )  # fmt: skip
        ip = frozenset((a,) for a in addresses if self.rng.random() < 0.35)
        ports = frozenset(
            (a, self.rng.choice((6, 17)) * 65536 + self.rng.choice(SET_PORTS)) for a in addresses if self.rng.random() < 0.35
        )
        return {"s": ip, "t": ports}

    def _set_flags(self, name: str) -> str:
        """
        Flags for the set: one per dimension, sometimes one more (which the kernel ignores), and
        sometimes one fewer (the kernel then never matches the set and SET leaves it unchanged).
        """
        if name == "s":
            return self.rng.choice(("src", "dst", "src", "dst", "src,dst"))
        return self.rng.choice(("src,dst", "src,dst", "dst,dst", "src,src", "dst,src", "src", "dst"))

    def _set_hint(self, name: str, flags: str) -> Hint:
        """Fields of a probe whose element is one of the initial ones, when there is one."""
        elements = sorted(self.set_contents[name])
        if not elements:
            return {}
        element = self.rng.choice(elements)
        sides = flags.split(",")
        hint: Hint = {sides[0]: element[0]}
        if name == "t" and len(sides) > 1:
            proto, port = divmod(element[1], 65536)
            hint.update({"proto": proto, "sport" if sides[1] == "src" else "dport": port})
        return hint

    def ipset(self) -> _Match:
        name = self.rng.choice(("s", "t"))
        self.used_sets.add(name)
        flags = self._set_flags(name)
        return _Match(f"-m set {self._not()}--match-set {name} {flags}", self._set_hint(name, flags))

    def set_target(self) -> str:
        name = self.rng.choice(("s", "t"))
        self.used_sets.add(name)
        return f"-j SET --{self.rng.choice(('add', 'add', 'del'))}-set {name} {self._set_flags(name)}"

    def _kinds(self) -> list[Callable[[], _Match]]:
        themes = {
            "recent": [self.recent, self.recent, self.recent, self.recent, self.ttl, self.ports],
            "marks": [self.state, self.ports, self.src],
            "connection": [self.conntrack, self.conntrack, self.conntrack, self.state, self.limit],
            "bits": [self.tos, self.tos, self.tcp_flags, self.icmp, self.length, self.addrtype],
            "sets": [self.ipset, self.ipset, self.ipset, self.ports, self.src],
        }
        if self.theme:
            return themes[self.theme]
        kinds = [self.src, self.src, self.dst, self.iprange, self.iface, self.ports, self.ports, self.proto,
                 self.tcp_flags, self.icmp, self.length, self.ttl, self.tos, self.addrtype, self.state, self.state,
                 self.conntrack, self.mark, self.mark, self.limit, self.recent, self.recent, self.ipset]  # fmt: skip
        return kinds + ([self.owner] if self.hook == "OUTPUT" else [self.mac, self.pkttype])

    def first_rules(self, chain: str, first: int) -> list[str]:
        """
        The rules that start the chain under test in a table with a theme, numbered from `first`: a
        sequence of writes and reads of the state of the theme, in an order where a wrong write
        changes what a later rule matches.
        """
        lines = {"marks": self._copies, "recent": self._recent_lines, "sets": self._set_lines}.get(self.theme, list)()
        return [" ".join(filter(None, (f"-A {chain}", match, f"-m comment --comment r{number}", target)))
                for number, (match, target) in enumerate(lines, first)]  # fmt: skip

    def _copies(self) -> list[tuple[str, str]]:
        """
        Writes of both marks, and copies from one to the other with masks that leave out some of the
        three low bits, each followed by a test of each of these bits of its result. The rules have
        conditions half of the time, so that the marks differ from packet to packet.
        """
        rng, lines = self.rng, []

        def bits() -> int:
            return rng.randint(1, 6)

        copies = ("save", "restore")
        for operation in ("MARK", "CONNMARK", rng.choice(copies), "MARK", rng.choice(copies)):
            match = rng.choice(self._kinds())() if rng.random() < 0.5 else _Match("")
            self.hints.setdefault(self.hook, []).append(match.hint)
            if operation in ("MARK", "CONNMARK"):
                change = rng.choice(("--set-mark {}", "--set-mark {}/{}", "--set-xmark {}/{}", "--or-mark {}",
                                     "--xor-mark {}"))  # fmt: skip
                lines.append((match.text, f"-j {operation} {change.format(bits(), bits())}"))
                continue
            masks = rng.choice(("--mask {}", *["--nfmask {} --ctmask {}"] * 2)).format(bits(), bits())
            lines.append((match.text, f"-j CONNMARK --{operation}-mark {masks}"))
            module = "connmark" if operation == "save" else "mark"
            lines += [(f"-m {module} --mark {bit}/{bit}", "-j LOG") for bit in (1, 2, 4)]
        return lines

    def _recent_lines(self) -> list[tuple[str, str]]:
        """
        A list of its own that only the packets with the usual TTL add their source to, then tested
        with `--rttl`, then emptied by some packets, then tested again.
        """
        self._bounds("ttl", 64)
        remove = self.rng.choice((self.ports, self.proto))()
        self.hints.setdefault(self.hook, []).extend(({"ttl": 64}, remove.hint))
        return [
            ("-m ttl --ttl-eq 64 -m recent --name c --set", "-j LOG"),
            ("-m recent --name c --rcheck --rttl", "-j LOG"),
            (f"{remove.text} -m recent --name c --remove", "-j LOG"),
            ("-m recent --name c --rcheck", "-j LOG"),
        ]

    def _set_lines(self) -> list[tuple[str, str]]:
        """
        Adds to both sets and deletions from them, some under a condition, each followed by tests of
        the element that it changed and of the other side of the packet.
        """
        lines = []
        for _ in range(4):
            match = self.rng.choice(self._kinds())() if self.rng.random() < 0.5 else _Match("")
            self.hints.setdefault(self.hook, []).append(match.hint)
            target = self.set_target()
            name, flags = target.split()[-2:]
            lines.append((match.text, target))
            other = ",".join("dst" if side == "src" else "src" for side in flags.split(","))
            lines += [(f"-m set --match-set {name} {flags}", "-j LOG"), (f"-m set --match-set {name} {other}", "-j LOG")]
        return lines

    def rule(self, chain: str, number: int, callees: list[str]) -> str:
        matches: list[_Match] = []
        kinds = self._kinds()
        count = self.rng.choice((0, 1, 1, 1, 2, 2, 3))
        writes_mark = self.theme == "marks" and self.rng.random() < 0.5
        if self.theme == "marks":       # a rule writes the mark, for most packets, or tests it
            kinds, count = (kinds, self.rng.choice((0, 0, 1))) if writes_mark else ([self.mark], 1)
        used: set[str] = set()
        for _ in range(count):
            kind = self.rng.choice(kinds)
            group = "proto" if kind.__name__ in ("ports", "proto", "tcp_flags", "icmp") else kind.__name__
            if group not in used:
                used.add(group)
                matches.append(kind())
        # Negated options are read left to right, and `-p` comes before the ports: keep the order
        hint: Hint = {}
        for match in matches:
            hint.update(match.hint)
        self.hints.setdefault(chain, []).append(hint)
        target = self._target(writes_mark, callees, hint if any(" tcp " in f" {m.text} " and "! -p" not in m.text
                                                         for m in matches) else {})
        return " ".join([f"-A {chain}", *(m.text for m in matches), f"-m comment --comment r{number}", target]).strip()

    def _target(self, writes_mark: bool, callees: list[str], tcp: Hint) -> str:
        verdicts = ["-j ACCEPT", "-j DROP"]
        if self.hook != "OUTPUT":       # the error would go through the tested chain
            verdicts += ["-j REJECT", "-j REJECT --reject-with icmp-host-prohibited"]
            verdicts += ["-j REJECT --reject-with tcp-reset"] if tcp else []
        others = [
            "-j LOG", "-j LOG --log-prefix \"x \"", "-j NFLOG", "", "-j MARK --set-mark 1", "-j MARK --set-xmark 0x3/0x2",
            "-j MARK --or-mark 2", "-j MARK --and-mark 1", "-j CONNMARK --save-mark", "-j CONNMARK --restore-mark",
            "-j CONNMARK --set-mark 2", "-j CONNMARK --set-xmark 0x1/0x3", "-j CONNMARK --save-mark --nfmask 1 --ctmask 3",
            "-j CONNMARK --save-mark --nfmask 3 --ctmask 1", "-j CONNMARK --restore-mark --nfmask 2 --ctmask 3",
            "-j MARK --set-mark 2/2", "-j MARK --set-mark 3", "-j MARK --xor-mark 3", "-j RETURN",
        ]
        calls = [f"{self.rng.choice(('-j', '-j', '-g'))} {name}" for name in callees]
        pick = self.rng.random()
        if writes_mark:
            return self.rng.choice([target for target in others if "MARK" in target])
        if self.theme in ("recent", "marks") and pick < 0.5:
            return "-j LOG"
        if (self.theme == "sets" and pick < 0.5) or (not self.theme and pick < 0.05):
            return self.set_target() if self.rng.random() < 0.5 else "-j LOG"
        if calls and pick < 0.3:
            return self.rng.choice(calls)
        return self.rng.choice(others if pick < 0.65 else verdicts)

    def probe(self, seen: set[tuple[int, ...]], number: int) -> Probe | None:
        """A packet close to one rule: its fields satisfy some of the matches, or miss them by one."""
        rng = self.rng
        p = Probe(self.address(self.sources), self.address(self.destinations), rng.choice((1, 6, 6, 17, 17)),
                  rng.randint(30000, 60000), rng.choice((22, 53, 80, 443, 8080, 50000)), number=number)  # fmt: skip
        p = replace(p, icmp_type=rng.choice((8, 8, 13, 0, 3, 11)), flags=rng.choice((2, 2, 2, 16, 18, 1, 4, 0, 41, 3, 24)))
        chosen: Hint = {}
        for name in rng.sample(sorted(self.hints), min(2, len(self.hints))):
            chosen.update({k: v for k, v in rng.choice(self.hints[name]).items() if rng.random() < 0.85})
        for name, values in self.values.items():
            if rng.random() < (0.5 if name in chosen else 0.25):
                chosen[name] = rng.choice(sorted(values))
        if self.theme == "marks" and rng.random() < 0.2:
            # Without a connection, CONNMARK changes nothing
            chosen.update(proto=17, sport=UNTRACKED_PORT, history="")
        p = replace(p, **chosen)  # type: ignore[arg-type]
        return self._sendable(p, seen)

    def _sendable(self, p: Probe, seen: set[tuple[int, ...]]) -> Probe | None:
        """The closest packet that the kernel lets in, or `None`."""
        rng = self.rng
        if p.history == "error":
            p = replace(p, proto=1, icmp_type=3, icmp_code=3)
        elif p.history == "reply":
            p = replace(p, proto=17) if self.hook == "OUTPUT" or p.proto not in (1, 6, 17) else p
            p = replace(p, flags=18, icmp_type=rng.choice(sorted(_ICMP_QUERIES.values())), icmp_code=0)
        if not _in(p.src, self.sources):
            p = replace(p, src=self.address(self.sources))
        if not _in(p.dst, self.destinations):
            p = replace(p, dst=self.address(self.destinations))
        if self.hook == "FORWARD":
            p = replace(p, in_iface="eth0", broadcast=False)
        if self.hook == "OUTPUT":
            p = replace(p, broadcast=False)
        p = replace(p, sport=min(max(p.sport, 1), 65535), dport=min(max(p.dport, 1), 65535),
                    ttl=min(max(p.ttl, 1), 254), length=min(max(p.length, 28), 1400))  # fmt: skip
        p = replace(p, length=packet_length(p))
        if p.history and p.sport == UNTRACKED_PORT or p.history and p.dport == UNTRACKED_PORT:
            return None
        if p.flow in seen or (p.history == "error" and replace(p, proto=17).flow in seen):
            return None
        seen |= {p.flow} | ({replace(p, proto=17).flow} if p.history == "error" else set())
        return p


def generate_cases(seed: int, count: int, packets: int = 14) -> Iterator[Case]:
    """Deterministic cases. No two packets of a run share a connection, except as their history says."""
    rng = random.Random(seed)
    seen: set[tuple[int, ...]] = set()
    number = 0
    for _ in range(count):
        hook = rng.choice(("INPUT", "INPUT", "FORWARD", "OUTPUT"))
        generator = _Generator(rng, hook)
        users = ["C1", "C2", "C3"][: rng.randint(0, 3)]
        lines, rule_number = [], 0
        for at, chain in enumerate((hook, *users)):
            if chain == hook:
                lines += generator.first_rules(chain, rule_number + 1)
                rule_number = len(lines)
            for _ in range(rng.randint(4, 8) if chain == hook else rng.randint(1, 5)):
                rule_number += 1
                lines.append(generator.rule(chain, rule_number, users[at:]))
        policies = [f":{name} {rng.choice(('ACCEPT', 'DROP')) if name == hook else 'ACCEPT'} [0:0]"
                    for name in ("INPUT", "FORWARD", "OUTPUT")]  # fmt: skip
        text = "\n".join(["*filter", *policies, *(f":{name} - [0:0]" for name in users), *lines, "COMMIT"]) + "\n"
        probes = []
        for _ in range(packets):
            number = number % 65000 + 1
            if probe := generator.probe(seen, number):
                probes.append(probe)
        sets = {name: generator.set_contents[name] for name in sorted(generator.used_sets)}
        yield Case(hook, text, probes, sets)

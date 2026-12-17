"""The probes of a ticket: the packets or requests that show the change, and the ones that must not.

Probe generation may use the checker, to find the interesting points; the verdict of the experiment
never comes from it, but from the real kernel or the real nginx (see `kernel.py` and `nginx_scorer.py`).

A firewall probe is an `iptables_gen.Probe` (the bytes and the cable of `tests/differential`), with
the connection history the model needs; a Nginx probe is the raw request of the checker, as the
replay code of `tests/test_nginx_replay.py` sends it. Each probe carries the kind the model gives it
on the pair (`change`: the decision or the outcome differs between v1 and the reference; `stable`:
it does not, and it must not). The scorer re-classifies every probe by what the real servers answer
on v1 and on the reference; the model kinds only order and cap the sample.

The packets respect the topology of the kernel runner: two veth cables (`eth0`, `eth1`) and the
loopback. `job_networks` says which networks the namespace of a ticket must route so that the probes
arrive at the tested hook.
"""

from __future__ import annotations

import ipaddress
import random
import re
from dataclasses import replace
from pathlib import Path
from typing import Any

from agent_eval2.tickets import Ticket

MAX_FW_CHANGE = 16
MAX_FW_STABLE = 24
MAX_NG_PROBES = 12
# The addresses and networks of the runner that are not the ones of the histories
LOCAL_NET = "10.0.0.0/8"          # where the packets of `OUTPUT` come from, and a local destination
BEHIND_NET = "198.18.0.0/15"      # behind `eth1`, where the packets of `FORWARD` go
TEST_IFACES = ("eth0", "eth1")    # the interfaces the runner has; `lo` carries no probe
MAX_NETS = 48                     # the routes of one namespace
_ICMP_REPLIES = (0, 14, 18)       # the ICMP replies whose query the runner can send first


def _net_of(address: int, prefix: int = 24) -> str:
    return str(ipaddress.IPv4Network(f"{ipaddress.IPv4Address(address)}/{prefix}", strict=False))


# --- Firewall ---------------------------------------------------------------------------------


def _another_source(source: int, change: dict[str, Any], step: int) -> int:
    """Another address for a stateful variant: inside the region of the change when it names one,
    else the next address of the runner's outside block."""
    cidr = change.get("source_cidr")
    if cidr:
        addresses = _region_addresses(cidr, 8)
        return addresses[step % len(addresses)]
    address = ipaddress.IPv4Address(source)
    try:
        return int(address + step)
    except ValueError:
        return source


def _default_addresses(hook: str) -> tuple[int, int]:
    """The source and destination a packet gets when the change or the rule names none."""
    if hook == "INPUT":
        return _outside_address(), _local_address()
    if hook == "OUTPUT":
        return _local_address(), _outside_address()
    return _outside_address(), _outside_address()      # FORWARD leaves by the default route, as the model says


def _packet_from_change(change: dict[str, Any], hook: str, routes: dict[str, list[str]] | None = None) -> list[Any]:
    """The model packets inside the region of one inferred change, one per value it names."""
    from lean_diff_proof.frontends import firewall
    from lean_diff_proof.frontends.firewall import Packet

    routes = routes or {}
    srcs = _region_addresses(change.get("source_cidr"), 2)
    dst_region = change.get("destination_cidr")
    if not dst_region and routes.get(change.get("out_interface") or ""):
        dst_region = routes[change["out_interface"]][0]      # a destination the change's interface routes
    dsts = _region_addresses(dst_region, 2)
    proto = change.get("proto")
    if isinstance(proto, list):
        proto = proto[0] if proto else None                 # a list of protocols: its first one
    if isinstance(proto, str):
        proto = firewall.PROTO_NUMBERS.get(proto, proto)      # the intent names the protocols
    protos = [proto] if isinstance(proto, int) else [6, 17]
    ports = [_first_port(change["dst_port"])] if change.get("dst_port") else [80]
    states = change.get("state") or ["new"]
    if change.get("in_interface"):
        ifaces = [change["in_interface"]]
    else:
        # The change may exclude an interface of the runner: then the other cable carries it
        excluded = {exc.get("in_interface") for exc in change.get("except") or []}
        ifaces = [i for i in TEST_IFACES if i not in excluded] or [None]
    sendable = (*TEST_IFACES, *routes, "lo")
    default_src, default_dst = _default_addresses(hook)
    packets: list[Any] = []
    for src in srcs:
        for dst in dsts:
            for proto in protos:
                for port in ports:
                    for state in states:
                        for iface in ifaces:
                            in_iface = iface or ("eth0" if hook != "OUTPUT" else "")
                            if hook != "OUTPUT" and in_iface not in sendable:
                                continue
                            if hook == "OUTPUT":
                                in_iface = ""
                            packet = Packet(
                                src_ip=src or default_src, dst_port=port, proto=proto or 6,
                                dst_ip=dst or default_dst, src_port=40000, in_iface=in_iface, conn_state=state,
                                tcp_flags=_flags_for(state),
                            )
                            packet = _wired(packet, hook, routes)
                            packets.append((packet, f"change {change.get('from')}->{change.get('to')}"))
    # The exceptions of the change: packets that fall in one of them keep the decision of v1
    for exc in change.get("except") or []:
        exc_proto = exc.get("proto")
        if isinstance(exc_proto, str):
            from lean_diff_proof.frontends import firewall as _fw

            exc_proto = _fw.PROTO_NUMBERS.get(exc_proto, exc_proto)
        packet = _packet_from_change({"source_cidr": exc.get("source_cidr"), "destination_cidr": exc.get("destination_cidr"),
                                      "proto": exc_proto, "dst_port": exc.get("dst_port"),
                                      "in_interface": exc.get("in_interface"), "from": change.get("from"),
                                      "out_interface": exc.get("out_interface"),
                                      "to": change.get("to"), "state": change.get("state")}, hook, routes)
        packets += [(p, f"exception of the change") for p, _ in packet]
    return packets


def _first_port(value: Any) -> int:
    """The first port of what an intent writes for one: a number, a range `a-b`, or a list of them."""
    if isinstance(value, list):
        value = value[0] if value else 80
    if isinstance(value, str):
        value = value.split("-")[0].split(":")[0]
    try:
        return int(value)
    except (TypeError, ValueError):
        return 80


def _region_addresses(cidr: str | list[str] | None, count: int) -> list[int]:
    """Up to `count` addresses of a region: its first and last usable ones, or `[0]` when it names none.
    A list of networks (as `infer` writes them) gives the addresses of its first network."""
    if isinstance(cidr, list):
        cidr = cidr[0] if cidr else None
    if not cidr:
        return [0]
    network = ipaddress.IPv4Network(cidr, strict=False)
    if network.num_addresses == 1:
        return [int(network.network_address)]
    first = int(network.network_address) + 1
    last = int(network.broadcast_address) - 1
    if count >= 2 and last > first:
        return [first, last]
    return [first]


def _outside_address() -> int:
    return int(ipaddress.IPv4Address("192.0.2.7"))


def _local_address() -> int:
    return int(ipaddress.IPv4Address("10.0.0.7"))


def _flags_for(state: str) -> int:
    """The TCP flags the runner gives a packet whose connection is in `state` (see `connection_state`)."""
    from lean_diff_proof.frontends.firewall import TCP_FLAGS

    return {
        "new": TCP_FLAGS["SYN"],
        "established": TCP_FLAGS["ACK"] | TCP_FLAGS["SYN"],      # 18, as the reply probes of the generator
        "invalid": TCP_FLAGS["FIN"],
    }.get(state, TCP_FLAGS["SYN"])


def _wired(packet: Any, hook: str, routes: dict[str, list[str]]) -> Any:
    """A model packet as the runner can carry it: the MAC address the probes have, and, in `FORWARD`,
    the output interface the routes give its destination. A packet whose output interface names an
    interface of `routes` gets a destination that interface routes, when it has none there."""
    from differential import iptables_gen

    if hook == "OUTPUT":
        return packet
    packet = replace(packet, src_mac=iptables_gen.Probe(0, 0).mac)
    if hook != "FORWARD":
        return packet
    wanted = packet.out_iface
    routed = iptables_gen.out_iface(iptables_gen.Probe(packet.src_ip, packet.dst_ip), hook, routes)
    if wanted and wanted != routed and routes.get(wanted):
        dst = _region_addresses(routes[wanted][0], 1)[0]
        return replace(packet, dst_ip=dst, out_iface=wanted)
    return replace(packet, out_iface=routed)


def _near_misses(packet: Any, hook: str, routes: dict[str, list[str]] | None = None) -> list[tuple[Any, str]]:
    """The packets one field away from a region: they must keep the decision of v1."""
    from dataclasses import fields as dc_fields

    out = []
    for name in ("src_ip", "dst_ip", "proto", "dst_port", "in_iface"):
        if name not in {f.name for f in dc_fields(packet)}:
            continue
        value = getattr(packet, name)
        for other in _neighbours(name, value, packet, routes or {}):
            out.append((_wired(replace(packet, **{name: other}), hook, routes or {}), f"near {name}"))
    return out


def _neighbours(name: str, value: Any, packet: Any, routes: dict[str, list[str]]) -> list[Any]:
    if name in ("src_ip", "dst_ip"):
        address = ipaddress.IPv4Address(value)
        try:
            return [int(address - 1), int(address + 1)]
        except (ValueError, ipaddress.AddressValueError):
            return []
    if name in ("proto", "dst_port"):
        return [value + 1, max(0, value - 1)] if value > 0 else [value + 1]
    if name == "in_iface":
        return [i for i in (*TEST_IFACES, *sorted(routes)[:2], "lo") if i != value]
    return []


def packet_to_probe(packet: Any, hook: str, number: int, ifaces: tuple[str, ...] = ()) -> Any:
    """A model packet as a packet the runner can send, or None when no cable carries it.

    The connection state of the model becomes what the runner can give it: a history (`reply`,
    `error`) for established and related, the untracked port for untracked, the flags the kernel
    reads as invalid. This mirrors `_sendable` of `tests/differential/iptables_gen.py`.
    """
    from dataclasses import replace

    from differential import iptables_gen

    history = {"established": "reply", "related": "error"}.get(packet.conn_state, "")
    proto, sport, flags = packet.proto, packet.src_port, packet.tcp_flags
    icmp_type, icmp_code = packet.icmp_type, packet.icmp_code
    if packet.conn_state == "untracked":
        proto, sport = 17, iptables_gen.UNTRACKED_PORT
    if history == "error":
        # An ICMP error about a UDP packet, as `_sendable` does
        proto, flags, icmp_type, icmp_code = 1, 0, 3, 3
    elif history == "reply":
        flags = 18                       # the flags the reply probes of the generator carry
        if proto not in (1, 6, 17) or hook == "OUTPUT":
            # In `OUTPUT` the opening packet arrives at the host, which answers a TCP one with a
            # reset and an ICMP query with its own reply: only UDP keeps the connection open
            proto = 17
        if proto == 1 and icmp_type not in _ICMP_REPLIES:
            icmp_type, icmp_code = 0, 0  # an echo reply, whose opening is an echo request
    if hook != "OUTPUT" and packet.in_iface not in (*TEST_IFACES, *ifaces):
        return None                     # `lo` and the interfaces the runner does not make carry no probe
    if hook == "OUTPUT" and _is_local(packet.dst_ip):
        return None                     # a destination that is local never leaves by the default route
    if hook in ("INPUT", "FORWARD") and _is_local(packet.src_ip):
        return None                     # the kernel refuses a local source before the filter table
    if hook == "FORWARD" and _is_local(packet.dst_ip):
        return None                     # a local destination is delivered, not forwarded; the
                                        # destinations of `INPUT` are local by the routes of the job
    if history and (sport == iptables_gen.UNTRACKED_PORT or packet.dst_port == iptables_gen.UNTRACKED_PORT):
        return None
    p = replace(packet, proto=proto, src_port=sport, tcp_flags=flags,
                icmp_type=icmp_type, icmp_code=icmp_code) if history else packet
    return iptables_gen.Probe(
        p.src_ip, p.dst_ip, p.proto, p.src_port, p.dst_port, p.tcp_flags,
        icmp_type=p.icmp_type, icmp_code=p.icmp_code, length=60,
        mac=p.src_mac if p.src_mac is not None else 0x020000000099,
        in_iface=p.in_iface or "eth0", history=history, number=number,
    )


def _is_local(address: int) -> bool:
    return ipaddress.IPv4Address(address) in ipaddress.IPv4Network(LOCAL_NET)


def _decisions(ir: Any, packet: Any) -> tuple[str | None, str | None]:
    """The decision of v1 and of the reference on a packet, None when the model says nothing."""
    found = []
    for ruleset in ir:
        try:
            decision, _, _ = ruleset.traverse(packet)
        except Exception:  # noqa: BLE001 - an opaque packet is no probe
            decision = None
        found.append(None if decision in (None, "unmodeled") else decision)
    return found[0], found[1]


def _rule_packets(ir1: Any, hook: str, limit: int, routes: dict[str, list[str]] | None = None) -> list[tuple[Any, str]]:
    """One packet per modeled rule of v1, built from its conditions: the rules a change may shadow."""
    from lean_diff_proof.frontends.firewall import Packet
    from lean_diff_proof.firewall_changes import _packet_for

    out = []
    default_src, default_dst = _default_addresses(hook)
    base = Packet(src_ip=default_src, dst_port=80, proto=6, dst_ip=default_dst, src_port=40000,
                  in_iface="eth0" if hook != "OUTPUT" else "")
    for rule in list(ir1.modeled_rules)[: limit * 3]:
        conditions = [c for c in rule.conditions if not c.negated]
        if not conditions:
            continue
        packet = _wired(_packet_for(replace(rule, conditions=tuple(conditions)), base), hook, routes or {})
        if hook != "OUTPUT" and packet.in_iface not in (*TEST_IFACES, *(routes or {}), "lo"):
            continue
        out.append((packet, f"rule {rule.text[:60]}"))
        if len(out) >= limit:
            break
    return out


def _witnesses(v1: Path, v2: Path, hook: str, count: int = MAX_FW_CHANGE // 2,
               timeout_s: float = 120.0) -> list[tuple[Any, str]]:
    """Packets whose decision the checker says changes between v1 and the reference, with the header
    only (the kernel state the checker gave them is what the runner cannot set). None when the checker
    finds none or cannot answer: the packets of the inferred changes remain."""
    from lean_diff_proof.firewall_changes import Evolution
    from lean_diff_proof.frontends.firewall import Packet

    out: list[tuple[Any, str]] = []
    # The address 0.0.0.0 and the port 0 that a witness leaves free are no packet the kernel lets
    # through: they become the addresses of the hook and a port of the runner, the source port
    # one of its own, so that the witness shares no connection with the packets of the changes
    default_src, default_dst = _default_addresses(hook)
    try:
        evo = Evolution(v1, v2, hook, allow_skip=True)
        for found in evo.find_changes_outside([], timeout_s=timeout_s, full=True):
            out.append((Packet(
                src_ip=found.src_ip or default_src, dst_port=found.dst_port or 80, proto=found.proto,
                dst_ip=found.dst_ip or default_dst, src_port=found.src_port or 41000 + len(out),
                in_iface=found.in_iface, out_iface=found.out_iface,
                conn_state=found.conn_state, tcp_flags=found.tcp_flags, icmp_type=found.icmp_type,
                icmp_code=found.icmp_code, src_mac=found.src_mac,
            ), "a packet the checker finds changed"))
            if len(out) >= count:
                break
    except Exception:  # noqa: BLE001 - the checker only helps to pick the points
        return out
    return out


def firewall_probes(ticket: Ticket, v1: Path, v2: Path, seed: int = 0) -> dict[str, Any]:
    """The probes of a firewall ticket, with the kind the model gives each of them."""
    from lean_diff_proof.frontends import firewall

    hook = ticket.chain or "INPUT"
    parsed = []
    for path in (v1, v2):
        try:
            parsed.append(firewall.parse_iptables(path, chain=hook))
        except firewall.UnsupportedFirewallRuleError:
            parsed.append(firewall.parse_iptables(path, allow_skip=True, chain=hook))
    ir1, ir2 = parsed
    changes = ticket.data.get("changes") or []
    routes: dict[str, list[str]] = ticket.data.get("ifaces") or {}
    rng = random.Random(seed)
    candidates: list[tuple[Any, str, str]] = []      # (packet, why, origin)
    # A stateful trap: the packets of the change again in another connection state, where the rules
    # that write or read the state (recent, limit, connmark) see them differently. Each variant
    # gets an address of its own: two packets of one connection would confuse the kernel.
    traps = set(ticket.traps)
    stateful = bool(traps & {"stateful:recent", "stateful:limit", "stateful:connmark"})
    for change in changes:
        for k, (packet, why) in enumerate(_packet_from_change(change, hook, routes)):
            candidates.append((packet, why, "change"))
            if stateful:
                for j, state in enumerate(("established", "related"), start=1):
                    if packet.conn_state == state:
                        continue
                    src = _another_source(packet.src_ip, change, k * 2 + j)
                    candidates.append((replace(packet, conn_state=state, src_ip=src),
                                       f"{why}, as {state}", "change"))
    for packet, why in _witnesses(v1, v2, hook):
        candidates.append((_wired(packet, hook, routes), why, "change"))
    for packet, why in _rule_packets(ir1, hook, MAX_FW_STABLE, routes):
        candidates.append((packet, why, "rule"))
    rng.shuffle(candidates)
    # The packets of the change come first: they are the ones the ticket is about
    candidates.sort(key=lambda candidate: 0 if candidate[2] == "change" else 1)
    probes: list[dict[str, Any]] = []
    seen: set[tuple[int, ...]] = set()
    number = 0
    for packet, why, origin in candidates:
        variants = [(packet, why), *_near_misses(packet, hook, routes)][: 1 if origin == "change" else 2]
        for variant, variant_why in variants:
            probe = packet_to_probe(variant, hook, number, tuple(routes))
            if probe is None or probe.flow in seen:
                break
            seen.add(probe.flow)
            first, second = _decisions((ir1, ir2), variant)
            if first is None or second is None:
                break
            number += 1
            probes.append({
                "id": f"p{number:03d}", "kind": "change" if first != second else "stable",
                "hook": hook, "why": variant_why, "origin": origin, "probe": vars(probe),
            })
    changes_list = [p for p in probes if p["kind"] == "change"][:MAX_FW_CHANGE]
    stable_list = [p for p in probes if p["kind"] == "stable"][:MAX_FW_STABLE]
    kept = changes_list + stable_list
    for i, probe in enumerate(kept):
        probe["id"] = f"p{i:03d}"
    out = {"hook": hook, "probes": kept, "dropped": len(probes) - len(kept)}
    if routes:
        out["ifaces"] = routes
    return out


def job_networks(probes: list[dict[str, Any]], hook: str,
                 routes: dict[str, list[str]] | None = None) -> dict[str, Any]:
    """The networks of the namespace of a ticket, from the probes that must arrive at the hook.

    `INPUT` needs its destinations local, `OUTPUT` its sources, so they join the local routes.
    `FORWARD` keeps its destinations on the default route through `eth0`: the model gives those
    packets `eth0` as output interface, and the counters of the hook do not care where the packet
    leaves to. `routes` are the interfaces of the history that the ticket names, with the networks
    routed through each (`tickets.firewall_topology`): the runner makes them, and the probes of
    `FORWARD` leave by them.
    """
    local: set[str] = set()
    for probe in probes:
        p = probe["probe"]
        if hook == "INPUT":
            local.add(_net_of(p["dst"]))
        elif hook == "OUTPUT":
            local.add(_net_of(p["src"]))
    networks: dict[str, Any] = {"local": [LOCAL_NET, *sorted(local)], "behind_eth1": [BEHIND_NET]}
    if routes:
        networks["ifaces"] = routes
    if len(networks["local"]) > MAX_NETS:
        networks["local"] = networks["local"][:MAX_NETS]
    return networks


# --- Nginx -------------------------------------------------------------------------------------


def _regex_matches(loc: Any, path: str) -> bool:
    """Whether a path matches a regex location, as the world of `build_world` computes it."""
    pattern, nocase = loc.path_prefix, loc.kind == "~*"
    pattern = re.sub(r"\(\?<(?=[A-Za-z_])", "(?P<", pattern)
    try:
        return re.search(pattern, path, re.IGNORECASE if nocase else 0) is not None
    except re.error:
        return False


def _raw(path: str, server: int, *, method: str = "GET", auth: bool = False, size: int = 0,
         client: int = 0, length: bool = True) -> dict[str, Any]:
    """A raw request of the checker, with an empty world and no regex match."""
    return {
        "path": path, "method": method, "client_address": client, "has_auth": auth,
        "has_content_length": length, "body_size": size, "server": server,
        "files": [], "directories": [], "matching": [], "matching_at": [],
    }


MAX_SAMPLES = 16         # the paths drawn from one regex


def regex_samples(pattern: str, limit: int = MAX_SAMPLES) -> list[str]:
    """Short strings the regex matches, one per alternative of its branches, up to `limit`.

    Each repetition takes its smallest count (at least one, so that `.*` still names a character),
    a class its first member, and `.` a letter. A construct the sampler does not know (a lookaround,
    a back reference) gives no sample: the location then gets no regex probe.
    """
    try:
        import re._constants as c
        import re._parser as parser
    except ImportError:          # Python before 3.11
        import sre_constants as c  # type: ignore[no-redef]
        import sre_parse as parser  # type: ignore[no-redef]
    pattern = re.sub(r"\(\?<(?=[A-Za-z_])", "(?P<", pattern)
    try:
        parsed = parser.parse(pattern)
    except re.error:
        return []

    def first_of_class(items: Any) -> str | None:
        for op, value in items:
            if op is c.LITERAL:
                return chr(value)
            if op is c.RANGE:
                return chr(value[0])
            if op is c.CATEGORY:
                return {c.CATEGORY_DIGIT: "0", c.CATEGORY_WORD: "a", c.CATEGORY_SPACE: " "}.get(value, "a")
            if op is c.NEGATE:
                return None          # a negated class: "a", unless it excludes it
        return "a"

    def walk(items: Any) -> list[str]:
        out = [""]
        for op, value in items:
            if op is c.LITERAL:
                parts = [chr(value)]
            elif op is c.NOT_LITERAL:
                parts = ["a" if value != ord("a") else "b"]
            elif op is c.ANY:
                parts = ["a"]
            elif op is c.IN:
                negated = any(o is c.NEGATE for o, _ in value)
                parts = ["a" if not negated else "_"] if first_of_class(value) is None else [first_of_class(value)]
            elif op is c.AT:
                parts = [""]
            elif op is c.SUBPATTERN:
                parts = walk(value[-1])
            elif op is c.BRANCH:
                parts = [s for branch in value[1] for s in walk(branch)]
            elif op in (c.MAX_REPEAT, c.MIN_REPEAT):
                low, _, body = value
                inner = walk(body)
                parts = [x * max(1, low) for x in inner]
            else:
                raise ValueError(op)
            out = [a + b for a in out for b in parts][: limit * 4]
        return out

    try:
        found = walk(parsed)
    except (ValueError, TypeError):
        return []
    seen: list[str] = []
    for text in found:
        if text not in seen and re.search(pattern, text):
            seen.append(text)
    return seen[:limit]


def _regex_paths(loc: Any, prefixes: list[str]) -> list[str]:
    """Paths that a regex location matches: its samples, after `/` when they need one, and after the
    prefix locations of the server when the pattern is not anchored at the start (a nested regex
    location, such as `\\.(png|webp)$` inside `/uploads/`, sees only the URIs of its parent)."""
    out = []
    anchored = loc.path_prefix.startswith("^")
    for sample in regex_samples(loc.path_prefix):
        if anchored:
            path = sample if sample.startswith("/") else "/" + sample
            out.append(path)
            if path.endswith("/"):
                out.append(path + "probe")       # a URI below the directory the pattern names
            continue
        for prefix in prefixes:
            out.append(prefix.rstrip("/") + "/probe" + sample)
    return out


def _location_paths(loc: Any) -> list[str]:
    """The paths that reach a location without matching any regex of the configuration."""
    if loc.kind in ("~", "~*", "@"):
        return []                      # a regex location needs a matching path, a named one no URI
    if loc.exact:
        return [loc.path_prefix]
    prefix = loc.path_prefix.rstrip("/")
    return [f"{prefix}/probe", f"{prefix}/"]


def nginx_probes(ticket: Ticket, v1_dir: Path, ref_dir: Path, seed: int = 0) -> dict[str, Any]:
    """The probes of an Nginx ticket: the request of the cached change, the paths that the regex
    locations of v1 and of the reference match, and samples around the locations of v1 that must
    keep their outcome, including the ones the traps name."""
    from lean_diff_proof import nginx_changes, symbolic
    from lean_diff_proof.frontends import nginx

    main = ticket.source.get("main") or "nginx.conf"
    v1, ref = v1_dir / main, ref_dir / main
    evo = nginx_changes.Evolution(v1, ref)
    ir1, ir2 = evo.irs
    probes: list[dict[str, Any]] = []
    number = 0

    def label(raw: dict[str, Any], why: str, origin: str) -> None:
        nonlocal number
        try:
            outcomes = [symbolic.evaluate_request(ir, raw, evo.ids) for ir in (ir1, ir2)]
        except Exception:  # noqa: BLE001 - a stale example or an opaque request is no probe
            return
        texts = [o.text for o in outcomes]
        if any(t in (nginx.UNMODELED, nginx.NO_SERVER) for t in texts):
            return
        number += 1
        probes.append({
            "id": f"p{number:03d}", "kind": "change" if texts[0] != texts[1] else "stable",
            "why": why, "origin": origin, "raw": raw, "model_v1": texts[0], "model_v2": texts[1],
        })

    example = ticket.data.get("example")
    if example:
        label(dict(example), f"the cached example: {ticket.data.get('example_text', '')}", "example")
    rng = random.Random(seed)
    # The regex locations of both versions: a pattern the change adds or widens is only in the
    # reference. Each path that names no directory is asked twice, without and with a file of its
    # name under every root of the configuration, so that a `try_files` that one version reaches and
    # not the other shows.
    unmodeled = evo.ids.regexes(interpreted=False)
    roots = sorted({loc.root.dir for ir in (ir1, ir2) for server in ir.servers for loc in server.locations
                    if loc.root is not None and not loc.root.strip})[:3]
    for server_index, server in enumerate(ir1.servers):
        prefixes = [loc.path_prefix for loc in server.locations if loc.kind not in ("~", "~*", "@")
                    and not loc.exact][:6] or ["/"]
        regex_locs = {loc.regex_key: loc for ir in (ir1, ir2) if server_index < len(ir.servers)
                      for loc in ir.servers[server_index].locations if loc.kind in ("~", "~*")}
        for loc in regex_locs.values():
            for path in _regex_paths(loc, prefixes):
                variants = [[]] if path.endswith("/") else [[], [root.rstrip("/") + path for root in roots]]
                for files in variants:
                    raw = _raw(path, server_index)
                    raw["files"] = files
                    raw["matching"] = _matching(evo.ids, unmodeled, path)
                    label(raw, f"location {loc.kind} {loc.path_prefix}" + (", the file exists" if files else ""),
                          "regex")
    for server_index, server in enumerate(ir1.servers):
        for loc in server.locations:
            paths = _location_paths(loc)
            if not paths:
                continue
            regexes = [other for other in server.locations if other.kind in ("~", "~*")]
            path = next((p for p in paths if not any(_regex_matches(r, p) for r in regexes)), None)
            if path is None:
                continue
            auths = [False, True] if loc.require_auth else [False]
            clients = _clients(loc)
            sizes = _sizes(loc, rng)
            methods = ["GET", "POST"] if loc.limit_except else ["GET"]
            for method in methods:
                for auth in auths:
                    for client in clients:
                        for size in sizes:
                            raw = _raw(path, server_index, method=method, auth=auth, size=size, client=client)
                            label(raw, f"location {loc.kind or 'prefix'} {loc.path_prefix}", "location")
    rng.shuffle(probes)
    changes = [p for p in probes if p["kind"] == "change"]
    changes.sort(key=lambda p: p["origin"] != "example")     # the cached example is always kept
    changes_list = changes[:max(1, MAX_NG_PROBES // 3)]
    stable_list = [p for p in probes if p["kind"] == "stable"][:MAX_NG_PROBES - len(changes_list)]
    kept = changes_list + stable_list
    for i, probe in enumerate(kept):
        probe["id"] = f"p{i:03d}"
    return {"probes": kept, "dropped": len(probes) - len(kept)}


def _matching(ids: Any, unmodeled: dict[int, str], path: str) -> list[int]:
    """The patterns the model does not interpret that match a path, as the replay computes them."""
    out = []
    for number in unmodeled:
        pattern, nocase = ids.regex_key(number)
        pattern = re.sub(r"\(\?<(?=[A-Za-z_])", "(?P<", pattern)
        try:
            if re.search(pattern, path, re.IGNORECASE if nocase else 0):
                out.append(number)
        except re.error:
            continue
    return out


def _clients(loc: Any) -> list[int]:
    """The client addresses a location's access rules separate: inside, and outside every range."""
    if not loc.rules:
        return [0]
    inside = next((r.range for r in loc.rules if r.allow and r.range), None)
    clients = [0]
    if inside:
        clients.append((inside[0] + inside[1]) // 2)
    deny = next((r.range for r in loc.rules if not r.allow and r.range), None)
    if deny:
        clients.append(deny[1] + 1 if deny[1] < 2**32 - 1 else deny[0] - 1)
    return clients[:3]


def _sizes(loc: Any, rng: random.Random) -> list[int]:
    """Body sizes around the limit of a location: under it, at it, and over it."""
    limit = loc.max_body_bytes
    if not limit:
        return [0]
    sizes = {0, limit - 1, limit, limit + 1, limit * 2}
    return sorted(s for s in sizes if s >= 0 and s <= 2**24)[:4]
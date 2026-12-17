"""
Differential random testing of the firewall model against the running kernel: real packets go
through random filter tables, and the kernel counters give the rules that they match. It needs root
for a network namespace of its own, so it only runs on demand. See docs/firewall-model-gap.md.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from dataclasses import replace
from pathlib import Path
from typing import Any
from unittest import mock

from differential import iptables_gen, iptables_real
from differential.iptables_gen import BURST, SET_TYPES, Case, Probe, SetElement, generate_cases, parse_ipset_save
from lean_diff_proof.runner import capped_lean_command
from lean_diff_proof.frontends import firewall
from lean_diff_proof.frontends.firewall import (
    CT_STATUS,
    Condition,
    FirewallIR,
    FwRule,
    MatchKey,
    Packet,
    RecentEntry,
    UnsupportedFirewallRuleError,
    parse_iptables,
)

ENABLE_ENV_VAR = "DIFFPROVE_IPTABLES"       # 1, or the variants to test: `iptables-nft,iptables-legacy`
CASES_ENV_VAR = "DIFFPROVE_DIFF_CASES"
SEED_ENV_VAR = "DIFFPROVE_DIFF_SEED"
DEFAULT_CASES, DEFAULT_SEED = 60, 17
VARIANTS = ("iptables-nft", "iptables-legacy")
SHOWN_MISMATCHES = 3
_LOCAL, _UNICAST = 2, 1                     # address types
_REPLIES = {8: 0, 13: 14, 17: 18}
_NAME_RE = re.compile(r"--comment (r\d+)")


def _rule_name(rule: FwRule) -> str:
    found = _NAME_RE.search(rule.text)
    assert found
    return found[1]


def _connection(p: Probe, state: str) -> dict[str, int]:
    """The attributes of the connection of a packet, in the direction that opened it."""
    if state in ("invalid", "untracked"):
        return {}
    ends = (p.src, p.sport), (p.dst, p.dport)
    proto, reply, status = p.proto, 0, 0
    if p.history:
        ends, reply = ends[::-1], 1
        status = CT_STATUS["CONFIRMED"] | (CT_STATUS["SEEN_REPLY"] if p.history == "reply" else 0)
    (src, sport), (dst, dport) = ends
    reply_ports = dport, sport
    if p.history == "error":
        proto = 17
    elif p.proto == 1:
        # The kernel keeps the identifier, the type and the code of the message in place of the ports
        answers = {**_REPLIES, **{answer: query for query, answer in _REPLIES.items()}}
        first, second = p.icmp_type << 8 | p.icmp_code, answers.get(p.icmp_type, 0) << 8
        if reply:
            first, second = second, first
        sport, dport, reply_ports = p.number, first, (p.number, second)
    elif p.proto not in (6, 17):
        sport, dport, reply_ports = 0, 0, (0, 0)
    return {
        "ctReply": reply, "ctStatus": status, "ctProto": proto, "ctOrigSrc": src, "ctOrigDst": dst,
        "ctOrigSrcPort": sport, "ctOrigDstPort": dport, "ctReplSrc": dst, "ctReplDst": src,
        "ctReplSrcPort": reply_ports[0], "ctReplDstPort": reply_ports[1],
    }  # fmt: skip


def model_packet(p: Probe, hook: str, state: str) -> Packet:
    """The packet as the model describes it, when the kernel says that its connection is in `state`."""
    packet = Packet(
        p.src, p.dport, p.proto, dst_ip=p.dst, src_port=p.sport, in_iface="" if hook == "OUTPUT" else p.in_iface,
        out_iface=iptables_gen.out_iface(p, hook), conn_state=state, tcp_flags=p.flags, icmp_type=p.icmp_type,
        icmp_code=p.icmp_code, src_mac=None if hook == "OUTPUT" else p.mac,
    )  # fmt: skip
    attributes = {
        "length": p.length, "ttl": p.ttl, "tos": p.tos, "pktType": int(p.broadcast),
        "srcType": _LOCAL if hook == "OUTPUT" else _UNICAST, "dstType": _LOCAL if hook == "INPUT" else _UNICAST,
        **({"socket": 1, "uid": 0, "gid": 0} if hook == "OUTPUT" else {}), **_connection(p, state),
    }  # fmt: skip
    for name, value in attributes.items():
        packet = packet.with_attribute(name, value)
    return packet


def _set_key(name: str) -> MatchKey:
    return (f"ip set {name}", 1)


def model_sets(sets: Any, names: Any) -> dict[str, set[SetElement]]:
    """The elements of the sets named `names` in the model state `sets`, by name."""
    return {name: {element for key, element in sets if key == _set_key(name)} for name in names}


class _Environment:
    """The state that a filter table keeps from one packet to the next, as the model updates it."""

    def __init__(self, ir: FirewallIR, case: Case) -> None:
        conditions = [c for rule in ir.modeled_rules for c in rule.conditions]
        self.buckets = {c.args for c in conditions if c.kind == "limit"}
        self.tokens: dict[tuple[MatchKey, int], int] = {}
        self.recent: dict[tuple[MatchKey, int], RecentEntry] = {}
        self.last_ttl: dict[tuple[MatchKey, int], int] = {}
        self.sets = frozenset((_set_key(name), e) for name, elements in case.sets.items() for e in elements)
        self.set_ports = tuple(sorted((_set_key(name), SET_TYPES[name][1]) for name in case.sets))

    @staticmethod
    def _bucket(key: MatchKey, packet: Packet) -> tuple[MatchKey, int]:
        return key, packet.src_ip if key[0].startswith("hashlimit") else 0

    def before(self, packet: Packet) -> Packet:
        for key in self.buckets:
            packet = packet.with_tokens(key, self.tokens.get(self._bucket(key, packet), BURST))
        for (key, address), (ages, _) in self.recent.items():
            same_ttl = self.last_ttl[key, address] == packet.attribute("ttl")
            packet = packet.with_recent(key, address, ages, same_ttl)
        return replace(packet, ip_sets=self.sets, set_ports=self.set_ports)

    def after(self, packet: Packet, state: Any) -> None:
        for key, count in state.tokens.items():
            self.tokens[self._bucket(key, packet)] = count
        for key, entry in state.recent.items():
            if len(entry[0]) > len(self.recent.get(key, ((), False))[0]):
                self.last_ttl[key] = packet.attribute("ttl")
        self.recent = dict(state.recent)
        self.sets = frozenset(state.sets)


def traverse(ir: FirewallIR, packet: Packet) -> tuple[str, list[str], Any]:
    """The decision of the model, every rule that matches, and the state afterwards."""
    matched: list[str] = []
    matches = FwRule.matches

    def record(rule: FwRule, *args: Any) -> bool:
        result = matches(rule, *args)
        if result:
            matched.append(_rule_name(rule))
        return result

    with mock.patch.object(FwRule, "matches", record):
        decision, _, state = ir.traverse(packet)
    return decision, matched, state


def _parsed_cases(seed: int, count: int) -> tuple[list[Case], list[FirewallIR], Counter[str]]:
    """The generated cases that the model reads, their tables, and why the model refused the others."""
    cases, tables = [], []
    refused: Counter[str] = Counter()
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory, "filter.rules")
        for case in generate_cases(seed, count):
            path.write_text(case.rules)
            try:
                tables.append(parse_iptables(path, chain=case.hook))
                cases.append(case)
            except UnsupportedFirewallRuleError as exc:
                refused[str(exc)] += 1
    return cases, tables, refused


def _answers(p: Probe) -> bool:
    """Whether the kernel sends an error back when it rejects this packet."""
    return not p.broadcast and not (p.proto == 6 and p.flags & 4) and not (p.proto == 1 and p.icmp_type in (3, 11, 0))


def _job(variant: str, cases: list[Case]) -> str:
    def packets(case: Case) -> dict[str, Any]:
        return {
            "hook": case.hook, "rules": case.rules, "sets": case.set_lines(),
            "before": [first for p in case.probes if (first := iptables_gen.opening(p, case.hook))],
            "packets": [iptables_gen.to_send(p, case.hook) for p in case.probes],
        }  # fmt: skip

    return json.dumps({
        "backend": variant, "macs": iptables_gen.MACS, "local": iptables_gen.LOCAL,
        "behind_eth1": iptables_gen.BEHIND_ETH1, "untracked_port": iptables_gen.UNTRACKED_PORT,
        "cases": [packets(case) for case in cases],
    })  # fmt: skip


def run_in_kernel(variant: str, cases: list[Case]) -> list[dict[str, Any]]:
    command = ["unshare", "-n", "--", sys.executable, "-I", iptables_real.__file__]
    if os.geteuid():
        command = ["sudo", "-n", *command]
    done = subprocess.run(command, input=_job(variant, cases), capture_output=True, text=True)
    if done.returncode:
        raise RuntimeError(f"The kernel side failed: {done.stderr.strip()[-2000:]}")
    return json.loads(done.stdout)


def ipset_installed() -> bool:
    return shutil.which("ipset", path=f"{os.environ['PATH']}:/usr/sbin:/sbin") is not None


def _variants() -> list[str]:
    asked = os.environ.get(ENABLE_ENV_VAR, "")
    if asked in ("", "0"):
        raise unittest.SkipTest(f"needs root for a network namespace; set {ENABLE_ENV_VAR}=1 to run it")
    wanted = VARIANTS if asked == "1" else tuple(asked.split(","))
    found = [name for name in wanted if shutil.which(f"{name}-restore", path=f"{os.environ['PATH']}:/usr/sbin:/sbin")]
    if not found:
        raise unittest.SkipTest(f"none of {', '.join(wanted)} is installed")
    return found


class TestAgainstTheKernel(unittest.TestCase):
    def _compare(self, case: Case, ir: FirewallIR, answer: dict[str, Any], stats: Counter[str]) -> list[dict[str, Any]]:
        """The packets of one case for which the kernel and the model differ."""
        mismatches = []
        environment = _Environment(ir, case)
        kernel_sets = answer.get("sets") or [None] * len(case.probes)
        for probe, counts, saved in zip(case.probes, answer["packets"], kernel_sets, strict=True):
            if counts is None:
                stats["lost"] += 1
                mismatches.append({"probe": vars(probe), "kernel": "the packet did not arrive"})
                continue
            state = next(s for s in iptables_real.STATES if f"{case.hook}.{s}" in counts).lower()
            stats[f"state {state}"] += 1
            packet = environment.before(model_packet(probe, case.hook, state))
            decision, matched, after = traverse(ir, packet)
            environment.after(packet, after)
            accepted = f"{case.hook}.accepted" in counts
            real = Counter({name: n for name, n in counts.items() if re.fullmatch(r"r\d+", name)})
            stats["packets"] += 1
            stats["matches"] += len(matched)
            stats[decision] += 1
            problems = []
            if state != iptables_gen.connection_state(probe):
                problems.append("unexpected connection state")
            if accepted != (decision == "accept"):
                problems.append("decision")
            if real != Counter(matched):
                problems.append("rules")
            if not accepted and case.hook != "OUTPUT" and _answers(probe):
                if ("OUTPUT.arrived" in counts) != (decision == "reject"):
                    problems.append("answer")
            sets: dict[str, Any] = {}
            if case.sets:
                real_sets = {name: elements for name, elements in parse_ipset_save(saved).items() if name in case.sets}
                expected = model_sets(after.sets, case.sets)
                stats["set elements"] += sum(map(len, expected.values()))
                if real_sets != expected:
                    problems.append("sets")
                    sets = {name: {"kernel": sorted(real_sets.get(name, ())), "model": sorted(expected[name])}
                            for name in case.sets}  # fmt: skip
            if problems:
                mismatches.append({
                    "problems": problems, "probe": vars(probe), "packet": packet.describe(),
                    "kernel": {"accepted": accepted, "rules": sorted(real.elements()), "counters": counts},
                    "model": {"decision": decision, "rules": matched}, **({"sets": sets} if sets else {}),
                })  # fmt: skip
        return mismatches

    def test_random_filter_tables(self) -> None:
        variants = _variants()
        seed = int(os.environ.get(SEED_ENV_VAR, DEFAULT_SEED))
        count = int(os.environ.get(CASES_ENV_VAR, DEFAULT_CASES))
        cases, tables, refused = _parsed_cases(seed, count)
        left_out = 0
        if not ipset_installed():
            kept = [(case, ir) for case, ir in zip(cases, tables, strict=True) if not case.sets]
            left_out = len(cases) - len(kept)
            cases, tables = [case for case, _ in kept], [ir for _, ir in kept]
        for variant in variants:
            with self.subTest(variant=variant):
                stats: Counter[str] = Counter()
                failures = []
                for case, ir, answer in zip(cases, tables, run_in_kernel(variant, cases), strict=True):
                    if "error" in answer:
                        failures.append({"rules": case.rules, "hook": case.hook, "refused by iptables": answer["error"]})
                    elif mismatches := self._compare(case, ir, answer, stats):
                        failures.append({"rules": case.rules, "hook": case.hook, "mismatches": mismatches})
                if os.environ.get("DIFFPROVE_DIFF_VERBOSE"):
                    print(variant, len(cases), "tables", dict(stats), "refused by the model:", dict(refused))
                if failures:
                    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as report:
                        json.dump({"seed": seed, "variant": variant, "failures": failures}, report, indent=1)
                    shown = json.dumps(failures[:SHOWN_MISMATCHES], indent=1)
                    self.fail(f"{len(failures)} filter tables differ (seed {seed}, all in {report.name}):\n{shown}")
                self.assertGreater(stats["packets"], 5 * len(cases))
        if left_out:
            self.skipTest(f"ipset is not installed: the {left_out} tables with ip sets were left out")

    def test_policy_match_ipsec_xfrm(self) -> None:
        """Exercise `-m policy --dir in|out --pol ipsec|none` on real ESP/XFRM traffic in isolated namespaces."""
        variants = _variants()
        for variant in variants:
            with self.subTest(variant=variant):
                script = f"""
set -e
NS1="ldp_pol_1_$$"
NS2="ldp_pol_2_$$"
trap 'ip netns del "$NS1" 2>/dev/null || true; ip netns del "$NS2" 2>/dev/null || true' EXIT
ip netns add "$NS1"
ip netns add "$NS2"
ip link add "veth1_$$" type veth peer name "veth2_$$"
ip link set "veth1_$$" netns "$NS1"
ip link set "veth2_$$" netns "$NS2"
ip -n "$NS1" addr add 10.99.0.1/24 dev "veth1_$$"
ip -n "$NS2" addr add 10.99.0.2/24 dev "veth2_$$"
ip -n "$NS1" link set lo up; ip -n "$NS1" link set "veth1_$$" up
ip -n "$NS2" link set lo up; ip -n "$NS2" link set "veth2_$$" up

KEY=0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
AUTH=0x0123456789abcdef0123456789abcdef01234567

ip -n "$NS1" xfrm state add src 10.99.0.1 dst 10.99.0.2 proto esp spi 0x1000 mode transport enc aes $KEY auth sha1 $AUTH
ip -n "$NS2" xfrm state add src 10.99.0.1 dst 10.99.0.2 proto esp spi 0x1000 mode transport enc aes $KEY auth sha1 $AUTH
ip -n "$NS1" xfrm policy add src 10.99.0.1/32 dst 10.99.0.2/32 proto udp dport 5000 dir out tmpl src 10.99.0.1 dst 10.99.0.2 proto esp mode transport
ip -n "$NS2" xfrm policy add src 10.99.0.1/32 dst 10.99.0.2/32 proto udp dport 5000 dir in tmpl src 10.99.0.1 dst 10.99.0.2 proto esp mode transport

ip netns exec "$NS1" {variant} -A OUTPUT -p udp --dport 5000 -m policy --dir out --pol ipsec -j ACCEPT
ip netns exec "$NS1" {variant} -A OUTPUT -p udp --dport 5000 -m policy --dir out --pol none -j DROP
ip netns exec "$NS1" {variant} -A OUTPUT -p udp --dport 5001 -m policy --dir out --pol ipsec -j DROP
ip netns exec "$NS1" {variant} -A OUTPUT -p udp --dport 5001 -m policy --dir out --pol none -j ACCEPT

ip netns exec "$NS2" {variant} -A INPUT -p udp --dport 5000 -m policy --dir in --pol ipsec -j ACCEPT
ip netns exec "$NS2" {variant} -A INPUT -p udp --dport 5000 -m policy --dir in --pol none -j DROP
ip netns exec "$NS2" {variant} -A INPUT -p udp --dport 5001 -m policy --dir in --pol ipsec -j DROP
ip netns exec "$NS2" {variant} -A INPUT -p udp --dport 5001 -m policy --dir in --pol none -j ACCEPT

ip netns exec "$NS1" {sys.executable} -c '
import socket
s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
s.sendto(b"ipsec", ("10.99.0.2", 5000))
s.sendto(b"plain", ("10.99.0.2", 5001))
'
echo "===OUT==="
ip netns exec "$NS1" {variant}-save -c -t filter | grep -- "-A OUTPUT"
echo "===IN==="
ip netns exec "$NS2" {variant}-save -c -t filter | grep -- "-A INPUT"
"""
                proc = subprocess.run(
                    ["sudo", "-n", "bash", "-c", script],
                    capture_output=True,
                    encoding="utf-8",
                    timeout=30,
                )
                self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
                counts = [int(m.group(1)) for m in re.finditer(r"^\[(\d+):\d+\]", proc.stdout, re.M)]
                # OUTPUT: [5000 ipsec=1, 5000 none=0, 5001 ipsec=0, 5001 none=1]
                # INPUT:  [5000 ipsec=1, 5000 none=0, 5001 ipsec=0, 5001 none=1]
                self.assertEqual(counts, [1, 0, 0, 1, 1, 0, 0, 1], proc.stdout)


def _changed(kind: str, change: Any) -> Any:
    """The model with another meaning for the targets whose effect is `kind`."""
    original = FwRule.apply

    def apply(rule: FwRule, packet: Packet, state: Any) -> None:
        if rule.effect[:1] == (kind,) and (kind == "mark" or packet.tracked):
            change(state, *rule.effect[1:])
        else:
            original(rule, packet, state)

    return mock.patch.object(FwRule, "apply", apply)


def _set(name: str, value: Any) -> Any:
    return lambda state, keep, bits: setattr(state, name, value(state, keep, bits))


def _kept(kind: str, operation: str = "") -> Any:
    """The model where the matches of `kind` (and `operation`) leave the state as they find it."""
    original = Condition.evaluate
    cell = "recent" if kind == "recent" else "tokens"

    def evaluate(condition: Condition, packet: Packet, state: Any) -> bool:
        if condition.kind != kind or operation not in ("", condition.args[0]):
            return original(condition, packet, state)
        kept = dict(getattr(state, cell))
        result = original(condition, packet, state)
        getattr(state, cell).clear()
        getattr(state, cell).update(kept)
        return result

    return mock.patch.object(Condition, "evaluate", evaluate)


def _recent_read_as(change: Any) -> Any:
    """The model where a `recent` match reads its arguments (`..., hit count, --rttl`) changed."""
    original = Condition._test

    def test(condition: Condition, packet: Packet, state: Any) -> bool:
        if condition.kind == "recent":
            condition = replace(condition, args=(*condition.args[:-2], *change(*condition.args[-2:])))
        return original(condition, packet, state)

    return mock.patch.object(Condition, "_test", test)


_ALL = 0xFFFFFFFF
# Faults in the model that the kernel test must catch: each one changes the decision or the rules
# that match for at least one packet of the default run. Letting an untracked packet set or save
# the connection mark, and nothing else, is no fault here: no rule can read that mark afterwards.
MUTANTS = {
    "--save-mark does nothing": _changed("save_mark", lambda *_: None),
    "--save-mark clears the bits outside --ctmask":
        _changed("save_mark", _set("connmark", lambda s, keep, bits: s.mark & bits)),
    "--save-mark ignores --nfmask":
        _changed("save_mark", _set("connmark", lambda s, keep, bits: s.connmark & keep ^ s.mark)),
    "--save-mark swaps the masks":
        _changed("save_mark", _set("connmark", lambda s, keep, bits: s.connmark & ~bits ^ s.mark & ~keep & _ALL)),
    "--restore-mark does nothing": _changed("restore_mark", lambda *_: None),
    "--restore-mark clears the bits outside --nfmask":
        _changed("restore_mark", _set("mark", lambda s, keep, bits: s.connmark & bits)),
    "--restore-mark ignores --ctmask":
        _changed("restore_mark", _set("mark", lambda s, keep, bits: s.mark & keep ^ s.connmark)),
    "--restore-mark swaps the masks":
        _changed("restore_mark", _set("mark", lambda s, keep, bits: s.mark & ~bits ^ s.connmark & ~keep & _ALL)),
    "CONNMARK --set-mark does nothing": _changed("connmark", lambda *_: None),
    "MARK does nothing": _changed("mark", lambda *_: None),
    "MARK sets bits with or, not xor": _changed("mark", _set("mark", lambda s, keep, bits: s.mark & keep | bits)),
    "an untracked packet has a connection mark": mock.patch.object(
        Packet, "tracked", property(lambda p: p.conn_state != "invalid")
    ),
    "a limit takes no token": _kept("limit"),
    "recent --set does nothing": _kept("recent", "set"),
    "--remove forgets nothing": _kept("recent", "remove"),
    "--hitcount is one too high": _recent_read_as(lambda count, rttl: (count + 1, rttl)),
    "--rttl is ignored": _recent_read_as(lambda count, rttl: (count, False)),
}  # fmt: skip


def _set_member_changed(change: Any) -> Any:
    """The model where a SET target, `(state, element, add)`, does `change` instead."""
    original = FwRule.apply

    def apply(rule: FwRule, packet: Packet, state: Any) -> None:
        if rule.effect[:1] == ("set_member",):
            _, ip_set, dims, add = rule.effect
            change(state, (ip_set, packet.set_key(ip_set, dims)), add)
        else:
            original(rule, packet, state)

    return mock.patch.object(FwRule, "apply", apply)


def _set_read_as(change: Any) -> Any:
    """The model where a `set` match reads its flags changed."""
    original = Condition._test

    def test(condition: Condition, packet: Packet, state: Any) -> bool:
        if condition.kind == "in_set":
            condition = replace(condition, args=(condition.args[0], change(condition.args[1])))
        return original(condition, packet, state)

    return mock.patch.object(Condition, "_test", test)


MUTANTS |= {
    "SET --add-set does nothing":
        _set_member_changed(lambda state, element, add: None if add else state.sets.discard(element)),
    "SET --del-set does nothing":
        _set_member_changed(lambda state, element, add: state.sets.add(element) if add else None),
    "a set match reads the source as the destination": _set_read_as(lambda dims: tuple(not d for d in dims)),
    "a set match reads only the address": _set_read_as(lambda dims: dims[:1]),
}  # fmt: skip


def _model_run(case: Case, ir: FirewallIR) -> list[tuple[str, list[str], dict[str, set[SetElement]]]]:
    """
    The decision, the rules that match and the content of the sets for each probe, in the state that
    the kernel gives it.
    """
    environment, results = _Environment(ir, case), []
    for probe in case.probes:
        packet = environment.before(model_packet(probe, case.hook, iptables_gen.connection_state(probe)))
        decision, matched, after = traverse(ir, packet)
        environment.after(packet, after)
        results.append((decision, matched, model_sets(after.sets, case.sets)))
    return results


class TestTheFaultsThatTheKernelCatches(unittest.TestCase):
    """
    Without root: the kernel agrees with the model on every packet of the default run, so a fault
    that changes what the model says about one of them makes the kernel test fail.
    """

    def test_each_fault_changes_a_result_of_the_default_run(self) -> None:
        cases, tables, _ = _parsed_cases(DEFAULT_SEED, DEFAULT_CASES)
        expected = [_model_run(case, ir) for case, ir in zip(cases, tables, strict=True)]
        for name, fault in MUTANTS.items():
            with self.subTest(fault=name), fault:
                runs = zip(cases, tables, expected, strict=True)
                caught = any(_model_run(case, ir) != results for case, ir, results in runs)
                self.assertTrue(caught, f"no packet of the default run tells the fault apart: {name}")


class TestIpSetsOfTheDefaultRun(unittest.TestCase):
    """Without root: the default run uses ip sets, and the output of `ipset save` reads back."""

    def test_tables_with_sets(self) -> None:
        cases, tables, refused = _parsed_cases(DEFAULT_SEED, DEFAULT_CASES)
        self.assertFalse(refused)
        with_sets = [(case, ir) for case, ir in zip(cases, tables, strict=True) if case.sets]
        self.assertGreaterEqual(len(with_sets), 10)
        texts = " ".join(case.rules for case, _ in with_sets)
        for option in ("--match-set s ", "--match-set t ", "--add-set s ", "--add-set t ", "--del-set s ", "--del-set t "):
            self.assertIn(option, texts)
        changes = matches = 0
        for case, ir in with_sets:
            self.assertEqual(set(case.sets), {name for name in SET_TYPES if f"-set {name} " in case.rules})
            self.assertIn(f"create {next(iter(sorted(case.sets)))} ", "\n".join(case.set_lines()))
            reads = {_NAME_RE.search(line)[1] for line in case.rules.splitlines() if "--match-set" in line}
            first = {name: set(elements) for name, elements in case.sets.items()}
            for _, matched, sets in _model_run(case, ir):
                changes += sets != first
                first = sets
                matches += len(reads.intersection(matched))
        self.assertGreater(changes, 10)
        self.assertGreater(matches, 10)

    def test_ipset_save_reads_back(self) -> None:
        """Every element of the default run, written as `ipset restore` reads it, reads back the same."""
        for case in generate_cases(DEFAULT_SEED, DEFAULT_CASES):
            lines = case.set_lines()
            self.assertEqual(parse_ipset_save("\n".join(lines)), {k: set(v) for k, v in case.sets.items()})
        saved = "\n".join([
            "create t hash:ip,port family inet hashsize 1024 maxelem 65536 bucketsize 12 initval 0x1d2c3b4a",
            "add t 10.0.0.1,icmp:echo-request", "add t 10.0.0.2,icmp:port-unreachable", "add t 10.0.0.3,icmp:3/8",
            "add t 10.0.0.5,50:0", "add t 10.0.0.6,tcp:80",
            "create s hash:ip family inet hashsize 1024 maxelem 65536 bucketsize 12 initval 0x1d2c3b4b",
            "add s 192.0.2.7",
        ])  # fmt: skip
        base = 10 << 24
        self.assertEqual(parse_ipset_save(saved), {
            "t": {(base + 1, 65536 + 0x800), (base + 2, 65536 + 0x303), (base + 3, 65536 + 0x308),
                  (base + 5, 50 * 65536), (base + 6, 6 * 65536 + 80)},
            "s": {((192 << 24) + (2 << 8) + 7,)},
        })  # fmt: skip


class TestPythonMirrorAgainstLean(unittest.TestCase):
    """
    Without root: compare the Python mirror directly against `DiffProve.Network.evalRuleset` in
    Lean 4 on every table and packet of the default kernel differential run (seed 17, 60 tables), and
    the persistent state that the mirror leaves against `evalRulesetFull`.
    """

    def test_default_run_agrees_with_lean_model(self) -> None:
        cases, tables, _ = _parsed_cases(DEFAULT_SEED, DEFAULT_CASES)
        parts = [
            "import DiffProve.Network",
            "open DiffProve.Network",
            "",
            "def checkDec (label : String) (actual expected : Action) : IO Unit := do",
            "  if actual != expected then",
            '    throw <| IO.userError s!"{label}: lean={repr actual}, mirror={repr expected}"',
            "",
            "def checkState (label : String) (r : Persistent) (connmark : Nat) (tokens : List (Nat × Nat))",
            "    (recent : List ((Nat × Nat) × (List Nat × Bool))) (sets : List ((Nat × List Nat) × Bool)) :",
            "    IO Unit := do",
            "  if r.connmark != connmark then",
            '    throw <| IO.userError s!"{label}: connmark lean={r.connmark}, mirror={connmark}"',
            "  for (b, c) in tokens do",
            "    if r.tokens b != c then",
            '      throw <| IO.userError s!"{label}: bucket {b} lean={r.tokens b}, mirror={c}"',
            "  for ((l, a), (ages, same)) in recent do",
            "    let e := r.recent l a",
            "    for w in none :: ages.map some do",
            "      if e.hits w != hitsOf ages w then",
            '        throw <| IO.userError s!"{label}: list {l} address {a} window {w} lean={e.hits w}"',
            "    if e.sameTtl != same then",
            '      throw <| IO.userError s!"{label}: list {l} address {a} same TTL lean={e.sameTtl}"',
            "  for ((n, k), member) in sets do",
            "    if r.sets n k != member then",
            '      throw <| IO.userError s!"{label}: set {n} element {k} lean={r.sets n k}, mirror={member}"',
            "",
        ]
        total_packets = 0
        state_checks: Counter[str] = Counter()
        for idx, (case, ir) in enumerate(zip(cases, tables, strict=True)):
            ids = firewall.environment_table(ir)
            chains = ",\n  ".join(
                f'("{name}", [{", ".join(firewall._rule_to_lean(rule, ids) for rule in chain)}])'
                for name, chain in ir.modeled_chains.items()
            )
            parts.append(f"def chains{idx} : Chains := [\n  {chains}\n]")
            policy = ir.policies.get(case.hook, "accept")
            env = _Environment(ir, case)
            checks = []
            for p_idx, probe in enumerate(case.probes):
                pkt = env.before(model_packet(probe, case.hook, iptables_gen.connection_state(probe)))
                decision, _, after = traverse(ir, pkt)
                env.after(pkt, after)
                pkt_lean = firewall._packet_to_lean(pkt, ids)
                parts.append(f"def pkt{idx}_{p_idx} : Packet :=\n  {pkt_lean}")
                checks.append(
                    f'  checkDec "t{idx}/p{p_idx}" (evalRuleset chains{idx} {ir.depth} '
                    f'"{case.hook}" Action.{policy} pkt{idx}_{p_idx}) Action.{decision}'
                )
                # The persistent state that the mirror leaves, on the cells that have a number
                tokens = [f"({ids[key]}, {count})" for key, count in after.tokens.items() if key in ids]
                entries = {key: ((), False) for key, _ in pkt.recent} | dict(after.recent)
                recent = [
                    f"(({ids[key]}, {address}), ({list(ages)}, {str(same).lower()}))"
                    for (key, address), (ages, same) in entries.items()
                    if key in ids
                ]
                # Every element that the set held before or holds after, and the ones of the packet
                elements = set(pkt.ip_sets) | set(after.sets)
                elements |= {(_set_key(name), pkt.set_key(_set_key(name), dims)) for name in case.sets
                             for dims in ((True,), (False,), (True, False), (False, True))}  # fmt: skip
                sets = [
                    f"(({ids[key]}, {list(element)}), {str((key, element) in after.sets).lower()})"
                    for key, element in sorted(elements)
                    if key in ids
                ]
                state_checks["tokens"] += len(tokens)
                state_checks["recent"] += len(recent)
                state_checks["sets"] += len(sets)
                state_checks["set changes"] += len(set(pkt.ip_sets) ^ set(after.sets))
                checks.append(
                    f'  checkState "t{idx}/p{p_idx}" (evalRulesetFull chains{idx} {ir.depth} '
                    f'"{case.hook}" Action.{policy} pkt{idx}_{p_idx}).2 {after.connmark} '
                    f"[{', '.join(tokens)}] [{', '.join(recent)}] [{', '.join(sets)}]"
                )
                total_packets += 1
            parts.append("#eval do")
            parts.extend(checks)
            parts.append("")
        self.assertGreater(total_packets, 500)
        self.assertGreater(state_checks["tokens"], 0)
        self.assertGreater(state_checks["recent"], 0)
        self.assertGreater(state_checks["sets"], 0)
        self.assertGreater(state_checks["set changes"], 0)
        lean_env = os.environ.copy()
        elan_bin = str(Path.home() / ".elan" / "bin")
        if elan_bin not in lean_env.get("PATH", "").split(os.pathsep):
            lean_env["PATH"] = f"{elan_bin}{os.pathsep}{lean_env.get('PATH', '')}"
        with tempfile.TemporaryDirectory() as tmp:
            lean_file = Path(tmp) / "fw_mirror_vs_lean.lean"
            lean_file.write_text("\n".join(parts) + "\n", encoding="utf-8")
            proc = subprocess.run(
                capped_lean_command([str(lean_file)]),
                cwd=Path(__file__).resolve().parent.parent / "lean_core",
                env=lean_env,
                capture_output=True,
                encoding="utf-8",
                timeout=120,
            )
            self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")


if __name__ == "__main__":
    unittest.main()

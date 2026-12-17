"""
Tests of firewall intents with several changes (`changes:`): schema, verification, inference, command line.

Random small rulesets are compared with an exhaustive enumeration. The rules only use the conditions of
`CONDITIONS`, and `UNIVERSE` holds a packet for each class of packets that these tell apart.
"""

from __future__ import annotations

import contextlib
import copy
import dataclasses
import io
import itertools
import random
import re
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

import yaml
from corpus import corpus_file

from lean_diff_proof import cli, firewall_changes, symbolic
from lean_diff_proof.frontends import firewall
from lean_diff_proof.frontends.firewall import Packet

EXAMPLES = Path(__file__).resolve().parent.parent / "examples" / "firewall"
V1, GOOD = EXAMPLES / "rules_v1.iptables", EXAMPLES / "rules_v2_good.iptables"
CORPUS_PAIR = [
    f"configs_medium-sized-company/iptables-save.iptables_mainfw_{day}.01.2016" for day in (30, 31)
]
WEB = {"proto": "tcp", "dst_port": 443, "from": "drop", "to": "accept"}


class ChangesTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def rules(self, name: str, *rules: str, policy: str = "DROP", chain: str = "INPUT") -> Path:
        path = self.dir / name
        lines = [f"-P {chain} {policy}", *(rule if rule.startswith("-N") else f"-A {rule}" for rule in rules)]
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        return path

    def pair(self, old: list[str], new: list[str], **options: Any) -> tuple[Path, Path]:
        rules = [[rule if rule.startswith("-N") else f"INPUT {rule}" for rule in version] for version in (old, new)]
        return self.rules("v1", *rules[0], **options), self.rules("v2", *rules[1], **options)

    def infer(self, old: list[str], new: list[str], **options: Any) -> firewall_changes.InferredIntent:
        """The inferred intent, whose file must be certified and say what the mapping says."""
        v1, v2 = self.pair(old, new)
        intent = firewall.infer_intent(v1, v2, **options)
        if intent:
            self.assertEqual(yaml.safe_load(intent.body), intent)
            self.assertTrue(self.verify(v1, v2, intent).passed)
        return intent

    def verify(self, v1: Path, v2: Path, intent: dict[str, Any], kernel: bool = False) -> symbolic.SymbolicReport:
        path = self.dir / "intent.yaml"
        path.write_text(yaml.safe_dump(dict(intent)), encoding="utf-8")
        problem = symbolic.load("firewall", v1, v2, path)
        return symbolic.check_in_kernel(problem) if kernel else symbolic.check(problem)

    def failures(self, v1: Path, v2: Path, *changes: dict[str, Any], **intent: Any) -> dict[str, str]:
        report = self.verify(v1, v2, {"changes": [*changes], **intent})
        self.assertEqual(report.unsupported, "")
        return {o.name: o.counterexample or o.error_detail for o in report.obligations if not o.passed}


class TestSchema(ChangesTestCase):
    def test_fields(self) -> None:
        change = {
            "source_cidr": "10.0.0.0/8", "destination_cidr": "192.0.2.1", "proto": 17, "dst_port": [53, "1024-2047", 54],
            "src_port": "53", "in_interface": "eth0", "out_interface": "eth1", "state": ["RELATED", "new"],
            "icmp_type": "3/1", "from": "drop", "to": "ACCEPT", "except": [{"proto": "gre"}, {"icmp_type": "ping"}],
        }  # fmt: skip
        intent = firewall_changes.parse_intent({"chain": "FORWARD", "changes": [change]})
        (parsed,) = intent.changes
        self.assertEqual((intent.chain, parsed.before, parsed.after, parsed.partial), ("FORWARD", "drop", "accept", False))
        self.assertEqual(parsed.header["dst_port"], ((53, 54), (1024, 2047)))
        self.assertEqual(parsed.header["state"], ("new", "related"))
        self.assertEqual(parsed.header["icmp_type"], (3, 1))
        self.assertEqual(parsed.exceptions, ({"proto": 47}, {"icmp_type": (8, None)}))

    def test_flags_and_mac_address(self) -> None:
        change = {
            **WEB, "tcp_flags": "syn,ack,FIN,RST SYN", "source_mac": "02:00:00:00:00:0A",
            "except": [{"tcp_flags": "ALL NONE"}, {"source_mac": "none"}],
        }  # fmt: skip
        (parsed,) = firewall_changes.parse_intent({"changes": [change]}).changes
        self.assertEqual(parsed.header["tcp_flags"], (0x17, 0x02))
        self.assertEqual(parsed.header["source_mac"], 0x02000000000A)
        self.assertEqual(parsed.exceptions, ({"tcp_flags": (0x3F, 0)}, {"source_mac": firewall_changes.NO_MAC}))
        self.assertEqual(firewall_changes.field_value("tcp_flags", parsed.header["tcp_flags"]), "FIN,SYN,RST,ACK SYN")
        self.assertEqual(firewall_changes.field_value("source_mac", parsed.header["source_mac"]), "02:00:00:00:00:0a")
        self.assertEqual(firewall_changes.field_value("source_mac", firewall_changes.NO_MAC), "none")

    def test_several_decisions(self) -> None:
        change = {**WEB, "from": ["DROP", "reject"], "to": ["accept"]}
        (parsed,) = firewall_changes.parse_intent({"changes": [change]}).changes
        self.assertEqual((parsed.allowed1, parsed.allowed2, parsed.mixed), (("drop", "reject"), ("accept",), True))
        self.assertEqual(parsed.decisions_text(), "DROP or REJECT -> ACCEPT")
        # The same decision on both sides is a claim too: some packets may keep it
        same = firewall_changes.parse_intent({"changes": [{**WEB, "from": ["drop", "accept"]}]}).changes[0]
        self.assertEqual((same.allowed1, same.allowed2), (("drop", "accept"), ("accept",)))

    def test_lists_of_addresses(self) -> None:
        change = {**WEB, "source_cidr": ["10.0.1.0/24", "192.0.2.7", "10.0.0.0/24"]}
        header = firewall_changes.parse_intent({"changes": [change]}).changes[0].header
        self.assertEqual(firewall_changes.field_value("source_cidr", header["source_cidr"]), ["10.0.0.0/23", "192.0.2.7/32"])

    def test_addresses_are_merged(self) -> None:
        sources = [f"10.0.0.{n}/32" for n in range(1, 16, 2)]
        intent = self.infer([], [f"-s {source} -p tcp --dport 443 -j ACCEPT" for source in sources])
        self.assertEqual(intent["changes"], [{"source_cidr": sources, **WEB}])
        self.assertEqual(yaml.safe_load(intent.body)["changes"], intent["changes"])

    def test_invalid_intents(self) -> None:
        cases: list[tuple[dict[str, Any], str]] = [
            ({"delta": {}, "changes": [WEB]}, "either `delta` or `changes`"),
            ({"changes": []}, "non-empty list"),
            ({"changes": WEB}, "non-empty list"),
            ({"changes": [WEB], "chian": "INPUT"}, "unknown key `chian`"),
            ({"changes": [WEB], "chain": "PREROUTING"}, "`chain` must be one of"),
            ({"changes": ["web"]}, "must be a mapping"),
            ({"changes": [{**WEB, "dport": 1}]}, "unknown key `dport`"),
            ({"changes": [{**WEB, "to": "drop"}]}, "changes nothing"),
            ({"changes": [{**WEB, "to": "pass"}]}, r"changes\[0\].to"),
            ({"changes": [{"to": "drop"}]}, r"changes\[0\].from"),
            ({"changes": [{**WEB, "partial": "yes"}]}, "partial"),
            ({"changes": [{**WEB, "from": []}]}, r"changes\[0\].from"),
            ({"changes": [{**WEB, "from": ["drop", "drop"]}]}, r"changes\[0\].from"),
            ({"changes": [{**WEB, "to": ["accept", "pass"]}]}, r"changes\[0\].to"),
            ({"changes": [{**WEB, "to": ["accept", "reject"], "partial": True}]}, "partial"),
            ({"changes": [{**WEB, "except": {"proto": "tcp"}}]}, "except` must be a list"),
            ({"changes": [{**WEB, "except": [{}]}]}, "at least one field"),
            ({"changes": [{**WEB, "except": [{"from": "drop"}]}]}, "unknown key `from`"),
            ({"changes": [WEB], "security_invariants": [{"dst_port": 22}]}, r"security_invariants\[0\]"),
        ]
        for field, values in {
            "dst_port": [True, -1, 65536, "80:90", "90-80", [], None, [[80]], "http"],
            "source_cidr": [1, "10.0.0.0/33", None, [], [1], ["10.0.0.0/8", "10.0.0.0/33"]],
            "proto": ["all", 256, True, None, "0x6"],
            "in_interface": ["", "eth+", 1, None],
            "state": ["new", [], ["open"], None],
            "icmp_type": ["256", "8/", "8/1/1", True, None, -1],
            "tcp_flags": ["SYN", "SYN,ACK", "SYN,ACK FIN", "SYN,BAD SYN", "ALL SYN,", 2, None, ["SYN", "SYN"]],
            "source_mac": ["02:00:00:00:00", "02:00:00:00:00:0g", 2, None, "02-00-00-00-00-01", ["02:00:00:00:00:01"]],
        }.items():
            for value in values:
                cases.append(({"changes": [{**WEB, field: value}]}, rf"changes\[0\].{field}` must be .*got"))
        for raw, message in cases:
            with self.subTest(raw=raw), self.assertRaisesRegex(ValueError, message):
                firewall_changes.parse_intent(raw)


class TestVerification(ChangesTestCase):
    RULE = "-p tcp --dport 443 -j ACCEPT"

    def test_certified(self) -> None:
        v1, v2 = self.pair(["-p udp --dport 53 -j ACCEPT"], [self.RULE])
        closing = {"proto": "udp", "dst_port": 53, "from": "accept", "to": "drop"}
        invariant = {"dst_port": 22, "proto": "tcp", "must_be": "drop"}
        self.assertEqual(self.failures(v1, v2, WEB, closing, security_invariants=[invariant]), {})
        # Overlapping changes may say the same thing twice
        self.assertEqual(self.failures(v1, v2, WEB, closing, {**WEB, "source_cidr": "10.0.0.0/8"}), {})

    def test_wrong_intents(self) -> None:
        v1, v2 = self.pair(["-p udp --dport 53 -j ACCEPT"], [self.RULE, "-s 10.0.0.1 -p udp --dport 53 -j REJECT"])
        closing = {"proto": "udp", "dst_port": 53, "from": "accept", "to": "drop", "except": [{"source_cidr": "10.0.0.1"}]}
        refused = {"proto": "udp", "dst_port": 53, "from": "accept", "to": "reject", "source_cidr": "10.0.0.1/32"}
        self.assertEqual(self.failures(v1, v2, WEB, closing, refused), {})
        for name, changes, obligation, text in (
            ("missing change", [WEB, closing], "firewall_non_regression", "10.0.0.1:53/udp"),
            ("wrong from", [{**WEB, "from": "reject"}, closing, refused], "firewall_change_1_baseline", "V1=DROP"),
            ("wrong to", [{**WEB, "to": "reject"}, closing, refused], "firewall_change_1_safety", "V2=ACCEPT"),
            ("too wide", [{**WEB, "dst_port": "443-444"}, closing, refused], "firewall_change_1_safety", ":444/tcp"),
            ("too narrow", [{**WEB, "src_port": "1-65535"}, closing, refused], "firewall_non_regression", "sport=0"),
            ("unused exception", [WEB, {**closing, "except": []}, refused], None, "overlap"),
        ):
            with self.subTest(name):
                if obligation is None:
                    with self.assertRaisesRegex(ValueError, f"Changes 2 and 3 .*{text}"):
                        self.failures(v1, v2, *changes)
                    continue
                failures = self.failures(v1, v2, *changes)
                self.assertIn(text, failures[obligation])

    def test_invariant(self) -> None:
        v1, v2 = self.pair([], [self.RULE])
        failures = self.failures(v1, v2, WEB, security_invariants=[{"dst_port": 443, "proto": "tcp", "must_be": "drop"}])
        self.assertEqual([*failures], ["firewall_invariant_1"])

    def test_change_without_packet(self) -> None:
        v1, v2 = self.pair([], [self.RULE])
        for extra in ({"except": [{"proto": "tcp"}]}, {"out_interface": "eth0"}):
            with self.subTest(extra=extra):
                failures = self.failures(v1, v2, WEB, {**WEB, **extra})
                self.assertEqual(failures, {"firewall_change_2_effectiveness": "no packet is in the region"})

    def test_partial_change(self) -> None:
        limited = "-p tcp --dport 443 -m limit --limit 5/min -j ACCEPT"
        for old, new, before, after in (([], [limited], "drop", "accept"), ([limited], [], "accept", "drop")):
            with self.subTest(after=after):
                v1, v2 = self.pair(old, new)
                change = {**WEB, "from": before, "to": after}
                self.assertTrue(self.failures(v1, v2, change))
                # The packets of the change take a token in one version only: the state changes there
                failures = self.failures(v1, v2, {**change, "partial": True})
                self.assertEqual([*failures], ["firewall_non_regression"])
                self.assertIn("token bucket", failures["firewall_non_regression"])
                self.assertEqual(self.failures(v1, v2, {**change, "partial": True}, state_changes="allowed"), {})
                # The opposite change, a decision that nothing takes, and a region where nothing changes
                opposite = {**change, "from": after, "to": before, "partial": True}
                self.assertTrue(self.failures(v1, v2, opposite))
                self.assertTrue(self.failures(v1, v2, {**change, "from": "reject", "partial": True}))
                failures = self.failures(
                    v1, v2, {**change, "partial": True}, {**change, "partial": True, "dst_port": 80},
                    state_changes="allowed",
                )
                self.assertEqual(failures, {"firewall_change_2_effectiveness": "no packet of the region changes"})

    def test_several_decisions(self) -> None:
        # With a mark that no field shows, V2 accepts, rejects or drops what V1 accepted or dropped
        old = ["-m mark --mark 1 -j DROP", "-p tcp --dport 22 -j ACCEPT"]
        new = [old[0], "-p tcp --dport 22 -m mark --mark 2 -j ACCEPT", "-p tcp --dport 22 -j REJECT"]
        v1, v2 = self.pair(old, new)
        change = {"proto": "tcp", "dst_port": 22, "from": ["accept", "drop"], "to": ["reject", "accept", "drop"]}
        self.assertEqual(self.failures(v1, v2, change), {})
        self.assertIn("mark=0x1", self.failures(v1, v2, {**change, "from": "accept"})["firewall_change_1_baseline"])
        failures = self.failures(v1, v2, {**change, "to": ["reject", "drop"]})
        self.assertIn("V2=ACCEPT", failures["firewall_change_1_safety"])
        # A region where nothing changes, and a change that is left out
        failures = self.failures(v1, v2, change, {**change, "dst_port": 23, "from": "drop", "to": ["drop", "accept"]})
        self.assertEqual(failures, {"firewall_change_2_effectiveness": "no packet of the region changes"})
        self.assertEqual([*self.failures(v1, v2, {**change, "source_cidr": "10.0.0.0/8"})], ["firewall_non_regression"])
        # Two changes that overlap must be able to agree on each side
        with self.assertRaisesRegex(ValueError, "Changes 1 and 2 .*overlap"):
            self.failures(v1, v2, change, {"proto": "tcp", "from": "reject", "to": "accept"})
        self.assertEqual(self.failures(v1, v2, change, {**change, "source_cidr": "10.0.0.0/8", "to": ["reject", "accept", "drop"]}), {})

    def test_flags_and_mac_address(self) -> None:
        mac = "02:00:00:00:00:01"
        v1, v2 = self.pair([], [f"-p tcp --syn --dport 443 -m mac --mac-source {mac} -j ACCEPT"])
        change = {**WEB, "tcp_flags": "FIN,SYN,RST,ACK SYN", "source_mac": mac}
        self.assertEqual(self.failures(v1, v2, change), {})
        self.assertEqual([*self.failures(v1, v2, {**change, "tcp_flags": "SYN SYN"})], ["firewall_change_1_safety"])
        self.assertEqual([*self.failures(v1, v2, {**change, "source_mac": "02:00:00:00:00:02"})],
                         ["firewall_change_1_safety", "firewall_change_1_effectiveness", "firewall_non_regression"])  # fmt: skip
        without = {**WEB, "tcp_flags": "FIN,SYN,RST,ACK SYN", "except": [{"source_mac": "none"}]}
        self.assertEqual([*self.failures(v1, v2, without)], ["firewall_change_1_safety"])

    def test_unsupported(self) -> None:
        v1, v2 = self.pair([], [self.RULE])
        # The kernel engine evaluates the checker, and gives its verdict
        report = self.verify(v1, v2, {"changes": [WEB]}, kernel=True)
        self.assertTrue(report.passed)
        self.assertEqual((report.engine, report.decider), (symbolic.KERNEL, symbolic.CHECKER))
        # Tests whose result may change during the traversal: the counters of an ip set, the time
        for rule in ("-m set --match-set blocked src --packets-gt 5 -j ACCEPT", "-m time --timestart 08:00 -j ACCEPT"):
            v1, v2 = self.pair([rule], [rule, self.RULE])
            with self.subTest(rule=rule):
                report = self.verify(v1, v2, {"changes": [WEB]})
                self.assertFalse(report.passed)
                self.assertIn("rule 1", report.unsupported)

    def test_wildcards_and_uninterpreted_tests(self) -> None:
        """Interface wildcards, ip sets and the opaque tests that read no version are decided."""
        for rule in (
            "-m string --string x --algo bm -j DROP", "-i eth+ -j DROP", "-m policy --dir in --pol ipsec -j DROP",
            "-m set --match-set blocked src -j DROP",
        ):  # fmt: skip
            v1, v2 = self.pair([rule], [rule, self.RULE])
            with self.subTest(rule=rule):
                report = self.verify(v1, v2, {"changes": [WEB]})
                self.assertEqual(report.unsupported, "")
                # The rule ahead keeps some packets of the change away from it
                self.assertFalse(report.passed)
                failed = [o for o in report.obligations if not o.passed]
                self.assertEqual([o.name for o in failed], ["firewall_change_1_safety"])
                expected = "by rule `-A INPUT -i eth+" if "eth+" in rule else "holds"
                self.assertIn(expected, failed[0].counterexample)
            v1, v2 = self.pair([rule], [self.RULE, rule])
            with self.subTest(rule=rule, ahead=False):
                self.assertTrue(self.verify(v1, v2, {"changes": [WEB]}).passed)

    def test_wrong_answer_of_the_checker_is_an_error(self) -> None:
        v1, v2 = self.pair([], [self.RULE])
        real = symbolic.run_checker

        def lie(request: dict[str, Any], timeout_s: float | None = None, **options: Any) -> dict[str, Any]:
            answer = copy.deepcopy(real(request, timeout_s, **options))
            # The request `firewall_intent` has a list of obligations
            for entry in answer["obligations"]:
                if "packet" in entry:
                    entry["old"] = entry["new"] = "reject"
            return answer

        with mock.patch.object(symbolic, "run_checker", lie):
            with self.assertRaisesRegex(symbolic.SymbolicEngineError, "does not confirm"):
                self.verify(v1, v2, {"changes": [WEB]})


class TestInference(ChangesTestCase):
    def changes(self, old: list[str], new: list[str], **options: Any) -> list[dict[str, Any]]:
        return self.infer(old, new, **options)["changes"]

    def test_opening(self) -> None:
        intent = self.infer(["-j DROP"], ["-p tcp --dport 443 -j ACCEPT", "-p tcp --dport 80 -j ACCEPT", "-j DROP"])
        self.assertEqual(intent, {"chain": "INPUT", "changes": [{**WEB, "dst_port": [80, 443]}]})
        self.assertIn("dst_port: [80, 443]  # 80 http, 443 https\n", intent.body)
        self.assertIn("  # 1. V1: `-A INPUT -j DROP`\n  # V2: `-A INPUT -p tcp --dport", intent.body)
        (warning,) = intent.notes
        self.assertRegex(warning, "WARNING: change 1: .* any source")

    def test_opening_to_one_source_has_no_warning(self) -> None:
        intent = firewall.infer_intent(V1, GOOD)
        self.assertEqual(intent["changes"], [{"source_cidr": "10.20.0.0/16", **WEB}])
        self.assertEqual(intent.notes, [])

    def test_closing(self) -> None:
        rules = ["-s 10.0.0.0/25 -j ACCEPT", "-s 10.0.0.128/25 -j ACCEPT"]
        self.assertEqual(self.changes(rules, []), [{"source_cidr": "10.0.0.0/24", "from": "accept", "to": "drop"}])

    def test_moved_blocking_rule(self) -> None:
        block, accept = "-d 192.0.2.7 -j REJECT", "-m state --state ESTABLISHED,RELATED -j ACCEPT"
        intent = self.infer([block, accept], [accept, block])
        self.assertEqual(intent["changes"], [{
            "destination_cidr": "192.0.2.7/32", "state": ["established", "related"], "from": "reject", "to": "accept",
        }])  # fmt: skip
        (warning,) = intent.notes
        self.assertRegex(warning, "change 1: .*the rule that blocked it is still in V2")
        self.assertIn(f"# 1. V1: `-A INPUT {block}`", intent.body)

    def test_new_rule_above_a_narrower_blocking_rule(self) -> None:
        intent = self.infer(["-s 192.0.2.7 -j DROP"], ["-p tcp -j ACCEPT", "-s 192.0.2.7 -j DROP"])
        # The opening holds for every source, and one of them was blocked by its own rule
        self.assertEqual(intent["changes"], [{"proto": "tcp", "from": "drop", "to": "accept"}])
        self.assertTrue(any("is still in V2" in note for note in intent.notes), intent.notes)

    def test_connection_state(self) -> None:
        old, new = ("-p tcp --dport 22 -m conntrack --ctstate NEW,ESTABLISHED -j ACCEPT", "-p tcp --dport 22 "
                    "-m conntrack --ctstate ESTABLISHED -j ACCEPT")  # fmt: skip
        self.assertEqual(
            self.changes([old], [new]), [{"proto": "tcp", "dst_port": 22, "state": ["new"], "from": "accept", "to": "drop"}]
        )

    def test_exception(self) -> None:
        block = "-s 192.0.2.0/24 -j DROP"
        self.assertEqual(
            self.changes([block], [block, "-p tcp --dport 443 -j ACCEPT"]),
            [{**WEB, "except": [{"source_cidr": "192.0.2.0/24"}]}],
        )
        self.assertEqual(
            self.changes([], ["-p tcp ! --dport 22 -j ACCEPT"]),
            [{"proto": "tcp", "from": "drop", "to": "accept", "except": [{"dst_port": 22}]}],
        )

    def test_several_changes(self) -> None:
        changes = self.changes(
            ["-p udp --dport 53 -j ACCEPT", "-p icmp --icmp-type 8 -j ACCEPT", "-i lan -j ACCEPT"],
            ["-i lan -j REJECT", "-p icmp --icmp-type 8 -j ACCEPT", "-p tcp --dport 8000:8010 -j ACCEPT"],
        )
        self.assertEqual([(c["from"], c["to"]) for c in changes],
                         [("drop", "accept"), ("accept", "drop"), ("accept", "reject")])  # fmt: skip
        self.assertEqual(changes[0]["dst_port"], "8000-8010")
        self.assertEqual(changes[2], {"in_interface": "lan", "from": "accept", "to": "reject"})

    def test_user_chain_and_policy(self) -> None:
        calls = ["-N web", "INPUT -p tcp -j web"]
        v1 = self.rules("v1", *calls, "web -p tcp --dport 80 -j ACCEPT")
        v2 = self.rules("v2", *calls, "web -p tcp --dport 80 -j ACCEPT", "web -s 10.0.0.0/8 -j ACCEPT")
        expected = {"source_cidr": "10.0.0.0/8", "proto": "tcp", "from": "drop", "to": "accept"}
        self.assertEqual(firewall.infer_intent(v1, v2)["changes"], [{**expected, "except": [{"dst_port": 80}]}])
        v2 = self.rules("v2", *calls, "web -p tcp --dport 80 -j ACCEPT", policy="ACCEPT")
        intent = firewall.infer_intent(v1, v2)
        expected = {"from": "drop", "to": "accept", "except": [{"proto": "tcp", "dst_port": 80}]}
        self.assertEqual(intent["changes"], [expected])
        self.assertIn("# V2: the INPUT policy (ACCEPT)", intent.body)

    def test_partial(self) -> None:
        intent = self.infer([], ["-p tcp --dport 443 -m limit --limit 5/min -j ACCEPT"])
        self.assertEqual(intent["changes"], [{**WEB, "partial": True}])
        self.assertIn("# Partial: some packets of this region keep their decision", intent.body)

    def test_flags_and_mac_address(self) -> None:
        syn = {**WEB, "tcp_flags": "FIN,SYN,RST,ACK SYN"}
        self.assertEqual(self.changes([], ["-p tcp --syn --dport 443 -j ACCEPT"]), [syn])
        mac = "12:30:00:00:00:01"
        intent = self.infer([], [f"-p tcp --dport 443 -m mac --mac-source {mac} -j ACCEPT"])
        self.assertEqual(intent["changes"], [{**WEB, "source_mac": mac}])
        # The address is a string in the file, not a number in base 60
        self.assertIn(f"source_mac: '{mac}'", intent.body)

    def test_usual_kernel_state_first(self) -> None:
        # Without the address in the list, V2 only accepts one MAC address; with it, both versions drop
        blocked = "-m recent --rcheck --seconds 60 --name bad -j DROP"
        mac = "02:00:00:00:00:01"
        intent = self.infer(
            [blocked, "-p tcp --dport 22 -j ACCEPT"],
            [blocked, f"-p tcp --dport 22 -m mac --mac-source {mac} -j ACCEPT"],
        )
        self.assertEqual(intent["changes"], [{
            "proto": "tcp", "dst_port": 22, "from": "accept", "to": "drop", "partial": True,
            "except": [{"source_mac": mac}],
        }])  # fmt: skip
        self.assertIn("V1 then decides by rule `-A INPUT -m recent", intent.body)

    def test_several_decisions(self) -> None:
        old = ["-m mark --mark 1 -j DROP", "-p tcp --dport 22 -j ACCEPT"]
        new = [old[0], "-p tcp --dport 22 -m mark --mark 2 -j ACCEPT", "-p tcp --dport 22 -j REJECT"]
        intent = self.infer(old, new)
        self.assertEqual(intent["changes"], [
            {"proto": "tcp", "dst_port": 22, "from": ["accept", "drop"], "to": ["reject", "accept", "drop"]}
        ])  # fmt: skip
        self.assertIn("also depend on the mark, which no field shows", intent.body)
        self.assertIn("from: [accept, drop]", intent.body)

    def test_one_change_for_a_chain(self) -> None:
        # A new rule before a chain of many rules: one change, not one for each rule of the chain
        chain = ["-N svc", *(f"svc -p tcp --dport {port} -j ACCEPT" for port in range(8000, 8010)), "svc -p udp -j REJECT"]
        v1 = self.rules("v1", *chain, "INPUT -j svc")
        v2 = self.rules("v2", *chain, "INPUT -i lan -j DROP", "INPUT -j svc")
        intent = firewall.infer_intent(v1, v2)
        self.assertEqual(intent["changes"], [{"in_interface": "lan", "from": ["accept", "drop", "reject"], "to": "drop"}])
        self.assertIn("One change for the whole region", intent.body)
        self.assertTrue(self.verify(v1, v2, intent).passed)
        # With few rules, each change is exact
        few = [*chain[:3], chain[-1]]
        v1 = self.rules("v1", *few, "INPUT -j svc")
        v2 = self.rules("v2", *few, "INPUT -i lan -j DROP", "INPUT -j svc")
        changes = firewall.infer_intent(v1, v2)["changes"]
        self.assertEqual(sorted((c["from"], c["to"]) for c in changes), [("accept", "drop"), ("reject", "drop")])

    def test_search_by_interface(self) -> None:
        # With large rulesets, the packets outside the changes are searched for each interface apart
        old = ["FORWARD -i lan -o wan -p tcp --dport 80 -j ACCEPT", "FORWARD -i dmz -p udp --dport 53 -j ACCEPT"]
        new = [old[0], "FORWARD -i wan -o dmz -p tcp --dport 443 -j ACCEPT", "FORWARD -p icmp -j REJECT"]
        v1, v2 = (self.rules(name, *rules, chain="FORWARD") for name, rules in (("v1", old), ("v2", new)))
        expected = firewall.infer_intent(v1, v2, chain="FORWARD")
        evo = firewall_changes.Evolution(v1, v2, "FORWARD")
        self.assertEqual([tests for tests, _ in evo.parts], [
            {"in_interface": "dmz"}, {"in_interface": "lan"}, {"in_interface": "wan"},
            {"in_interface": None, "out_interface": "dmz"}, {"in_interface": None, "out_interface": "wan"},
            {"in_interface": None, "out_interface": None},
        ])  # fmt: skip
        # Each question with two regions or more is also shared between the checkers
        with (
            mock.patch.object(firewall_changes, "_SPLIT_RULES", 0),
            mock.patch.object(firewall_changes, "_SHARED_QUERIES", 2),
        ):  # fmt: skip
            evo = firewall_changes.Evolution(v1, v2, "FORWARD")
            packets = [*evo.find_changes_outside([])]
            # One packet for each part where a decision changes, in the order of the parts
            self.assertEqual(
                [(packet.in_iface, packet.out_iface) for packet in packets],
                [("dmz", "x"), ("lan", "x"), ("wan", "dmz"), ("x", "dmz"), ("x", "wan"), ("x", "x")],
            )
            self.assertEqual(packets[0], evo.find_change_outside([]))
            self.assertEqual(len({*evo._lanes.values()}), min(len(evo.parts), firewall_changes._LANES))
            # The same rulesets again: each part goes to the checker that knows it
            again = firewall_changes.Evolution(v1, v2, "FORWARD")
            self.assertEqual(again.find_change_outside([]), packets[0])
            self.assertIs(again._lanes, evo._lanes)
            intent = firewall.infer_intent(v1, v2, chain="FORWARD")
            self.assertEqual(intent, expected)
            self.assertEqual(len(intent["changes"]), 3)
            self.assertTrue(self.verify(v1, v2, intent).passed)
            for index in range(3):
                rest = {**intent, "changes": [c for i, c in enumerate(intent["changes"]) if i != index]}
                failed = [o.name for o in self.verify(v1, v2, rest).obligations if not o.passed]
                self.assertEqual(failed, ["firewall_non_regression"])

    def test_chain_where_many_rules_differ(self) -> None:
        # One change for the packets that the call of the chain tests, with all the decisions of V1 and V2
        calls = ["-N servers", "FORWARD -o dmz -j servers", "FORWARD -o wan -j ACCEPT"]
        old = [f"servers -d 10.0.0.{host} -p tcp --dport 80 -j ACCEPT" for host in range(1, 9)]
        new = [f"servers -d 10.0.1.{host} -p tcp --dport 443 -j REJECT" for host in range(1, 9)]
        v1, v2 = (self.rules(name, *calls, *rules, chain="FORWARD") for name, rules in (("v1", old), ("v2", new)))
        intent = firewall.infer_intent(v1, v2, chain="FORWARD")
        expected = {"out_interface": "dmz", "from": ["accept", "drop"], "to": ["drop", "reject"]}
        self.assertEqual([{**change, "to": sorted(change["to"])} for change in intent["changes"]], [expected])
        self.assertTrue(self.verify(v1, v2, intent).passed)
        # With fewer rules that differ, one change for each of them
        v1, v2 = (
            self.rules(name, *calls, *rules[:3], chain="FORWARD") for name, rules in (("v1", old), ("v2", new))
        )
        intent = firewall.infer_intent(v1, v2, chain="FORWARD")
        decisions = {(str(change["from"]), str(change["to"])) for change in intent["changes"]}
        self.assertEqual(decisions, {("accept", "drop"), ("drop", "reject")})

    def test_time_limit(self) -> None:
        v1, v2 = self.pair([], ["-p tcp --dport 443 -j ACCEPT", "-p udp --dport 53 -j REJECT"])
        with self.assertRaisesRegex(ValueError, "must be more than 0 seconds; got 0"):
            firewall.infer_intent(v1, v2, time_limit_s=0)
        with self.assertRaises(ValueError) as caught:
            firewall.infer_intent(v1, v2, time_limit_s=1e-9)
        self.assertEqual(
            str(caught.exception),
            "No intent was found in 1e-09 s, so none is written. Raise `--time-limit`, or compare versions that "
            "are closer.",
        )
        # The time is over after the first change: it is in the message
        described = firewall_changes._Inference._change_of

        def change_of(inference: Any, packet: Packet) -> firewall_changes.Change:
            change = described(inference, packet)
            inference.evo.deadline = 0.0
            return change

        with (
            mock.patch.object(firewall_changes._Inference, "_change_of", change_of),
            self.assertRaisesRegex(ValueError, r"No intent was found in 60 s.* Changes found so far: \(1\) protocol "),
        ):  # fmt: skip
            firewall.infer_intent(v1, v2, time_limit_s=60)
        self.assertEqual(len(firewall.infer_intent(v1, v2, time_limit_s=None)["changes"]), 2)

    def test_checker_without_answer(self) -> None:
        """A verification that the checker does not answer in time is reported as such, not as a request
        outside the fragment of the other checker."""
        v1, v2 = self.pair([], ["-p tcp --dport 443 -j ACCEPT"])
        real = symbolic.run_checker
        asked: list[bool] = []

        def late(request: dict[str, Any], timeout_s: float | None = None, **options: Any) -> dict[str, Any]:
            if request["kind"] == "firewall_intent":
                asked.append(request["stateful"])
                return symbolic._no_answer("no answer from the checker in 300 s")
            return real(request, timeout_s, **options)

        with mock.patch.object(symbolic, "run_checker", late):
            with self.assertRaisesRegex(ValueError, "could not be verified.*no answer from the checker in 300 s") as caught:
                firewall.infer_intent(v1, v2)
            self.assertNotIn("fragment", str(caught.exception))
            self.assertIn("LEAN_DIFF_PROOF_TIMEOUT", str(caught.exception))
            report = self.verify(v1, v2, {"changes": [WEB]})
        self.assertFalse(report.passed)
        self.assertEqual(report.unsupported, "no answer from the checker in 300 s")
        # The stateless checker is not asked after the stateful one gave no answer
        self.assertEqual(asked, [True, True])

    def test_decisions_that_depend_on_what_an_intent_cannot_test(self) -> None:
        # For one header, each version takes the three decisions: no list of decisions says anything
        with self.assertRaises(ValueError) as caught:
            self.infer(
                ["-m mark --mark 1 -j DROP", "-m mark --mark 3 -j REJECT", "-j ACCEPT"],
                ["-m mark --mark 1 -j ACCEPT", "-m mark --mark 3 -j DROP", "-j REJECT"],
            )
        message = str(caught.exception)
        self.assertIn("no description of the change was found for Packet(", message)
        self.assertRegex(message, r"V1 decides DROP, or REJECT by rule `-A INPUT -m mark --mark 3 -j REJECT` with "
                                  r"another mark, or ACCEPT by rule `[^`]*` with another mark; V2 decides ACCEPT, or")
        self.assertIn("The decisions depend on the mark, which an intent cannot test", message)

    def test_hidden_fields(self) -> None:
        packet = Packet(0x0A000001, 22, 6)
        self.assertEqual(firewall_changes._hidden_fields(packet, packet), [])
        bucket = ("limit --limit 5/min", 1)
        other = dataclasses.replace(packet, tcp_flags=0, mark=1, src_mac=1).with_tokens(bucket, 2)
        self.assertEqual(
            firewall_changes._hidden_fields(packet, other),
            ["number of tokens of `limit --limit 5/min`", "mark"],
        )
        # A bucket that a packet does not list is empty
        self.assertEqual(firewall_changes._hidden_fields(packet, packet.with_tokens(bucket, 0)), [])

    def test_no_change(self) -> None:
        intent = self.infer(["-p tcp -j ACCEPT", "-p udp -j DROP"], ["-p udp -j DROP", "-p tcp -j ACCEPT"])
        self.assertEqual((intent, intent.notes), ({}, []))

    def test_unsupported_module(self) -> None:
        with self.assertRaisesRegex(ValueError, "symbolic checker does not cover the input: .*rule 1"):
            self.infer([], ["-m time --timestart 08:00 -j ACCEPT"])

    def test_limit_on_changes(self) -> None:
        rules = [f"-s 10.0.0.{n} -p tcp --dport {n} -j ACCEPT" for n in range(1, 5)]
        self.assertEqual(len(self.changes([], rules, max_changes=4)), 4)
        with self.assertRaises(ValueError) as caught:
            self.infer([], rules, max_changes=3)
        message = str(caught.exception)
        self.assertIn("more than 3 changes", message)
        self.assertEqual(len(re.findall(r"\(\d\) from 10\.0\.0\.\d/32", message)), 4)
        with self.assertRaisesRegex(ValueError, "at least 1"):
            self.infer([], rules, max_changes=0)

    def test_other_chains(self) -> None:
        texts = [":INPUT DROP", ":FORWARD DROP", ":OUTPUT ACCEPT", "-A INPUT -i lo -j ACCEPT"]
        paths = [self.dir / "v1", self.dir / "v2"]
        for path, extra in zip(paths, ([], ["-A FORWARD -i lan -j ACCEPT"])):
            path.write_text("\n".join(["*filter", *texts, *extra, "COMMIT", ""]), encoding="utf-8")
        intent = firewall.infer_intent(*paths)
        self.assertEqual(intent, {})
        (note,) = intent.notes
        self.assertIn("chain FORWARD also change", note)
        intent = firewall.infer_intent(*paths, chain="FORWARD")
        expected = {"in_interface": "lan", "from": "drop", "to": "accept"}
        self.assertEqual(intent, {"chain": "FORWARD", "changes": [expected]})


# --- Random rulesets --------------------------------------------------------------------------

CONDITIONS = {
    "-s": ["10.0.0.0/31", "10.0.0.1", "10.0.0.2/31"],
    "-d": ["192.0.2.1"],
    "-p": ["tcp", "udp"],
    "-i": ["lan"],
    "-m state --state": ["NEW", "ESTABLISHED,RELATED", "NEW,ESTABLISHED"],
}
PORTS = ["80", "80:81", "443"]
UNIVERSE = [
    Packet(src, port, proto, dst_ip=dst, in_iface=iface, conn_state=state)
    for src, dst, (proto, port), iface, state in itertools.product(
        [(10 << 24) + n for n in range(4)] + [1],
        [0, (192 << 24) + (2 << 8) + 1],
        [(1, 0), *itertools.product((6, 17), (0, 80, 81, 443))],
        ["lan", "wan"],
        ["new", "established", "related", "invalid"],
    )
]


def random_rule(rng: random.Random) -> str:
    parts = []
    for option, values in CONDITIONS.items():
        if rng.random() < 0.35:
            # In iptables the negation comes before the option
            negation = "! " if option in ("-s", "-i") and rng.random() < 0.2 else ""
            parts.append(f"{negation}{option} {rng.choice(values)}")
            if option == "-p" and rng.random() < 0.7:
                parts.append(f"--dport {rng.choice(PORTS)}")
    return " ".join([*parts, "-j", rng.choice(["ACCEPT", "ACCEPT", "DROP", "REJECT"])])


class TestRandomRulesets(ChangesTestCase):
    def random_pair(self, rng: random.Random) -> tuple[Path, Path]:
        old = [random_rule(rng) for _ in range(rng.randint(0, 4))]
        new = list(old)
        for _ in range(rng.randint(1, 2)):
            action = rng.choice(["add", "remove", "move"])
            if action == "add" or not new:
                new.insert(rng.randint(0, len(new)), random_rule(rng))
            else:
                rule = new.pop(rng.randrange(len(new)))
                if action == "move":
                    new.insert(rng.randint(0, len(new)), rule)
        return self.pair(old, new)

    def test_against_enumeration(self) -> None:
        rng = random.Random(25)
        sizes = []
        for number in range(60):
            v1, v2 = self.random_pair(rng)
            with self.subTest(number=number, v1=v1.read_text(encoding="utf-8"), v2=v2.read_text(encoding="utf-8")):
                intent = firewall.infer_intent(v1, v2)
                old, new = (firewall.parse_iptables(path) for path in (v1, v2))
                decisions = [(old.evaluate(p)[0], new.evaluate(p)[0]) for p in UNIVERSE]
                if not intent:
                    self.assertTrue(all(before == after for before, after in decisions))
                    continue
                self.assertTrue(self.verify(v1, v2, intent).passed)
                changes = firewall_changes.parse_intent(dict(intent)).changes
                self.assertFalse(any(change.partial for change in changes))
                sizes.append(len(changes))
                regions = [change.region() for change in changes]
                used = set()
                for packet, (before, after) in zip(UNIVERSE, decisions):
                    inside = [i for i, region in enumerate(regions) if symbolic.is_packet_in_region(region, packet)]
                    self.assertEqual(bool(inside), before != after, packet)
                    for index in inside:
                        self.assertEqual((before, after), (changes[index].before, changes[index].after), packet)
                    used |= {*inside}
                self.assertEqual(used, {*range(len(changes))})
                if len(changes) > 1:
                    # Each change is necessary
                    rest = {**intent, "changes": intent["changes"][1:]}
                    self.assertFalse(self.verify(v1, v2, rest).passed)
        self.assertGreater(len(sizes), 20)
        self.assertGreater(max(sizes), 1)


class TestStateChanges(ChangesTestCase):
    """The inference describes the changes of the persistent state that keep the decisions."""

    COUNTER = "-p udp -m recent --set --name SCAN"

    def test_state_change_only(self) -> None:
        v1, v2 = self.pair([self.COUNTER], [])
        intent = firewall.infer_intent(v1, v2)
        self.assertEqual(dict(intent), {})
        (note,) = (note for note in intent.notes if "persistent state" in note)
        self.assertIn("DROP in V1 and V2, and it no longer updates `recent` list `recent --name SCAN`", note)

    def test_set_change_only(self) -> None:
        v1, v2 = self.pair(["-p udp -j SET --add-set scanners src"], [])
        intent = firewall.infer_intent(v1, v2)
        self.assertEqual(dict(intent), {})
        (note,) = (note for note in intent.notes if "persistent state" in note)
        self.assertIn("DROP in V1 and V2, and it no longer updates ip set `scanners`", note)

    def test_state_change_outside_the_changes(self) -> None:
        v1, v2 = self.pair([self.COUNTER], ["-p tcp --dport 443 -j ACCEPT"])
        with self.assertRaisesRegex(ValueError, "no longer updates `recent` list `recent --name SCAN`"):
            firewall.infer_intent(v1, v2)

    def test_state_change_in_the_changes(self) -> None:
        intent = self.infer(["-p tcp --dport 443 -m recent --set --name WEB"], ["-p tcp --dport 443 -j ACCEPT"])
        self.assertEqual(intent["state_changes"], "allowed")
        self.assertIn("\nstate_changes: allowed\n", intent.body)
        self.assertEqual([(c["proto"], c["dst_port"]) for c in intent["changes"]], [("tcp", 443)])


class TestCorpus(ChangesTestCase):
    def test_input(self) -> None:
        v1, v2 = map(corpus_file, CORPUS_PAIR)
        intent = firewall.infer_intent(v1, v2)
        # The rule after which UDP 1194 is accepted still refuses the sources of a recent port scan
        self.assertEqual(intent["changes"], [{
            "proto": "udp", "dst_port": 1194, "state": ["new"], "from": "reject", "to": "accept", "partial": True,
            "except": [{"in_interface": "eth0"}, {"in_interface": "lo"}],
        }])  # fmt: skip
        self.assertIn("dst_port: 1194  # openvpn", intent.body)
        self.assertIn("V2 by rule `-A UDP -p udp -m recent --update", intent.body)
        self.assertTrue(any("--chain FORWARD" in note for note in intent.notes))
        self.assertTrue(any("any source" in note for note in intent.notes))
        # The accepted packets no longer reach the rule that records the sources of a port scan
        self.assertEqual(intent["state_changes"], "allowed")
        (note,) = (note for note in intent.notes if "persistent state" in note)
        self.assertIn("V1=REJECT, V2=ACCEPT, and it no longer updates `recent` list `recent --name UDP-PORTSCAN`", note)

    def test_forward(self) -> None:
        v1, v2 = map(corpus_file, CORPUS_PAIR)
        intent = firewall.infer_intent(v1, v2, chain="FORWARD")
        (moved,) = [c for c in intent["changes"] if c.get("state") == ["established", "related"]]
        blocked = moved["destination_cidr"]
        # One of the CIDRs holds two of the 52 addresses
        self.assertEqual(sum(2 ** (32 - int(cidr.partition("/")[2])) for cidr in blocked), 52)
        self.assertEqual((moved["from"], moved["to"]), ("reject", "accept"))
        warning = next(note for note in intent.notes if "is still in V2" in note)
        self.assertIn(f"change {intent['changes'].index(moved) + 1}: ", warning)
        self.assertIn("# V2: `-A FORWARD -m conntrack --ctstate RELATED,ESTABLISHED -j ACCEPT`", intent.body)

        (closing,) = (c for c in intent["changes"] if c["to"] == "reject")
        self.assertEqual((closing["in_interface"], closing["from"]), ("eth0", "accept"))
        self.assertIn("new", closing["state"])
        services = [e["dst_port"] for e in closing["except"] if {*e} == {"proto", "dst_port"}]
        self.assertEqual(services, [[80, 443]])
        self.assertIn(blocked, [e.get("destination_cidr") for e in closing["except"]])
        self.assertNotIn("state_changes", intent)
        self.assertEqual(len(intent["changes"]), 4)


class TestCommand(ChangesTestCase):
    def run_cli(self, *args: str | Path) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with (
            contextlib.redirect_stdout(out), contextlib.redirect_stderr(err),
        ):  # fmt: skip
            code = cli.main([*map(str, args)])
        return code, out.getvalue(), err.getvalue()

    def test_infer(self) -> None:
        code, out, err = self.run_cli("infer", "firewall", V1, GOOD)
        self.assertEqual(code, 0, err)
        self.assertEqual(yaml.safe_load(out)["changes"][0]["source_cidr"], "10.20.0.0/16")
        self.assertTrue(out.startswith(f"# Inferred from {V1.name} and {GOOD.name}. This file must be reviewed:"))
        self.assertIn("CERTIFIED", err)
        self.assertEqual(self.run_cli("infer", "firewall", V1, GOOD, "--no-check")[1:], (out, ""))

    def test_inferred_file_is_accepted_by_verify(self) -> None:
        path = self.dir / "intent.yaml"
        code, out, err = self.run_cli("infer", "firewall", V1, GOOD, "-o", path)
        self.assertEqual((code, err), (0, ""), out)
        code, out, _ = self.run_cli("verify", "firewall", V1, GOOD, path)
        self.assertEqual(code, 0)
        self.assertIn("Engine: compiled", out)
        code, out, _ = self.run_cli("verify", "firewall", V1, GOOD, path, "--engine", "compiled")
        self.assertEqual((code, "Engine: compiled" in out), (0, True))
        code, out, _ = self.run_cli("verify", "firewall", V1, GOOD, path, "--engine", "kernel")
        self.assertEqual(code, 0)
        self.assertIn("Engine: kernel (decided by the verified checker, evaluated by the Lean kernel", out)
        lean = self.dir / "x.lean"
        code, out, _ = self.run_cli("verify", "firewall", V1, GOOD, path, "--keep-lean", lean)
        self.assertEqual(code, 0)
        self.assertIn("PROVED (Lean 4 kernel certified)", out)
        self.assertIn("theorem request_certified : Holds req := run_sound_of checker_answer", lean.read_text())
        code, out, _ = self.run_cli("verify", "firewall", V1, EXAMPLES / "rules_v2_leak.iptables", path)
        self.assertEqual(code, 1)

    def test_no_change(self) -> None:
        path = self.dir / "intent.yaml"
        code, out, _ = self.run_cli("infer", "firewall", V1, V1, "-o", path)
        self.assertEqual((code, path.exists()), (0, False))
        self.assertIn("No changed decision between", out)

    def test_chain_and_limit(self) -> None:
        v1 = self.rules("v1", chain="FORWARD")
        v2 = self.rules("v2", "FORWARD -i lan -j ACCEPT", "FORWARD -o wan -p udp -j REJECT", chain="FORWARD")
        code, out, err = self.run_cli("infer", "firewall", v1, v2, "--chain", "FORWARD")
        self.assertEqual((code, len(yaml.safe_load(out)["changes"])), (0, 2), err)
        code, out, err = self.run_cli("infer", "firewall", v1, v2, "--chain", "FORWARD", "--max-changes", "1")
        self.assertEqual((code, out), (2, ""))
        self.assertIn("more than 1 changes", err)
        code, out, err = self.run_cli("infer", "firewall", v1, v2, "--chain", "FORWARD", "--time-limit", "1e-9")
        self.assertEqual((code, out), (2, ""))
        self.assertIn("No intent was found in 1e-09 s", err)
        with self.assertRaises(SystemExit):
            self.run_cli("infer", "nginx", v1, v2, "--time-limit", "5")
        code, out, _ = self.run_cli("extract", "firewall", v2, "--chain", "FORWARD")
        self.assertEqual((code, yaml.safe_load(out)["chain"]), (0, "FORWARD"))
        with self.assertRaises(SystemExit):
            self.run_cli("infer", "python_api", v1, v2, "--chain", "FORWARD")


if __name__ == "__main__":
    unittest.main()

"""iptables matches and targets: parsing, agreement of the Python and Lean evaluators, evolutions."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from corpus import corpus_file

from lean_diff_proof.frontends import firewall
from lean_diff_proof.frontends.firewall import Condition, FwRule, Packet, UnsupportedFirewallRuleError
from lean_diff_proof.runner import VerificationReport, run_lean_verification

INTENT = """\
delta:
  source_cidr: '10.20.0.0/16'
  dst_port: 443
  proto: tcp
  expected_action: accept
"""
NEW_RULE = "-A INPUT -s 10.20.0.0/16 -p tcp -m tcp --dport 443 -j ACCEPT"
LIMIT = "-m limit --limit 5/min"
TCP, UDP, ICMP = 6, 17, 1


def ports(*ranges: tuple[int, int]) -> tuple[tuple[tuple[int, int], ...]]:
    return (ranges,)


def ip(a: int, b: int, c: int, d: int) -> int:
    return a << 24 | b << 16 | c << 8 | d


class ModelTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)

    def write(self, text: str, name: str = "rules.ipt") -> Path:
        path = self.tmp / name
        path.write_text(text, encoding="utf-8")
        return path

    def parse(self, *rules: str, policy: str = "DROP", allow_skip: bool = False) -> firewall.FirewallIR:
        text = "\n".join([f"-P INPUT {policy}", *rules]) + "\n"
        return firewall.parse_iptables(self.write(text), allow_skip=allow_skip)

    def conditions(self, options: str) -> list[Condition]:
        (rule,) = self.parse(f"-A INPUT {options} -j ACCEPT").rules
        return list(rule.conditions)

    def assert_parsed(self, options: str, *expected: Condition) -> None:
        with self.subTest(options=options):
            self.assertEqual(self.conditions(options), list(expected))

    def assert_rejected(self, rule: str, reason: str) -> None:
        with self.subTest(rule=rule):
            with self.assertRaisesRegex(UnsupportedFirewallRuleError, reason):
                self.parse(rule)
            self.assertEqual(len(self.parse(rule, allow_skip=True).skipped_rules), 1)


class TestExactMatches(ModelTestCase):
    def test_interfaces(self) -> None:
        self.assert_parsed("-i eth0", Condition("in_iface", ("eth0", False)))
        self.assert_parsed("-i ppp+", Condition("in_iface", ("ppp", True)))
        self.assert_parsed("-o eth1", Condition("out_iface", ("eth1", False)))
        for options in ("! -i lo", "-i ! lo", "! --in-interface lo"):
            self.assert_parsed(options, Condition("in_iface", ("lo", False), negated=True))
        self.assert_parsed("! -o br-+", Condition("out_iface", ("br-", True), negated=True))
        self.assert_rejected("-A INPUT -i a-name-that-is-too-long -j DROP", "interface")

    def test_addresses(self) -> None:
        ten = (ip(10, 0, 0, 0), ip(10, 255, 255, 255))
        for options in ("-d 10.0.0.0/8", "--dst 10.0.0.0/255.0.0.0", "--destination=10.0.0.0/8"):
            self.assert_parsed(options, Condition("dst", ten))
        for options in ("! -s 10.0.0.0/8", "-s ! 10.0.0.0/8", "! --source 10.0.0.0/8"):
            self.assert_parsed(options, Condition("src", ten, negated=True))
        self.assert_rejected("-A INPUT -s 2001:db8::/32 -j DROP", "IPv6 address 2001:db8::/32: only IPv4")
        # iptables reads this as a non-contiguous mask, not as a /24
        self.assert_rejected("-A INPUT -s 10.0.0.0/0.0.0.255 -j DROP", "0.0.0.255")

    def test_iprange(self) -> None:
        span = (ip(10, 0, 0, 5), ip(10, 0, 0, 9))
        self.assert_parsed("-m iprange --src-range 10.0.0.5-10.0.0.9", Condition("src", span))
        self.assert_parsed("-m iprange ! --dst-range 10.0.0.5-10.0.0.9", Condition("dst", span, negated=True))
        # iptables only warns about a reversed range: it never matches, so its negation always does
        never = Condition("attr_in", ("length", ()))
        self.assert_parsed("-m iprange --src-range 10.0.0.9-10.0.0.5", never)
        self.assert_parsed("-m iprange ! --src-range 10.0.0.9-10.0.0.5", Condition("attr_in", ("length", ()), True))

    def test_protocols(self) -> None:
        for text, number in (
            ("tcp", 6), ("UDP", 17), ("icmp", 1), ("gre", 47), ("esp", 50), ("ah", 51), ("2", 2), ("ipv6", 41),
            ("ipv6-icmp", 58), ("icmpv6", 58), ("ipencap", 4), ("ipip", 94), ("mobility-header", 135), ("255", 255),
        ):  # fmt: skip
            self.assert_parsed(f"-p {text}", Condition("proto", (number,)))
        self.assert_parsed("! -p sctp", Condition("proto", (132,), negated=True))
        for text in ("all", "ip", "0"):
            self.assert_parsed(f"-p {text}")
        self.assert_rejected("-A INPUT -p 300 -j DROP", "protocol 300")
        self.assert_rejected("-A INPUT -p example -j DROP", "protocol example")

    def test_ports(self) -> None:
        tcp, udp = Condition("proto", (TCP,)), Condition("proto", (UDP,))
        self.assert_parsed("-p udp -m udp --sport 53", udp, Condition("sport", ports((53, 53))))
        self.assert_parsed("-p tcp --dport 8000:8010", tcp, Condition("dport", ports((8000, 8010))))
        self.assert_parsed("-p tcp --dport :1023", tcp, Condition("dport", ports((0, 1023))))
        self.assert_parsed("-p tcp --dport 1024:", tcp, Condition("dport", ports((1024, 65535))))
        for options in ("-p tcp ! --dport 22", "-p tcp --dport ! 22"):
            self.assert_parsed(options, tcp, Condition("dport", ports((22, 22)), negated=True))
        # iptables keeps a reversed range, which never matches (so its negation always does)
        self.assert_parsed("-p tcp --dport 90:80", tcp, Condition("dport", ports()))
        self.assert_parsed("-p tcp ! --dport 90:80", tcp, Condition("dport", ports(), negated=True))
        for rule in ("--dport 80", "-p icmp --dport 80", "! -p tcp --dport 80", "-p udp -m tcp --dport 80"):
            self.assert_rejected(f"-A INPUT {rule} -j DROP", "needs `-p`")

    def test_multiport(self) -> None:
        tcp = Condition("proto", (TCP,))
        ranges = ports((22, 22), (80, 90), (443, 443))
        for option in ("--dports", "--destination-ports", "--dport"):
            self.assert_parsed(f"-p tcp -m multiport {option} 22,80:90,443", tcp, Condition("dport", ranges))
        self.assert_parsed("-p tcp -m multiport ! --sports 22,80:90,443", tcp, Condition("sport", ranges, negated=True))
        self.assert_parsed("-p tcp -m multiport --ports 22,80:90,443", tcp, Condition("ports", ranges))
        self.assert_parsed(
            "-p tcp -m multiport --dports 22,80:90,443 -m multiport --dports 22",
            tcp, Condition("dport", ranges), Condition("dport", ports((22, 22))),
        )  # fmt: skip
        self.assert_rejected("-A INPUT -p tcp -m tcp --dport 22,80 -j DROP", "22,80")
        self.assert_rejected("-A INPUT -p tcp -m multiport -j DROP", "without options")

    def test_states(self) -> None:
        self.assert_parsed(
            "-m state --state INVALID,NEW,UNTRACKED", Condition("state", (("new", "invalid", "untracked"),))
        )
        for options in ("! --ctstate ESTABLISHED", "--ctstate ! ESTABLISHED"):
            self.assert_parsed(f"-m conntrack {options}", Condition("state", (("established",),), negated=True))
        self.assert_rejected("-A INPUT -m state --state OPEN -j DROP", "OPEN")
        self.assert_rejected("-A INPUT -m state -j DROP", "without options")

    def test_tcp_flags(self) -> None:
        tcp = Condition("proto", (TCP,))
        self.assert_parsed("-p tcp --syn", tcp, Condition("tcp_flags", (0b010111, 0b000010)))
        for options in ("! --syn", "! --tcp-flags FIN,SYN,RST,ACK SYN", "--tcp-flags ! FIN,SYN,RST,ACK SYN"):
            self.assert_parsed(f"-p tcp {options}", tcp, Condition("tcp_flags", (0b010111, 0b000010), negated=True))
        self.assert_parsed("-p tcp -m tcp --tcp-flags ALL NONE", tcp, Condition("tcp_flags", (63, 0)))
        self.assert_rejected("-A INPUT --syn -j DROP", "needs `-p`")
        self.assert_rejected("-A INPUT -p tcp --tcp-flags ALL ECE -j DROP", "ECE")

    def test_icmp_types(self) -> None:
        icmp = Condition("proto", (ICMP,))
        for text, args in (("8", (8, None)), ("3/4", (3, 4)), ("echo-request", (8, None)), ("host-unreachable", (3, 1))):
            self.assert_parsed(f"-p icmp -m icmp --icmp-type {text}", icmp, Condition("icmp", args))
        self.assert_parsed("-p icmp ! --icmp-type 8", icmp, Condition("icmp", (8, None), negated=True))
        self.assert_parsed("-p icmp --icmp-type any", icmp)
        self.assert_parsed("-p icmp ! --icmp-type any", icmp, Condition("attr_in", ("length", ())))
        self.assert_rejected("-A INPUT -p icmp --icmp-type 8/x -j DROP", "8/x")

    def test_source_mac(self) -> None:
        address = Condition("src_mac", (0x0200000000FF,))
        self.assert_parsed("-m mac --mac-source 02:00:00:00:00:FF", address)
        # A packet without an Ethernet header does not match the negated form either
        (rule,) = self.parse("-A INPUT -m mac ! --mac-source 02:00:00:00:00:FF -j DROP").rules
        base = Packet(0, 0, TCP)
        macs = (None, 0x0200000000FF, 1)
        self.assertEqual([rule.matches(firewall.replace(base, src_mac=m)) for m in macs], [False, False, True])

    def test_comment_counters_and_family_are_ignored(self) -> None:
        self.assert_parsed('-4 -p tcp -m comment --comment "a --dport 80 ! rule" -c 10 200', Condition("proto", (TCP,)))
        self.assert_parsed('-m comment --comment "--syn"')

    def test_order_of_options_does_not_matter(self) -> None:
        a, b = "-s 10.0.0.1 -p tcp --dport 22 -i eth0", "-i eth0 -p tcp --dport 22 -s 10.0.0.1"
        self.assertEqual(self.conditions(a), self.conditions(b))


class TestOpaqueMatches(ModelTestCase):
    def opaque(self, *rules: str) -> list[tuple[str, int]]:
        return [c.args for r in self.parse(*rules).rules for c in r.conditions if c.kind == "opaque"]

    def test_one_condition_per_module(self) -> None:
        for options, text in (
            ("-m time", "time"),
            ("-m set --match-set allowed src,dst --packets-gt 5", "set --match-set allowed src,dst --packets-gt 5"),
            ("-m statistic --mode random --probability=0.5", "statistic --mode random --probability 0.5"),
            ("-m policy --dir in --pol ipsec --proto esp", "policy --dir in --pol ipsec --proto esp"),
            ("-m example ! --some-option 1 2", "example ! --some-option 1 2"),
            ("-p tcp --tcp-option 8", "tcp --tcp-option 8"),
        ):
            with self.subTest(options=options):
                self.assertEqual(self.opaque(f"-A INPUT {options} -j ACCEPT"), [(text, 1)])

    def test_modeled_options_stay_modeled(self) -> None:
        policy = Condition("opaque", ("policy --dir in --pol none", 1))
        tcp, ssh = Condition("proto", (TCP,)), Condition("dport", ports((22, 22)))
        self.assert_parsed("-p tcp -m policy --dir in --pol none --dport 22", tcp, ssh, policy)
        self.assert_parsed("! -f", Condition("opaque", ("-f", 1), negated=True))

    def test_quoted_text_is_not_an_option(self) -> None:
        self.assert_parsed(
            '-p tcp -m string --string "--syn" --algo bm',
            Condition("proto", (TCP,)), Condition("opaque", ("string --string --syn --algo bm", 1)),
        )  # fmt: skip

    def test_modules_that_need_options(self) -> None:
        self.assert_rejected("-A INPUT -m recent -j DROP", "recent` without options")
        self.assert_rejected("-A INPUT -p tcp -m recent --dport 22 -j DROP", "recent` without options")

    def test_unknown_options(self) -> None:
        self.assert_rejected("-A INPUT --limit 5/min -j DROP", "unmodeled flag `--limit`")
        self.assert_rejected("-A INPUT -j DROP --queue-num 0", "unmodeled flag `--queue-num`")
        self.assert_rejected("-A INPUT stray -j DROP", "unexpected argument `stray`")

    def test_occurrences(self) -> None:
        # Two `statistic` matches have separate counters; two `policy` matches read the same thing
        for match, numbers in (("-m statistic --mode nth --every 3", [1, 2]), ("-m policy --dir in --pol none", [1, 1])):
            self.assertEqual([n for _, n in self.opaque(*[f"-A INPUT {match} -j ACCEPT"] * 2)], numbers)

    def test_table_in_the_specification(self) -> None:
        path = self.write(f"-P INPUT DROP\n-A INPUT {LIMIT} -j LOG\n-A INPUT -m policy --dir in --pol none -j ACCEPT\n")
        spec = firewall.extract_human_spec(path)
        self.assertEqual(spec["environment"], {0: "limit --limit 5/min"})
        self.assertEqual(spec["opaque_matches"], {1: "policy --dir in --pol none"})
        self.assertEqual(spec["rules"][0]["limit"], "limit --limit 5/min")
        self.assertEqual(spec["rules"][1]["opaque"], ["policy --dir in --pol none"])
        self.assertEqual((spec["rules"][0]["action"], spec["rules"][0]["verdict"]), ("LOG", "none"))

    def test_marks_changed_then_read(self) -> None:
        set_mark, read_mark = "-A INPUT -i eth0 -j MARK --set-mark 1", "-A INPUT -m mark --mark 1 -j ACCEPT"
        ir = self.parse(set_mark, read_mark)
        self.assertEqual([ir.eval_packet(0, 80, TCP, in_iface=name) for name in ("eth0", "eth1")], ["accept", "drop"])
        self.assertEqual(self.parse(read_mark, set_mark).eval_packet(0, 80, TCP), "drop")
        restore, read_connmark = "-A INPUT -j CONNMARK --restore-mark", "-A INPUT -m connmark --mark 1 -j ACCEPT"
        self.assertEqual(self.parse(restore, read_mark).eval_packet(0, 80, TCP, connmark=1), "accept")
        self.assertEqual(self.parse(restore, read_connmark).eval_packet(0, 80, TCP, mark=1), "drop")

    def test_set_matches_and_targets(self) -> None:
        seen = ("ip set seen", 1)
        self.assert_parsed("-m set --match-set seen src,dst", Condition("in_set", (seen, (True, False))))
        self.assert_parsed("-m set ! --match-set seen dst", Condition("in_set", (seen, (False,)), negated=True))
        (rule,) = self.parse("-A INPUT -j SET --del-set seen src,src --exist").rules
        self.assertEqual(rule.effect, ("set_member", seen, (True, True), False))
        self.assert_rejected("-A INPUT -j SET --map-set seen src", "--map-set")

    def test_set_match_reads_what_a_set_target_wrote(self) -> None:
        seen = ("ip set seen", 1)
        reader, writer = "-A INPUT -m set --match-set seen src -j {}", "-A INPUT -j SET --{}-set seen src"
        for operation, decisions in (("add", ("accept", "drop")), ("del", ("accept", "accept"))):
            ir = self.parse(reader.format("ACCEPT"), writer.format(operation), reader.format("DROP"), policy="ACCEPT")
            with self.subTest(operation=operation):
                members = (frozenset({(seen, (7,))}), frozenset())
                self.assertEqual(tuple(ir.eval_packet(7, 80, TCP, ip_sets=m) for m in members), decisions)
        # The element of a packet holds the addresses and ports that the flags name, in that order
        p = firewall.Packet(7, 80, 6, dst_ip=9, src_port=1000, set_ports=((seen, (False, True)),))
        self.assertEqual((p.set_key(seen, (True, False)), p.set_key(seen, (False,))), ((7, 6 * 65536 + 80), (9, 6 * 65536 + 80)))

    def test_recent_lists_changed_then_read(self) -> None:
        def recent(options: str) -> str:
            return f"-A INPUT -m recent {options} -j RETURN"

        check_a, accept = "-A INPUT -m recent --rcheck --name A -j ACCEPT", "-A INPUT -j ACCEPT"
        for writer in ("--set --name A", "--update --seconds 60 --name A", "--set"):
            with self.subTest(writer=writer):
                before = self.parse(check_a, recent(writer), accept)
                self.assertEqual(before.eval_packet(0, 80, TCP), "drop" if "--set" in writer else "accept")
        # The address is recorded by a rule without a target, then found
        self.assertEqual(self.parse("-A INPUT -m recent --set --name A", check_a).eval_packet(0, 80, TCP), "accept")
        self.assertEqual(self.parse("-A INPUT -m recent --set --name B", check_a).eval_packet(0, 80, TCP), "drop")


class TestTargets(ModelTestCase):
    def test_targets_without_verdict(self) -> None:
        for target in (
            'LOG --log-prefix "denied: " --log-level 7 --log-uid', "NFLOG --nflog-group 2", "ULOG", "TRACE",
            "MARK --set-xmark 0x1/0xffffffff", "CONNMARK --save-mark", "TCPMSS --clamp-mss-to-pmtu", "AUDIT --type drop",
            "CLASSIFY --set-class 1:2", "SET --add-set seen src --exist", "NOTRACK", "CT --notrack",
        ):  # fmt: skip
            with self.subTest(target=target):
                (rule,) = self.parse(f"-A INPUT -j {target}").rules
                self.assertEqual((rule.conditions, rule.action, rule.target), ((), "continue", target.split()[0]))

    def test_terminal_targets(self) -> None:
        rules = self.parse(
            "-A INPUT -j RETURN", "-A INPUT -j REJECT --reject-with tcp-reset", "-A INPUT -j DROP", "-A INPUT -j ACCEPT"
        ).rules
        self.assertEqual([r.action for r in rules], ["return", "reject", "drop", "accept"])

    def test_unsupported_targets(self) -> None:
        for target, reason in (
            ("QUEUE", "user-space"),
            ("NFQUEUE --queue-num 0", "user-space"),
            ("DNAT --to-destination 192.0.2.1", "not valid in the filter table"),
            ("custom", "custom jump custom"),
        ):
            self.assert_rejected(f"-A INPUT -j {target}", reason)
        self.assert_rejected("-A INPUT -g custom", "goto")


class TestLeanAgreement(ModelTestCase):
    """The Python evaluator and `evalChain` give the same decision, checked by the Lean kernel."""

    BASE = Packet(ip(192, 0, 2, 7), 443, TCP)
    CASES: tuple[tuple[str, dict[str, object], str], ...] = (
        # (rules separated by `;`, fields of the packet, decision with policy DROP)
        ("-i eth0 -j ACCEPT", {"in_iface": "eth0"}, "accept"),
        ("-i eth0 -j ACCEPT", {"in_iface": "eth01"}, "drop"),
        ("-i eth+ -j ACCEPT", {"in_iface": "eth01"}, "accept"),
        ("-i eth+ -j ACCEPT", {"in_iface": "et"}, "drop"),
        ("! -i lo -j ACCEPT", {"in_iface": "eth0"}, "accept"),
        ("! -i lo -j ACCEPT", {"in_iface": "lo"}, "drop"),
        ("-o eth0 -j ACCEPT", {}, "drop"),
        ("! -d 127.0.0.0/8 -j ACCEPT", {"dst_ip": ip(127, 0, 0, 1)}, "drop"),
        ("! -d 127.0.0.0/8 -j ACCEPT", {"dst_ip": ip(128, 0, 0, 0)}, "accept"),
        ("-p tcp -m multiport --dports 22,400:443 -j ACCEPT", {}, "accept"),
        ("-p tcp -m multiport --dports 22,400:443 -j ACCEPT", {"dst_port": 444}, "drop"),
        ("-p tcp -m multiport ! --dports 22,400:443 -j ACCEPT", {"dst_port": 444}, "accept"),
        ("-p tcp -m multiport --ports 53 -j ACCEPT", {"src_port": 53}, "accept"),
        ("-p tcp -m multiport ! --ports 53 -j ACCEPT", {"src_port": 53}, "drop"),
        ("-p tcp --sport 1024: -j ACCEPT", {"src_port": 1023}, "drop"),
        ("-p udp --dport 443 -j ACCEPT", {}, "drop"),
        ("! -p udp -j ACCEPT", {}, "accept"),
        ("-m state --state RELATED,ESTABLISHED -j ACCEPT", {"conn_state": "related"}, "accept"),
        ("-m state --state RELATED,ESTABLISHED -j ACCEPT", {"conn_state": "invalid"}, "drop"),
        ("-m state ! --state NEW,INVALID -j ACCEPT", {"conn_state": "untracked"}, "accept"),
        ("-p tcp --syn -j ACCEPT", {"tcp_flags": 2 | 8 | 32}, "accept"),
        ("-p tcp --syn -j ACCEPT", {"tcp_flags": 2 | 16}, "drop"),
        ("-p tcp ! --syn -j ACCEPT", {"tcp_flags": 2 | 16}, "accept"),
        ("-p icmp --icmp-type 3/4 -j ACCEPT", {"proto": ICMP, "icmp_type": 3, "icmp_code": 4}, "accept"),
        ("-p icmp --icmp-type 3/4 -j ACCEPT", {"proto": ICMP, "icmp_type": 3, "icmp_code": 1}, "drop"),
        ("-p icmp --icmp-type 3 -j ACCEPT", {"proto": ICMP, "icmp_type": 3, "icmp_code": 1}, "accept"),
        ("-m mac ! --mac-source 02:00:00:00:00:01 -j ACCEPT", {}, "drop"),
        ("-m mac ! --mac-source 02:00:00:00:00:01 -j ACCEPT", {"src_mac": 5}, "accept"),
        ("-m mac --mac-source 02:00:00:00:00:01 -j ACCEPT", {"src_mac": 0x020000000001}, "accept"),
        ("-j LOG; -p tcp -j REJECT; -j ACCEPT", {}, "reject"),
        ("-j LOG", {}, "drop"),
        ("-p udp -j RETURN; -j ACCEPT", {}, "accept"),
        ("-p tcp -j RETURN; -j ACCEPT", {}, "drop"),
        (f"{LIMIT} -j ACCEPT; -j REJECT", {}, "reject"),
        (f"{LIMIT} -j ACCEPT; -j REJECT", {"tokens": ((("limit --limit 5/min", 1), 1),)}, "accept"),
        (f"{LIMIT} -j LOG; {LIMIT} -j ACCEPT", {"tokens": ((("limit --limit 5/min", 1), 2),)}, "drop"),
        ("-m time -j ACCEPT", {"true_opaque": frozenset({(("time", 1), ())})}, "accept"),
        ("-m time -j LOG; -m time -j ACCEPT", {"true_opaque": frozenset({(("time", 1), ())})}, "drop"),
    )

    def test_decisions(self) -> None:
        source = ["import DiffProve.Network", "open DiffProve.Network"]
        obligations = []
        for index, (rules, fields, decision) in enumerate(self.CASES):
            ir = self.parse(*(f"-A INPUT {rule.strip()}" for rule in rules.split(";")))
            packet = firewall.replace(self.BASE, **fields)
            with self.subTest(rules=rules, fields=fields):
                self.assertEqual(ir.evaluate(packet)[0], decision)
            table = firewall.environment_table(ir)
            source += [
                firewall._emit_rule_list(f"rules{index}", ir.rules, table),
                f"theorem case{index} : evalChain rules{index} Action.drop",
                f"    {firewall._packet_to_lean(packet, table)} = Action.{decision} := by",
                "  decide +kernel",
            ]
            obligations.append((f"case{index}", "Agreement", rules))
        report = run_lean_verification("firewall", "\n".join(source) + "\n", obligations)
        self.assertTrue(report.passed, report.raw_output)


class EvolutionTestCase(ModelTestCase):
    """V1 is `before` + `after`, V2 is `before` + `added` + `after`, unless the test says otherwise."""

    def files(self, v1: list[str], v2: list[str], intent: str = INTENT, policy: str = "DROP") -> tuple[Path, Path, Path]:
        head = [f"-P INPUT {policy}"]
        return (
            self.write("\n".join(head + v1) + "\n", "v1.ipt"),
            self.write("\n".join(head + v2) + "\n", "v2.ipt"),
            self.write(intent, "intent.yaml"),
        )

    def verify(self, *files: Path, **options: object) -> VerificationReport:
        source, obligations = firewall.generate_lean_proof(*files, **options)
        self.source = source
        return run_lean_verification("firewall", source, obligations, timeout_s=120)

    def assert_proved(self, *files: Path, **options: object) -> None:
        report = self.verify(*files, **options)
        self.assertTrue(report.passed, report.raw_output)

    def assert_fails(self, files: tuple[Path, Path, Path], *names: str) -> dict[str, str]:
        """Exactly the obligations `names` fail, and each has a counterexample, which is returned."""
        report = self.verify(*files)
        failed = {o.name for o in report.obligations if not o.passed}
        self.assertEqual(failed, {f"firewall_{name}" for name in names}, report.raw_output)
        cex = firewall.find_counterexamples(*files, failed)
        self.assertEqual(set(cex), failed)
        return cex


class TestEvolutions(EvolutionTestCase):
    def test_shared_limit_rule(self) -> None:
        for target in ("LOG", "ACCEPT"):
            with self.subTest(target=target):
                limit = f"-A INPUT {LIMIT} -j {target}"
                self.assert_proved(*self.files([limit, "-A INPUT -j DROP"], [limit, NEW_RULE, "-A INPUT -j DROP"]))
                self.assertIn("--   0: limit --limit 5/min", self.source)

    def test_changed_target_of_a_limit_rule(self) -> None:
        v1 = [f"-A INPUT {LIMIT} -j LOG", "-A INPUT -j DROP"]
        v2 = [f"-A INPUT {LIMIT} -j ACCEPT", NEW_RULE, "-A INPUT -j DROP"]
        cex = self.assert_fails(self.files(v1, v2), "non_regression")
        self.assertIn("`limit --limit 5/min` has 1 token", cex["firewall_non_regression"])

    def test_repeated_limit_is_not_redundant(self) -> None:
        # The second rule has its own counter, so it accepts packets that the first one does not
        limit = f"-A INPUT {LIMIT} -j ACCEPT"
        self.assert_fails(self.files([limit], [limit, limit, NEW_RULE]), "non_regression")

    def test_limit_ahead_of_the_change_keeps_its_bucket(self) -> None:
        limit = f"-A INPUT {LIMIT} -j DROP"
        v1 = ["-A INPUT -p udp -j ACCEPT", limit, "-A INPUT -j ACCEPT"]
        intent = INTENT.replace("accept", "drop")
        rule = NEW_RULE.replace("ACCEPT", "DROP")
        self.assert_proved(*self.files(v1, [v1[0], rule, *v1[1:]], intent))

    def test_rule_ahead_may_break_safety(self) -> None:
        for match, reason in (
            (LIMIT, "`limit --limit 5/min` has 1 token"),
            ("-m policy --dir in --pol none", "`policy --dir in --pol none` holds"),
        ):
            with self.subTest(match=match):
                rule = f"-A INPUT {match} -j DROP"
                cex = self.assert_fails(self.files([rule], [rule, NEW_RULE]), "delta_safety")
                self.assertIn(reason, cex["firewall_delta_safety"])

    def test_witness_satisfies_the_new_rule(self) -> None:
        narrow = NEW_RULE.replace(
            "-j", "-i tun0 ! -d 0.0.0.0/8 --sport 1000:2000 -m state --state RELATED -m mark --mark 7 -j"
        )
        before = ["-A INPUT -m mac --mac-source 02:00:00:00:00:01 -j DROP", "-A INPUT -m state --state NEW -j RETURN"]
        # The rule does not cover the delta, but it does take effect
        self.assert_fails(self.files(before, [*before, narrow]), "delta_safety")
        self.assertIn("inIface := ['t', 'u', 'n', '0']", self.source)

    def test_witness_avoids_earlier_rules(self) -> None:
        before = ["-A INPUT -i eth+ -j ACCEPT", "-A INPUT -s 10.20.0.0/24 -j ACCEPT", "-A INPUT -p tcp --syn -j ACCEPT"]
        self.assert_proved(*self.files(before, [*before, NEW_RULE]))

    def test_interface_rule_leaks(self) -> None:
        added = "-A INPUT -i wlan+ -p tcp -j ACCEPT"
        cex = self.assert_fails(self.files([], [NEW_RULE, added]), "non_regression")
        self.assertIn("in=wlan", cex["firewall_non_regression"])

    def test_return_rules(self) -> None:
        before = ["-A INPUT -p udp -j RETURN", "-A INPUT -p icmp -j ACCEPT"]
        self.assert_proved(*self.files(before, [*before, NEW_RULE]))
        before = ["-A INPUT -i eth0 -j RETURN"]
        self.assert_fails(self.files(before, [*before, NEW_RULE]), "delta_safety")

    def test_added_log_rule_changes_nothing(self) -> None:
        report = self.verify(*self.files(["-A INPUT -j DROP"], ["-A INPUT -j LOG", "-A INPUT -j DROP"]))
        by_name = {o.name: o.passed for o in report.obligations}
        self.assertTrue(by_name["firewall_non_regression"])
        self.assertFalse(by_name["firewall_effectiveness"])

    def test_change_split_in_several_rules(self) -> None:
        """No single rule covers the delta or the old rule: `grind` closes these proofs."""
        old = "-A INPUT -i tun+ -p udp -m multiport --dports 53,123 -j ACCEPT"
        split = [old.replace("53,123", "53"), old.replace("53,123", "123")]
        states = [NEW_RULE.replace("-j", "-m state --state NEW -j"), NEW_RULE.replace("-j", "-m state ! --state NEW -j")]
        self.assert_proved(*self.files([old, "-A INPUT -j DROP"], [*split, *states, "-A INPUT -j DROP"]))

    def test_changes_far_apart(self) -> None:
        kept = [f"-A INPUT -p tcp --dport {9000 + i} -j ACCEPT" for i in range(8)]
        log = f"-A INPUT {LIMIT} -j LOG"
        self.assert_proved(*self.files([*kept, log], [NEW_RULE, *kept]))

    def test_changed_policy(self) -> None:
        v1, v2, intent = self.files(["-A INPUT -p icmp -j ACCEPT"], ["-A INPUT -p icmp -j ACCEPT", NEW_RULE, "-A INPUT -j DROP"])
        v2.write_text(v2.read_text(encoding="utf-8").replace("-P INPUT DROP", "-P INPUT ACCEPT"), encoding="utf-8")
        self.assert_proved(v1, v2, intent)

    def test_naive_mode(self) -> None:
        before = ["-A INPUT -i lo -j ACCEPT", f"-A INPUT {LIMIT} -j LOG", "-A INPUT -p udp -m multiport --dports 53,123 -j DROP"]
        files = self.files(before, [*before, NEW_RULE])
        self.assert_proved(*files, compositional=False)

    def test_security_invariants(self) -> None:
        intent = INTENT + (
            "security_invariants:\n"
            "  - {dst_port: 22, proto: tcp, must_be: drop, except_source_cidr: '10.0.1.0/24'}\n"
            "  - {dst_port: 3306, proto: tcp, must_be: drop}\n"
        )
        before = [
            f"-A INPUT {LIMIT} -j LOG",
            "-A INPUT -s 10.0.1.0/24 -p tcp -m multiport --dports 22,2222 -j ACCEPT",
            "-A INPUT -p tcp -m multiport ! --dports 22,443,3306 -j ACCEPT",
        ]
        self.assert_proved(*self.files(before, [*before, NEW_RULE], intent))
        broken = [*before, "-A INPUT -i eth1 -p tcp --dport 3000:4000 -j ACCEPT"]
        cex = self.assert_fails(self.files(broken, [*broken, NEW_RULE], intent), "invariant_2")
        self.assertIn("in=eth1", cex["firewall_invariant_2"])

    def test_loopback_protection_rule(self) -> None:
        """No earlier rule is excepted from the safety claim, unless the intent asks for it."""
        for destination in ("127.0.0.0/8", "192.0.2.0/24"):
            with self.subTest(destination=destination):
                before = [f"-A INPUT -d {destination} ! -i lo -j REJECT"]
                cex = self.assert_fails(self.files(before, [*before, NEW_RULE]), "delta_safety")
                self.assertIn(f"V2=REJECT (expected ACCEPT), by rule `{before[0]}`", cex["firewall_delta_safety"])
                preserving = INTENT + "  preserve_earlier_rules: true\n"
                self.assert_proved(*self.files(before, [*before, NEW_RULE], preserving))

    def test_earlier_rules_preserved(self) -> None:
        before = ["-A INPUT -i eth9 -j DROP", f"-A INPUT {LIMIT} -j LOG", "-A INPUT -m state --state INVALID -j RETURN"]
        files = self.files(before, [*before, NEW_RULE], INTENT + "  preserve_earlier_rules: true\n")
        self.assert_proved(*files)


class TestScale(EvolutionTestCase):
    def test_real_world_rules_are_all_modeled(self) -> None:
        ir = firewall.parse_iptables(corpus_file("config_veroneau.net/iptables-save"))
        self.assertEqual((len(ir.rules), ir.skipped_rules), (261, []))
        self.assertEqual(ir.rules[-2], FwRule((Condition("limit", ("limit --limit 5/min", 1)),), "continue"))

    def test_500_rules(self) -> None:
        before = [
            f"-A INPUT -p tcp -s 10.{100 + i // 250}.{i % 250}.0/24 --dport {8000 + i} -j ACCEPT" for i in range(499)
        ]
        self.assert_proved(*self.files([*before, "-A INPUT -j DROP"], [*before, NEW_RULE, "-A INPUT -j DROP"]))


if __name__ == "__main__":
    unittest.main()

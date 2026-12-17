"""User-defined chains: parsing, agreement of the Python and Lean evaluators, evolutions."""

from __future__ import annotations

import time

import yaml
from corpus import corpus_file
from test_firewall_model import ICMP, INTENT, LIMIT, TCP, UDP, EvolutionTestCase, ModelTestCase, ip, ports

from lean_diff_proof.frontends import firewall
from lean_diff_proof.frontends.firewall import Condition, FirewallIR, Packet, UnsupportedFirewallRuleError
from lean_diff_proof.runner import run_lean_verification

FORWARD_INTENT = f"chain: FORWARD\n{INTENT}"
PRESERVING = "  preserve_earlier_rules: true\n"
NEW_RULE = "-s 10.20.0.0/16 -p tcp -m tcp --dport 443 -j ACCEPT"
FIREWALL = """\
*nat
:PREROUTING ACCEPT [0:0]
:web - [0:0]
-A PREROUTING -j web
COMMIT
*filter
:INPUT DROP [0:0]
:FORWARD ACCEPT [0:0]
:OUTPUT ACCEPT [0:0]
:ssh - [0:0]
:web - [0:0]
-A INPUT -p tcp --dport 22 -j ssh
-A FORWARD -i eth0 -j web
-A FORWARD -j DROP
-A ssh -s 192.0.2.0/24 -j ACCEPT
-A ssh -j RETURN
-A web -p tcp --dport 80 -j ACCEPT
COMMIT
"""


class ChainTestCase(EvolutionTestCase):
    def ruleset(self, *rules: str, name: str = "rules.ipt", policy: str = "DROP") -> Path:
        """A FORWARD ruleset; every chain that has rules is declared."""
        chains = dict.fromkeys(rule.split()[1] for rule in rules if rule.startswith("-A "))
        declared = [f"-N {chain}" for chain in chains if chain not in firewall.BUILTIN_CHAINS]
        return self.write("\n".join([f"-P FORWARD {policy}", *declared, *rules]) + "\n", name)

    def parse_forward(self, *rules: str, allow_skip: bool = False) -> FirewallIR:
        return firewall.parse_iptables(self.ruleset(*rules), allow_skip=allow_skip, chain="FORWARD")

    def evolution(self, v1: list[str], v2: list[str], intent: str = FORWARD_INTENT) -> tuple[Path, Path, Path]:
        return self.ruleset(*v1, name="v1.ipt"), self.ruleset(*v2, name="v2.ipt"), self.write(intent, "intent.yaml")

    def assert_raises(self, reason: str, *rules: str) -> None:
        """The ruleset raises, with or without `allow_skip`."""
        for allow_skip in (False, True):
            with self.subTest(rules=rules, allow_skip=allow_skip):
                with self.assertRaisesRegex(UnsupportedFirewallRuleError, reason):
                    self.parse_forward(*rules, allow_skip=allow_skip)


class TestChainSelection(ChainTestCase):
    def test_all_filter_chains_are_kept(self) -> None:
        ir = firewall.parse_iptables(self.write(FIREWALL), chain="FORWARD")
        self.assertEqual(ir.policies, {"INPUT": "drop", "FORWARD": "accept", "OUTPUT": "accept"})
        self.assertEqual({name: len(rules) for name, rules in ir.chains.items()},
                         {"INPUT": 1, "FORWARD": 2, "OUTPUT": 0, "ssh": 2, "web": 1})  # fmt: skip
        self.assertEqual((ir.chain, ir.default_policy, ir.called, ir.depth), ("FORWARD", "accept", ("web",), 1))
        ir = firewall.parse_iptables(self.write(FIREWALL))
        self.assertEqual((ir.chain, ir.default_policy, ir.called), ("INPUT", "drop", ("ssh",)))

    def test_specification(self) -> None:
        spec = firewall.extract_human_spec(self.write(FIREWALL), chain="FORWARD")
        self.assertEqual((spec["chain"], spec["default_policy"]), ("FORWARD", "ACCEPT"))
        self.assertEqual([(r["action"], r.get("chain")) for r in spec["rules"]], [("JUMP", "web"), ("DROP", None)])
        self.assertEqual(list(spec["called_chains"]), ["web"])
        self.assertEqual(spec["called_chains"]["web"][0]["dst_port"], 80)
        self.assertEqual(yaml.safe_load(yaml.safe_dump(spec)), spec)

    def test_evolution_of_the_output_chain(self) -> None:
        v1 = "-P INPUT DROP\n-P OUTPUT DROP\n-N out\n-A OUTPUT -j out\n-A out -o lo -j ACCEPT\n"
        files = self.write(v1, "v1.ipt"), self.write(f"{v1}-A out {NEW_RULE}\n", "v2.ipt")
        self.assert_proved(*files, self.write(f"chain: OUTPUT\n{INTENT}", "intent.yaml"))
        self.assertIn("inIface := [], outIface := ['e', 't', 'h', '0']", self.source)

    def test_only_the_reachable_chains_matter(self) -> None:
        text = FIREWALL.replace("-A ssh -j RETURN", "-A ssh -j NFQUEUE")
        path = self.write(text)
        self.assertEqual(firewall.parse_iptables(path, chain="FORWARD").skipped_rules, [])
        with self.assertRaisesRegex(UnsupportedFirewallRuleError, "NFQUEUE"):
            firewall.parse_iptables(path)
        # Without a chain, the list covers every chain that can be analysed
        self.assertEqual([len(firewall.list_skipped_rules(path, chain)) for chain in ("INPUT", "FORWARD", None)], [1, 0, 1])

    def test_invalid_chain_in_the_intent(self) -> None:
        for chain in ("web", "forward", "[FORWARD]"):
            with self.subTest(chain=chain):
                files = self.evolution([], [], f"chain: {chain}\n{INTENT}")
                with self.assertRaisesRegex(ValueError, "`chain`"):
                    firewall.generate_lean_proof(*files)

    def test_policy_of_the_analysed_chain_must_be_explicit(self) -> None:
        path = self.write("-P INPUT DROP\n-A FORWARD -j ACCEPT\n")
        with self.assertRaisesRegex(UnsupportedFirewallRuleError, "No explicit FORWARD policy"):
            firewall.parse_iptables(path, chain="FORWARD")

    def test_nftables_files_have_only_input(self) -> None:
        path = self.write("table inet filter {\n  chain input {\n    type filter hook input priority 0; policy drop;\n  }\n}\n")
        with self.assertRaisesRegex(UnsupportedFirewallRuleError, "nftables"):
            firewall.parse_iptables(path, chain="FORWARD")


class TestChainErrors(ChainTestCase):
    def test_loops(self) -> None:
        self.assert_raises("loop of chain calls: a -> a", "-A FORWARD -j a", "-A a -j a")
        self.assert_raises(
            "loop of chain calls: a -> b -> c -> a", "-A FORWARD -j a", "-A a -p tcp -j b", "-A b -g c", "-A c -j a"
        )

    def test_unknown_chain(self) -> None:
        for option in ("-j", "-g"):
            rule = f"-A FORWARD -p tcp {option} missing"
            with self.subTest(rule=rule):
                with self.assertRaisesRegex(UnsupportedFirewallRuleError, "missing: no such user-defined chain"):
                    self.parse_forward(rule)
                self.assertEqual(len(self.parse_forward(rule, allow_skip=True).skipped_rules), 1)

    def test_other_invalid_calls_and_chains(self) -> None:
        for rules, reason in (
            (["-A FORWARD -j INPUT"], "INPUT: no such user-defined chain"),
            (["-N LOG"], "name of a target"),
            (["-N a", "-N a"], "declared twice"),
            (["-A FORWARD -j a", "-A a -j ACCEPT", "-I a -j DROP"], "unsupported iptables command `-I a`"),
            (["-N a", "-A FORWARD ! -g a"], "negation"),
        ):
            with self.subTest(rules=rules):
                with self.assertRaisesRegex(UnsupportedFirewallRuleError, reason):
                    self.parse_forward(*rules)

    def test_match_evaluated_twice(self) -> None:
        """A chain that two rules call evaluates its `limit` match twice, and takes two tokens."""
        calls = ["-A FORWARD -p tcp -j a", "-A FORWARD -i eth0 -j a"]
        ir = self.parse_forward(*calls, f"-A a {LIMIT} -j RETURN", "-A a -j ACCEPT")
        bucket = ("limit --limit 5/min", 1)
        for fields, tokens, decision in (({}, 2, "drop"), ({}, 1, "accept"), ({"in_iface": "eth9"}, 1, "drop")):
            with self.subTest(fields=fields, tokens=tokens):
                self.assertEqual(ir.eval_packet(0, 80, TCP, tokens=((bucket, tokens),), **fields), decision)

    def test_recent_lists_across_chains(self) -> None:
        update, set_rule = "-m recent --update --seconds 60 --name A -j REJECT", "-m recent --set --name A -j RETURN"
        ir = self.parse_forward("-A FORWARD -j a", "-A FORWARD -j ACCEPT", f"-A a {update}", f"-A a {set_rule}")
        self.assertEqual(ir.eval_packet(0, 80, TCP), "accept")
        ir = self.parse_forward("-A FORWARD -j a", f"-A FORWARD {update}", f"-A a {set_rule}")
        self.assertEqual(ir.eval_packet(0, 80, TCP), "reject")


class TestServiceNamesAndAddressLists(ChainTestCase):
    def test_service_names(self) -> None:
        for name, port in (
            ("ssh", 22), ("http", 80), ("https", 443), ("domain", 53), ("smtp", 25), ("ftp", 21), ("ntp", 123),
            ("imap", 143), ("imaps", 993), ("pop3", 110), ("pop3s", 995), ("mysql", 3306), ("postgresql", 5432),
        ):  # fmt: skip
            self.assert_parsed(f"-p tcp --dport {name}", Condition("proto", (TCP,)), Condition("dport", ports((port, port))))
        self.assert_parsed(
            "-p tcp -m multiport --dports ssh,http:https",
            Condition("proto", (TCP,)), Condition("dport", ports((22, 22), (80, 443))),
        )  # fmt: skip
        self.assert_rejected("-A INPUT -p tcp --dport example-service -j ACCEPT", "example-service")

    def test_address_lists(self) -> None:
        rules = self.parse("-A INPUT -d 192.0.2.1,192.0.2.2 -s 10.0.0.0/8,198.51.100.7 -p tcp -j ACCEPT").rules
        self.assertEqual(
            [(r.src_cidr, r.dst_cidr, r.proto) for r in rules],
            [
                ("10.0.0.0/8", "192.0.2.1/32", "tcp"), ("10.0.0.0/8", "192.0.2.2/32", "tcp"),
                ("198.51.100.7/32", "192.0.2.1/32", "tcp"), ("198.51.100.7/32", "192.0.2.2/32", "tcp"),
            ],
        )  # fmt: skip
        self.assert_rejected("-A INPUT ! -s 10.0.0.1,10.0.0.2 -j DROP", "negation of the address list")
        self.assert_rejected("-A INPUT -s 10.0.0.1, -j DROP", "CIDR")

    def test_each_expanded_rule_has_its_own_counter(self) -> None:
        rules = self.parse(f"-A INPUT -s 10.0.0.1,10.0.0.2 {LIMIT} -j ACCEPT").rules
        self.assertEqual([r.conditions[-1].args[1] for r in rules], [1, 2])


class TestLeanAgreement(ChainTestCase):
    """The Python evaluator and `evalRuleset` give the same decision, checked by the Lean kernel."""

    BASE = Packet(ip(192, 0, 2, 7), 443, TCP, out_iface="eth1")
    UDP53 = {"proto": UDP, "dst_port": 53}
    CASES: tuple[tuple[str, dict[str, object], str], ...] = (
        # (rules separated by `;`, fields of the packet, decision with policy DROP)
        # A jump, with a verdict or with fall-through to the next rule
        ("FORWARD -j a; FORWARD -j REJECT; a -p tcp -j ACCEPT", {}, "accept"),
        ("FORWARD -j a; FORWARD -j REJECT; a -p tcp -j ACCEPT", UDP53, "reject"),
        ("FORWARD -i eth7 -j a; FORWARD -j REJECT; a -p tcp -j ACCEPT", {}, "reject"),
        ("FORWARD -j a; a -p udp -j ACCEPT", {}, "drop"),
        # RETURN in a user-defined chain, then in the built-in chain
        ("FORWARD -j a; FORWARD -j REJECT; a -p tcp -j RETURN; a -j ACCEPT", {}, "reject"),
        ("FORWARD -j a; FORWARD -j REJECT; a -p tcp -j RETURN; a -j ACCEPT", UDP53, "accept"),
        ("FORWARD -j a; FORWARD -j RETURN; FORWARD -j ACCEPT; a -j RETURN", {}, "drop"),
        # After a goto, evaluation does not come back to the calling chain
        ("FORWARD -g a; FORWARD -j ACCEPT; a -p udp -j ACCEPT", {}, "drop"),
        ("FORWARD -g a; FORWARD -j ACCEPT; a -p udp -j REJECT", UDP53, "reject"),
        ("FORWARD -p udp -g a; FORWARD -j ACCEPT; a -j LOG", {}, "accept"),
        ("FORWARD -j a; FORWARD -j REJECT; a -g b; a -j ACCEPT; b -p udp -j ACCEPT", {}, "reject"),
        ("FORWARD -j a; FORWARD -j REJECT; a -g b; a -j ACCEPT; b -j RETURN", {}, "reject"),
        # Nested jumps
        ("FORWARD -j a; FORWARD -j REJECT; a -j b; a -j ACCEPT; b -j c; b -p udp -j DROP; c -j RETURN", {}, "accept"),
        ("FORWARD -j a; FORWARD -j REJECT; a -j b; a -j ACCEPT; b -j c; b -p udp -j DROP; c -j RETURN", UDP53, "drop"),
        ("FORWARD -j a; a -j b; a -j REJECT; b -j c; c -p tcp -j ACCEPT", {}, "accept"),
        # One chain called twice
        ("FORWARD -p udp -j a; FORWARD -p tcp -j a; a -p tcp -j ACCEPT", {}, "accept"),
        ("FORWARD -p icmp -j a; a -p icmp --icmp-type 8 -j b; b -j REJECT", {"proto": ICMP}, "reject"),
    )

    def test_decisions(self) -> None:
        source = ["import DiffProve.Network", "open DiffProve.Network"]
        obligations = []
        for index, (rules, fields, decision) in enumerate(self.CASES):
            rules = [f"-A {rule.strip()}" for rule in rules.split(";")]
            names = dict.fromkeys(rule.split()[1] for rule in rules)
            path = self.write("\n".join(["-P FORWARD DROP", *(f"-N {n}" for n in names if n != "FORWARD"), *rules]))
            ir = firewall.parse_iptables(path, chain="FORWARD")
            packet = firewall.replace(self.BASE, **fields)
            with self.subTest(rules=rules, fields=fields):
                self.assertEqual(ir.evaluate(packet)[0], decision)
            chains = ",\n  ".join(
                f'("{name}", [{", ".join(firewall._rule_to_lean(r, {}) for r in chain)}])'
                for name, chain in ir.modeled_chains.items()
            )
            source += [
                f"def chains{index} : Chains := [\n  {chains}\n]",
                f'theorem calls{index} : callsOk chains{index} {ir.depth} (chains{index}.rules "FORWARD") = true := by',
                "  decide +kernel",
                f'theorem case{index} : evalRuleset chains{index} {ir.depth} "FORWARD" Action.drop',
                f"    {firewall._packet_to_lean(packet, {})} = Action.{decision} := by",
                "  decide +kernel",
            ]
            obligations += [(f"{kind}{index}", "Agreement", " ".join(rules)) for kind in ("calls", "case")]
        report = run_lean_verification("firewall", "\n".join(source) + "\n", obligations)
        self.assertTrue(report.passed, report.raw_output)


class TestLeanCallCheck(ChainTestCase):
    def test_wrong_calls_are_refused_in_lean_too(self) -> None:
        """`callsOk` does not rely on the checks of the frontend."""
        source = (
            "import DiffProve.Network\nopen DiffProve.Network\n"
            'def jumpTo (name : String) : List Rule := [{ target := .jump name }]\n'
            'theorem loop : callsOk [("a", jumpTo "b"), ("b", jumpTo "a")] 20 (jumpTo "a") = false := by decide +kernel\n'
            'theorem missing : callsOk [("a", jumpTo "b")] 20 (jumpTo "a") = false := by decide +kernel\n'
            'theorem short : callsOk [("a", jumpTo "b"), ("b", [])] 1 (jumpTo "a") = false := by decide +kernel\n'
            'theorem enough : callsOk [("a", jumpTo "b"), ("b", [])] 2 (jumpTo "a") = true := by decide +kernel\n'
        )
        names = ("loop", "missing", "short", "enough")
        report = run_lean_verification("firewall", source, [(name, "Calls", name) for name in names])
        self.assertTrue(report.passed, report.raw_output)


class TestChainEvolutions(ChainTestCase):
    V1 = (
        "-A FORWARD -m state --state RELATED,ESTABLISHED -j ACCEPT",
        "-A FORWARD -j guard",
        "-A FORWARD -j services",
        "-A FORWARD -j REJECT",
        "-A guard -p udp --dport 53 -j RETURN",
        f"-A guard -p udp {LIMIT} -j DROP",
        "-A services -p tcp --dport 80 -j ACCEPT",
        "-A services -p icmp -g pings",
        "-A services -p tcp --dport 22 -j DROP",
        "-A pings -p icmp --icmp-type 8 -j ACCEPT",
    )

    def insert(self, *rules: str, after: str = "-A services -p tcp --dport 80 -j ACCEPT") -> list[str]:
        index = self.V1.index(after) + 1
        return [*self.V1[:index], *rules, *self.V1[index:]]

    def test_rule_inserted_in_a_user_chain(self) -> None:
        self.assert_proved(*self.evolution([*self.V1], self.insert(f"-A services {NEW_RULE}")))
        self.assertIn('evalRuleset v2Chains 2 "FORWARD"', self.source)
        self.assertIn('target := .goto "pings"', self.source)
        self.assertIn("theorem chain_calls_checked", self.source)

    def test_leaking_rule_in_a_user_chain(self) -> None:
        leak = "-A services -p tcp --dport 443 -j ACCEPT"
        cex = self.assert_fails(self.evolution([*self.V1], self.insert(leak)), "non_regression")
        self.assertIn("V1=REJECT, V2=ACCEPT", cex["firewall_non_regression"])

    def test_rule_after_the_chain_has_decided(self) -> None:
        v1 = ["-A FORWARD -j a", "-A a -p tcp -j DROP"]
        cex = self.assert_fails(self.evolution(v1, [*v1, f"-A a {NEW_RULE}"]), "delta_safety", "effectiveness")
        self.assertIn("by rule `-A a -p tcp -j DROP`", cex["firewall_delta_safety"])

    def test_rule_in_a_chain_called_for_some_packets(self) -> None:
        v1 = ["-A FORWARD -i eth5 -j a", "-A a -p udp -j ACCEPT"]
        cex = self.assert_fails(self.evolution(v1, [*v1, f"-A a {NEW_RULE}"]), "delta_safety")
        self.assertIn("by the FORWARD policy", cex["firewall_delta_safety"])
        self.assertIn("inIface := ['e', 't', 'h', '5']", self.source)

    def test_new_chain(self) -> None:
        """The new chain accepts everything: it counts only for the packets that the new jump sends."""
        web = ["-A web -m state --state INVALID -j LOG", "-A web -j ACCEPT"]
        jump = f"-A FORWARD {NEW_RULE.replace('ACCEPT', 'web')}"
        self.assert_proved(*self.evolution([*self.V1], [*self.insert(jump, after="-A FORWARD -j guard"), *web]))
        wide = "-A FORWARD -s 10.20.0.0/16 -p tcp -j web"
        self.assert_fails(
            self.evolution([*self.V1], [*self.insert(wide, after="-A FORWARD -j guard"), *web]), "non_regression"
        )

    def test_new_chain_called_for_every_packet(self) -> None:
        v2 = [*self.insert("-A FORWARD -j web", after="-A FORWARD -j guard"), f"-A web {NEW_RULE}"]
        self.assert_proved(*self.evolution([*self.V1], v2))

    def test_jump_replaced_by_goto(self) -> None:
        v1 = ["-A FORWARD -j a", "-A FORWARD -p udp -j ACCEPT", "-A a -p icmp -j ACCEPT"]
        v2 = ["-A FORWARD -g a", *v1[1:], f"-A a {NEW_RULE}"]
        cex = self.assert_fails(self.evolution(v1, v2), "non_regression")
        self.assertIn("V1=ACCEPT, V2=DROP", cex["firewall_non_regression"])

    def test_split_rules_need_grind(self) -> None:
        states = [f"-A services {NEW_RULE.replace('-j', f'-m state {state} NEW -j')}" for state in ("--state", "! --state")]
        self.assert_proved(*self.evolution([*self.V1], self.insert(*states)))

    def test_security_invariants(self) -> None:
        intent = FORWARD_INTENT + (
            "security_invariants:\n"
            "  - {dst_port: 22, proto: tcp, must_be: drop, except_source_cidr: '10.0.1.0/24'}\n"
            "  - {dst_port: 53, proto: udp, must_be: accept}\n"
        )
        v1 = [
            "-A FORWARD -j a", "-A FORWARD -p udp -m state --state NEW -j ACCEPT",
            "-A FORWARD -p udp -m state ! --state NEW -j ACCEPT", "-A a -s 10.0.1.0/24 -p tcp --dport 22 -j ACCEPT",
        ]  # fmt: skip
        self.assert_proved(*self.evolution(v1, [*v1, f"-A a {NEW_RULE}"], intent))
        broken = [*v1, "-A a -i eth1 -p tcp --dport 20:30 -j ACCEPT"]
        cex = self.assert_fails(self.evolution(broken, [*broken, f"-A a {NEW_RULE}"], intent), "invariant_1")
        self.assertIn(f"by rule `{broken[-1]}`", cex["firewall_invariant_1"])

    def test_naive_mode(self) -> None:
        v1 = ["-A FORWARD -j a", "-A FORWARD -p udp -j ACCEPT", "-A a -p icmp -j ACCEPT"]
        self.assert_proved(*self.evolution(v1, [*v1, f"-A a {NEW_RULE}"]), compositional=False)


class TestEarlierRules(ChainTestCase):
    STRAY = "-A INPUT -d 127.0.0.0/8 ! -i lo -j REJECT"

    def test_no_automatic_exception(self) -> None:
        v1, v2 = [self.STRAY], [self.STRAY, f"-A INPUT {NEW_RULE}"]
        cex = self.assert_fails(self.files(v1, v2), "delta_safety")
        self.assertIn(f"by rule `{self.STRAY}`", cex["firewall_delta_safety"])
        self.assertIn("dst=127.", cex["firewall_delta_safety"])
        self.assert_proved(*self.files(v1, v2, INTENT + PRESERVING))

    def test_preserved_in_a_user_chain(self) -> None:
        blocked = ["-A a -s 10.20.7.0/24 -j RETURN", "-A a -s 10.20.8.0/24 -j DROP"]
        v1 = ["-A FORWARD -i eth9 -j DROP", "-A FORWARD -j a", "-A FORWARD -j REJECT", *blocked]
        v2 = [*v1, f"-A a {NEW_RULE}"]
        self.assert_fails(self.evolution(v1, v2), "delta_safety")
        self.assert_proved(*self.evolution(v1, v2, FORWARD_INTENT + PRESERVING))
        self.assertIn("(reached p → a = Action.accept) ∧ (¬ reached p → a = v1Eval p)", self.source)

    def test_preserving_does_not_hide_a_narrow_rule(self) -> None:
        v1 = ["-A FORWARD -j a", "-A a -s 10.20.7.0/24 -j DROP"]
        narrow = f"-A a -i eth5 {NEW_RULE}"
        cex = self.assert_fails(self.evolution(v1, [*v1, narrow], FORWARD_INTENT + PRESERVING), "delta_safety")
        self.assertIn("by the FORWARD policy", cex["firewall_delta_safety"])

    def test_preserving_with_split_rules(self) -> None:
        v1 = ["-A FORWARD -j a", "-A a -s 10.20.7.0/24 -j DROP"]
        states = [f"-A a {NEW_RULE.replace('-j', f'-m state {state} NEW -j')}" for state in ("--state", "! --state")]
        self.assert_proved(*self.evolution(v1, [*v1, *states], FORWARD_INTENT + PRESERVING))

    def test_preserving_needs_a_change_in_one_chain(self) -> None:
        v1 = ["-A FORWARD -j a", "-A a -p icmp -j ACCEPT"]
        files = self.evolution(v1, [f"-A FORWARD {NEW_RULE}", *v1, f"-A a {NEW_RULE}"], FORWARD_INTENT + PRESERVING)
        with self.assertRaisesRegex(ValueError, "preserve_earlier_rules.*FORWARD, a"):
            firewall.generate_lean_proof(*files)


class TestRealRulesets(ChainTestCase):
    def test_ufw_chains(self) -> None:
        """A server with ufw and fail2ban: 33 user-defined chains, up to 3 nested calls."""
        path = corpus_file("config_vsrv/iptables-save.txt")
        ir = firewall.parse_iptables(path)
        self.assertEqual((ir.skipped_rules, len(ir.chains), ir.depth), ([], 36, 3))
        for chain in ("FORWARD", "OUTPUT"):
            self.assertEqual(firewall.parse_iptables(path, chain=chain).skipped_rules, [])

        anchor = "-A ufw-before-input -p icmp -m icmp --icmp-type 3 -j ACCEPT"
        text = path.read_text(encoding="utf-8")
        v2 = self.write(text.replace(anchor, f"-A ufw-before-input {NEW_RULE}\n{anchor}"), "v2.ipt")
        self.assert_proved(path, v2, self.write(INTENT + PRESERVING, "intent.yaml"))
        # An invalid packet is dropped earlier, by the same chain
        cex = self.assert_fails((path, v2, self.write(INTENT, "strict.yaml")), "delta_safety")
        self.assertIn("by rule `-A ufw-before-input -m state --state INVALID -j DROP`", cex["firewall_delta_safety"])


class TestChainScale(ChainTestCase):
    def test_500_rules_in_10_chains(self) -> None:
        chains = [
            [f"-A c{c} -p tcp -s 10.{100 + c}.{i}.0/24 --dport {8000 + 50 * c + i} -j ACCEPT" for i in range(49)]
            for c in range(10)
        ]
        calls = [f"-A FORWARD -j c{c}" for c in range(10)]
        v1 = [*calls, *(rule for chain in chains for rule in chain)]
        v2 = [*calls, *(rule for c, chain in enumerate(chains) for rule in (*chain, *([f"-A c5 {NEW_RULE}"] * (c == 5))))]
        self.assertEqual((len(v1), len(v2)), (500, 501))
        files = self.evolution(v1, v2)
        start = time.perf_counter()
        self.assert_proved(*files)
        self.assertLess(time.perf_counter() - start, 10)

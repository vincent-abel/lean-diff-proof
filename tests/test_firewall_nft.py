"""Table and chain scoping of nftables files, and the certificate that includes the invariants."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from lean_diff_proof.frontends import firewall
from lean_diff_proof.frontends.firewall import FirewallIR, UnsupportedFirewallRuleError
from lean_diff_proof.runner import run_lean_verification

INPUT_CHAIN = """\
  chain input {
    type filter hook input priority 0; policy drop;
    ip saddr 10.0.1.0/24 tcp dport 22 accept
  }
"""
OUTPUT_CHAIN = """\
  chain output {
    type filter hook output priority 0; policy accept;
    tcp dport 22 accept
  }
"""
INTENT = """\
delta:
  source_cidr: '10.20.0.0/16'
  dst_port: 443
  proto: tcp
  expected_action: accept
"""
INVARIANTS = """\
security_invariants:
  - dst_port: 22
    proto: tcp
    must_be: drop
    except_source_cidr: '10.0.1.0/24'
  - dst_port: 3306
    proto: tcp
    must_be: drop
"""


def table(*chains: str, header: str = "table inet filter") -> str:
    return f"{header} {{\n{''.join(chains)}}}\n"


class NftTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)

    def write(self, text: str, name: str = "rules.nft") -> Path:
        path = self.tmp / name
        path.write_text(text, encoding="utf-8")
        return path

    def parse(self, text: str, allow_skip: bool = False) -> FirewallIR:
        return firewall.parse_iptables(self.write(text), allow_skip=allow_skip)

    def assert_input_only(self, text: str) -> None:
        """The model holds exactly the policy and the rule of INPUT_CHAIN."""
        ir = self.parse(text)
        self.assertEqual(ir.default_policy, "drop")
        self.assertEqual([(r.src_cidr, r.dst_port, r.action) for r in ir.rules], [("10.0.1.0/24", 22, "accept")])
        self.assertEqual(ir.skipped_rules, [])

    def assert_always_raises(self, text: str, reason: str) -> None:
        for allow_skip in (False, True):
            with self.subTest(text=text, allow_skip=allow_skip):
                with self.assertRaisesRegex(UnsupportedFirewallRuleError, reason):
                    self.parse(text, allow_skip=allow_skip)


class TestChainScope(NftTestCase):
    def test_output_chain_does_not_reach_the_input_model(self) -> None:
        self.assert_input_only(table(INPUT_CHAIN, OUTPUT_CHAIN))
        self.assert_input_only(table(OUTPUT_CHAIN, INPUT_CHAIN))

    def test_forward_chain_is_ignored(self) -> None:
        forward = (
            "  chain forward {\n"
            "    type filter hook forward priority filter; policy accept;\n"
            '    iifname "eth0" tcp dport { 80, 443 } accept comment "a } b"\n'
            "    ct state vmap {\n"
            "      established : accept,\n"
            "      invalid : drop\n"
            "    }\n"
            "    jump other\n"
            "  }\n"
        )
        self.assert_input_only(table(forward, INPUT_CHAIN))

    def test_other_tables_chains_and_objects_are_ignored(self) -> None:
        self.assert_input_only(
            table(INPUT_CHAIN.replace("policy drop", "policy accept"), header="table ip6 filter")
            + table(
                "  chain input {\n    type nat hook input priority 100; policy accept;\n    accept\n  }\n",
                header="table ip nat",
            )
            + table(
                "  set allowed {\n    type ipv4_addr\n    elements = { 10.0.0.1, 10.0.0.2 }\n  }\n",
                "  chain helper {\n    tcp dport 80 accept\n  }\n",
                INPUT_CHAIN,
            )
        )

    def test_chain_is_selected_by_its_hook_not_its_name(self) -> None:
        self.assert_input_only(
            table("  chain input {\n    accept\n  }\n", INPUT_CHAIN.replace("chain input", "chain from_outside"))
        )

    def test_brace_placement(self) -> None:
        block = table(INPUT_CHAIN, OUTPUT_CHAIN)
        self.assert_input_only(block.replace(" {\n", "\n{\n"))
        self.assert_input_only(block.replace(" {\n", "\n\n# comment {\n{ # comment }\n"))
        self.assert_input_only(" ".join(block.replace("accept\n", "accept;\n").split()))

    def test_reopened_chain(self) -> None:
        declaration, rule = INPUT_CHAIN.splitlines(keepends=True)[1:3]
        first = table(f"  chain input {{\n{rule}  }}\n")
        second = table(f"  chain input {{\n{declaration}  }}\n")
        self.assert_input_only(first + second)
        self.assert_input_only(second + first)

    def test_two_input_chains_raise(self) -> None:
        second = INPUT_CHAIN.replace("chain input", "chain early")
        self.assert_always_raises(table(INPUT_CHAIN, second), "more than one")
        self.assert_always_raises(table(INPUT_CHAIN) + table(INPUT_CHAIN, header="table ip filter"), "more than one")

    def test_iptables_and_nftables_input_raise(self) -> None:
        self.assert_always_raises("-P INPUT ACCEPT\n" + table(INPUT_CHAIN), "mixed")
        self.assert_always_raises(table(INPUT_CHAIN) + "-P INPUT ACCEPT\n", "mixed")

    def test_rule_outside_a_chain_raises(self) -> None:
        rule = "tcp dport 80 accept"
        for text in (
            f"{rule}\n" + table(INPUT_CHAIN),
            table(INPUT_CHAIN) + f"{rule}\n",
            table(INPUT_CHAIN, f"  {rule}\n"),
        ):
            with self.subTest(text=text):
                with self.assertRaisesRegex(UnsupportedFirewallRuleError, f"outside any chain in rule: {rule}"):
                    self.parse(text)
                ir = self.parse(text, allow_skip=True)
                self.assertEqual(len(ir.rules), 1)
                self.assertEqual(len(ir.skipped_rules), 1)

    def test_unsupported_input_rules_raise(self) -> None:
        for rule in ("jump other", "goto other", "tcp dport 80 jump other", "tcp dport { 80, 443 } accept"):
            with self.subTest(rule=rule):
                text = table(INPUT_CHAIN.replace("  }\n", f"    {rule}\n  }}\n"))
                with self.assertRaisesRegex(UnsupportedFirewallRuleError, "unsupported nftables"):
                    self.parse(text)
                self.assertEqual(len(self.parse(text, allow_skip=True).skipped_rules), 1)

    def test_unbalanced_braces_raise(self) -> None:
        self.assert_always_raises(table(INPUT_CHAIN) + "}\n", "unbalanced")
        self.assert_always_raises(table(INPUT_CHAIN)[:-2], "unclosed")

    def test_policy_of_another_chain_is_not_the_input_policy(self) -> None:
        self.assert_always_raises(
            table(INPUT_CHAIN.replace(" policy drop;", ""), OUTPUT_CHAIN), "No explicit INPUT policy"
        )


class TestFlatSyntax(NftTestCase):
    RULE = "ip saddr 10.0.1.0/24 tcp dport 22 accept"
    DECLARATION = "add chain inet filter input { type filter hook input priority 0; policy drop; }\n"

    def test_input_and_output(self) -> None:
        output = (
            "add chain inet filter output { type filter hook output priority 0; policy accept; }\n"
            "add rule inet filter output tcp dport 22 accept\n"
        )
        rule = f"add rule inet filter input {self.RULE}\n"
        self.assert_input_only("add table inet filter\n" + self.DECLARATION + output + rule)
        self.assert_input_only(rule + output + self.DECLARATION)

    def test_undeclared_chain(self) -> None:
        for name in ("input", "INPUT"):
            with self.subTest(name=name):
                rules = f"add rule inet filter {name} {self.RULE}\nadd rule inet filter output accept\n"
                self.assert_input_only("type filter hook input priority 0; policy drop;\n" + rules)
                self.assert_always_raises(rules, "No explicit INPUT policy")

    def test_other_input_chain_name_is_not_dropped_without_notice(self) -> None:
        with self.assertRaisesRegex(UnsupportedFirewallRuleError, "early"):
            self.parse(self.DECLARATION.replace("filter input {", "filter early {") + "add rule inet filter early accept\n")


class TestCertificate(NftTestCase):
    def generate(self, intent: str, extra_v2: str = "") -> tuple[str, list[tuple[str, str, str]]]:
        added = "    ip saddr 10.20.0.0/16 tcp dport 443 accept\n"
        v1 = self.write(table(INPUT_CHAIN, OUTPUT_CHAIN), "v1.nft")
        v2 = self.write(table(INPUT_CHAIN.replace("  }\n", f"{added}{extra_v2}  }}\n"), OUTPUT_CHAIN), "v2.nft")
        return firewall.generate_lean_proof(v1, v2, self.write(intent, "intent.yaml"))

    def test_certificate_with_invariants_passes(self) -> None:
        src, obligations = self.generate(INTENT + INVARIANTS)
        self.assertIn("theorem evolution_certified_with_invariants", src)
        self.assertNotIn("evolution_certified_with_invariants", [name for name, _, _ in obligations])
        # The kernel must accept the combined statement without any extra axiom
        obligations = [*obligations, ("evolution_certified_with_invariants", "Certificate", "all invariants")]
        rep = run_lean_verification("firewall", src, obligations)
        self.assertTrue(rep.passed, rep.raw_output)

    def test_broken_invariant_fails(self) -> None:
        src, obligations = self.generate(INTENT + INVARIANTS, extra_v2="    tcp dport 3306 accept\n")
        rep = run_lean_verification("firewall", src, obligations)
        self.assertFalse(rep.passed)
        by_name = {o.name: o.passed for o in rep.obligations}
        self.assertTrue(by_name["firewall_invariant_1"])
        self.assertFalse(by_name["firewall_invariant_2"])

    def test_no_invariants(self) -> None:
        src, _ = self.generate(INTENT)
        self.assertNotIn("evolution_certified_with_invariants", src)


if __name__ == "__main__":
    unittest.main()

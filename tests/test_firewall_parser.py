"""Parser, intent validation and CLI tests for the firewall frontend (no Lean run needed)."""

from __future__ import annotations

import contextlib
import io
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import yaml

from lean_diff_proof import cli
from lean_diff_proof.frontends import firewall
from lean_diff_proof.frontends.firewall import Condition, UnsupportedFirewallRuleError
from lean_diff_proof.runner import VerificationReport

EX = Path(__file__).resolve().parent.parent / "examples"
FW = EX / "firewall"
UNMODELED = "-A INPUT -j NFQUEUE --queue-num 0"


class FirewallTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)

    def write(self, text: str, name: str = "rules.ipt") -> Path:
        path = self.tmp / name
        path.write_text(text, encoding="utf-8")
        return path

    def fail_open_v2(self) -> Path:
        """The good V2 with a rule that leaves every decision to user space added before every other rule."""
        text = (FW / "rules_v2_good.iptables").read_text(encoding="utf-8")
        return self.write(text.replace("-P INPUT DROP\n", f"-P INPUT DROP\n{UNMODELED}\n"), "v2.ipt")


class TestRejectedConstructs(FirewallTestCase):
    def assert_rejected(self, rule: str, reason: str) -> None:
        """`rule` raises by default and is skipped as a whole with `allow_skip=True`."""
        path = self.write(f"-P INPUT DROP\n{rule}\n-A INPUT -p tcp --dport 22 -j ACCEPT\n")
        with self.assertRaises(UnsupportedFirewallRuleError) as ctx:
            firewall.parse_iptables(path)
        self.assertIn(reason, str(ctx.exception))
        self.assertIn(rule, str(ctx.exception))

        ir = firewall.parse_iptables(path, allow_skip=True)
        self.assertEqual([r.dst_port for r in ir.rules], [22])
        self.assertEqual(len(ir.skipped_rules), 1)
        self.assertIn(rule, ir.skipped_rules[0])

    def assert_condition(self, options: str, *expected: Condition) -> None:
        """`options` parses, and gives exactly the `expected` conditions besides the protocol."""
        path = self.write(f"-P INPUT DROP\n-A INPUT {options} -j ACCEPT\n")
        (rule,) = firewall.parse_iptables(path).rules
        self.assertEqual([c for c in rule.conditions if c.kind != "proto"], list(expected))

    def test_input_interface(self) -> None:
        self.assert_condition("-i eth0", Condition("in_iface", ("eth0", False)))

    def test_source_port(self) -> None:
        self.assert_condition("-p tcp --sport 53", Condition("sport", (((53, 53),),)))

    def test_multiport(self) -> None:
        self.assert_condition(
            "-p tcp -m multiport --dports 80,443", Condition("dport", (((80, 80), (443, 443)),))
        )

    def test_negated_dport(self) -> None:
        self.assert_condition("-p tcp ! --dport 80", Condition("dport", (((80, 80),),), negated=True))

    def test_port_range(self) -> None:
        self.assert_condition("-p tcp --dport 80:90", Condition("dport", (((80, 90),),)))

    def test_port_out_of_range(self) -> None:
        self.assert_rejected("-A INPUT -p tcp --dport 70000 -j ACCEPT", "70000")

    def test_repeated_dport(self) -> None:
        self.assert_rejected("-A INPUT -p tcp --dport 80 -m tcp --dport 443 -j ACCEPT", "repeated dport")

    def test_custom_jump(self) -> None:
        self.assert_rejected("-A INPUT -p tcp -j fail2ban-ssh", "fail2ban-ssh")

    def test_jump_to_chain_named_like_a_target(self) -> None:
        self.assert_rejected("-A INPUT -p tcp -j drop", "custom jump drop")

    def test_multi_state(self) -> None:
        self.assert_condition(
            "-m state --state RELATED,ESTABLISHED", Condition("state", (("established", "related"),))
        )

    def test_repeated_state(self) -> None:
        # Two modules: both conditions must hold
        self.assert_condition(
            "-m state --state NEW -m conntrack --ctstate RELATED",
            Condition("state", (("new",),)),
            Condition("state", (("related",),)),
        )

    def test_missing_target(self) -> None:
        """A counter rule gives no verdict: evaluation goes on with the next rule."""
        path = self.write("-P INPUT DROP\n-A INPUT\n-A INPUT -p tcp --dport 80\n-A INPUT -j ACCEPT\n")
        ir = firewall.parse_iptables(path)
        self.assertEqual([r.action for r in ir.rules], ["continue", "continue", "accept"])
        self.assertEqual((ir.skipped_rules, ir.eval_packet(0, 80, "tcp")), ([], "accept"))

    def test_order_dependent_commands(self) -> None:
        for rule in (
            "-I INPUT -j ACCEPT",
            "-I INPUT 1 -p tcp --dport 80 -j ACCEPT",
            "iptables --insert INPUT -j ACCEPT",
            "-D INPUT 1",
            "-R INPUT 1 -j ACCEPT",
            "-F INPUT",
            "-F",
        ):
            with self.subTest(rule=rule):
                self.assert_rejected(rule, "unsupported iptables command")

    def test_unbalanced_quote(self) -> None:
        self.assert_rejected('-A INPUT -j ACCEPT "', "cannot tokenize")

    def test_nftables_invalid_cidr(self) -> None:
        self.assert_rejected("ip saddr 999.0.0.0/8 accept", "999.0.0.0/8")


class TestPolicyAndScope(FirewallTestCase):
    def test_missing_policy_raises_even_with_allow_skip(self) -> None:
        for text in (
            "-A INPUT -j DROP\n",
            "-P FORWARD DROP\n-A INPUT -j DROP\n",
            "*nat\n:INPUT ACCEPT [0:0]\nCOMMIT\n*filter\n-A INPUT -j DROP\nCOMMIT\n",
            "table inet filter {\n  chain input {\n    drop\n  }\n}\n",
        ):
            for allow_skip in (False, True):
                with self.subTest(text=text, allow_skip=allow_skip):
                    with self.assertRaisesRegex(UnsupportedFirewallRuleError, "No explicit INPUT policy"):
                        firewall.parse_iptables(self.write(text), allow_skip=allow_skip)

    def test_invalid_policy_raises(self) -> None:
        for line in ("-P INPUT REJECT", "-P INPUT", ":INPUT - [0:0]", ":INPUT"):
            for allow_skip in (False, True):
                with self.subTest(line=line, allow_skip=allow_skip):
                    with self.assertRaises(UnsupportedFirewallRuleError):
                        firewall.parse_iptables(self.write(line + "\n"), allow_skip=allow_skip)

    def test_explicit_policy_forms(self) -> None:
        for line in (
            "-P INPUT ACCEPT",
            "iptables -P INPUT ACCEPT",
            "iptables -t filter --policy INPUT ACCEPT",
            ":INPUT ACCEPT [12:3456]",
            "type filter hook input priority 0; policy accept;",
        ):
            with self.subTest(line=line):
                self.assertEqual(firewall.parse_iptables(self.write(line + "\n")).default_policy, "accept")

    def test_lines_outside_the_input_model_are_ignored(self) -> None:
        path = self.write(
            "*filter\n"
            ":INPUT DROP [0:0]\n"
            ":FORWARD ACCEPT [0:0]\n"
            ":custom - [0:0]\n"
            "-P OUTPUT ACCEPT\n"
            "-P FORWARD ACCEPT\n"
            "-N other\n"
            "-A FORWARD -i eth0 -j ACCEPT\n"
            "-A custom -p tcp -j ACCEPT\n"
            "iptables -t nat -A INPUT -j ACCEPT\n"
            "-A INPUT -p tcp --dport 22 -j ACCEPT\n"
            "COMMIT\n"
        )
        with mock.patch.object(firewall, "_parse_nftables_line") as nft:
            ir = firewall.parse_iptables(path)
        nft.assert_not_called()
        self.assertEqual(ir.default_policy, "drop")
        self.assertEqual(len(ir.rules), 1)
        self.assertEqual(ir.skipped_rules, [])

    def test_counter_prefix(self) -> None:
        body = ":INPUT DROP [0:0]\n{0}-A INPUT -p tcp -s 10.0.1.0/24 --dport 22 -j ACCEPT\n{0}-A FORWARD -j DROP\n"
        plain = firewall.parse_iptables(self.write(body.format("")))
        counted = firewall.parse_iptables(self.write(body.format("[12:3456] ")))
        self.assertEqual(len(counted.rules), 1)
        self.assertEqual(counted, plain)


class TestIntentValidation(FirewallTestCase):
    def assert_invalid(self, field: str, delta: dict | None = None, invariant: dict | None = None) -> None:
        intent = {
            "delta": {
                "source_cidr": "10.20.0.0/16",
                "dst_port": 443,
                "proto": "tcp",
                "expected_action": "accept",
                **(delta or {}),
            },
            "security_invariants": [
                {
                    "dst_port": 22,
                    "proto": "tcp",
                    "must_be": "drop",
                    "except_source_cidr": "10.0.1.0/24",
                    **(invariant or {}),
                }
            ],
        }
        path = self.write(yaml.safe_dump(intent), "intent.yaml")
        with self.assertRaises(ValueError) as ctx:
            firewall.generate_lean_proof(FW / "rules_v1.iptables", FW / "rules_v2_good.iptables", path)
        self.assertIn(f"`{field}`", str(ctx.exception))

    def test_proto(self) -> None:
        for bad in ("sctp", "tcp := by sorry", 6, None):
            with self.subTest(bad=bad):
                self.assert_invalid("delta.proto", delta={"proto": bad})
                self.assert_invalid("security_invariants[0].proto", invariant={"proto": bad})

    def test_action(self) -> None:
        self.assert_invalid("delta.expected_action", delta={"expected_action": "allow"})
        self.assert_invalid("security_invariants[0].must_be", invariant={"must_be": "deny"})

    def test_port(self) -> None:
        for bad in (-1, 65536, "443", 443.5, True, None):
            with self.subTest(bad=bad):
                self.assert_invalid("delta.dst_port", delta={"dst_port": bad})
                self.assert_invalid("security_invariants[0].dst_port", invariant={"dst_port": bad})

    def test_addresses(self) -> None:
        for bad in ("10.20.0.0/33", "example.com", 10):
            with self.subTest(bad=bad):
                self.assert_invalid("delta.source_cidr", delta={"source_cidr": bad})
                self.assert_invalid(
                    "security_invariants[0].except_source_cidr", invariant={"except_source_cidr": bad}
                )
        self.assert_invalid("delta.source_cidr", delta={"source_cidr": None})
        self.assert_invalid("delta.witness_ip", delta={"witness_ip": "10.20.0.300"})

    def test_missing_delta(self) -> None:
        path = self.write("security_invariants: []\n", "intent.yaml")
        with self.assertRaisesRegex(ValueError, "`delta`"):
            firewall.generate_lean_proof(FW / "rules_v1.iptables", FW / "rules_v2_good.iptables", path)


class TestFailOpenRegression(FirewallTestCase):
    """A V2 that adds an unmodeled rule must not be verified without notice."""

    def test_raises_by_default(self) -> None:
        v2 = self.fail_open_v2()
        with self.assertRaisesRegex(UnsupportedFirewallRuleError, "NFQUEUE"):
            firewall.generate_lean_proof(FW / "rules_v1.iptables", v2, FW / "intent.yaml")
        with self.assertRaisesRegex(UnsupportedFirewallRuleError, "NFQUEUE"):
            firewall.extract_human_spec(v2)

    def test_listed_with_allow_skip(self) -> None:
        v2 = self.fail_open_v2()
        firewall.generate_lean_proof(FW / "rules_v1.iptables", v2, FW / "intent.yaml", allow_skip=True)
        skipped = firewall.list_skipped_rules(v2)
        self.assertEqual(len(skipped), 1)
        self.assertIn(UNMODELED, skipped[0])
        self.assertEqual(firewall.extract_human_spec(v2, allow_skip=True)["skipped_unmodeled_rules"], 1)

    def test_find_counterexamples_accepts_unmodeled_rules(self) -> None:
        cex = firewall.find_counterexamples(
            FW / "rules_v1.iptables", self.fail_open_v2(), FW / "intent.yaml", {"firewall_non_regression"}
        )
        self.assertEqual(cex, {})


class TestCli(FirewallTestCase):
    def run_cli(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        report = VerificationReport(domain="firewall", passed=True, elapsed_ms=0.0, obligations=[], raw_output="")
        with (
            mock.patch.object(cli, "run_lean_verification", return_value=report),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(err),
        ):
            code = cli.main(list(argv))
        return code, out.getvalue(), err.getvalue()

    def verify_args(self, v2: Path) -> list[str]:
        return ["verify", "firewall", str(FW / "rules_v1.iptables"), str(v2), str(FW / "intent.yaml")]

    def test_verify(self) -> None:
        args = self.verify_args(self.fail_open_v2())
        code, _, err = self.run_cli(*args)
        self.assertEqual(code, 2)
        self.assertIn("error:", err)
        code, out, _ = self.run_cli(*args, "--allow-skip")
        self.assertEqual(code, 0)
        self.assertIn(f"Skipped rule (V2): {UNMODELED}", out)
        self.assertEqual(
            out.splitlines()[-1], "The verdict holds only for the modeled subset (1 rule skipped)."
        )

    def test_verify_without_skipped_rules(self) -> None:
        _, out, _ = self.run_cli(*self.verify_args(FW / "rules_v2_good.iptables"), "--allow-skip")
        self.assertNotIn("modeled subset", out)

    def test_extract_keeps_stdout_parseable(self) -> None:
        v2 = str(self.fail_open_v2())
        self.assertEqual(self.run_cli("extract", "firewall", v2)[0], 2)
        code, out, err = self.run_cli("extract", "firewall", v2, "--allow-skip")
        self.assertEqual(code, 0)
        self.assertEqual(yaml.safe_load(out)["skipped_unmodeled_rules"], 1)
        self.assertIn(UNMODELED, err)
        self.assertIn("modeled subset (1 rule skipped)", err)

    def test_other_domains(self) -> None:
        conf = str(EX / "nginx" / "nginx_v1.conf")
        self.assertEqual(self.run_cli("extract", "nginx", conf)[0], 0)
        with self.assertRaises(SystemExit):
            self.run_cli("extract", "nginx", conf, "--allow-skip")


if __name__ == "__main__":
    unittest.main()

"""End-to-end verification test suite for lean-diff-proof across all 3 domains."""

from __future__ import annotations

import unittest
from pathlib import Path

from corpus import corpus_file

from lean_diff_proof.frontends import firewall, nginx, python_api
from lean_diff_proof.runner import run_lean_verification

ROOT = Path(__file__).resolve().parent.parent
EX = ROOT / "examples"


class TestLeanDiffProofE2E(unittest.TestCase):
    # --- Domain 1: Python API ---
    def test_python_api_extract_spec(self) -> None:
        spec = python_api.extract_human_spec(EX / "python_api" / "api_v1.py")
        self.assertEqual(spec["domain"], "python_api")
        self.assertIn("compute_quota", spec["endpoints"])
        self.assertIn("compute_rate_limit", spec["endpoints"])

    def test_python_api_good_passes(self) -> None:
        src, obs = python_api.generate_lean_proof(
            EX / "python_api" / "api_v1.py",
            EX / "python_api" / "api_v2_good.py",
            EX / "python_api" / "intent.yaml",
        )
        rep = run_lean_verification("python_api", src, obs)
        self.assertTrue(rep.passed, rep.raw_output)

    def test_python_api_noop_fails_effectiveness_only(self) -> None:
        src, obs = python_api.generate_lean_proof(
            EX / "python_api" / "api_v1.py",
            EX / "python_api" / "api_v2_noop.py",
            EX / "python_api" / "intent.yaml",
        )
        rep = run_lean_verification("python_api", src, obs)
        self.assertFalse(rep.passed)
        by_name = {o.name: o.passed for o in rep.obligations}
        self.assertTrue(by_name["compute_quota_safety"])
        self.assertFalse(by_name["compute_quota_effectiveness"])
        self.assertTrue(by_name["compute_quota_non_regression"])
        self.assertTrue(by_name["compute_rate_limit_untouched_equiv"])

    def test_python_api_overflow_fails_effectiveness(self) -> None:
        src, obs = python_api.generate_lean_proof(
            EX / "python_api" / "api_v1.py",
            EX / "python_api" / "api_v2_overflow.py",
            EX / "python_api" / "intent.yaml",
        )
        rep = run_lean_verification("python_api", src, obs)
        self.assertFalse(rep.passed)
        by_name = {o.name: o.passed for o in rep.obligations}
        self.assertFalse(by_name["compute_quota_effectiveness"])

    def test_python_api_indirect_regression_fails_untouched(self) -> None:
        src, obs = python_api.generate_lean_proof(
            EX / "python_api" / "api_v1.py",
            EX / "python_api" / "api_v2_regression.py",
            EX / "python_api" / "intent.yaml",
        )
        rep = run_lean_verification("python_api", src, obs)
        self.assertFalse(rep.passed)
        by_name = {o.name: o.passed for o in rep.obligations}
        self.assertTrue(by_name["compute_quota_safety"])
        self.assertTrue(by_name["compute_quota_effectiveness"])
        self.assertFalse(by_name["compute_rate_limit_untouched_equiv"])

    # --- Domain 2: Firewall (iptables) ---
    def test_firewall_extract_spec(self) -> None:
        spec = firewall.extract_human_spec(EX / "firewall" / "rules_v1.iptables")
        self.assertEqual(spec["default_policy"], "DROP")
        self.assertEqual(len(spec["rules"]), 4)

    def test_firewall_good_passes(self) -> None:
        src, obs = firewall.generate_lean_proof(
            EX / "firewall" / "rules_v1.iptables",
            EX / "firewall" / "rules_v2_good.iptables",
            EX / "firewall" / "intent.yaml",
        )
        rep = run_lean_verification("firewall", src, obs)
        self.assertTrue(rep.passed, rep.raw_output)

    def test_firewall_shadowed_fails_safety_and_effectiveness(self) -> None:
        src, obs = firewall.generate_lean_proof(
            EX / "firewall" / "rules_v1.iptables",
            EX / "firewall" / "rules_v2_shadowed.iptables",
            EX / "firewall" / "intent.yaml",
        )
        rep = run_lean_verification("firewall", src, obs)
        self.assertFalse(rep.passed)
        by_name = {o.name: o.passed for o in rep.obligations}
        self.assertFalse(by_name["firewall_delta_safety"])
        self.assertFalse(by_name["firewall_effectiveness"])
        self.assertTrue(by_name["firewall_non_regression"])

    def test_firewall_public_leak_fails_non_regression(self) -> None:
        src, obs = firewall.generate_lean_proof(
            EX / "firewall" / "rules_v1.iptables",
            EX / "firewall" / "rules_v2_leak.iptables",
            EX / "firewall" / "intent.yaml",
        )
        rep = run_lean_verification("firewall", src, obs)
        self.assertFalse(rep.passed)
        by_name = {o.name: o.passed for o in rep.obligations}
        self.assertTrue(by_name["firewall_delta_safety"])
        self.assertFalse(by_name["firewall_non_regression"])

    # --- Domain 3: Nginx (nginx.conf) ---
    def test_nginx_extract_spec(self) -> None:
        spec = nginx.extract_human_spec(EX / "nginx" / "nginx_v1.conf")
        self.assertEqual(len(spec["routes"]), 4)

    def test_nginx_good_passes(self) -> None:
        src, obs = nginx.generate_lean_proof(
            EX / "nginx" / "nginx_v1.conf",
            EX / "nginx" / "nginx_v2_good.conf",
            EX / "nginx" / "intent.yaml",
        )
        rep = run_lean_verification("nginx", src, obs)
        self.assertTrue(rep.passed, rep.raw_output)

    def test_nginx_broken_auth_fails_invariant_and_non_regression(self) -> None:
        src, obs = nginx.generate_lean_proof(
            EX / "nginx" / "nginx_v1.conf",
            EX / "nginx" / "nginx_v2_broken_auth.conf",
            EX / "nginx" / "intent.yaml",
        )
        rep = run_lean_verification("nginx", src, obs)
        self.assertFalse(rep.passed)
        by_name = {o.name: o.passed for o in rep.obligations}
        self.assertFalse(by_name["nginx_security_invariant_1"])
        self.assertFalse(by_name["nginx_non_regression"])
        cexs = nginx.find_counterexamples(
            EX / "nginx" / "nginx_v1.conf",
            EX / "nginx" / "nginx_v2_broken_auth.conf",
            EX / "nginx" / "intent.yaml",
            {"nginx_security_invariant_1", "nginx_non_regression"},
        )
        self.assertIn("/admin", cexs["nginx_non_regression"])

    # --- TCB Semantic Fidelity & nftables ---
    def test_python_floor_div_mod_negative_semantics(self) -> None:
        """Verify Python `//` and `%` compile to Lean `Int.fdiv`/`Int.fmod` (exact on negatives)."""
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            v1 = td / "div_v1.py"
            v2 = td / "div_v2.py"
            intent = td / "intent.yaml"
            code = (
                "def api_endpoint(f): return f\n"
                "@api_endpoint\n"
                "def bucket(x: int) -> int:\n"
                "    return (x // 2) + (x % 2)\n"
            )
            v1.write_text(code, encoding="utf-8")
            v2.write_text(code, encoding="utf-8")
            intent.write_text("changed_endpoints: {}\n", encoding="utf-8")
            src, obs = python_api.generate_lean_proof(v1, v2, intent)
            self.assertIn("Int.fdiv", src)
            self.assertIn("Int.fmod", src)
            # Also assert exact concrete negative evaluation matches Python (-7 // 2 = -4, -7 % 2 = 1)
            src += "\ntheorem neg_floor_check : V1.bucket (-7) = (-3 : Int) := by decide\n"
            rep = run_lean_verification("python_api", src, obs)
            self.assertTrue(rep.passed, rep.raw_output)

    def test_nftables_syntax_supported(self) -> None:
        """Verify modern nftables syntax parses and verifies end-to-end."""
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            v1 = td / "v1.nft"
            v2 = td / "v2.nft"
            intent = td / "intent.yaml"
            v1.write_text(
                "table inet filter {\n"
                "  chain input {\n"
                "    type filter hook input priority 0; policy drop;\n"
                "    ip saddr 10.0.1.0/24 tcp dport 22 accept\n"
                "    drop\n"
                "  }\n"
                "}\n",
                encoding="utf-8",
            )
            v2.write_text(
                "table inet filter {\n"
                "  chain input {\n"
                "    type filter hook input priority 0; policy drop;\n"
                "    ip saddr 10.0.1.0/24 tcp dport 22 accept\n"
                "    ip saddr 10.20.0.0/16 tcp dport 443 accept\n"
                "    drop\n"
                "  }\n"
                "}\n",
                encoding="utf-8",
            )
            intent.write_text(
                "delta:\n"
                "  source_cidr: '10.20.0.0/16'\n"
                "  dst_port: 443\n"
                "  proto: tcp\n"
                "  expected_action: accept\n",
                encoding="utf-8",
            )
            src, obs = firewall.generate_lean_proof(v1, v2, intent)
            rep = run_lean_verification("firewall", src, obs)
            self.assertTrue(rep.passed, rep.raw_output)

    def test_real_world_diekmann_veroneau_firewall(self) -> None:
        """Verify evolutions on real-world 261-rule production firewall (Diekmann dataset)."""
        import tempfile

        v1 = corpus_file("config_veroneau.net/iptables-save")
        ir = firewall.parse_iptables(v1, allow_skip=True)
        self.assertGreaterEqual(len(ir.rules), 250)
        text = v1.read_text(encoding="utf-8")
        anchor = "-A INPUT -j REJECT --reject-with icmp-port-unreachable"

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            intent = td / "intent.yaml"
            intent.write_text(
                "delta:\n"
                "  source_cidr: '10.50.0.0/16'\n"
                "  dst_port: 8443\n"
                "  proto: tcp\n"
                "  expected_action: accept\n"
                "  preserve_earlier_rules: true\n",
                encoding="utf-8",
            )

            # 1. Valid evolution
            v2_good = td / "v2_good.ipt"
            v2_good.write_text(
                text.replace(anchor, "-A INPUT -p tcp -s 10.50.0.0/16 --dport 8443 -j ACCEPT\n" + anchor),
                encoding="utf-8",
            )
            src, obs = firewall.generate_lean_proof(v1, v2_good, intent, allow_skip=True)
            rep_good = run_lean_verification("firewall", src, obs)
            self.assertTrue(rep_good.passed, rep_good.raw_output)

            # 2. Public leak bug
            v2_leak = td / "v2_leak.ipt"
            v2_leak.write_text(
                text.replace(anchor, "-A INPUT -p tcp --dport 8443 -j ACCEPT\n" + anchor),
                encoding="utf-8",
            )
            src, obs = firewall.generate_lean_proof(v1, v2_leak, intent, allow_skip=True)
            rep_leak = run_lean_verification("firewall", src, obs)
            self.assertFalse(rep_leak.passed)
            cexs = firewall.find_counterexamples(v1, v2_leak, intent, {"firewall_non_regression"})
            self.assertIn("8443/tcp", cexs["firewall_non_regression"])

    # --- P0 + P1 Verification Tests (Argon Review Roadmap) ---
    def test_firewall_fail_closed_and_negation(self) -> None:
        """Fail-closed TCB: `! -s` preserves polarity; unmodeled flags raise by default."""
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            p_neg = td / "neg.ipt"
            p_neg.write_text("-P INPUT ACCEPT\n-A INPUT ! -s 10.0.0.0/8 -j DROP\n", encoding="utf-8")
            ir = firewall.parse_iptables(p_neg)
            self.assertEqual(len(ir.rules), 1)
            self.assertTrue(ir.rules[0].src_negated)
            self.assertEqual(ir.rules[0].src_cidr, "10.0.0.0/8")

            p_bad = td / "bad.ipt"
            p_bad.write_text(
                "-P INPUT ACCEPT\n-A INPUT -p icmp -j NFQUEUE --queue-num 0\n", encoding="utf-8"
            )
            with self.assertRaises(firewall.UnsupportedFirewallRuleError):
                firewall.parse_iptables(p_bad)
            ir_skip = firewall.parse_iptables(p_bad, allow_skip=True)
            self.assertEqual(len(ir_skip.rules), 0)
            self.assertEqual(len(ir_skip.skipped_rules), 1)

    def test_firewall_windowed_multi_rule_diff(self) -> None:
        """P1: Windowed multi-rule patch inside a 100-rule firewall certifies in O(|mid|)."""
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            pre = ["-P INPUT DROP"] + [
                f"-A INPUT -p tcp -s 10.{(i//250)+1}.{(i%250)+1}.0/24 --dport {8000+i} -j ACCEPT"
                for i in range(96)
            ]
            suf = ["-A INPUT -j DROP"]
            v1 = td / "v1.ipt"
            v2 = td / "v2.ipt"
            v1.write_text("\n".join(pre + ["-A INPUT -p tcp -s 10.200.0.0/16 --dport 443 -j DROP"] + suf) + "\n")
            v2.write_text("\n".join(pre + ["-A INPUT -p tcp -s 10.200.0.0/16 --dport 443 -j ACCEPT"] + suf) + "\n")
            intent = td / "intent.yaml"
            intent.write_text(
                "delta:\n  source_cidr: '10.200.0.0/16'\n  dst_port: 443\n  proto: tcp\n  expected_action: accept\n"
            )
            src, obs = firewall.generate_lean_proof(v1, v2, intent)
            self.assertIn("evalChain_window_congr", src)
            rep = run_lean_verification("firewall", src, obs)
            self.assertTrue(rep.passed, rep.raw_output)

    def test_firewall_non_disjoint_blocklist_then_allow(self) -> None:
        """P1: Allow 31.214.0.0/16 behind real Diekmann blocklist containing 31.214.133.16/32 REJECT."""
        import tempfile

        v1 = corpus_file("config_veroneau.net/iptables-save")
        text = v1.read_text(encoding="utf-8")
        anchor = "-A INPUT -j REJECT --reject-with icmp-port-unreachable"
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            v2 = td / "v2_overlap.ipt"
            v2.write_text(
                text.replace(anchor, "-A INPUT -p tcp -s 31.214.0.0/16 --dport 8443 -j ACCEPT\n" + anchor)
            )
            intent = td / "intent.yaml"
            intent.write_text(
                "delta:\n"
                "  source_cidr: '31.214.0.0/16'\n"
                "  dst_port: 8443\n"
                "  proto: tcp\n"
                "  expected_action: accept\n"
                "  preserve_earlier_rules: true\n"
            )
            src, obs = firewall.generate_lean_proof(v1, v2, intent, allow_skip=True)
            self.assertIn("evalChain_skip_unmatched_prefix", src)
            rep = run_lean_verification("firewall", src, obs)
            self.assertTrue(rep.passed, rep.raw_output)

    def test_firewall_security_invariant_on_200_rules(self) -> None:
        """P0 #3: O(N) decidable security_invariant on a 200-rule firewall passes in <1s."""
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            base = ["-P INPUT DROP", "-A INPUT -p tcp -s 10.0.1.0/24 --dport 22 -j ACCEPT"] + [
                f"-A INPUT -p tcp -s 10.{(i//250)+1}.{(i%250)+1}.0/24 --dport {8000+i} -j ACCEPT"
                for i in range(197)
            ]
            v1, v2 = td / "v1.ipt", td / "v2.ipt"
            v1.write_text("\n".join(base + ["-A INPUT -j DROP"]) + "\n")
            v2.write_text("\n".join(base + ["-A INPUT -p tcp -s 10.200.0.0/16 --dport 443 -j ACCEPT", "-A INPUT -j DROP"]) + "\n")
            intent = td / "intent.yaml"
            intent.write_text(
                "delta:\n  source_cidr: '10.200.0.0/16'\n  dst_port: 443\n  proto: tcp\n  expected_action: accept\n"
                "security_invariants:\n  - dst_port: 22\n    proto: tcp\n    must_be: drop\n    except_source_cidr: '10.0.1.0/24'\n"
            )
            src, obs = firewall.generate_lean_proof(v1, v2, intent)
            self.assertIn("evalChain_invariant_decide", src)
            rep = run_lean_verification("firewall", src, obs)
            self.assertTrue(rep.passed, rep.raw_output)

    def test_nginx_abstracts_regex_and_multiserver(self) -> None:
        """Regex (~, ~*), ^~, multi-server and nested blocks are accepted and abstracted."""
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)

            def parse(name: str, content: str) -> nginx.NginxIR:
                p = td / name
                p.write_text(content, encoding="utf-8")
                return nginx.parse_nginx_conf(p)

            regex = parse("regex.conf", "server { location ~ \\.php$ { proxy_pass http://php; } }")
            self.assertEqual(regex.servers[0].regexes(), [("\\.php$", False)])
            self.assertEqual(regex.eval_request("/a.php", 0, False), "HTTP 404")
            matching = [("\\.php$", False)]
            self.assertEqual(
                regex.eval_request("/a.php", 0, False, matching=matching), "proxy_pass(http://php)"
            )

            pref = parse("pref.conf", "server { location ^~ /static/ { proxy_pass http://cdn; } }")
            self.assertEqual(pref.locations[0].kind, nginx.NO_REGEX)
            self.assertEqual(pref.eval_request("/static/x", 0, False), "proxy_pass(http://cdn)")

            multi = parse(
                "multi.conf", "server { location / { return 200; } } server { location / { return 404; } }"
            )
            self.assertEqual(multi.eval_request("/", 0, False, server=0), "HTTP 200")
            self.assertEqual(multi.eval_request("/", 0, False, server=1), "HTTP 404")

            nested = parse("nested.conf", "server { location / { if ($x) { return 403; } } }")
            self.assertTrue(nested.locations[0].opaque)
            self.assertIn("`if`", nested.locations[0].opaque_reason)
            self.assertEqual(nested.eval_request("/", 0, False), nginx.UNMODELED)

    def test_nginx_prefix_route_and_shrinking_limit(self) -> None:
        """P0 #3 + P1: Prefix-match route (`location /api/upload`), shrinking 16g->4g, and O(N) security invariant."""
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            blocks = [f"  location = /svc/r_{i} {{ proxy_pass http://s_{i}; }}" for i in range(47)]
            v1_txt = (
                "server {\n"
                + "\n".join(blocks)
                + "\n  location /api/upload { client_max_body_size 16g; proxy_pass http://upload_service; }\n"
                + "  location = /admin { auth_basic \"Admin\"; auth_basic_user_file /etc/nginx/htpasswd; proxy_pass http://admin_service; }\n"
                + "  location / { proxy_pass http://web_backend; }\n}\n"
            )
            v2_txt = v1_txt.replace("client_max_body_size 16g;", "client_max_body_size 4g;")
            f1, f2, intent = td / "v1.conf", td / "v2.conf", td / "intent.yaml"
            f1.write_text(v1_txt)
            f2.write_text(v2_txt)
            intent.write_text(
                "delta:\n  path: '/api/upload'\n  old_max_body: '16g'\n  new_max_body: '4g'\n  expected_upstream: 'http://upload_service'\n"
                "security_invariants:\n  - path: '/admin'\n    unauthenticated_status: 401\n"
            )
            src, obs = nginx.generate_lean_proof(f1, f2, intent)
            self.assertIn("evalNginx_select_target_decide", src)
            rep = run_lean_verification("nginx", src, obs)
            self.assertTrue(rep.passed, rep.raw_output)

    def test_python_bool_prop_mode_and_ssa_reassignment(self) -> None:
        """P0 #2 + P2: Bool params in prop_mode and sequential SSA if-reassignment."""
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            v1, v2, intent = td / "v1.py", td / "v2.py", td / "intent.yaml"
            v1.write_text(
                "def api_endpoint(f): return f\n"
                "def clamp_int(x: int, lo: int, hi: int) -> int: return max(lo, min(x, hi))\n"
                "@api_endpoint\n"
                "def quota(req: int, is_pro: bool) -> int:\n"
                "    if is_pro:\n"
                "        cap = 4_000_000_000\n"
                "    else:\n"
                "        cap = 1_000_000_000\n"
                "    return clamp_int(req, 0, cap)\n"
            )
            v2.write_text(v1.read_text().replace("4_000_000_000", "16_000_000_000"))
            intent.write_text(
                "changed_endpoints:\n"
                "  quota:\n"
                "    valid_input: 'req >= 0'\n"
                "    changed_from: [0, 4000000000]\n"
                "    output_range: [0, 16000000000]\n"
                "    unchanged_when: 'not is_pro or req <= 4000000000'\n"
            )
            src, obs = python_api.generate_lean_proof(v1, v2, intent)
            self.assertIn("CertifiedEvolution", src)
            rep = run_lean_verification("python_api", src, obs)
            self.assertTrue(rep.passed, rep.raw_output)

            # Also verify omitting `unchanged_when` raises ValueError (no silent Stage 2 skip!)
            bad_intent = td / "bad_intent.yaml"
            bad_intent.write_text(
                "changed_endpoints:\n  quota:\n    changed_from: [0, 4000000000]\n    output_range: [0, 16000000000]\n"
            )
            with self.assertRaises(ValueError):
                python_api.generate_lean_proof(v1, v2, bad_intent)


if __name__ == "__main__":
    unittest.main()

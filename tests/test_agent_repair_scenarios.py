"""Scripted draft, counterexample and repair scenarios in the three domains. No model is involved:
each test replays the drafts of a fictional agent and checks the verdicts of the symbolic checker."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from lean_diff_proof import symbolic


class TestScriptedRepairScenarios(unittest.TestCase):
    def _check(self, domain: str, ext: str, v1: str, v2: str, intent: str) -> symbolic.SymbolicReport:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            p1, p2, pi = d / f"v1.{ext}", d / f"v2.{ext}", d / "intent.yaml"
            p1.write_text(v1, encoding="utf-8")
            p2.write_text(v2, encoding="utf-8")
            pi.write_text(intent, encoding="utf-8")
            return symbolic.check(symbolic.load(domain, p1, p2, pi))

    def test_python_agent_repairs_32bit_wrap_and_discount_bypass(self) -> None:
        v1 = (
            "def api_endpoint(fn):\n    return fn\n\n"
            "def clamp_int(x: int, lo: int, hi: int) -> int:\n    return max(lo, min(x, hi))\n\n"
            "def legacy_u32(x: int) -> int:\n    return x % 4294967296\n\n"
            "@api_endpoint\n"
            "def compute_quota(req: int, tier: str) -> int:\n"
            "    raw = clamp_int(req, 0, 1_000_000_000) if tier == 'free' else clamp_int(req, 0, 4_000_000_000)\n"
            "    return legacy_u32(raw)\n"
        )
        intent = (
            "changed_endpoints:\n"
            "  compute_quota:\n"
            "    valid_input: 'req >= 0'\n"
            "    changed_from: [0, 4000000000]\n"
            "    output_range: [0, 16000000000]\n"
            "    unchanged_when: \"tier == 'free' or tier == 'pro' or req <= 4000000000\"\n"
            "    delta_output: 'min(req, 16000000000)'\n"
        )
        # Iteration 1: agent widens clamp to 16 GB for enterprise, forgets `legacy_u32` (passes 4.1 GB smoke test!)
        v2_iter1 = (
            "def api_endpoint(fn):\n    return fn\n\n"
            "def clamp_int(x: int, lo: int, hi: int) -> int:\n    return max(lo, min(x, hi))\n\n"
            "def legacy_u32(x: int) -> int:\n    return x % 4294967296\n\n"
            "@api_endpoint\n"
            "def compute_quota(req: int, tier: str) -> int:\n"
            "    if tier == 'free':\n        raw = clamp_int(req, 0, 1_000_000_000)\n"
            "    elif tier == 'pro':\n        raw = clamp_int(req, 0, 4_000_000_000)\n"
            "    else:\n        raw = clamp_int(req, 0, 16_000_000_000)\n"
            "    return legacy_u32(raw)\n"
        )
        # Flatten elif for Frontend A as an agent fixes after syntax/subset check
        v2_iter1_clean = v2_iter1.replace(
            "    if tier == 'free':\n        raw = clamp_int(req, 0, 1_000_000_000)\n"
            "    elif tier == 'pro':\n        raw = clamp_int(req, 0, 4_000_000_000)\n"
            "    else:\n        raw = clamp_int(req, 0, 16_000_000_000)\n"
            "    return legacy_u32(raw)\n",
            "    if tier == 'free':\n        return legacy_u32(clamp_int(req, 0, 1_000_000_000))\n"
            "    if tier == 'pro':\n        return legacy_u32(clamp_int(req, 0, 4_000_000_000))\n"
            "    return legacy_u32(clamp_int(req, 0, 16_000_000_000))\n",
        )
        rep1 = self._check("python_api", "py", v1, v2_iter1_clean, intent)
        self.assertFalse(rep1.passed)
        failed1 = {o.name for o in rep1.obligations if not o.passed}
        self.assertIn("compute_quota_effectiveness", failed1)

        # Iteration 2: agent removes `legacy_u32` on the return paths after reading tightness/exact failure -> certified
        v2_iter2 = v2_iter1_clean.replace("return legacy_u32(", "return (")
        rep2 = self._check("python_api", "py", v1, v2_iter2, intent)
        self.assertFalse(rep2.unsupported)
        self.assertTrue(rep2.passed, rep2.raw_output)

    def test_firewall_agent_repairs_shadowed_subchain_and_wildcard_leak(self) -> None:
        v1 = (
            "*filter\n:INPUT DROP [0:0]\n:FORWARD DROP [0:0]\n:OUTPUT ACCEPT [0:0]\n"
            "-A INPUT -i lo -j ACCEPT\n"
            "-A INPUT -i wan+ -j DROP\n"
            "-A INPUT -j DROP\nCOMMIT\n"
        )
        intent = (
            "chain: INPUT\n"
            "changes:\n"
            "  - in_interface: wan0\n"
            "    source_cidr: 203.0.113.0/24\n"
            "    proto: udp\n"
            "    dst_port: 51820\n"
            "    from: drop\n"
            "    to: accept\n"
        )
        # Iteration 1: placed after `-i wan+ -j DROP` -> shadowed (effectiveness fails)
        v2_iter1 = v1.replace(
            "-A INPUT -i wan+ -j DROP\n",
            "-A INPUT -i wan+ -j DROP\n-A INPUT -i wan0 -p udp -s 203.0.113.0/24 --dport 51820 -j ACCEPT\n",
        )
        rep1 = self._check("firewall", "iptables", v1, v2_iter1, intent)
        self.assertFalse(rep1.passed)

        # Iteration 2: placed before `-i wan+`, but agent used `-i wan+` instead of `-i wan0` -> non-regression fails on `wan1`/`wanx`
        v2_iter2 = v1.replace(
            "-A INPUT -i wan+ -j DROP\n",
            "-A INPUT -i wan+ -p udp -s 203.0.113.0/24 --dport 51820 -j ACCEPT\n-A INPUT -i wan+ -j DROP\n",
        )
        rep2 = self._check("firewall", "iptables", v1, v2_iter2, intent)
        self.assertFalse(rep2.passed)
        cx = " ".join(o.counterexample or "" for o in rep2.obligations if not o.passed)
        self.assertIn("wan", cx)

        # Iteration 3: scoped to `-i wan0` before `-i wan+ -j DROP` -> certified
        v2_iter3 = v1.replace(
            "-A INPUT -i wan+ -j DROP\n",
            "-A INPUT -i wan0 -p udp -s 203.0.113.0/24 --dport 51820 -j ACCEPT\n-A INPUT -i wan+ -j DROP\n",
        )
        rep3 = self._check("firewall", "iptables", v1, v2_iter3, intent)
        self.assertTrue(rep3.passed, rep3.raw_output)

    def test_nginx_agent_repairs_plain_prefix_shadowed_by_regex(self) -> None:
        v1 = (
            "server {\n"
            "    client_max_body_size 1m;\n"
            "    location ~* \\.(json|csv)$ { return 403; }\n"
            "    location /api/ { proxy_pass http://api_svc; }\n"
            "    location / { proxy_pass http://web_svc; }\n"
            "}\n"
        )
        intent = (
            "changes:\n"
            "  - path_prefix: /api/bulk/\n"
            "    body_up_to: 1m\n"
            "    from: [proxy http://api_svc, status 403]\n"
            "    to: proxy http://bulk_svc\n"
            "  - path_prefix: /api/bulk/\n"
            "    body_larger_than: 1m\n"
            "    body_up_to: 50m\n"
            "    from: [status 403, status 413]\n"
            "    to: proxy http://bulk_svc\n"
            "  - path_prefix: /api/bulk/\n"
            "    body_larger_than: 50m\n"
            "    from: status 403\n"
            "    to: status 413\n"
            "    partial: true\n"
            "  - path: /api/bulk\n"
            "    body_up_to: 1m\n"
            "    from: proxy http://api_svc\n"
            "    to: status 301\n"
            "  - path: /api/bulk\n"
            "    body_larger_than: 1m\n"
            "    body_up_to: 50m\n"
            "    from: status 413\n"
            "    to: status 301\n"
            "  - path: /api/bulk\n"
            "    body_larger_than: 50m\n"
            "    from: status 413\n"
            "    to: status 301\n"
            "    partial: true\n"
        )
        # Iteration 1: plain prefix `location /api/bulk/` loses to `location ~* \.(json|csv)$` on `/api/bulk/a.json`!
        v2_iter1 = v1.replace(
            "    location /api/ {",
            "    location /api/bulk/ { client_max_body_size 50m; proxy_pass http://bulk_svc; }\n    location /api/ {",
        )
        rep1 = self._check("nginx", "conf", v1, v2_iter1, intent)
        self.assertFalse(rep1.passed)

        # Iteration 2: `location ^~ /api/bulk/` overrides regex locations -> certified!
        v2_iter2 = v2_iter1.replace("location /api/bulk/", "location ^~ /api/bulk/")
        rep2 = self._check("nginx", "conf", v1, v2_iter2, intent)
        self.assertTrue(rep2.passed, rep2.raw_output)


if __name__ == "__main__":
    unittest.main()

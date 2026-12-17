"""Tests for the nginx phase order, unlimited body sizes and authentication invariants."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from lean_diff_proof.frontends import nginx
from lean_diff_proof.runner import VerificationReport, run_lean_verification

USER_FILE = "auth_basic_user_file /etc/nginx/htpasswd;"
AUTH = f'auth_basic "Private"; {USER_FILE}'

PHASES_CONF = f"""
server {{
    client_max_body_size 1k;
    location = /auth {{ {AUTH} proxy_pass http://backend; }}
    location = /return {{ return 200; }}
    location = /auth-return {{ {AUTH} return 200; }}
    location = /unlimited {{ client_max_body_size 0; proxy_pass http://backend; }}
    location = /proxy {{ proxy_pass http://backend; }}
    location = /none {{ }}
}}
"""

PROXIED = "proxy_pass(http://backend)"

# (path, body size, has_auth, has_content_length, outcome)
# The first seven rows were measured on nginx 1.30.6. A 200 there is the backend's answer
# for `/unlimited`, which the model represents as `proxy_pass`.
PHASE_ROWS = [
    ("/auth", 2048, False, True, "HTTP 413"),
    ("/auth", 10, False, True, "HTTP 401"),
    ("/auth", 2048, False, False, "HTTP 401"),
    ("/return", 2048, False, True, "HTTP 413"),
    ("/return", 2048, False, False, "HTTP 200"),
    ("/auth-return", 10, False, True, "HTTP 200"),
    ("/unlimited", 2048, False, True, PROXIED),
    # Remaining steps of the model.
    ("/auth", 2048, True, False, "HTTP 413"),
    ("/auth", 1024, True, True, PROXIED),
    ("/unlimited", 2048, False, False, PROXIED),
    ("/proxy", 2048, False, False, "HTTP 413"),
    ("/none", 10, False, True, "HTTP 404"),
]

V1 = f"""
server {{
    location = /api/upload {{ client_max_body_size 4g; proxy_pass http://upload_service; }}
    location = /admin {{ {AUTH} proxy_pass http://admin_service; }}
    location / {{ proxy_pass http://web_backend; }}
}}
"""

INVARIANT = "security_invariants:\n  - path: '/admin'\n    unauthenticated_status: 401\n"


def make_intent(old: str, new: str, invariants: str = INVARIANT) -> str:
    return (
        f"delta:\n  path: '/api/upload'\n  old_max_body: '{old}'\n  new_max_body: '{new}'\n"
        f"  expected_upstream: 'http://upload_service'\n{invariants}"
    )


class NginxPhasesTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def write(self, name: str, content: str) -> Path:
        path = self.dir / name
        path.write_text(content, encoding="utf-8")
        return path

    def parse(self, content: str) -> nginx.NginxIR:
        return nginx.parse_nginx_conf(self.write("nginx.conf", content))

    def verify(
        self, v1: str, v2: str, intent: str, compositional: bool = True
    ) -> tuple[str, VerificationReport]:
        src, obligations = nginx.generate_lean_proof(
            self.write("v1.conf", v1),
            self.write("v2.conf", v2),
            self.write("intent.yaml", intent),
            compositional=compositional,
        )
        return src, run_lean_verification("nginx", src, obligations)

    def counterexamples(self, *failed: str) -> dict[str, str]:
        """Counterexamples for the files of the last `verify` call."""
        return nginx.find_counterexamples(
            self.dir / "v1.conf", self.dir / "v2.conf", self.dir / "intent.yaml", set(failed)
        )


class TestPhaseOrder(NginxPhasesTestCase):
    def test_python_evaluator(self) -> None:
        ir = self.parse(PHASES_CONF)
        for path, size, auth, content_length, expected in PHASE_ROWS:
            with self.subTest(path=path, size=size, auth=auth, content_length=content_length):
                self.assertEqual(ir.eval_request(path, size, auth, content_length), expected)

    def test_lean_model(self) -> None:
        ir = self.parse(PHASES_CONF)
        parts = [
            "import DiffProve.Http",
            "open DiffProve.Http",
            nginx._emit_loc_list("locs", ir.locations),
        ]
        obligations = []
        for idx, (path, size, auth, content_length, expected) in enumerate(PHASE_ROWS):
            if expected == PROXIED:
                outcome = 'HttpOutcome.proxyPass "http://backend"'
            else:
                outcome = f"HttpOutcome.status {expected.removeprefix('HTTP ')}"
            request = f'⟨"{path}", Method.POST, {size}, {str(auth).lower()}, {str(content_length).lower()}⟩'
            parts.append(f"theorem row_{idx} : evalNginx locs {request} = {outcome} := by decide")
            obligations.append((f"row_{idx}", "Phase order", f"{path} {size} {auth} {content_length}"))
        report = run_lean_verification("nginx", "\n".join(parts) + "\n", obligations)
        self.assertTrue(report.passed, report.raw_output)


class TestUserFile(NginxPhasesTestCase):
    def test_auth_without_user_file_is_rejected(self) -> None:
        for content in (
            'server { location /a { auth_basic "Private"; } }',
            'server { auth_basic "Private"; location /a { } location / { auth_basic off; } }',
            'http { auth_basic "Private"; server { location /a { } } }',
            f'server {{ auth_basic "Private"; location /a {{ {USER_FILE} }} }}',
            f'server {{ location /a {{ auth_basic "Private"; }} location /b {{ {USER_FILE} }} }}',
            'server { location /a { auth_basic "Private"; auth_basic_user_file ""; } }',
        ):
            with self.subTest(content=content):
                with self.assertRaisesRegex(nginx.UnsupportedNginxConfigError, "auth_basic_user_file"):
                    self.parse(content)

    def test_user_file_is_inherited_separately(self) -> None:
        for content in (
            f'http {{ {USER_FILE} server {{ location /a {{ auth_basic "Private"; }} }} }}',
            f'server {{ {USER_FILE} location /a {{ auth_basic "Private"; }} }}',
            f'http {{ auth_basic "Private"; server {{ {USER_FILE} location /a {{ }} }} }}',
            f'server {{ auth_basic "Private"; location /a {{ {USER_FILE} }} location / {{ auth_basic off; }} }}',
        ):
            with self.subTest(content=content):
                loc = self.parse(content).select_location("/a")
                self.assertIsNotNone(loc)
                self.assertTrue(loc.require_auth)

    def test_user_file_alone_does_not_enable_auth(self) -> None:
        ir = self.parse(f"server {{ {USER_FILE} location /a {{ return 200; }} }}")
        self.assertEqual([loc.require_auth for loc in ir.locations], [False])

    def test_removing_the_user_file_is_rejected(self) -> None:
        v2 = V1.replace("4g", "16g").replace(USER_FILE, "")
        with self.assertRaisesRegex(nginx.UnsupportedNginxConfigError, "auth_basic_user_file"):
            self.verify(V1, v2, make_intent("4g", "16g"))


class TestUnlimitedBodySize(NginxPhasesTestCase):
    def test_human_spec(self) -> None:
        path = self.write("nginx.conf", PHASES_CONF)
        limits = {r["path"]: r["max_body_bytes"] for r in nginx.extract_human_spec(path)["routes"]}
        self.assertEqual(limits["/unlimited"], "unlimited")
        self.assertEqual(limits["/auth"], 1024)

    def test_changes_to_and_from_unlimited_verify(self) -> None:
        for old, new in (("4g", "0"), ("0", "4g")):
            for compositional in (True, False):
                with self.subTest(old=old, new=new, compositional=compositional):
                    v1, v2 = V1.replace("4g", old), V1.replace("4g", new)
                    _, report = self.verify(v1, v2, make_intent(old, new), compositional)
                    self.assertTrue(report.passed, report.raw_output)

    def test_unlimited_intent_rejects_a_finite_limit(self) -> None:
        _, report = self.verify(V1, V1.replace("4g", "16g"), make_intent("4g", "0"))
        by_name = {o.name: o.passed for o in report.obligations}
        self.assertFalse(by_name["nginx_delta_safety"])

    def test_intent_without_change_is_rejected(self) -> None:
        conf = V1.replace("4g", "0")
        with self.assertRaisesRegex(ValueError, "unlimited"):
            self.verify(conf, conf, make_intent("0", "0"))


class TestSecurityInvariant(NginxPhasesTestCase):
    def test_certificate_contains_the_invariants(self) -> None:
        invariants = INVARIANT + "  - path: '/internal'\n    unauthenticated_status: 403\n"
        extra = "location = /internal { client_max_body_size 0; return 403; }\n    location / {"
        v1 = V1.replace("location / {", extra)
        for compositional in (True, False):
            with self.subTest(compositional=compositional):
                src, report = self.verify(
                    v1, v1.replace("4g", "16g"), make_intent("4g", "16g", invariants), compositional
                )
                self.assertTrue(report.passed, report.raw_output)
                self.assertNotIn("with_invariants", " ".join(o.name for o in report.obligations))
                certificate = src[src.index("theorem evolution_certified_with_invariants"):]
                self.assertIn("CertifiedEvolution nginxContract ∧", certificate)
                self.assertIn('req.path = "/admin"', certificate)
                self.assertIn("req.bodySize ≤ 1048576 → v2Eval req = HttpOutcome.status 401", certificate)
                self.assertIn('req.path = "/internal"', certificate)

    def test_no_extended_certificate_without_invariants(self) -> None:
        src, _ = nginx.generate_lean_proof(
            self.write("v1.conf", V1),
            self.write("v2.conf", V1.replace("4g", "16g")),
            self.write("intent.yaml", make_intent("4g", "16g", "")),
        )
        self.assertNotIn("evolution_certified_with_invariants", src)

    def test_status_for_any_body_size_is_not_provable(self) -> None:
        """The statement used before the phase order was corrected is refuted by the model."""
        src, _ = nginx.generate_lean_proof(
            self.write("v1.conf", V1),
            self.write("v2.conf", V1.replace("4g", "16g")),
            self.write("intent.yaml", make_intent("4g", "16g")),
        )
        src += (
            "\ntheorem refuted : ¬ ∀ req : HttpRequest, req.path = \"/admin\" → req.hasAuth = false →\n"
            "    v2Eval req = HttpOutcome.status 401 := by\n"
            "  intro h\n"
            "  exact absurd (h ⟨\"/admin\", Method.POST, 2097152, false, true⟩ rfl rfl) (by decide)\n"
        )
        report = run_lean_verification("nginx", src, [("refuted", "Model", "refuted")])
        self.assertTrue(report.passed, report.raw_output)

    def test_invariant_counterexample(self) -> None:
        v2 = V1.replace("4g", "16g").replace(AUTH, "")
        _, report = self.verify(V1, v2, make_intent("4g", "16g"))
        by_name = {o.name: o.passed for o in report.obligations}
        self.assertFalse(by_name["nginx_security_invariant_1"])
        self.assertTrue(by_name["nginx_delta_safety"], report.raw_output)
        found = self.counterexamples("nginx_security_invariant_1")["nginx_security_invariant_1"]
        self.assertIn("V2=proxy_pass(http://admin_service) (expected HTTP 401)", found)

    def test_regression_visible_in_one_transfer_mode_only(self) -> None:
        """The body limit of a `return` location only matters when the size is declared."""
        health = "location = /health { client_max_body_size 2m; return 200; }\n    location / {"
        v1 = V1.replace("location / {", health)
        v2 = v1.replace("4g", "16g").replace("2m", "3m")
        _, report = self.verify(v1, v2, make_intent("4g", "16g"))
        by_name = {o.name: o.passed for o in report.obligations}
        self.assertFalse(by_name["nginx_non_regression"])
        found = self.counterexamples("nginx_non_regression")["nginx_non_regression"]
        self.assertIn("2,097,153 B (Content-Length)", found)
        self.assertIn("V1=HTTP 413, V2=HTTP 200", found)


if __name__ == "__main__":
    unittest.main()

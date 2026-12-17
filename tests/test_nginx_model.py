"""Tests of the nginx model: location selection, context ids, opaque locations, includes, servers."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from lean_diff_proof.frontends import nginx
from lean_diff_proof.runner import VerificationReport, run_lean_verification

INTENT = (
    "delta:\n  path: '/api/upload'\n  old_max_body: '4g'\n  new_max_body: '16g'\n"
    "  expected_upstream: 'http://upload_service'\n"
)
UPLOAD = "location = /api/upload { client_max_body_size 4g; proxy_pass http://upload_service; }"
WEB = "location / { proxy_pass http://web_backend; }"

SAFETY, EFFECTIVENESS, NON_REGRESSION = "nginx_delta_safety", "nginx_effectiveness", "nginx_non_regression"


def make_server(*body: str) -> str:
    return "server {\n  " + "\n  ".join(body) + "\n}\n"


class ModelTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def write(self, name: str, content: str) -> Path:
        path = self.dir / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
        return path

    def parse(self, content: str) -> nginx.NginxIR:
        return nginx.parse_nginx_conf(self.write("nginx.conf", content))

    def generate(
        self, v1: str, v2: str | None = None, intent: str = INTENT, compositional: bool = True
    ) -> tuple[str, list[tuple[str, str, str]]]:
        """Without `v2`, V2 is V1 with the 4g limits raised to 16g."""
        return nginx.generate_lean_proof(
            self.write("v1.conf", v1),
            self.write("v2.conf", v1.replace("4g", "16g") if v2 is None else v2),
            self.write("intent.yaml", intent),
            compositional=compositional,
        )

    def verify(self, v1: str, v2: str | None = None, intent: str = INTENT) -> VerificationReport:
        return run_lean_verification("nginx", *self.generate(v1, v2, intent))

    def assert_proved(self, v1: str, v2: str | None = None, intent: str = INTENT) -> None:
        report = self.verify(v1, v2, intent)
        self.assertTrue(report.passed, report.raw_output)
        self.assertIn("evolution_certified", report.axioms)

    def assert_failed(self, failed: set[str], v1: str, v2: str | None = None, intent: str = INTENT) -> dict[str, str]:
        """Exactly the obligations `failed` are rejected. Returns their counterexamples."""
        report = self.verify(v1, v2, intent)
        self.assertFalse(report.passed)
        self.assertEqual({o.name for o in report.obligations if not o.passed}, failed, report.raw_output)
        return nginx.find_counterexamples(
            self.dir / "v1.conf", self.dir / "v2.conf", self.dir / "intent.yaml", failed
        )


class TestSelectionOrder(ModelTestCase):
    CONF = make_server(
        "location / { return 201; }",
        "location /img/ { return 202; }",
        "location ~ \\.png\\b { return 203; }",      # `\b` is not interpreted
        "location ^~ /img/raw/ { return 204; }",
        "location = /img/logo.png { return 205; }",
        "location ~* \\.PNG\\b { return 206; }",
        "location /img/raw/deep/ { return 207; }",
        "location @fallback { return 208; }",
    )
    PNG, PNG_NOCASE = ("\\.png\\b", False), ("\\.PNG\\b", True)
    # (path, status when no pattern matches, when both match, when only the second one matches)
    ROWS = [
        ("/other", 201, 203, 206),
        ("/img/a", 202, 203, 206),
        ("/img/raw/a", 204, 204, 204),
        ("/img/raw/deep/a", 207, 203, 206),
        ("/img/logo.png", 205, 205, 205),
        ("/img/logo.png/x", 202, 203, 206),
        ("@fallback", 400, 400, 400),     # not a request path: nginx answers 400 before any location
        ("/@fallback", 201, 203, 206),
    ]
    ORACLES = [((), "fun _ => false"), ((PNG, PNG_NOCASE), "fun _ => true"), ((PNG_NOCASE,), "fun i => i == 1")]

    def test_python_evaluator(self) -> None:
        ir = self.parse(self.CONF)
        for path, *statuses in self.ROWS:
            for (matching, _), status in zip(self.ORACLES, statuses, strict=True):
                with self.subTest(path=path, matching=matching):
                    self.assertEqual(ir.eval_request(path, 0, False, matching=matching), f"HTTP {status}")

    def test_lean_model(self) -> None:
        server = self.parse(self.CONF).servers[0]
        parts = [
            "import DiffProve.Http",
            "open DiffProve.Http",
            nginx._emit_loc_list("locs", server.routes, nginx._IdTable()),
        ]
        obligations = []
        for row, (path, *statuses) in enumerate(self.ROWS):
            for column, ((_, oracle), status) in enumerate(zip(self.ORACLES, statuses, strict=True)):
                name = f"row_{row}_{column}"
                # The text of a regular expression is the context of its location.
                ctx = {203: 1, 206: 2}.get(status, 0)
                parts.append(
                    f'theorem {name} : evalNginx locs (@HttpRequest.mk "{path}" .GET 0 false true ⟨{oracle}, 0⟩) =\n'
                    f"    HttpOutcome.status {status} {ctx} := by decide"
                )
                obligations.append((name, "Selection", path))
        report = run_lean_verification("nginx", "\n".join(parts) + "\n", obligations)
        self.assertTrue(report.passed, report.raw_output)

    def test_redirect_to_the_trailing_slash(self) -> None:
        """nginx answers `/dir` with a 301 when `/dir/` is proxied and `/dir` is not a location."""
        proxied = "location /dir/ { client_max_body_size 10; proxy_pass http://backend; }"
        ir = self.parse(make_server(proxied, "location ~ d { return 200; }"))
        self.assertEqual(ir.eval_request("/dir", 10, False, matching=[("d", False)]), "HTTP 301")
        self.assertEqual(ir.eval_request("/dir", 11, False), "HTTP 413")
        ir = self.parse(make_server(proxied, "location /dir { return 200; }"))
        self.assertEqual(ir.eval_request("/dir", 0, False), "HTTP 200")
        ir = self.parse(make_server("location /dir/ { return 200; }"))
        self.assertEqual(ir.eval_request("/dir", 0, False), "HTTP 404")


class TestProvability(ModelTestCase):
    REGEX = "location ~ \\.php\\b { proxy_pass http://php; }"       # `\b` is not interpreted
    INTERPRETED = "location ~ \\.php$ { proxy_pass http://php; }"
    PREFIX_UPLOAD = UPLOAD.replace("= ", "")

    def test_prefix_target_with_an_interpreted_regex_location(self) -> None:
        self.assert_proved(make_server(self.PREFIX_UPLOAD, self.INTERPRETED, WEB))
        taken_over = self.INTERPRETED.replace("\\.php$", "load$")
        self.assert_failed({SAFETY, EFFECTIVENESS}, make_server(self.PREFIX_UPLOAD, taken_over, WEB))

    def test_exact_target_with_a_regex_location(self) -> None:
        self.assert_proved(make_server(UPLOAD, self.REGEX, WEB))

    def test_no_regex_prefix_target_with_a_regex_location(self) -> None:
        self.assert_proved(make_server(UPLOAD.replace("=", "^~"), self.REGEX, WEB))

    def test_prefix_target_with_a_regex_location_is_not_provable(self) -> None:
        conf = make_server(self.PREFIX_UPLOAD, self.REGEX, WEB)
        src, obligations = self.generate(conf)
        description = next(desc for name, _, desc in obligations if name == SAFETY)
        self.assertRegex(description, "^Not provable, a regular expression location may take over")
        self.assertNotIn(f"theorem {SAFETY}", src)
        self.assertNotIn("theorem evolution_certified", src)
        self.assert_failed({SAFETY}, conf)

    def test_invariant_that_a_regex_location_may_break(self) -> None:
        admin = "location /admin { return 403; }"
        intent = INTENT + "security_invariants:\n  - path: '/admin'\n    unauthenticated_status: 403\n"
        self.assert_proved(make_server(UPLOAD, admin, WEB), intent=intent)
        self.assert_proved(make_server(UPLOAD, admin, self.INTERPRETED, WEB), intent=intent)
        found = self.assert_failed(
            {"nginx_security_invariant_1"}, make_server(UPLOAD, admin, self.REGEX, WEB), intent=intent
        )
        self.assertIn("matching `~ \\.php\\b`", found["nginx_security_invariant_1"])

    def test_several_changed_locations(self) -> None:
        for match in ("= /api/upload/big", "/api/upload/big"):
            nested = f"location {match} {{ client_max_body_size 4g; return 204; }}"
            with self.subTest(match=match):
                self.assert_proved(make_server(self.PREFIX_UPLOAD, nested, WEB))
        outside = "location = /big { client_max_body_size 4g; return 204; }"
        self.assert_failed({NON_REGRESSION}, make_server(self.PREFIX_UPLOAD, outside, WEB))

    def test_target_with_a_trailing_slash(self) -> None:
        """The delta covers `/api/upload`, redirected by nginx under the limit of `/api/upload/`."""
        conf = make_server(self.PREFIX_UPLOAD.replace("upload {", "upload/ {"), WEB)
        self.assert_proved(conf, intent=INTENT.replace("/api/upload", "/api/upload/"))
        self.assertIn('∨ req.path = "/api/upload")', self.generate(conf, intent=INTENT.replace("upload'", "upload/'", 1))[0])

    def test_500_exact_locations(self) -> None:
        routes = [f"location = /svc/r_{i} {{ proxy_pass http://s_{i}; }}" for i in range(498)]
        report = self.verify(make_server(*routes[:249], UPLOAD, *routes[249:], WEB))
        self.assertTrue(report.passed, report.raw_output)
        self.assertLess(report.elapsed_ms, 20_000)


class TestContext(ModelTestCase):
    def test_changed_extra_outside_the_delta(self) -> None:
        v1 = make_server(UPLOAD, "location = /a { return 200; add_header X-A one; }", WEB)
        found = self.assert_failed({NON_REGRESSION}, v1, v1.replace("4g", "16g").replace("one", "two"))
        self.assertIn('path="/a"', found[NON_REGRESSION])
        self.assertIn("V1 has `one;`, V2 has `two;`", found[NON_REGRESSION])

    def test_changed_text_around_the_servers(self) -> None:
        v1 = f"http {{ upstream web_backend {{ server 192.0.2.1; }} {make_server(UPLOAD, WEB)} }}"
        self.assert_proved(v1)
        self.assert_failed({NON_REGRESSION}, v1, v1.replace("4g", "16g").replace("192.0.2.1", "192.0.2.2"))

    def test_context_change_alone_is_not_an_effect(self) -> None:
        v1 = make_server(UPLOAD.replace("{", "{ add_header X-A one;"), WEB).replace("4g", "16g")
        src, obligations = self.generate(v1, v1.replace("one", "two"))
        self.assertNotIn(f"theorem {EFFECTIVENESS}", src)
        self.assertIn("not modeled", next(desc for name, _, desc in obligations if name == EFFECTIVENESS))

    def test_uri_of_proxy_pass_depends_on_the_location(self) -> None:
        """`/a/x` becomes `/x` upstream under `location /a/` and `/a/x` under `location /`."""
        slash = "proxy_pass http://backend/;"
        root, sub = self.parse(make_server(f"location / {{ {slash} }}", f"location /a/ {{ {slash} }}")).locations
        self.assertNotEqual(root.context, sub.context)

    def test_ids_are_listed(self) -> None:
        conf = make_server("listen 443 ssl;", UPLOAD, "location ~* \\.php$ { deny all; }", WEB)
        src, _ = self.generate(conf)
        self.assertIn("--   1: server-settings { listen 443 ssl; }\n", src)
        self.assertIn('--   0: ~* \\.php$\n', src)
        spec = nginx.extract_human_spec(self.write("nginx.conf", conf))
        self.assertEqual(spec["contexts"][1], "server-settings { listen 443 ssl; }")
        self.assertEqual(spec["regexes"], {0: "~* \\.php$"})
        upload, php, _ = spec["routes"]
        self.assertEqual((upload["match"], upload["outcome"], upload["opaque"]), ("exact", "proxy_pass", False))
        self.assertEqual((php["outcome"], php["opaque"], php["regex_interpreted"]), ("not_found", False, True))
        self.assertEqual(php["directives"], {"deny": ["deny all;"]})
        conf = conf.replace("deny all;", "deny unix:;")
        spec = nginx.extract_human_spec(self.write("nginx.conf", conf))
        php = spec["routes"][1]
        self.assertEqual(
            (php["outcome"], php["opaque_because"]), ("unmodeled", "`deny` not modeled (only IPv4 addresses are)")
        )
        self.assertIn("deny unix:;", spec["contexts"][php["context"]])


class TestOpaqueLocations(ModelTestCase):
    REWRITE = "location /old { rewrite ^ /new last; }"

    def test_unchanged_opaque_location_elsewhere(self) -> None:
        """Control directives that start no internal redirect do not see the rest of the server."""
        for opaque in (
            "location /private { deny all; proxy_pass http://web_backend; }",
            "location /static/ { root /srv; }",
            "location ~ \\.php$ { fastcgi_pass 192.0.2.1:9000; }",
        ):
            with self.subTest(opaque=opaque):
                self.assert_proved(make_server(UPLOAD, opaque, WEB))

    def test_unchanged_redirect_may_reach_the_changed_location(self) -> None:
        """
        The target of the `rewrite` is interpreted: non-regression only fails if a request to
        `/old` ends in `/api/upload`, whose limit changed.
        """
        conf = make_server(UPLOAD, self.REWRITE, WEB)
        self.assert_proved(conf)
        found = self.assert_failed({NON_REGRESSION}, conf.replace("/new", "/api/upload"))
        self.assertIn('path="/old"', found[NON_REGRESSION])
        self.assertIn("V1=HTTP 413 after rewrite, V2=proxy_pass(http://upload_service) after rewrite", found[NON_REGRESSION])

    def test_uninterpreted_redirect_may_reach_the_changed_location(self) -> None:
        conf = make_server(UPLOAD, "location /old { rewrite ^ /$cookie_x last; }", WEB)
        found = self.assert_failed({NON_REGRESSION}, conf)
        self.assertIn('path="/old"', found[NON_REGRESSION])

    def test_changed_rewrite(self) -> None:
        """
        Expected result: failure when a request can select the changed location, here `/old` itself.
        A `rewrite` in a named location that no location can redirect to has no effect.
        """
        v1 = make_server(UPLOAD, self.REWRITE, WEB)
        self.assert_failed({NON_REGRESSION}, v1, v1.replace("4g", "16g").replace("/new", "/newer"))
        named = v1.replace("/old", "@old")
        self.assert_proved(named, named.replace("4g", "16g").replace("/new", "/newer"))
        # `try_files` can reach the named location.
        reachable = named.replace(WEB, "location /files { try_files $uri @old; } " + WEB)
        self.assert_failed(
            {NON_REGRESSION}, reachable, reachable.replace("4g", "16g").replace("/new", "/newer")
        )

    def test_removed_deny(self) -> None:
        v1 = make_server(UPLOAD, "location /private { deny all; proxy_pass http://web_backend; }", WEB)
        found = self.assert_failed({NON_REGRESSION}, v1, v1.replace("4g", "16g").replace("deny all;", ""))
        self.assertIn("V1=HTTP 403, V2=proxy_pass(http://web_backend)", found[NON_REGRESSION])

    def test_removed_server_level_deny(self) -> None:
        """With IPv6 rules all of V1 is opaque, so the effect of the change is not provable either."""
        for rule, failed in (("all", {NON_REGRESSION}), ("2001:db8::/32", {EFFECTIVENESS, NON_REGRESSION})):
            with self.subTest(rule=rule):
                v1 = make_server(f"deny {rule};", UPLOAD, WEB)
                self.assert_failed(failed, v1, v1.replace("4g", "16g").replace(f"deny {rule};", ""))

    def test_opaque_target(self) -> None:
        src, obligations = self.generate(make_server("ssl_verify_client on;", UPLOAD, WEB))
        description = next(desc for name, _, desc in obligations if name == SAFETY)
        self.assertIn("`ssl_verify_client` at server level", description)
        self.assertNotIn(f"theorem {SAFETY}", src)
        self.assertNotIn(f"theorem {EFFECTIVENESS}", src)


class TestNestedLocations(ModelTestCase):
    """Nested locations, constant variables and `break`, as in the sample configuration of Discourse."""

    PARENT = (
        "location / { root /srv; client_max_body_size 1k; location ~ \\.css$ { expires 1d; return 201; }"
        " location /mb/ { proxy_pass http://web_backend; break; } location = /zz { return 202; } try_files $uri @app; }"
    )
    OTHERS = ("location /s { return 203; }", "location @app { proxy_pass http://app; }")

    def test_unchanged(self) -> None:
        self.assert_proved(make_server(UPLOAD, self.PARENT, *self.OTHERS))

    def test_changed_nested_locations(self) -> None:
        v1 = make_server(UPLOAD, self.PARENT, *self.OTHERS)
        for old, new, shown in (
            ("return 201;", "return 204;", ".css"),
            ("expires 1d;", "expires 2d;", ".css"),
            ("location = /zz { return 202; }", "location = /zz { return 205; }", "/zz"),
            ("http://web_backend; break;", "http://app; break;", "/mb"),
            ("client_max_body_size 1k;", "client_max_body_size 2k;", ""),
            ("location /s { return 203; }", "location /s { return 206; }", "/s"),
        ):
            with self.subTest(new=new):
                v2 = v1.replace("4g", "16g").replace(old, new)
                found = self.assert_failed({NON_REGRESSION}, v1, v2)
                self.assertIn(f'path="{shown}' if shown.startswith("/") else shown, found[NON_REGRESSION])

    def test_changed_constant(self) -> None:
        v1 = make_server("set $pub /srv;", UPLOAD, "location /f { root $pub; }", WEB)
        self.assert_proved(v1)
        found = self.assert_failed({NON_REGRESSION}, v1, v1.replace("4g", "16g").replace("/srv", "/data"))
        self.assertIn('path="/f', found[NON_REGRESSION])

    def test_nested_in_a_regular_expression(self) -> None:
        inner = "location ~ ^/u/ { location ~ \\.png$ { return 207; } proxy_pass http://app; }"
        v1 = make_server(UPLOAD, inner, WEB)
        self.assert_proved(v1)
        self.assert_failed({NON_REGRESSION}, v1, v1.replace("4g", "16g").replace("207", "208"))


class TestInclude(ModelTestCase):
    def test_glob(self) -> None:
        self.write("conf.d/b.conf", "location /b { return 202; }")
        self.write("conf.d/a.conf", "location /a { include ../snippets/limit.conf; return 201; }")
        self.write("conf.d/ignored.txt", "location /c { return 203; }")
        self.write("snippets/limit.conf", "client_max_body_size 7;")
        server = "server { include conf.d/*.conf; include empty.d/*.conf; }"
        locations = self.parse(server).locations
        self.assertEqual([(loc.path_prefix, loc.max_body_bytes) for loc in locations], [("/a", 7), ("/b", 1048576)])

    def test_changed_included_file(self) -> None:
        self.write("one/extra.conf", "add_header X-A one;")
        self.write("two/extra.conf", "add_header X-A two;")
        v1 = make_server(UPLOAD, "location / { include one/*.conf; proxy_pass http://web_backend; }")
        self.assert_proved(v1)
        self.assert_failed({NON_REGRESSION}, v1, v1.replace("4g", "16g").replace("one/", "two/"))

    def test_invalid_includes(self) -> None:
        self.write("loop.conf", "include loop.conf;")
        self.write("sub/main.conf", "include part.conf;")
        self.write("sub/part.conf", "")
        self.write("part.conf", "")
        self.write("open.conf", "location /a {")
        for name, message in (
            ("loop.conf", "nested deeper"),
            ("sub/main.conf", "Ambiguous"),
            ("open.conf", "missing"),
            ("absent.conf", "not found"),
        ):
            with self.subTest(name=name):
                with self.assertRaisesRegex(nginx.UnsupportedNginxConfigError, message):
                    self.parse(f"server {{ include {name}; }}")


class TestSeveralServers(ModelTestCase):
    REDIRECT = "server { listen 80; return 301 https://example.com/; }\n"
    CONF = REDIRECT + make_server("listen 443 ssl;", UPLOAD, WEB)

    def test_intent_server_key(self) -> None:
        for intent in (INTENT + "server: 1\n", INTENT + "  server: 1\n"):
            with self.subTest(intent=intent):
                self.assert_proved(self.CONF, intent=intent)

    def test_invariant_on_the_target_server(self) -> None:
        conf = self.CONF.replace(WEB, "location = /admin { return 403; }")
        invariant = "security_invariants:\n  - path: '/admin'\n    unauthenticated_status: 403\n"
        src, _ = self.generate(conf, intent=f"server: 1\n{INTENT}{invariant}")
        self.assertIn('req.server = 1 → req.path = "/admin"', src)
        self.assert_proved(conf, intent=f"server: 1\n{INTENT}{invariant}")

    def test_missing_or_invalid_key(self) -> None:
        for suffix, message in (
            ("", "`server` key"),
            ("server: 2\n", "between 0 and 1"),
            ("server: x\n", "between 0 and 1"),
            ("server: 0\n", "not a location"),
            ("  server: 0\nserver: 1\n", "two different"),
        ):
            with self.subTest(suffix=suffix):
                with self.assertRaisesRegex(ValueError, message):
                    self.generate(self.CONF, intent=INTENT + suffix)

    def test_change_in_the_other_server(self) -> None:
        v2 = self.CONF.replace("4g", "16g").replace("301", "302")
        found = self.assert_failed({NON_REGRESSION}, self.CONF, v2, INTENT + "server: 1\n")
        self.assertIn("server=0", found[NON_REGRESSION])

    def test_server_level_return_answers_first(self) -> None:
        """The `return` of a server answers before its body limit and its locations: they do not matter."""
        v1 = self.CONF.replace("listen 80;", "listen 80; client_max_body_size 1k; location / { deny all; }")
        v2 = self.CONF.replace("4g", "16g")
        self.assert_proved(v1, v2, INTENT + "server: 1\n")
        found = self.assert_failed({NON_REGRESSION}, v1, v2.replace("return 301", "return 444"), INTENT + "server: 1\n")
        self.assertIn("server=0", found[NON_REGRESSION])

    def test_different_number_of_servers(self) -> None:
        v1 = make_server(UPLOAD, WEB)
        found = self.assert_failed(
            {SAFETY, EFFECTIVENESS, NON_REGRESSION},
            v1,
            v1.replace("4g", "16g") + self.REDIRECT,
            INTENT + "server: 0\n",
        )
        self.assertIn("server 1 exists in V2 and not in V1", found[NON_REGRESSION])


if __name__ == "__main__":
    unittest.main()

"""Tests for the nginx.conf parser, its abstractions and the Lean code generated from it."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from lean_diff_proof.frontends import nginx
from lean_diff_proof.runner import run_lean_verification

USER_FILE = "auth_basic_user_file /etc/nginx/htpasswd;"

UPLOAD_INTENT = (
    "delta:\n"
    "  path: '/api/upload'\n"
    "  old_max_body: '4g'\n"
    "  new_max_body: '16g'\n"
    "  expected_upstream: 'http://upload_service'\n"
)


class NginxTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def write(self, name: str, content: str) -> Path:
        path = self.dir / name
        path.write_bytes(content.encode("utf-8"))
        return path

    def parse(self, content: str) -> nginx.NginxIR:
        return nginx.parse_nginx_conf(self.write("nginx.conf", content))

    def location(self, content: str, path: str = "/a") -> nginx.NginxLocation:
        return next(loc for loc in self.parse(content).locations if loc.path_prefix == path)

    def assert_rejected(self, content: str, *fragments: str) -> None:
        with self.assertRaises(nginx.UnsupportedNginxConfigError) as ctx:
            self.parse(content)
        for fragment in fragments:
            self.assertIn(fragment, str(ctx.exception))


class TestAbstractedConstructs(NginxTestCase):
    def test_location_modifiers(self) -> None:
        for match, kind, path in (
            ("~ ^/admin", nginx.REGEX, "^/admin"),
            ("~^/admin", nginx.REGEX, "^/admin"),
            ("~* \\.php$", nginx.REGEX_NOCASE, "\\.php$"),
            ("~*\\.php$", nginx.REGEX_NOCASE, "\\.php$"),
            ("^~ /static/", nginx.NO_REGEX, "/static/"),
            ("^~/static/", nginx.NO_REGEX, "/static/"),
            ("@fb", nginx.NAMED, "@fb"),
            ("= @fb", nginx.EXACT, "@fb"),
            ("=", nginx.EXACT, ""),
            ("relative", nginx.PREFIX, "relative"),
            ("= relative", nginx.EXACT, "relative"),
            ('"~" /a', nginx.REGEX, "/a"),
        ):
            with self.subTest(match=match):
                loc = self.parse(f"server {{ location {match} {{ return 200; }} }}").locations[0]
                self.assertEqual((loc.kind, loc.path_prefix, loc.opaque), (kind, path, False))

    def test_regex_ids_are_shared_by_pattern_and_case_flag(self) -> None:
        ids = nginx._IdTable()
        numbers = [
            ids.regex(loc.regex_key)
            for content in ("server { location ~ a { } location ~* a { } }", "server { location ~a { } location ~ b { } }")
            for loc in self.parse(content).locations
            if loc.regex_key is not None
        ]
        self.assertEqual(numbers, [0, 1, 0, 2])

    def assert_opaque(self, content: str, reason: str, paths: tuple[str, ...], whole_server: bool) -> None:
        """The locations of `paths` are opaque because of `reason`, and the other ones are not."""
        for loc in self.parse(content).locations:
            self.assertEqual(loc.opaque, loc.path_prefix in paths, loc)
            if loc.opaque:
                self.assertIn(reason, loc.opaque_reason)
                self.assertEqual(loc.whole_server, whole_server)

    def test_location_control_directives(self) -> None:
        """A directive stays opaque when its arguments are outside the model."""
        for name, args, whole_server in (
            ("deny", "2001:db8::/32", False),
            ("allow", "unix:", False),
            ("rewrite", "^ /b$cookie_x last", True),
            ("try_files", "$uri @fb", True),
            ("satisfy", "some", False),
            ("error_page", "403 /b$arg_x", True),
            ("limit_req", "zone=one", False),
            ("unknown_directive", "x", True),
        ):
            with self.subTest(name=name):
                content = f"server {{ location /a {{ {name} {args}; }} location /b {{ return 200; }} }}"
                self.assert_opaque(content, f"`{name}`", ("/a",), whole_server)

    def test_exact_location_directives(self) -> None:
        for directive, expected in (
            ("deny all;", "HTTP 403"),
            ("allow 192.0.2.0/24;", "HTTP 404"),
            ("allow 192.0.2.0/24; deny all;", "HTTP 403"),
            ("rewrite ^ /b last;", "HTTP 200"),
            ("try_files $uri /b;", "HTTP 200"),
            ("satisfy any;", "HTTP 404"),
            ("error_page 403 /b;", "HTTP 404"),
            ("error_page 403 /b; deny all;", "HTTP 200"),
            ("internal;", "HTTP 404"),
            ("limit_except POST { deny all; }", "HTTP 403"),
            ("limit_except GET { deny all; }", "HTTP 404"),
        ):
            with self.subTest(directive=directive):
                content = f"server {{ location /a {{ {directive} }} location /b {{ return 200; }} }}"
                self.assert_opaque(content, "", (), False)
                self.assertEqual(self.parse(content).eval_request("/a", 0, False), expected)

    def test_server_control_directives(self) -> None:
        content = "server { deny all; location / { return 200; } location = /a { } }"
        self.assert_opaque(content, "", (), False)
        self.assertEqual(self.parse(content).eval_request("/a", 0, False), "HTTP 403")
        self.assertEqual(self.parse(content).eval_request("/b", 0, False), "HTTP 200")
        for name, args in (
            ("deny", "2001:db8::/32"),
            ("rewrite", "^ /b last"),
            ("proxy_pass", "http://backend"),
        ):
            with self.subTest(name=name):
                content = f"server {{ {name} {args}; location / {{ return 200; }} location = /a {{ }} }}"
                self.assert_opaque(content, f"`{name}` at server level", ("/", "/a"), True)

    def test_server_level_return(self) -> None:
        """A first `return` at server level answers every request, before the body limit and the locations."""
        for args, status in (("301 https://example.com/", 301), ("444", 444), ("200 'ok $uri'", 200)):
            with self.subTest(args=args):
                content = f"server {{ client_max_body_size 1k; return {args}; location /a {{ deny all; }} if ($x) {{ }} }}"
                [loc] = self.parse(content).locations
                self.assertEqual((loc.path_prefix, loc.return_status, loc.max_body_bytes, loc.opaque), ("/", status, None, False))
                for path in ("/", "/a", "/b/c"):
                    self.assertEqual(self.parse(content).eval_request(path, 10**6, False), f"HTTP {status}")
        # The text and what it may read are in the context; the status alone needs nothing more
        texts = [self.parse(f"server {{ server_name {n}; return {r}; }}").locations[0].context for n, r in
                 (("a", "301 https://$server_name/"), ("b", "301 https://$server_name/"), ("a", "444"), ("b", "444"))]
        self.assertNotEqual(texts[0], texts[1])
        self.assertIn("server_name", texts[2])

    def test_server_level_return_that_stays_opaque(self) -> None:
        for content, reason in (
            ("server { set $a $uri; return 403; location / { } }", "`set` at server level"),
            ("server { if ($x) { return 403; } return 404; location / { } }", "`if` at server level"),
            ("server { error_page 404 /e; return 404; location / { } }", "`return` at server level"),
            ("server { limit_req zone=one; return 404; location / { } }", "`limit_req` at server level"),
            ("http { limit_req zone=one; server { return 404; location / { } } }", "`limit_req` outside the servers"),
        ):
            with self.subTest(content=content):
                self.assert_opaque(content, reason, ("/",), True)
        # With a text, `error_page` does not apply
        [loc] = self.parse("server { error_page 404 /e; return 404 gone; location / { } }").locations
        self.assertEqual((loc.return_status, loc.opaque), (404, False))
        with self.assertRaises(nginx.UnsupportedNginxConfigError):
            self.parse("server { return 200; location /a { } location /a { } }")

    def test_http_and_top_level_directives(self) -> None:
        self.assert_opaque("http { deny unix:; server { location / { } } }", "`deny`", ("/",), True)
        inherited = "http { deny all; server { location / { } } }"
        self.assert_opaque(inherited, "", (), False)
        self.assertEqual(self.parse(inherited).eval_request("/", 0, False), "HTTP 403")
        self.assert_opaque("auth_basic x; http { server { location / { } } }", "`auth_basic`", ("/",), True)
        self.assert_opaque("stream { } server { location / { } }", "", (), False)
        for content in ("stream { } server { }", "http { map $a $b { default 1; } server { } }"):
            server = self.parse(content).servers[0]
            self.assertIn(content.split()[0], server.routes[0].context)

    def test_if_and_nested_blocks(self) -> None:
        self.assert_opaque("server { if ($x) { return 403; } location / { } }", "`if`", ("/",), True)
        self.assert_opaque("server { location /a { if ($x) { return 403; } } }", "`if`", ("/a",), True)
        self.assert_opaque(
            "server { location /a { limit_except GET { proxy_pass http://backend; } } }", "`limit_except`", ("/a",), True
        )
        for content, paths in (
            ("server { location /a { location /a/b { } } location /b { location /b/c { } } }", ("/a", "/b", "/")),
            ("server { location /a { location /a/b { } } location ~ x { } }", ("/a", "x", "/")),
            ("server { location /a { location /a/b/c { } } location /a/b { } }", ("/a", "/a/b", "/")),
            ("server { location /a { location = /a/b/c { } } location ^~ /a/b { } }", ("/a", "/a/b", "/")),
            ("server { location /a { location = /a/b { } } location = /a/b { } }", ("/a", "/a/b", "/")),
            ("server { location /a { internal; location /a/b { } } }", ("/a", "/")),
            ("server { location /a { if ($x) { } location /a/b { } } }", ("/a", "/")),
            ("server { location /a { location /a/b { location /a/b/c { } } } }", ("/a", "/")),
            ("server { location /a { location /b { } } }", ("/a", "/")),
        ):
            with self.subTest(content=content):
                self.assert_opaque(content, "nested `location`", paths, True)

    def test_nested_locations(self) -> None:
        """Nested locations are selected after their parent, their regular expressions first."""
        content = (
            "server { location /a { client_max_body_size 5; location /a/b/ { return 200; } location = /a/e { return 203; }"
            " location ~ c { return 201; } return 202; } location /b { return 204; } location = /a/f { return 205; } }"
        )
        ir = self.parse(content)
        self.assert_opaque(content, "", (), False)
        for path, expected in (
            ("/a/b/x", "HTTP 200"), ("/a/b/c", "HTTP 201"), ("/a/c", "HTTP 201"), ("/a/x", "HTTP 202"),
            ("/a/e", "HTTP 203"), ("/a/f", "HTTP 205"), ("/b/c", "HTTP 204"), ("/c", "HTTP 404"), ("/a/b", "HTTP 202"),
        ):  # fmt: skip
            with self.subTest(path=path):
                self.assertEqual(ir.evaluate(nginx.Request(path)).text, expected)
        caret_content = "server { location ^~ /a { location /a/b { return 200; } return 202; } }"
        caret_ir = self.parse(caret_content)
        self.assert_opaque(caret_content, "", (), False)
        self.assertEqual(caret_ir.evaluate(nginx.Request("/a/b")).text, "HTTP 200")
        self.assertEqual(caret_ir.evaluate(nginx.Request("/a/x")).text, "HTTP 202")
        regex_content = (
            "server { location ~ ^/uploads/ { "
            "location ~ /_?optimized/ { return 201; } "
            "location ~* \\.(gif|png)$ { return 202; } "
            "proxy_pass http://app; } }"
        )
        regex_ir = self.parse(regex_content)
        self.assert_opaque(regex_content, "", (), False)
        for path, expected in (
            ("/uploads/_optimized/a.txt", "HTTP 201"),
            ("/uploads/default/optimized/a.txt", "HTTP 201"),
            ("/uploads/a.PNG", "HTTP 202"),
            ("/uploads/a.gif", "HTTP 202"),
            ("/uploads/a.txt", "proxy_pass(http://app)"),
            ("/UPLOADS/a.png", "HTTP 404"),
            ("/other/optimized/a.txt", "HTTP 404"),
        ):
            with self.subTest(regex_nested_path=path):
                self.assertEqual(regex_ir.evaluate(nginx.Request(path)).text, expected)
        self.assertEqual(ir.evaluate(nginx.Request("/a/b/x", 6)).text, "HTTP 413")    # the limit of the parent
        kinds = {loc.path_prefix: loc.kind for loc in ir.servers[0].routes}
        self.assertEqual((kinds["/b"], kinds["/"], kinds["/a"]), (nginx.NO_REGEX, nginx.NO_REGEX, nginx.PREFIX))
        # In a regular expression location, they stay in it, and only it is opaque
        content = "server { location ~ x { location ~ y { return 200; } return 201; } location /b { } }"
        self.assert_opaque(content, "`location` not modeled", ("x",), False)
        self.assert_opaque(content.replace("return 200;", "root /srv;"), "`location` not modeled", ("x",), True)

    def test_server_constants(self) -> None:
        """A `set` of a constant text at server level is the value of its variable everywhere in the server."""
        content = "server { set $pub /srv/p; location / { root $pub; try_files $uri ${pub}x =404; } location /d/ { alias $pub/; } }"
        ir = self.parse(content)
        self.assert_opaque(content, "", (), False)
        files = frozenset({"/srv/p/a", "/srv/p/b"})
        for path, expected in (("/a", "file(/srv/p/a)"), ("/d/b", "file(/srv/p/b)"), ("/c", "HTTP 404")):
            with self.subTest(path=path):
                self.assertEqual(ir.evaluate(nginx.Request(path, files=files)).text, expected)
        self.assertIn("set $pub /srv/p;", ir.servers[0].locations[0].context)
        for other in (
            "server { set $pub /srv/p; location / { set $pub /x; root $pub; } }",
            "server { set $pub /srv/$uri; location / { root $pub; } }",
            "server { set $args /srv/p; location / { root $args; } }",
            "server { if ($x) { } set $pub /srv/p; location / { root $pub; } }",
            "http { map $uri $pub { default /x; } server { set $pub /srv/p; location / { root $pub; } } }",
        ):
            with self.subTest(other=other):
                self.assertTrue(all(loc.opaque for loc in self.parse(other).servers[0].locations))

    def test_break(self) -> None:
        """`break` first among the directives of the rewrite module stops only those after it."""
        loc = self.location("server { location /a { proxy_pass http://b; break; return 403; } }")
        self.assertEqual((loc.opaque, loc.upstream, loc.return_status), (False, "http://b", None))
        loc = self.location("server { location /a { rewrite ^ /b; break; } }")
        self.assertTrue(loc.opaque)

    def test_named_group(self) -> None:
        """A named group is interpreted; its variable is not modeled."""
        ir = self.parse("server { location ~ ^/a/(?<n>[a-z]+)$ { return 204; } location / { return 200; } }")
        self.assertIsNotNone(nginx.parse_regex("^/a/(?<n>[a-z]+)$"))
        self.assertEqual(ir.evaluate(nginx.Request("/a/b")).text, "HTTP 204")
        self.assertEqual(ir.evaluate(nginx.Request("/a/1")).text, "HTTP 200")
        loc = self.location("server { location ~ ^/a/(?<n>.+)$ { root /srv/$n; } }", "^/a/(?<n>.+)$")
        self.assertTrue(loc.opaque)

    def test_index_redirect_may_leave_the_location(self) -> None:
        for other, expected in (
            ("= /b", "file(/srv/a/index.html)"),
            ("= /a/index.html", "HTTP 200"),
            ("/a/ind", "HTTP 200"),
            ("~ \\.html$", "HTTP 200"),
        ):
            with self.subTest(other=other):
                content = f"server {{ location {other} {{ return 200; }} location /a/ {{ root /srv; }} }}"
                self.assert_opaque(content, "", (), False)
                files = frozenset({"/srv/a/index.html"})
                request = nginx.Request("/a/", files=files, directories=frozenset({"/srv/a"}))
                self.assertEqual(self.parse(content).evaluate(request).text, expected)

    def test_opaque_files_are_local_unless_the_index_redirect_may_leave(self) -> None:
        for body, whole_server in (("fastcgi_pass 192.0.2.1:9000;", False), ("limit_req zone=one;", True)):
            with self.subTest(body=body):
                content = f"server {{ location /a/ {{ root /srv; {body} }} location /b {{ return 200; }} }}"
                self.assert_opaque(content, body.split()[0], ("/a/",), whole_server)

    def test_extras_go_into_the_context(self) -> None:
        plain = self.location("server { location /a { return 200; } }")
        extra = self.location("server { location /a { return 200; add_header X-A b; } }")
        self.assertEqual((plain.context, plain.opaque, extra.opaque), ("", False, False))
        self.assertIn("add_header X-A b;", extra.context)
        for before, after in (
            ("location /a { return 200 ok; }", "location /a { return 200 ko; }"),
            ("location /a { return 200; } server_tokens on;", "location /a { return 200; } server_tokens off;"),
            (f"location /a {{ auth_basic x; {USER_FILE} }}", f"location /a {{ auth_basic y; {USER_FILE} }}"),
            (
                "location /a { auth_basic x; auth_basic_user_file /etc/nginx/a; }",
                "location /a { auth_basic x; auth_basic_user_file /etc/nginx/b; }",
            ),
        ):
            with self.subTest(before=before):
                contexts = [self.location(f"server {{ {body} }}").context for body in (before, after)]
                self.assertNotEqual(*contexts)

    def test_context_ignores_layout_and_comments(self) -> None:
        a = self.location("server { location /a { add_header X-A 'b c'; } }")
        b = self.location('server {\n  # note\n  location /a {\n add_header X-A\t"b c" ; }\n}')
        c = self.location("server { location /a { add_header X-A b c; } }")
        self.assertEqual(a.context, b.context)
        self.assertNotEqual(a.context, c.context)

    def test_servers_are_selected_by_index(self) -> None:
        for template in ("{}", "http {{ {} }}"):
            ir = self.parse(template.format("server { return 200; } server { location / { return 404; } }"))
            self.assertEqual(len(ir.servers), 2)
            self.assertEqual(ir.eval_request("/", 0, False, server=0), "HTTP 200")
            self.assertEqual(ir.eval_request("/", 0, False, server=1), "HTTP 404")

    def test_first_return_wins(self) -> None:
        loc = self.location("server { location /a { return 200; return 404; } }")
        self.assertEqual((loc.return_status, loc.opaque), (200, False))

    def test_auth_realm_variable_is_opaque(self) -> None:
        content = f"server {{ location /a {{ auth_basic $realm; {USER_FILE} }} }}"
        self.assert_opaque(content, "`auth_basic`", ("/a",), True)

    def test_words_as_in_the_nginx_lexer(self) -> None:
        ir = self.parse('server { server_name exam"ple.com a}b; access_log /var/log/${host}.log; }')
        self.assertEqual(ir.servers[0].names, ['exam"ple.com', "a}b"])
        self.assertIn("/var/log/${host}.log", ir.servers[0].opaque_context)
        self.assertTrue(self.location('server { location /a { if ($a ~ "x;}") { return 403; } } }').opaque)


class TestRejectedConstructs(NginxTestCase):
    def test_invalid_location_modifier(self) -> None:
        self.assert_rejected("server { location ~~ /a { } }", "location ~~ /a")
        self.assert_rejected("server { location = /a b { } }", "`location`")
        self.assert_rejected("server { location /a; }", "`location`")

    def test_missing_included_file(self) -> None:
        for content in (
            "server { location /a { include extra.conf; } }",
            "server { include extra.conf; }",
            "http { include extra.conf; server { } }",
            "include extra.conf; server { }",
        ):
            with self.subTest(content=content):
                self.assert_rejected(content, "`include extra.conf`", "not found")

    def test_duplicate_location(self) -> None:
        self.assert_rejected("server { location /a { return 200; } location /a { return 404; } }", "Duplicate")
        self.assert_rejected("server { location = /a { return 200; } location =/a { return 404; } }", "Duplicate")
        self.assert_rejected("server { location /a { return 200; } location ^~ /a { return 404; } }", "Duplicate")
        self.assert_rejected("server { location ~ a { return 200; } location ~a { return 404; } }", "Duplicate")

    def test_no_server(self) -> None:
        self.assert_rejected("events { }", "server")
        self.assert_rejected("http { }", "server")

    def test_repeated_or_invalid_directives(self) -> None:
        for body in (
            "auth_basic x; auth_basic off;",
            "client_max_body_size 1m; client_max_body_size 2m;",
            "proxy_pass http://a; proxy_pass http://b;",
            "auth_basic $realm;",
            "auth_basic;",
            "client_max_body_size 1x;",
            'proxy_pass "";',
            "return /relative;",
            "return 99999;",
            "return $code text;",
        ):
            with self.subTest(body=body):
                self.assert_rejected(f"server {{ location /a {{ {body} }} }}")

    def test_malformed_input(self) -> None:
        for content in (
            "server {",
            "server { } }",
            "server { listen 80 }",
            "server { listen 80",
            'server { server_name "example.com; }',
            'server { server_name "example.com"x; }',
            "server { ; }",
            "{ }",
            "server { listen 80\\",
            "server { location /a { " + "x { " * 5000,
        ):
            with self.subTest(content=content[:60]):
                self.assert_rejected(content)

    def test_invalid_utf8(self) -> None:
        path = self.dir / "nginx.conf"
        path.write_bytes(b"server { server_name \xff; }")
        with self.assertRaises(nginx.UnsupportedNginxConfigError):
            nginx.parse_nginx_conf(path)


class TestAcceptedConfigurations(NginxTestCase):
    def test_full_whitelist(self) -> None:
        ir = self.parse(
            "events { worker_connections 1024; }\n"
            "http {\n"
            "  upstream backend { server 192.0.2.1:8080; }\n"
            "  auth_basic_user_file /etc/nginx/htpasswd;\n"
            "  server {\n"
            "    listen 80; listen 443 ssl; server_name example.com;\n"
            "    access_log off; error_log /var/log/nginx/error.log;\n"
            "    proxy_set_header Host $host;\n"
            "    location = /a { proxy_pass http://backend; proxy_set_header X-Real-IP $remote_addr; }\n"
            "    location =/b { return 204; }\n"
            "    location /a { proxy_pass http://backend; access_log off; }\n"
            "  }\n"
            "}\n"
        )
        self.assertEqual(
            [(loc.path_prefix, loc.exact) for loc in ir.locations],
            [("/a", True), ("/b", True), ("/a", False)],
        )

    def test_comments_and_quotes(self) -> None:
        loc = self.location(
            "server { # location /ignored { deny all; }\n"
            "  location '/a' {\n"
            "    auth_basic \"Realm; with } and # and \\\" inside\";\n"
            "    auth_basic_user_file /etc/nginx/htpasswd;\n"
            "    proxy_pass http://backend/#fragment;\n"
            "  }\n"
            "}\n"
        )
        self.assertTrue(loc.require_auth)
        self.assertEqual(loc.upstream, "http://backend/#fragment")

    def test_comment_is_not_ended_by_carriage_return(self) -> None:
        loc = self.location("server { location /a {\n# note\r auth_basic x;\n return 200; } }")
        self.assertFalse(loc.require_auth)

    def test_auth_inheritance(self) -> None:
        for content in (
            f'auth_basic "Private"; {USER_FILE} server {{ location /a {{ }} }}',
            f'http {{ auth_basic "Private"; {USER_FILE} server {{ location /a {{ }} }} }}',
            f'server {{ auth_basic "Private"; {USER_FILE} location /a {{ }} }}',
            f'server {{ location /a {{ }} auth_basic "Private"; {USER_FILE} }}',
            f'http {{ auth_basic off; server {{ auth_basic "Private"; {USER_FILE} location /a {{ }} }} }}',
            f'server {{ auth_basic off; location /a {{ auth_basic "Private"; {USER_FILE} }} }}',
        ):
            with self.subTest(content=content):
                self.assertTrue(self.location(content).require_auth)

    def test_auth_off_override(self) -> None:
        for content in (
            f'server {{ auth_basic "Private"; {USER_FILE} location /a {{ auth_basic off; }} }}',
            f'server {{ auth_basic "Private"; {USER_FILE} location /a {{ auth_basic "off"; }} }}',
            f'http {{ auth_basic "Private"; {USER_FILE} server {{ auth_basic off; location /a {{ }} }} }}',
        ):
            with self.subTest(content=content):
                self.assertFalse(self.location(content).require_auth)

    def test_body_size_inheritance(self) -> None:
        mib = 1024**2
        for content, expected in (
            ("server { location /a { } }", mib),
            ("http { client_max_body_size 2m; server { location /a { } } }", 2 * mib),
            ("server { location /a { } client_max_body_size 3m; }", 3 * mib),
            ("http { client_max_body_size 2m; server { client_max_body_size 3m; location /a { } } }", 3 * mib),
            ("server { client_max_body_size 3m; location /a { client_max_body_size 4m; } }", 4 * mib),
        ):
            with self.subTest(content=content):
                self.assertEqual(self.location(content).max_body_bytes, expected)

    def test_size_zero_is_unlimited_at_every_level(self) -> None:
        directive = "client_max_body_size 0;"
        for content, path in (
            (f"http {{ {directive} server {{ location /a {{ }} }} }}", "/a"),
            (f"server {{ {directive} location /a {{ }} }}", "/a"),
            (f"server {{ {directive} }}", "/"),
            (f"server {{ location /a {{ {directive} }} }}", "/a"),
            ("server { client_max_body_size 0m; location /a { } }", "/a"),
        ):
            with self.subTest(content=content):
                self.assertIsNone(self.location(content, path).max_body_bytes)

    def test_server_settings_apply_to_unmatched_paths(self) -> None:
        protected = self.parse(
            f'server {{ auth_basic "Private"; {USER_FILE} location /a {{ return 200; }} }}'
        )
        self.assertEqual(protected.eval_request("/other", 0, False), "HTTP 401")
        self.assertEqual(protected.eval_request("/other", 0, True), "HTTP 404")
        self.assertEqual(len(self.parse("server { location /a { return 200; } }").locations), 1)

    def test_return_status(self) -> None:
        for args, expected in (
            ("404", 404),
            ('200 "ok"', 200),
            ("301 https://example.com/", 301),
            ("https://example.com/", 302),
            ("http://example.com/", 302),
            ("$scheme://example.com/", 302),
        ):
            with self.subTest(args=args):
                loc = self.location(f"server {{ location /a {{ return {args}; }} }}")
                self.assertEqual(loc.return_status, expected)


class TestGeneratedProof(NginxTestCase):
    def generate(self, v1: str, v2: str, intent: str) -> tuple[str, list[tuple[str, str, str]]]:
        return nginx.generate_lean_proof(
            self.write("v1.conf", v1), self.write("v2.conf", v2), self.write("intent.yaml", intent)
        )

    def test_intent_paths_must_be_v2_locations(self) -> None:
        v1 = "server { location /api/upload { client_max_body_size 4g; proxy_pass http://upload_service; } }"
        v2 = v1.replace("4g", "16g")
        with self.assertRaisesRegex(ValueError, "/api/uplaod"):
            self.generate(v1, v2, UPLOAD_INTENT.replace("/api/upload", "/api/uplaod"))
        invariant = "security_invariants:\n  - path: '/admin'\n    unauthenticated_status: 401\n"
        with self.assertRaisesRegex(ValueError, "/admin"):
            self.generate(v1, v2, UPLOAD_INTENT + invariant)

    def test_control_characters_are_rejected(self) -> None:
        v1 = 'server { location "/a\\nb" { proxy_pass http://upload_service; } location /api/upload { } }'
        with self.assertRaisesRegex(ValueError, "Control character"):
            self.generate(v1, v1, UPLOAD_INTENT)
        plain = "server { location /api/upload { } }"
        bad_intent = UPLOAD_INTENT.replace("'http://upload_service'", '"http://upload\\nservice"')
        with self.assertRaisesRegex(ValueError, "Control character"):
            self.generate(plain, plain, bad_intent)

    def test_quotes_and_backslashes_are_escaped(self) -> None:
        v1 = (
            "server { location '/a\"b\\\\c' {"
            " client_max_body_size 4g; proxy_pass 'http://up\"x\\\\y'; } }"
        )
        intent = (
            "delta:\n  path: '/a\"b\\c'\n  old_max_body: '4g'\n  new_max_body: '16g'\n"
            "  expected_upstream: 'http://up\"x\\y'\n"
        )
        src, obligations = self.generate(v1, v1.replace("4g", "16g"), intent)
        self.assertIn('"/a\\"b\\\\c"', src)
        report = run_lean_verification("nginx", src, obligations)
        self.assertTrue(report.passed, report.raw_output)

    def test_removed_server_auth_fails_non_regression(self) -> None:
        v1 = (
            'server {\n  auth_basic "Private"; auth_basic_user_file /etc/nginx/htpasswd;\n'
            "  location /api/upload { client_max_body_size 4g; proxy_pass http://upload_service; }\n"
            "  location / { proxy_pass http://web_backend; }\n}\n"
        )
        v2 = v1.replace('  auth_basic "Private"; auth_basic_user_file /etc/nginx/htpasswd;\n', "").replace("4g", "16g")
        src, obligations = self.generate(v1, v2, UPLOAD_INTENT)
        report = run_lean_verification("nginx", src, obligations)
        self.assertFalse(report.passed)
        by_name = {o.name: o.passed for o in report.obligations}
        self.assertTrue(by_name["nginx_delta_safety"], report.raw_output)
        self.assertTrue(by_name["nginx_effectiveness"], report.raw_output)
        self.assertFalse(by_name["nginx_non_regression"])
        counterexamples = nginx.find_counterexamples(
            self.dir / "v1.conf", self.dir / "v2.conf", self.dir / "intent.yaml", {"nginx_non_regression"}
        )
        self.assertIn("V1=HTTP 401", counterexamples["nginx_non_regression"])

    def test_removed_server_auth_on_unmatched_paths_only(self) -> None:
        """The removal is reported even when every explicit location keeps its behavior."""
        v1 = (
            'server {\n  auth_basic "Private"; auth_basic_user_file /etc/nginx/htpasswd;\n  location /api/upload { auth_basic off;'
            " client_max_body_size 4g; proxy_pass http://upload_service; }\n}\n"
        )
        v2 = v1.replace('  auth_basic "Private"; auth_basic_user_file /etc/nginx/htpasswd;\n', "").replace("4g", "16g")
        src, obligations = self.generate(v1, v2, UPLOAD_INTENT)
        report = run_lean_verification("nginx", src, obligations)
        by_name = {o.name: o.passed for o in report.obligations}
        self.assertFalse(by_name["nginx_non_regression"])


if __name__ == "__main__":
    unittest.main()

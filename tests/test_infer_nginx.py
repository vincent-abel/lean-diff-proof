"""
Tests of nginx intents with several changes (`changes:`): schema, verification, inference, command line.

Random small configurations are compared with an enumeration of the requests and environments of `universe`.
"""

from __future__ import annotations

import contextlib
import copy
import importlib.util
import io
import itertools
import random
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

import yaml

from lean_diff_proof import cli, nginx_changes, symbolic
from lean_diff_proof.frontends import nginx
from lean_diff_proof.frontends.nginx import Request
from lean_diff_proof.nginx_changes import Answer

EXAMPLES = Path(__file__).resolve().parent.parent / "examples" / "nginx"
HOOK = Path(__file__).resolve().parent.parent / "scripts" / "pr_verify_hook.py"
V1, GOOD, BROKEN = (EXAMPLES / f"nginx_{name}.conf" for name in ("v1", "v2_good", "v2_broken_auth"))

WEB = "location / { proxy_pass http://web; } "
AUTH = "auth_basic x; auth_basic_user_file /etc/users; "
API = {"path_prefix": "/api/", "body_up_to": "1m", "from": "proxy http://a", "to": "proxy http://b"}
STATIC = ["file", "status 301", "status 403", "status 404", "status 405"]


class ChangesTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def write(self, name: str, text: str) -> Path:
        path = self.dir / name
        path.write_text(text + "\n", encoding="utf-8")
        return path

    def pair(self, old: str, new: str) -> tuple[Path, Path]:
        """Two configurations, of one server unless they hold several."""
        texts = [text if text.startswith("server") else f"server {{ {text} }}" for text in (old, new)]
        return self.write("v1.conf", texts[0]), self.write("v2.conf", texts[1])

    def verify(self, v1: Path, v2: Path, intent: dict[str, Any], kernel: bool = False) -> symbolic.SymbolicReport:
        path = self.write("intent.yaml", yaml.safe_dump(dict(intent)))
        problem = symbolic.load("nginx", v1, v2, path)
        return symbolic.check_in_kernel(problem) if kernel else symbolic.check(problem)

    def failures(self, v1: Path, v2: Path, *changes: dict[str, Any], **intent: Any) -> dict[str, str]:
        report = self.verify(v1, v2, {"changes": [*changes], **intent})
        self.assertEqual(report.unsupported, "")
        return {o.name: o.counterexample or o.error_detail for o in report.obligations if not o.passed}

    def infer(self, old: str, new: str, **options: Any) -> nginx_changes.InferredIntent:
        """The inferred intent, whose file must be certified and say what the mapping says."""
        v1, v2 = self.pair(old, new)
        intent = nginx.infer_intent(v1, v2, **options)
        if intent:
            self.assertEqual(yaml.safe_load(intent.body), intent)
            self.assertTrue(self.verify(v1, v2, intent).passed)
        return intent


class TestSchema(ChangesTestCase):
    def parse(self, raw: dict[str, Any], config: str = WEB) -> nginx_changes.Intent:
        irs = tuple(map(nginx.parse_nginx_conf, self.pair(config, config)))
        return nginx_changes.parse_intent(raw, irs)

    def test_fields(self) -> None:
        change = {
            "server": 0, "path": ["/a", "/b"], "path_prefix": "/c/", "method": ["post", "GET"], "authenticated": False,
            "body_larger_than": "1m", "body_up_to": "4g", "client": ["10.0.0.0/8", "192.0.2.1"],
            "from": "status 403", "to": ["proxy http://a", "file", {"file": "/srv"}, {"status": 404, "redirected": True}],
            "except": [{"method": "HEAD"}],
        }  # fmt: skip
        (parsed,) = self.parse({"changes": [change]}).changes
        self.assertEqual(parsed.header, {
            "server": (0,), "paths": ((False, "/a"), (False, "/b"), (True, "/c/")), "method": ("GET", "POST"),
            "authenticated": False, "body": (1024**2 + 1, 4 * 1024**3),
            "client": ((10 << 24, (11 << 24) - 1), (0xC0000201, 0xC0000201)),
        })  # fmt: skip
        self.assertEqual(parsed.before, (Answer("status", 403),))
        self.assertEqual(
            parsed.after, (Answer("proxy", "http://a"), Answer("file"), Answer("file", "/srv"), Answer("status", 404, True))
        )
        self.assertEqual(parsed.exceptions, ({"method": ("HEAD",)},))

    def test_directives_are_compared_as_tokens(self) -> None:
        change = {"directives": {"removed": ["expires   1h"], "added": ['add_header "X"  1;']}}
        (parsed,) = self.parse({"changes": [change]}).changes
        self.assertEqual(parsed.directives, (("expires 1h;",), ("add_header X 1;",)))

    def test_server_names(self) -> None:
        config = "server { server_name a.example.com www.example.com; } server { server_name b.example.com www.example.com; }"
        (parsed,) = self.parse({"changes": [{**API, "server": ["b.example.com", 0]}]}, config).changes
        self.assertEqual(parsed.header["server"], (0, 1))
        for name in ("www.example.com", "c.example.com", 2, True, None):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, r"changes\[0\].server` must be"):
                self.parse({"changes": [{**API, "server": name}]}, config)

    def test_invalid_intents(self) -> None:
        cases: list[tuple[dict[str, Any], str]] = [
            ({"delta": {}, "changes": [API]}, "either `delta` or `changes`"),
            ({"changes": []}, "non-empty list"),
            ({"changes": [API], "chain": "INPUT"}, "unknown key `chain`"),
            ({"changes": ["api"]}, "must be a mapping"),
            ({"changes": [{**API, "paht": "/"}]}, "unknown key `paht`"),
            ({"changes": [{**API, "to": API["from"]}]}, "in both `from` and `to`"),
            ({"changes": [{**API, "to": API["from"], "partial": True}]}, "changes nothing"),
            ({"changes": [{**API, "to": ["status 403", "proxy http://a"]}]}, "needs `partial: true`"),
            ({"changes": [{"to": "file"}]}, r"changes\[0\].from"),
            ({"changes": [{**API, "partial": 1}]}, "partial"),
            ({"changes": [{**API, "except": {"path": "/"}}]}, "except` must be a list"),
            ({"changes": [{**API, "except": [{}]}]}, "at least one field"),
            ({"changes": [{**API, "except": [{"from": "file"}]}]}, "unknown key `from`"),
            ({"changes": [{**API, "body_larger_than": "1m"}]}, "no body is larger"),
            ({"changes": [{**API, "directives": {"added": ["expires 1h;"]}}]}, "also `from`"),
            ({"changes": [{"directives": {}}]}, "`removed` or `added`"),
            ({"changes": [{"directives": {"added": ["a; b;"]}}]}, "list of nginx directives"),
            ({"changes": [{"directives": {"add": []}}]}, "unknown key `add`"),
            ({"changes": [API], "security_invariants": [{"path": "/"}]}, "unauthenticated_status"),
            ({"changes": [API], "security_invariants": [{"path": "/x", "unauthenticated_status": 401}]}, "not a location"),
        ]
        for field, values in {
            "path": ["api", "", 1, [], None], "path_prefix": [["/a", "b"]], "method": ["", 1, [], "A B"],
            "authenticated": ["yes", 1, None], "body_up_to": ["1t", -1, True, None], "client": ["10.0.0.0/33", 1, []],
            "from": [None, 403, "status", "status 4", "http://a", "files", [], {}, {"proxy": 1}, {"status": 403, "file": True},
                     {"status": 403, "redirected": 1}, {"file": False}],
        }.items():  # fmt: skip
            for value in values:
                cases.append(({"changes": [{**API, field: value}]}, rf"changes\[0\].{field}` must be .*got"))
        for raw, message in cases:
            with self.subTest(raw=raw), self.assertRaisesRegex(ValueError, message):
                self.parse(raw)


class TestVerification(ChangesTestCase):
    OLD = WEB + "location /api/ { proxy_pass http://a; }"
    NEW = WEB + "location /api/ { proxy_pass http://b; }"

    def test_certified(self) -> None:
        v1, v2 = self.pair(self.OLD, self.NEW)
        self.assertEqual(self.failures(v1, v2, API), {})
        # Overlapping changes may say the same thing twice
        self.assertEqual(self.failures(v1, v2, API, {**API, "path_prefix": "/api/x"}), {})

    def test_wrong_intents(self) -> None:
        v1, v2 = self.pair(self.OLD, self.NEW + " location = /new { return 403; }")
        added = {"path": "/new", "from": ["proxy http://web", "status 413"], "to": ["status 403", "status 413"], "partial": True}
        self.assertEqual(self.failures(v1, v2, API, added), {})
        for name, changes, obligation, text in (
            ("missing change", [API], "nginx_non_regression", 'path="/new"'),
            ("wrong from", [{**API, "from": "proxy http://c"}, added], "nginx_change_1_baseline", "V1=proxy_pass(http://a)"),
            ("wrong to", [{**API, "to": "status 404"}, added], "nginx_change_1_safety", "V2=proxy_pass(http://b)"),
            ("wide path", [{**API, "path_prefix": "/a"}, added], "nginx_change_1_baseline", "by `location = /api`"),
            ("wide size", [{**API, "body_up_to": "2m"}, added], "nginx_change_1_baseline", "V1=HTTP 413"),
            ("narrow size", [{**API, "body_up_to": 10}, added], "nginx_non_regression", "body=11 B"),
            ("narrow method", [{**API, "method": "GET"}, added], "nginx_non_regression", "method="),
            ("no effect", [API, added, {**API, "path_prefix": "/api/", "path": "/api", "except": [{"path_prefix": "/api"}]}],
             "nginx_change_3_effectiveness", "no request"),
            ("directives", [{"path_prefix": "/api/", "directives": {"added": ["expires 1h;"]}}, added],
             "nginx_change_1_directives", "V2=proxy_pass(http://b)"),
        ):  # fmt: skip
            with self.subTest(name):
                self.assertIn(text, self.failures(v1, v2, *changes)[obligation])

    def test_invariant(self) -> None:
        protected = f"location /admin {{ {AUTH} proxy_pass http://adm; }}"
        v1, v2 = self.pair(self.OLD + protected, self.NEW + protected)
        invariants = [{"path": "/admin", "unauthenticated_status": 401}]
        self.assertEqual(self.failures(v1, v2, API, security_invariants=invariants), {})
        invariants = [{"path": "/admin", "unauthenticated_status": 403}]
        failures = self.failures(v1, v2, API, security_invariants=invariants)
        self.assertEqual([*failures], ["nginx_security_invariant_1"])
        self.assertIn("V2=HTTP 401", failures["nginx_security_invariant_1"])

    def test_static_files(self) -> None:
        v1, v2 = self.pair(WEB, WEB + "location /s/ { root /srv/www; }")
        small = {"path_prefix": "/s/", "body_up_to": "1m", "from": "proxy http://web", "to": STATIC}
        large = {**small, "from": "status 413", "partial": True, "body_larger_than": "1m"}
        del large["body_up_to"]
        self.assertEqual(self.failures(v1, v2, small, large), {})
        for missing, text in (("file", "V2=file(/srv/www/s/"), ("status 403", "V2=HTTP 403"), ("status 404", "V2=HTTP 404")):
            with self.subTest(missing=missing):
                to = [outcome for outcome in STATIC if outcome != missing]
                self.assertIn(text, self.failures(v1, v2, {**small, "to": to}, large)["nginx_change_1_safety"])
        # The 301 of a directory is decided apart from the files
        to = [outcome for outcome in STATIC if outcome != "status 301"]
        self.assertRegex(self.failures(v1, v2, {**small, "to": to}, large)["nginx_change_1_safety"], "301")
        # The directory of the files counts if the intent gives it
        self.assertEqual(self.failures(v1, v2, {**small, "to": [{"file": "/srv/www"}, *STATIC[1:]]}, large), {})
        self.assertTrue(self.failures(v1, v2, {**small, "to": [{"file": "/srv/other"}, *STATIC[1:]]}, large))

    def test_partial_change_is_not_a_blank_cheque(self) -> None:
        old, new = (WEB + rf"location ~ \.php$ {{ proxy_pass http://{name}; }}" for name in ("a", "b"))
        change = {"body_up_to": "1m", "from": "proxy http://a", "to": "proxy http://b", "partial": True}
        v1, v2 = self.pair(old, new)
        self.assertEqual(self.failures(v1, v2, change), {})
        self.assertTrue(self.failures(v1, v2, {**change, "from": "proxy http://b", "to": "proxy http://a"}))
        self.assertTrue(self.failures(v1, v2, {**change, "from": "proxy http://web"}))
        v1, v2 = self.pair(old, new + " location = /x { proxy_pass http://c; }")
        self.assertTrue(self.failures(v1, v2, change))

    def test_directives(self) -> None:
        header = "add_header X 1;"
        v1, v2 = self.pair(WEB, f"{header} {WEB}")
        self.assertEqual(self.failures(v1, v2, {"directives": {"added": [header]}}), {})
        for texts in ({"removed": [header]}, {"added": ["add_header X 2;"]}):
            with self.subTest(texts=texts):
                failures = self.failures(v1, v2, {"directives": texts})
                self.assertIn("under different directives", failures["nginx_change_1_directives"])
        # A directive that only some requests of the region lose
        old, new = (rf"{WEB} location ~ \.php$ {{ proxy_pass http://web; {text} }}" for text in ("expires 1h;", ""))
        v3, v4 = self.pair(old, new)
        self.assertEqual(self.failures(v3, v4, {"directives": {"removed": ["expires 1h;"]}, "partial": True}), {})
        self.assertTrue(self.failures(v3, v4, {"directives": {"removed": ["expires 2h;"]}, "partial": True}))
        v1, v2 = self.pair(WEB, f"{header} {WEB}")
        # It is not enough that the outcome is the same
        self.assertIn("add_header X 1;", self.failures(v1, v2, {**API, "path_prefix": "/x"})["nginx_non_regression"])

    def test_unsupported_and_captures(self) -> None:
        capture = " location /c { rewrite ^/c(.*)$ /d$1 last; }"
        v1, v2 = self.pair(self.OLD + capture, self.NEW + capture)
        # A `rewrite` is not direct, and the configuration is above the size limit of the checker
        # evaluated as a whole
        report = self.verify(v1, v2, {"changes": [API]}, kernel=True)
        self.assertIn("is not direct", report.unsupported)
        self.assertIn("too large for an evaluation in the kernel", report.unsupported)
        report = self.verify(v1, v2, {"changes": [API]})
        # A `rewrite` that uses a capture is exact in the checker
        self.assertTrue(report.passed)
        self.assertEqual(report.unsupported, "")

    def test_one_rewrite_in_the_kernel(self) -> None:
        # A location of one `rewrite` to a fixed URI is read by the certificate checker (`NginxAbs.aStep`):
        # the requests of /c go to /api/x, so they change too
        rewrite = " location /c { rewrite ^ /api/x last; }"
        v1, v2 = self.pair(self.OLD + rewrite, self.NEW + rewrite)
        kernel = self.verify(v1, v2, {"changes": [API]}, kernel=True)
        self.assertEqual(kernel.unsupported, "")
        compiled = self.verify(v1, v2, {"changes": [API]})
        verdicts = {o.name: o.passed for o in compiled.obligations}
        self.assertFalse(verdicts["nginx_non_regression"])
        self.assertEqual({o.name: o.passed for o in kernel.obligations}, verdicts)

    def test_wrong_answer_of_the_checker_is_an_error(self) -> None:
        v1, v2 = self.pair(self.OLD, self.NEW)
        real = symbolic.run_checker

        def lie(
            request: dict[str, Any], timeout_s: float | None = None, keep: bool = False, lane: int = 0
        ) -> dict[str, Any]:
            answer = copy.deepcopy(real(request, timeout_s, keep=keep, lane=lane))
            # The questions of the inference, if any, keep their answers
            for entry in answer["obligations"] if isinstance(answer["obligations"], list) else []:
                if entry["name"] == "safety" and not entry["holds"]:
                    entry["new"] = {"kind": "status", "value": 200, "ctx": 0, "via": []}
            return answer

        with mock.patch.object(symbolic, "run_checker", lie):
            with self.assertRaisesRegex(symbolic.SymbolicEngineError, "does not confirm"):
                self.verify(v1, v2, {"changes": [{**API, "to": "status 404"}]})

    def test_reference_evaluator_and_null_bytes(self) -> None:
        """
        The reference evaluator answers 400 to a path with a null byte before it selects a server, as
        `Http.evalServers` and nginx do: without it, each example of the real histories whose path has
        one was an internal error.
        """
        v1, _ = self.pair(WEB, WEB)
        ir = nginx.parse_nginx_conf(v1)
        for server in (0, len(ir.servers)):
            with self.subTest(server=server):
                outcome = symbolic.evaluate_request(ir, {"server": server, "path": "/a\x00b"}, nginx._IdTable())
                self.assertEqual(outcome.text, nginx.BAD_REQUEST)


class TestInference(ChangesTestCase):
    def changes(self, old: str, new: str, **options: Any) -> list[dict[str, Any]]:
        return self.infer(old, new, **options)["changes"]

    def test_larger_limit(self) -> None:
        intent = nginx.infer_intent(V1, GOOD)
        self.assertEqual(intent, {"changes": [{
            "path": "/api/upload", "body_larger_than": "4g", "body_up_to": "16g",
            "from": "status 413", "to": "proxy http://upload_service",
        }]})  # fmt: skip
        self.assertIn("  # 1. V1: `location = /api/upload`\n  # V2: `location = /api/upload`\n", intent.body)
        self.assertEqual(intent.notes, [])

    def test_lost_authentication(self) -> None:
        intent = nginx.infer_intent(V1, BROKEN)
        self.assertEqual(intent["changes"][0], {
            "path": "/admin", "authenticated": False, "body_up_to": "1m",
            "from": "status 401", "to": "proxy http://admin_service",
        })  # fmt: skip
        (warning,) = intent.notes
        self.assertRegex(warning, "WARNING: change 1: requests without credentials")
        # For the other clients, the outcome is the same one under other directives
        self.assertEqual(intent["changes"][-1]["directives"], {
            "removed": ['auth_basic "Admin Area";', "auth_basic_user_file /etc/nginx/htpasswd;"]
        })  # fmt: skip

    def test_new_and_removed_locations(self) -> None:
        api = {"path_prefix": "/api/", "body_up_to": "1m"}
        new = WEB + "location /api/ { proxy_pass http://a; } location = /api { proxy_pass http://web; }"
        base = WEB + "location = /api { proxy_pass http://web; }"
        self.assertEqual(self.changes(base, new), [{**api, "from": "proxy http://web", "to": "proxy http://a"}])
        self.assertEqual(self.changes(new, base), [{**api, "from": "proxy http://a", "to": "proxy http://web"}])

    def test_changed_upstream_with_exception(self) -> None:
        inner = "location /api/v2/ { proxy_pass http://c; } "
        changes = self.changes(
            f"{WEB}{inner}location /api/ {{ proxy_pass http://a; }}", f"{WEB}{inner}location /api/ {{ proxy_pass http://b; }}"
        )
        # `/api/v2` is redirected to `/api/v2/` in both versions
        self.assertEqual(changes, [{**API, "except": [{"path": "/api/v2", "path_prefix": "/api/v2/"}]}])

    def test_same_change_in_several_places(self) -> None:
        text = WEB + "location /a/ { proxy_pass http://%s; } location /b/ { proxy_pass http://%s; }"
        self.assertEqual(
            self.changes(text % ("a", "a"), text % ("b", "b")), [{**API, "path_prefix": ["/a/", "/b/"]}]
        )

    def test_shadowed_location(self) -> None:
        admin = f"location /admin {{ {AUTH} proxy_pass http://adm; }}"
        intent = self.infer(WEB + admin, WEB + admin + " location ~ ^/admin { proxy_pass http://adm; }")
        self.assertIn(
            "WARNING: no request reaches `location /admin` in V2, because `location ~ ^/admin` comes first", intent.notes
        )
        self.assertTrue(any("credentials" in note for note in intent.notes), intent.notes)
        # A location that some requests reach is not shadowed
        intent = self.infer(WEB + admin, WEB + admin + r" location ~ \.php$ { proxy_pass http://adm; }")
        self.assertFalse(any("no request reaches" in note for note in intent.notes), intent.notes)

    def test_one_method(self) -> None:
        location = WEB + "location /f { proxy_pass http://a; %s }"
        changes = self.changes(location % "", location % "limit_except GET POST { deny all; }")
        self.assertEqual(changes[0], {
            "path_prefix": "/f", "body_up_to": "1m", "from": "proxy http://a", "to": "status 403",
            "except": [{"method": ["GET", "HEAD", "POST"]}],
        })  # fmt: skip

    def test_lost_address_restriction(self) -> None:
        location = WEB + "location /a { client_max_body_size 0; %s proxy_pass http://a; }"
        intent = self.infer(location % "allow 10.0.0.0/8; deny all;", location % "")
        self.assertEqual(intent["changes"], [{
            "path_prefix": "/a", "from": "status 403", "to": "proxy http://a", "except": [{"client": "10.0.0.0/8"}],
        }])  # fmt: skip
        self.assertRegex(intent.notes[0], "WARNING: change 1: .*HTTP 403")
        intent = self.infer(location % "", location % "deny 192.0.2.7;")
        self.assertEqual(intent["changes"], [{
            "path_prefix": "/a", "client": "192.0.2.7/32", "from": "proxy http://a", "to": "status 403",
        }])  # fmt: skip
        self.assertEqual(intent.notes, [])

    def test_reachable_path(self) -> None:
        intent = self.infer(
            WEB + "location = /old { return 404; }", WEB + "location = /old { return 301 https://www.example.com/; }"
        )
        # Above the limit, HTTP 413 depends on whether the request declares its size
        self.assertEqual(intent["changes"], [
            {"path": "/old", "body_up_to": "1m", "from": "status 404", "to": "status 301"},
            {"path": "/old", "body_larger_than": "1m", "from": ["status 404", "status 413"],
             "to": ["status 301", "status 413"], "partial": True},
        ])  # fmt: skip
        self.assertRegex(intent.notes[0], "changes 1 to 2: .*becomes reachable")

    def test_changes_that_depend_on_files(self) -> None:
        changes = self.changes(WEB, WEB + "location /s/ { root /srv/www; }")
        self.assertEqual(changes[0], {
            "path_prefix": "/s/", "body_up_to": "1m", "from": "proxy http://web", "to": STATIC,
        })  # fmt: skip
        root = "client_max_body_size 0; root /srv; "
        (change,) = self.changes(
            root + "location / { try_files $uri =404; }",
            root + "location / { try_files $uri @app; } location @app { proxy_pass http://app; }",
        )
        self.assertTrue(change["partial"])
        self.assertIn("status 404", change["from"])
        self.assertIn("proxy http://app", change["to"])
        self.assertIn("file", change["to"])

    def test_other_directory(self) -> None:
        text = "client_max_body_size 0; location / { root /srv/%s; }"
        (change,) = self.changes(text % "a", text % "b")
        self.assertEqual((change["from"][0], change["to"][0]), ({"file": "/srv/a"}, {"file": "/srv/b"}))

    def test_internal_redirect(self) -> None:
        text = "client_max_body_size 0; " + WEB + "location /a { %s }"
        (change,) = self.changes(text % "proxy_pass http://web;", text % "rewrite ^ /b last;")
        self.assertEqual(change, {
            "path_prefix": "/a", "from": {"proxy": "http://web", "redirected": False},
            "to": {"proxy": "http://web", "redirected": True}, "partial": True,
        })  # fmt: skip

    def test_several_servers(self) -> None:
        text = "server { server_name a.example.com; %s } server { server_name b.example.com; %s }"
        old, new = (f"location / {{ proxy_pass http://{name}; }}" for name in "ab")
        change = {"body_up_to": "1m", "from": "proxy http://a", "to": "proxy http://b"}
        self.assertEqual(self.changes(text % (old, old), text % (old, new)), [{"server": "b.example.com", **change}])
        self.assertEqual(self.changes(text % (old, old), text % (new, new)), [change])
        with self.assertRaisesRegex(ValueError, "V1 has 2 servers and V2 has 1"):
            self.infer(text % (old, old), old)

    def test_directives_that_are_not_interpreted(self) -> None:
        intent = self.infer(WEB + "location /a { proxy_pass http://a; }",
                            "add_header X 1; " + WEB + "location /a { proxy_pass http://a; }")  # fmt: skip
        self.assertEqual(intent["changes"], [{"directives": {"added": ["add_header X 1;"]}}])
        location = WEB + "location /a { proxy_pass http://a; expires %s; }"
        self.assertEqual(self.changes(location % "1h", location % "2h"), [{
            "path_prefix": "/a", "directives": {"removed": ["expires 1h;"], "added": ["expires 2h;"]},
        }])  # fmt: skip

    def test_directives_only_say_so(self) -> None:
        location = WEB + "location /a { proxy_pass http://a; %s }"
        intent = self.infer(location % "expires 1h;", "add_header X 1; " + location % "expires 2h;")
        self.assertEqual(intent.notes, [intent.summary])
        self.assertRegex(intent.summary, r"^No modeled outcome changes; directives changed: ")
        for text in ("expires, add_header on all requests", "not a change of behaviour"):
            self.assertIn(text, intent.summary)
        # With one change of outcome, the intent certifies behaviour: no such remark
        intent = self.infer(location % "expires 1h;", location.replace("http://a", "http://b") % "expires 2h;")
        self.assertTrue(any("from" in change for change in intent["changes"]))
        self.assertEqual((intent.summary, intent.notes), ("", []))

    def test_no_change(self) -> None:
        intent = self.infer(WEB + "location /a { return 403; }", "location /a { return 403; } " + WEB)
        self.assertEqual((intent, intent.notes), ({}, []))

    def test_unsupported_constructs(self) -> None:
        for old, new, message in (
            (WEB, WEB + "location /a { limit_req zone=z; }", r"`location /a` is not modeled in V2 \(`limit_req` not modeled"),
        ):
            with self.subTest(new=new), self.assertRaisesRegex(ValueError, message):
                self.infer(old, new)

    def test_rewrite_with_a_capture_is_inferred(self) -> None:
        intent = self.infer(WEB, WEB + "location /c { rewrite ^/c(.*)$ /d$1 last; }")
        self.assertTrue(intent)

    def test_limit_on_changes(self) -> None:
        text = "client_max_body_size 0; " + WEB
        new = text + " ".join(f"location = /{n} {{ proxy_pass http://u{n}; }}" for n in range(4))
        self.assertEqual(len(self.changes(text, new, max_changes=4)), 4)
        with self.assertRaisesRegex(ValueError, "more than 3 changes.*path /[0-3]: proxy http://web -> proxy http://u"):
            self.infer(text, new, max_changes=3)
        with self.assertRaisesRegex(ValueError, "at least 1"):
            self.infer(text, new, max_changes=0)


# --- Random configurations --------------------------------------------------------------------

MATCHES = ["/a/", "/a/b", "= /a/b", "= /f.html", r"~ \.html$", "^~ /a/c"]
SETTINGS = ["", "", AUTH, "client_max_body_size 10;", "allow 10.0.0.0/8; deny all;", "error_page 403 404 /f.html;", "internal;"]
HANDLERS = ["proxy_pass http://a;", "proxy_pass http://b;", "return 403;", "return 200;", "root /srv;", "root /alt;"]
REDIRECTS = [
    "root /srv; try_files $uri =404;", "root /srv; try_files $uri /f.html;", "try_files $uri @app;",
    "rewrite ^ /f.html last;", "root /srv; rewrite ^ /a/b break;", "alias /alt/;",
]  # fmt: skip
NAMED = "location @app { proxy_pass http://app; }"


def random_location(rng: random.Random, handlers: list[str]) -> str:
    return f"{rng.choice(SETTINGS)} {rng.choice(handlers)}"


def render(locations: dict[str, str]) -> str:
    texts = [f"location {match} {{ {body} }}" for match, body in locations.items()]
    return "client_max_body_size 100; " + " ".join([*texts, NAMED])


def random_locations(rng: random.Random, handlers: list[str]) -> dict[str, str]:
    locations = {match: random_location(rng, handlers) for match in rng.sample(MATCHES, rng.randint(1, 3))}
    return {"/": rng.choice(handlers), **locations}


def universe() -> list[Request]:
    files = [f"{root}/{name}" for root in ("/srv", "/alt") for name in ("a/b", "f.html", "index.html", "a/index.html")]
    worlds = [(frozenset(), frozenset()), (frozenset(files), frozenset({"/srv", "/alt", "/srv/a", "/alt/a"})),
              (frozenset(files[:1]), frozenset({"/srv/a/c"}))]  # fmt: skip
    return [
        Request(path, size, auth, declared, method, address, *world)
        for path, size, auth, declared, method, address, world in itertools.product(
            ["/", "/a", "/a/", "/a/b", "/a/c", "/a/x.html", "/f.html"], [0, 11, 101], [False, True], [True, False],
            ["GET", "POST", "PUT"], [1, 10 << 24], worlds,
        )
    ]  # fmt: skip


def as_raw(request: Request) -> dict[str, Any]:
    return {
        "path": request.path, "body_size": request.body_size, "has_auth": request.has_auth, "method": request.method,
        "has_content_length": request.has_content_length, "client_address": request.address, "server": 0,
    }  # fmt: skip


class TestRandomConfigurations(ChangesTestCase):
    def test_altered_configuration(self) -> None:
        """Every outcome that is not expected is another one in the altered configuration."""
        rng = random.Random(26)
        requests = universe()
        unexpected = expected = kept = 0
        for number in range(150):
            text = render(random_locations(rng, HANDLERS + REDIRECTS))
            path = self.write("v.conf", f"server {{ {text} }}")
            (server,) = nginx.parse_nginx_conf(path).servers
            chosen = rng.sample(requests, 150)
            outcomes = [server.evaluate(request) for request in chosen]
            seen = list(dict.fromkeys(map(nginx_changes._answer_of, outcomes)))
            answers = tuple(answer for answer in seen if rng.random() < 0.7)
            altered = nginx.NginxServer(nginx_changes._altered(server, answers))
            for request, outcome in zip(chosen, outcomes):
                other = altered.evaluate(request)
                same = (outcome.text, outcome.path, [c for _, c in outcome.via]) == (
                    other.text, other.path, [c for _, c in other.via]
                ) and other.context != nginx_changes._MARK  # fmt: skip
                if nginx_changes._covers(answers, outcome):
                    expected += 1
                    kept += same
                elif len(outcome.via) > 10:
                    self.assertTrue(nginx_changes._may_loop(server), text)      # HTTP 500, decided apart
                else:
                    unexpected += 1
                    self.assertFalse(same, (number, text, answers, request, outcome, other))
        self.assertGreater(unexpected, 1000)
        self.assertGreater(kept, expected / 2)

    def check_pair(self, rng: random.Random, handlers: list[str]) -> bool:
        """Compare the inferred intent with an enumeration. False if no intent is found."""
        old = random_locations(rng, handlers)
        new = dict(old)
        match rng.choice(["add", "remove", "change"]):
            case "add":
                new[rng.choice(MATCHES)] = random_location(rng, handlers)
            case "remove" if len(new) > 1:
                del new[rng.choice([*new][1:])]
            case _:
                new[rng.choice([*new])] = random_location(rng, handlers)
        v1, v2 = self.pair(render(old), render(new))
        servers = [nginx.parse_nginx_conf(path).servers[0] for path in (v1, v2)]
        with self.subTest(old=render(old), new=render(new)):
            try:
                intent = nginx.infer_intent(v1, v2)
            except ValueError as exc:
                self.assertIn("no description of the change was found", str(exc), (v1.read_text(), v2.read_text()))
                return False
            pairs = [(r, servers[0].evaluate(r), servers[1].evaluate(r)) for r in universe()]
            if not intent:
                self.assertTrue(all(before == after for _, before, after in pairs))
                return True
            self.assertTrue(self.verify(v1, v2, intent).passed)
            irs = tuple(map(nginx.parse_nginx_conf, (v1, v2)))
            changes = nginx_changes.parse_intent(dict(intent), irs).changes
            regions = [change.region(1) for change in changes]
            for request, before, after in pairs:
                raw = as_raw(request)
                inside = [c for c, r in zip(changes, regions) if symbolic.is_in_request_region(r, raw)]
                if before != after:
                    self.assertTrue(inside, (request, before, after))
                for change in inside:
                    if change.directives is not None:
                        self.assertEqual(before.text, after.text, request)
                        continue
                    both = change.before + change.after
                    self.assertTrue(nginx_changes._covers(both if change.partial else change.before, before) or (
                        change.partial and before.text == after.text), (request, before, change))  # fmt: skip
                    self.assertTrue(nginx_changes._covers(both if change.partial else change.after, after) or (
                        change.partial and before.text == after.text), (request, after, change))  # fmt: skip
            if len(changes) > 1 and not any(change.partial for change in changes):
                # Each change is necessary. A partial one may hold requests that another one says more about
                rest = {**intent, "changes": intent["changes"][1:]}
                self.assertFalse(self.verify(v1, v2, rest).passed)
        return True

    def test_direct_locations_against_enumeration(self) -> None:
        rng = random.Random(1)
        for _ in range(12):
            self.assertTrue(self.check_pair(rng, HANDLERS[:4]))

    def test_files_and_redirects_against_enumeration(self) -> None:
        rng = random.Random(2)
        found = [self.check_pair(rng, HANDLERS + REDIRECTS) for _ in range(12)]
        self.assertGreater(sum(found), 8)


class TestCommand(ChangesTestCase):
    def run_cli(self, *args: str | Path) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = cli.main([*map(str, args)])
        return code, out.getvalue(), err.getvalue()

    def test_infer(self) -> None:
        code, out, err = self.run_cli("infer", "nginx", V1, GOOD)
        self.assertEqual(code, 0, err)
        self.assertEqual(yaml.safe_load(out)["changes"][0]["path"], "/api/upload")
        self.assertTrue(out.startswith(f"# Inferred from {V1.name} and {GOOD.name}. This file must be reviewed:"))
        self.assertIn("CERTIFIED", err)

    def test_inferred_file_is_accepted_by_verify(self) -> None:
        path = self.dir / "intent.yaml"
        self.assertEqual(self.run_cli("infer", "nginx", V1, GOOD, "-o", path)[0], 0)
        code, out, _ = self.run_cli("verify", "nginx", V1, GOOD, path)
        self.assertEqual(code, 0)
        self.assertIn("Engine: compiled", out)
        self.assertEqual(self.run_cli("verify", "nginx", V1, GOOD, path, "--engine", "compiled")[0], 0)
        code, out, _ = self.run_cli("verify", "nginx", V1, GOOD, path, "--engine", "kernel")
        self.assertEqual((code, "Engine: kernel" in out), (0, True))
        code, out, _ = self.run_cli("verify", "nginx", V1, BROKEN, path)
        self.assertEqual((code, 'path="/admin"' in out), (1, True))
        with self.assertRaisesRegex(ValueError, "No proof is generated for an intent with `changes`"):
            nginx.generate_lean_proof(V1, GOOD, path)

    def test_directives_only_in_header_and_hook_report(self) -> None:
        v1, v2 = self.pair(WEB, "add_header X 1; " + WEB)
        code, out, err = self.run_cli("infer", "nginx", v1, v2)
        self.assertEqual(code, 0, err)
        header = [line for line in out.splitlines() if line.startswith("#")]
        self.assertTrue(header[2].startswith("# No modeled outcome changes; directives changed: add_header on all"))
        spec = importlib.util.spec_from_file_location("pr_verify_hook", HOOK)
        assert spec is not None and spec.loader is not None
        hook = importlib.util.module_from_spec(spec)
        self.addCleanup(sys.modules.pop, spec.name, None)
        sys.modules[spec.name] = hook       # for its dataclasses
        spec.loader.exec_module(hook)
        for side, path in (("base", v1), ("head", v2)):
            (self.dir / side).mkdir()
            (self.dir / side / "nginx.conf").write_bytes(path.read_bytes())
        verifier = hook.Verifier(self.dir / "base", self.dir / "head")
        result = verifier.check(hook.Target("nginx", "nginx.conf", None, {}))
        self.assertEqual(result.verdict, hook.PROPOSED)
        report = hook.render([result], [], markdown=False)
        self.assertIn("Note: No modeled outcome changes; directives changed: add_header on all requests", report)

    def test_no_change_and_limit(self) -> None:
        path = self.dir / "intent.yaml"
        code, out, _ = self.run_cli("infer", "nginx", V1, V1, "-o", path)
        self.assertEqual((code, path.exists()), (0, False))
        self.assertIn("No changed outcome between", out)
        code, out, err = self.run_cli("infer", "nginx", V1, BROKEN, "--max-changes", "1")
        self.assertEqual((code, out), (2, ""))
        self.assertIn("more than 1 changes", err)


if __name__ == "__main__":
    unittest.main()

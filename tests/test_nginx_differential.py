"""
Differential random testing of the nginx model: the Python mirror, the Lean model and a real nginx
answer the same random requests on the same random configurations. See docs/model-gap.md.
"""

from __future__ import annotations

import json
import os
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict
from pathlib import Path
from unittest import mock

from differential import nginx_gen, nginx_real
from differential.lean_eval import evaluate_in_lean, model_request, new_ids, show_outcome
from differential.nginx_gen import Case, GeneratedRequest, generate_cases, make_server
from lean_diff_proof.frontends import nginx

CASES_ENV_VAR = "DIFFPROVE_DIFF_CASES"      # number of random configurations
SEED_ENV_VAR = "DIFFPROVE_DIFF_SEED"
DEFAULT_CASES, DEFAULT_SEED = 40, 17
SHOWN_MISMATCHES = 2

# Discrepancies that were fixed: `(configuration, [(request, outcome)])`. All the evaluators run them.
REGRESSIONS = [
    # Without a handler and without `root`, the static module still refuses the other methods.
    (
        make_server([
            "location /none { }",
            "location /page { error_page 405 @page; }",
            "location /limited { limit_except GET { allow all; } }",
            "location @page { return 211 r211; }",
        ]),
        [
            (GeneratedRequest("/none"), "HTTP 404"),
            (GeneratedRequest("/none", "POST"), "HTTP 404"),
            (GeneratedRequest("/none", "PUT"), "HTTP 405"),
            (GeneratedRequest("/none/", "DELETE"), "HTTP 405"),
            (GeneratedRequest("/unmatched", "PURGE"), "HTTP 405"),
            (GeneratedRequest("/page", "PUT"), "HTTP 211 after error_page 405"),
            (GeneratedRequest("/page", "HEAD"), "HTTP 404"),
            (GeneratedRequest("/limited", "PATCH"), "HTTP 405"),
        ],
    ),
    # A path with a null byte gets 400 before any location is selected, even one that answers at once or
    # refuses the body; no other control byte does.
    (
        make_server([
            "location / { return 200 any; }",
            "location /small { client_max_body_size 1; }",
        ]),
        [
            (GeneratedRequest("/a\x00b"), "HTTP 400"),
            (GeneratedRequest("/\x00"), "HTTP 400"),
            (GeneratedRequest("/small/\x00", "POST", 10), "HTTP 400"),
            (GeneratedRequest("/small/x", "POST", 10), "HTTP 413"),
            (GeneratedRequest("/a\x01b"), "HTTP 200"),
            (GeneratedRequest("/a\x7f"), "HTTP 200"),
        ],
    ),
]

# What nginx makes of a request target: the resulting `$uri`, or a status if it refuses the target.
NORMALIZATION_CONF = make_server(["location / { return 200 $uri; }", "location /a/b { return 200 in:$uri; }"])
NORMALIZATION = [
    ("/a/b", "in:/a/b"),
    ("/a//b", "in:/a/b"),
    ("//a///b", "in:/a/b"),
    ("/a/./b", "in:/a/b"),
    ("/a/x/../b", "in:/a/b"),
    ("/a/b/..", "/a/"),
    ("/a/b/.", "in:/a/b/"),
    ("/a%2fb", "in:/a/b"),
    ("/a%2F%2Fb", "in:/a/b"),
    ("/%61/b", "in:/a/b"),
    ("/x/%2e%2e/a/b", "in:/a/b"),
    ("/a%20b", "/a b"),
    ("/a+b", "/a+b"),
    ("/a%3Fb", "/a?b"),
    ("/a%252Fb", "/a%2Fb"),
    ("/a/b?x=//y%2f", "in:/a/b"),
    ("http://s0.example.com/a//b", "in:/a/b"),
    ("/../a", 400),
    ("/%2e%2e/a", 400),
    ("/a%00", 400),
    ("/a%zz", 400),
    # A null byte anywhere in the decoded path, and no other byte, is refused before routing
    ("/a%00b", 400),
    ("/%00", 400),
    ("/a/%00/b", 400),
    ("/a%2500", "/a%00"),
    ("/a%01", "/a\x01"),
    ("/a%09", "/a\t"),
    ("/a%0a", "/a\n"),
    ("/a%0d", "/a\r"),
    ("/a%1f", "/a\x1f"),
    ("/a%7f", "/a\x7f"),
]


class TestDifferential(unittest.TestCase):
    """The configurations are served once, for all the tests of the class."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.seed = int(os.environ.get(SEED_ENV_VAR) or DEFAULT_SEED)
        cls.cases = generate_cases(cls.seed, int(os.environ.get(CASES_ENV_VAR) or DEFAULT_CASES))
        cls.first_regression = len(cls.cases)
        for number, (http, rows) in enumerate(REGRESSIONS):
            cls.cases.append(Case(f"regression-{number}", http, tuple(request for request, _ in rows)))
        cls.cases.append(Case("normalization", NORMALIZATION_CONF, ()))
        tmp = tempfile.TemporaryDirectory(prefix="diffprove-nginx-")
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name).resolve()
        nginx_real.populate(cls.work)
        cls.files, cls.directories = nginx_real.list_files(cls.work)
        backends = nginx_real.Backends()
        cls.addClassCleanup(backends.close)
        texts = [case.http for case in cls.cases]
        cls.unavailable = ""
        try:
            cls.servers = nginx_real.NginxServers(nginx_real.find_nginx(), texts, backends.ports, cls.work)
        except nginx_real.NginxUnavailable as exc:
            cls.unavailable = str(exc)
            cls.servers = nginx_real.NginxServers(None, texts, backends.ports, cls.work)
        cls.addClassCleanup(cls.servers.close)
        cls.irs = [nginx.parse_nginx_conf(path) for path in cls.servers.paths]

    def model(self, number: int) -> list[nginx.Outcome]:
        return [self.irs[number].evaluate(request, server) for request, server in self.requests(number)]

    def requests(self, number: int) -> list[tuple[nginx.Request, int]]:
        return [
            (model_request(request, self.files, self.directories), request.server)
            for request in self.cases[number].requests
        ]

    def lean(self, number: int) -> list[str]:
        requests = self.requests(number)
        return evaluate_in_lean(self.irs[number], requests) if requests else []

    def shown(self, number: int) -> list[str]:
        ids = new_ids(self.irs[number])
        return [show_outcome(outcome, ids) for outcome in self.model(number)]

    def observe(self, number: int, index: int) -> str:
        request = self.cases[number].requests[index]
        return nginx_real.observe(nginx_real.send(self.servers.ports[number], request), request.method)

    def report(self, mismatches: list[tuple[int, int]], compared: int) -> None:
        """Fail if there are mismatches, given as `(case, request)`."""
        if not mismatches:
            return
        lean = {number: self.lean(number) for number in dict.fromkeys(number for number, _ in mismatches)}
        details = []
        for number, index in mismatches:
            case = self.cases[number]
            details.append({
                "seed": self.seed,
                "case": case.name,
                "request": asdict(case.requests[index]),
                "python": self.shown(number)[index],
                "python_trace": str(self.model(number)[index]),
                "lean": lean[number][index],
                "nginx": "not available" if self.unavailable else self.observe(number, index),
                "config": case.http,
            })
        with tempfile.NamedTemporaryFile(
            "w", prefix="diffprove-mismatch-", suffix=".json", delete=False, encoding="utf-8"
        ) as file:
            json.dump(details, file, indent=1)
        text = "\n".join(
            "\n".join(f"{key}: {value}" for key, value in detail.items()) for detail in details[:SHOWN_MISMATCHES]
        )
        self.fail(f"{len(mismatches)} mismatches in {compared} requests, written to {file.name}\n{text}")

    def test_generated_configurations_are_modeled(self) -> None:
        reasons = [loc.opaque_reason for ir in self.irs for server in ir.servers for loc in server.routes if loc.opaque]
        self.assertEqual(reasons, [])

    def test_python_mirror_against_lean(self) -> None:
        with ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 1)) as pool:
            lean = list(pool.map(self.lean, range(len(self.cases))))
        mismatches = [
            (number, index)
            for number, outcomes in enumerate(lean)
            for index, (a, b) in enumerate(zip(self.shown(number), outcomes, strict=True))
            if a != b
        ]
        self.report(mismatches, sum(map(len, lean)))

    def test_model_against_nginx(self) -> None:
        if self.unavailable:
            self.skipTest(f"no comparison with a real nginx: {self.unavailable}")
        mismatches, compared = [], 0
        for number, case in enumerate(self.cases):
            for index, (request, outcome) in enumerate(zip(case.requests, self.model(number), strict=True)):
                if outcome.text == nginx.UNMODELED:
                    continue
                compared += 1
                if self.observe(number, index) != nginx_real.expected_observation(outcome, request.method, self.work):
                    mismatches.append((number, index))
        self.assertGreater(compared, 0)
        self.report(mismatches, compared)

    def test_regressions(self) -> None:
        """The outcomes of the model. The other tests compare them with Lean and nginx."""
        for number, (_, rows) in enumerate(REGRESSIONS, start=self.first_regression):
            for (request, expected), outcome in zip(rows, self.model(number), strict=True):
                with self.subTest(case=self.cases[number].name, request=request):
                    self.assertEqual(str(outcome), expected)

    def test_normalization_of_the_request_target(self) -> None:
        """The path of the model is the one that nginx computes from the target."""
        if self.unavailable:
            self.skipTest(f"no measure with a real nginx: {self.unavailable}")
        for target, expected in NORMALIZATION:
            with self.subTest(target=target):
                response = nginx_real.send(self.servers.ports[-1], GeneratedRequest("/"), target)
                answer = response.body.decode() if response.status == 200 else response.status
                self.assertEqual(answer, expected)


class TestGenerator(unittest.TestCase):
    def test_same_seed_same_cases(self) -> None:
        cases = generate_cases(3, 12)
        self.assertEqual(cases, generate_cases(3, 12))
        self.assertEqual(cases[:5], generate_cases(3, 5))
        self.assertNotEqual(cases, generate_cases(4, 12))

    def test_constructs_are_covered(self) -> None:
        cases = generate_cases(DEFAULT_SEED, 40)
        text = "\n".join(case.http for case in cases)
        for word in (
            "location = /", "location ^~ /", "location ~ ", "location ~* ", "location @n0", "return ", "proxy_pass ",
            "auth_basic Private;", "auth_basic off;", "client_max_body_size 0;", "allow ", "deny ", "satisfy any;",
            "limit_except ", "internal;", "try_files ", "root ", "alias ", "index ", "error_page ", " last;",
            " break;", " redirect;", " permanent;", "if ($request_method", "if ($uri", "server_name s1.example.com;",
        ):
            with self.subTest(word=word):
                self.assertIn(word, text)
        requests = [request for case in cases for request in case.requests]
        self.assertEqual({request.credentials for request in requests}, {"none", "valid", "wrong"})
        self.assertTrue(any(request.size and not request.content_length for request in requests))


class TestDiscovery(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.write("differential.json", nginx_image="nginx:stable", use_docker=True)

    def write(self, name: str, **settings: object) -> None:
        (self.dir / name).write_text(json.dumps(settings), encoding="utf-8")

    def find(self, environ: dict[str, str], on_path: str | None = None, images: tuple[str, ...] = ()) -> nginx_real.Nginx:
        """Discovery on a machine with this `nginx` on PATH and these local images."""

        def which(name: str, path: str | None = None) -> str | None:
            return on_path if name == "nginx" else name if name.startswith("/opt/") else None

        def run(command: list[str], **_: object) -> mock.Mock:
            self.assertEqual(command[:3], ["docker", "image", "inspect"])     # nothing is pulled
            return mock.Mock(returncode=0 if command[3] in images else 1)

        with mock.patch.object(nginx_real.shutil, "which", which), mock.patch.object(nginx_real.subprocess, "run", run):
            return nginx_real.find_nginx(environ, self.dir)

    def test_order(self) -> None:
        images = ("nginx:stable", "nginx:other")
        binary, image = nginx_real.BIN_ENV_VAR, nginx_real.IMAGE_ENV_VAR
        for environ, on_path, expected in (
            ({binary: "/opt/nginx", image: "nginx:other"}, "/usr/bin/nginx", nginx_real.Nginx(binary="/opt/nginx")),
            ({image: "nginx:other"}, "/usr/bin/nginx", nginx_real.Nginx(image="nginx:other")),
            ({}, "/usr/bin/nginx", nginx_real.Nginx(binary="/usr/bin/nginx")),
            ({}, None, nginx_real.Nginx(image="nginx:stable")),
        ):
            with self.subTest(environ=environ, on_path=on_path):
                self.assertEqual(self.find(environ, on_path, images), expected)

    def test_local_settings_come_first(self) -> None:
        self.write("differential.local.json", nginx_image="nginx:local", use_docker=True)
        self.assertEqual(self.find({}, images=("nginx:local",)), nginx_real.Nginx(image="nginx:local"))

    def test_reasons(self) -> None:
        with self.assertRaisesRegex(nginx_real.NginxUnavailable, "no local image nginx:stable .from differential.json"):
            self.find({})
        with self.assertRaisesRegex(nginx_real.NginxUnavailable, nginx_real.BIN_ENV_VAR):
            self.find({nginx_real.BIN_ENV_VAR: "/absent/nginx"}, "/usr/bin/nginx")
        self.write("differential.local.json", nginx_image="nginx:local", use_docker=False)
        with self.assertRaisesRegex(nginx_real.NginxUnavailable, "differential.local.json does not allow docker"):
            self.find({}, images=("nginx:local",))

    def test_docker_that_does_not_work(self) -> None:
        with mock.patch.object(nginx_real.subprocess, "run", side_effect=FileNotFoundError):
            with self.assertRaises(nginx_real.NginxUnavailable):
                nginx_real.find_nginx({nginx_real.IMAGE_ENV_VAR: "nginx:stable"}, self.dir)

    def test_committed_settings(self) -> None:
        settings = json.loads((nginx_real.CONFIG_DIR / "differential.json").read_text(encoding="utf-8"))
        self.assertEqual((settings["nginx_image"], settings["use_docker"]), ("nginx:stable", True))


class TestRequestPathInTheSpec(unittest.TestCase):
    def test_notes(self) -> None:
        conf = make_server([
            "location /a//b { return 200; }",
            "location = /a/.. { return 200; }",
            "location /a%20b { return 200; }",
            "location /a/.well-known { return 200; }",
            r"location ~ //\. { return 200; }",
        ])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "nginx.conf"
            path.write_text(nginx_gen.render(conf, {"PORT": 8080}), encoding="utf-8")
            spec = nginx.extract_human_spec(path)
        self.assertIn("percent-decoded", spec["request_paths"])
        notes = [route.get("path_note", "") for route in spec["routes"]]
        self.assertIn("only an internal redirect", notes[0])
        self.assertIn("only an internal redirect", notes[1])
        self.assertIn("`%25`", notes[2])
        self.assertEqual(notes[3:5], ["", ""])

    def test_alias_with_try_files_uri_fallback_is_opaque(self) -> None:
        conf = make_server(["location ^~ /a { alias /srv/site; try_files $uri /a/b.txt?x=$uri; }"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "nginx.conf"
            path.write_text(nginx_gen.render(conf, {"PORT": 8080}), encoding="utf-8")
            ir = nginx.parse_nginx_conf(path)
        self.assertTrue(ir.servers[0].routes[0].opaque)
        self.assertIn("alias", ir.servers[0].routes[0].opaque_reason)


if __name__ == "__main__":
    unittest.main()

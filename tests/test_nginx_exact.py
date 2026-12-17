"""Tests of the nginx constructs that are modeled exactly: patterns, access rules, files, redirects."""

from __future__ import annotations

import ipaddress
import random
import re
import tempfile
import unittest
from pathlib import Path

from lean_diff_proof.frontends import nginx
from lean_diff_proof.frontends.nginx import Request
from lean_diff_proof.runner import VerificationReport, run_lean_verification

SAFETY, EFFECTIVENESS, NON_REGRESSION = "nginx_delta_safety", "nginx_effectiveness", "nginx_non_regression"
INTENT = (
    "delta:\n  path: '/api/upload'\n  old_max_body: '4g'\n  new_max_body: '16g'\n"
    "  expected_upstream: 'http://upload_service'\n"
)
UPLOAD = "location = /api/upload { client_max_body_size 4g; proxy_pass http://upload_service; }"
PREFIX_UPLOAD = UPLOAD.replace("= ", "")
WEB = "location / { proxy_pass http://web_backend; }"
AUTH = "auth_basic Private; auth_basic_user_file /etc/nginx/htpasswd;"
GIB = 1024**3


def make_server(*body: str) -> str:
    return "server {\n  " + "\n  ".join(body) + "\n}\n"


def address(text: str) -> int:
    return int(ipaddress.IPv4Address(text))


class ExactTestCase(unittest.TestCase):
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
        self, v1: str, v2: str | None = None, intent: str = INTENT, compositional: bool = True
    ) -> VerificationReport:
        """Without `v2`, V2 is V1 with the 4g limits raised to 16g."""
        src, obligations = nginx.generate_lean_proof(
            self.write("v1.conf", v1),
            self.write("v2.conf", v1.replace("4g", "16g") if v2 is None else v2),
            self.write("intent.yaml", intent),
            compositional=compositional,
        )
        self.descriptions = {name: description for name, _, description in obligations}
        return run_lean_verification("nginx", src, obligations)

    def assert_proved(self, v1: str, v2: str | None = None, intent: str = INTENT) -> None:
        for compositional in (True, False):
            report = self.verify(v1, v2, intent, compositional)
            self.assertTrue(report.passed, f"{report.obligations}\n{report.raw_output}")
            self.assertIn("evolution_certified", report.axioms)

    def assert_failed(self, failed: set[str], v1: str, v2: str | None = None, intent: str = INTENT) -> dict[str, str]:
        """Exactly the obligations `failed` are rejected. Returns their counterexamples."""
        report = self.verify(v1, v2, intent)
        self.assertEqual({o.name for o in report.obligations if not o.passed}, failed, report.raw_output)
        return nginx.find_counterexamples(
            self.dir / "v1.conf", self.dir / "v2.conf", self.dir / "intent.yaml", failed
        )


# --- Regular expressions

REGEX_SUBJECTS = [
    "/", "/a", "/index.php", "/INDEX.PHP", "/a/b/c.html", "/img/logo_1.png", "/v1/x/v22/y", "/a-b c.d", "/x\n"
]
REGEX_PATTERNS = [
    "\\.php$",
    "^/a",
    "^/$",
    "^/(a|img)/",
    "/(?:a|index)(/|\\.)",
    "^/v(\\d+)/(.*)$",
    "^/(?<first>[a-z]+)/(?P<rest>.*)$",
    "^/v(\\d+)/(.*?)/v(\\d{2})",
    "\\.(png|html?|php)$",
    "[a-c]/[^/]+$",
    "^/[^.]*$",
    "^(/[\\w-]+)(/.*)?$",
    "\\d{2,}",
    "(\\w{1,3})_(\\d)",
    "\\s",
    "^/\\S+$",
    "\\D\\W",
    "(a|b|)c",
    "x?y*z{0}$",
    "(/[a-z]+){2}",
    "(/[a-z]+)*\\.html",
    "[]a]",
    "[\\]/-]b",
    "a|^$|b",
    "INDEX",
    "",
]
UNSUPPORTED_PATTERNS = [
    "(a)\\1",
    "a(?=b)",
    "a(?!b)",
    "(?<=a)b",
    "a++",
    "a*+",
    "\\p{L}",
    "(?i)a",
    "(?<1a>a)",
    "\\bword\\b",
    "[[:alpha:]]",
    "a{,3}",
    "a{",
    "(a+)+",
    "a**",
    "^*",
    "*a",
    "(a",
    "a)",
    "[a",
    "[b-a]",
    "[\\w-z]",
    "a\\",
]


def python_pattern(pattern: str) -> str:
    """The pattern for `re`: a named group of PCRE, `(?<name>...)`, is `(?P<name>...)` there."""
    return re.sub(r"\(\?<(?=[A-Za-z_])", "(?P<", pattern)


def python_search(pattern: str, nocase: bool, subject: str) -> list[str] | None:
    """Groups of the first match according to `re`, an absent group being empty."""
    found = re.search(python_pattern(pattern).encode(), subject.encode(), re.IGNORECASE if nocase else 0)
    return None if found is None else [(group or b"").decode("latin-1") for group in found.groups()]


class TestRegexEngine(ExactTestCase):
    def mirror_search(self, pattern: str, nocase: bool, subject: str) -> list[str] | None:
        regex = nginx.parse_regex(pattern)
        self.assertIsNotNone(regex, pattern)
        captures = nginx.search_regex(regex, nocase, nginx._to_bytes(subject))
        count = re.compile(python_pattern(pattern)).groups
        return None if captures is None else [captures.get(index, "") for index in range(1, count + 1)]

    def test_python_mirror(self) -> None:
        for pattern in REGEX_PATTERNS:
            for subject in REGEX_SUBJECTS:
                for nocase in (False, True):
                    with self.subTest(pattern=pattern, subject=subject, nocase=nocase):
                        expected = python_search(pattern, nocase, subject)
                        self.assertEqual(self.mirror_search(pattern, nocase, subject), expected)

    def test_lean_engine(self) -> None:
        parts = ["import DiffProve.Regex", "open DiffProve", "set_option maxRecDepth 8192"]
        obligations = []
        for i, pattern in enumerate(REGEX_PATTERNS):
            parts.append(f"def r{i} : Regex := {nginx._regex_to_lean(nginx.parse_regex(pattern))}")
            count = re.compile(python_pattern(pattern)).groups
            rows = []
            for subject in REGEX_SUBJECTS:
                for nocase in (False, True):
                    expected = python_search(pattern, nocase, subject)
                    call = f"r{i}.search {str(nocase).lower()} {nginx._lean_bytes(subject)}"
                    captures = "[" + ", ".join(f"Regex.capture c {n}" for n in range(1, count + 1)) + "]"
                    value = "none" if expected is None else f"some [{', '.join(map(nginx._lean_bytes, expected))}]"
                    rows.append(f"({call}).map (fun c => ({captures} : List String)) = {value}")
            parts.append(f"theorem regex_{i} :\n    " + " ∧\n    ".join(rows) + " := by decide")
            obligations.append((f"regex_{i}", "Regex", pattern))
        report = run_lean_verification("nginx", "\n".join(parts) + "\n", obligations)
        self.assertTrue(report.passed, report.raw_output)

    def test_random_patterns_against_re(self) -> None:
        rng = random.Random(14)

        def generate(depth: int) -> str:
            atoms = ["a", "b", "/", ".", "[ab]", "[^a]", "\\d", "\\.", "\\w"]
            kind = rng.randrange(7) if depth else 0
            if kind == 1:
                return f"({generate(depth - 1)})"
            if kind == 2:
                return f"(?:{generate(depth - 1)}|{generate(depth - 1)})"
            if kind == 3:
                quantifier = rng.choice(["*", "+", "?", "{2}", "{1,2}", "*?", "+?", "??"])
                return f"(?:{rng.choice(atoms)}{rng.choice(atoms)}){quantifier}"
            if kind == 4:
                return rng.choice(atoms) + rng.choice(["*", "+", "?", "{0,2}", "{1,}", "*?"])
            if kind == 5:
                return generate(depth - 1) + generate(depth - 1)
            if kind == 6:
                return f"({generate(depth - 1)}){rng.choice(['?', '*', '+', '{2}'])}"
            return rng.choice(atoms)

        compared = 0
        for _ in range(1500):
            pattern = rng.choice(["", "^"]) + generate(3) + generate(2) + rng.choice(["", "$"])
            regex = nginx.parse_regex(pattern)
            if regex is None:
                continue
            for _ in range(4):
                subject = "".join(rng.choice("ab/.1") for _ in range(rng.randrange(9)))
                expected, actual = python_search(pattern, False, subject), self.mirror_search(pattern, False, subject)
                self.assertEqual(actual is None, expected is None, (pattern, subject))
                if nginx._has_exact_captures(regex):
                    self.assertEqual(actual, expected, (pattern, subject))
                    compared += 1
        self.assertGreater(compared, 2000)

    def test_unsupported_patterns_are_not_interpreted(self) -> None:
        for pattern in UNSUPPORTED_PATTERNS:
            with self.subTest(pattern=pattern):
                self.assertIsNone(nginx.parse_regex(pattern))

    def test_patterns_see_bytes(self) -> None:
        """nginx compiles its patterns without the UTF flag: `é` is two characters for them."""
        two, one = (nginx.parse_regex(pattern) for pattern in ("^/..$", "^/.$"))
        self.assertIsNotNone(nginx.search_regex(two, False, nginx._to_bytes("/é")))
        self.assertIsNone(nginx.search_regex(one, False, nginx._to_bytes("/é")))


# --- Outcomes, in the Python mirror and in Lean

SITE = make_server(
    "root /srv;",
    "index index.html index.php;",
    "error_page 404 /404.html;",
    "error_page 403 =200 @denied;",
    "location / { try_files $uri $uri/ /front.php?$args; }",
    "location ~ \\.php$ { proxy_pass http://php; }",
    "location = /404.html { internal; }",
    "location @denied { return 200 denied; }",
    "location /static/ { }",
    "location /private/ { allow 192.0.2.0/24; deny all; }",
    "location /raw/ { alias /data/raw/; }",
    "location /spa/ { alias /data/spa/; try_files $uri $uri/ =404; }",
    "location /strict/ { try_files $uri =404; error_page 404 = @strict; }",
    "location @strict { proxy_pass http://strict; }",
    "location /gone { error_page 410 https://example.com/gone; return 410; }",
    "location /moved { error_page 404 =301 /static/new.txt; return 404; }",
)
SITE_FILES = frozenset(
    "/srv/a.txt /srv/docs/index.php /srv/404.html /srv/static/new.txt /srv/private/x "
    "/data/raw/r.txt /data/spa/app.js /srv/strict/s.txt".split()
)
SITE_DIRECTORIES = frozenset("/srv /srv/docs /srv/static /srv/empty /data/raw /data/spa".split())
SMALL = dict(files=SITE_FILES, directories=SITE_DIRECTORIES)
INSIDE, OUTSIDE = address("192.0.2.7"), address("198.51.100.7")

SITE_ROWS = [
    (Request("/a.txt", **SMALL), "file(/srv/a.txt)"),
    (Request("/a.txt", method="HEAD", **SMALL), "file(/srv/a.txt)"),
    (Request("/a.txt", method="POST", **SMALL), "HTTP 405"),
    (Request("/a.txt", method="PUT", **SMALL), "HTTP 405"),
    # `try_files` finds the directory, whose index file is in the location of the `.php` files.
    (Request("/docs/", **SMALL), "proxy_pass(http://php) after index"),
    (Request("/docs", **SMALL), "HTTP 301"),
    (Request("/absent", **SMALL), "proxy_pass(http://php) after try_files"),
    (Request("/absent", body_size=2 * 1024**2, has_content_length=False, **SMALL), "HTTP 413 after try_files"),
    (Request("/empty/", **SMALL), "HTTP 200 after error_page 403"),
    (Request("/404.html", **SMALL), "file(/srv/404.html) after error_page 404"),
    (Request("/static/new.txt", **SMALL), "file(/srv/static/new.txt)"),
    (Request("/static/none", **SMALL), "file(/srv/404.html) after error_page 404"),
    (Request("/static/none", method="POST", **SMALL), "file(/srv/404.html) after error_page 404"),
    # One `error_page` only: the second 404 is the answer.
    (Request("/static/none"), "HTTP 404 after error_page 404"),
    (Request("/static/", **SMALL), "HTTP 200 after error_page 403"),
    (Request("/static/nowhere/", **SMALL), "file(/srv/404.html) after error_page 404"),
    (Request("/private/x", address=INSIDE, **SMALL), "file(/srv/private/x)"),
    (Request("/private/x", address=OUTSIDE, **SMALL), "HTTP 200 after error_page 403"),
    (Request("/raw/r.txt", **SMALL), "file(/data/raw/r.txt)"),
    (Request("/spa/app.js", **SMALL), "file(/data/spa/app.js)"),
    (Request("/spa/none", **SMALL), "file(/srv/404.html) after error_page 404"),
    (Request("/strict/s.txt", **SMALL), "file(/srv/strict/s.txt)"),
    (Request("/strict/none", **SMALL), "proxy_pass(http://strict) after error_page 404"),
    (Request("/gone", **SMALL), "HTTP 302 after error_page 410"),
    (Request("/moved", **SMALL), "file(/srv/static/new.txt) after error_page 404"),
]

REWRITES = make_server(
    "location / { return 200; }",
    "location /old/ { rewrite ^/old/(en|fr)/(.*)$ /new/$2/$1 last; return 410; }",
    "location /new/ { root /srv; }",
    "location /api/ { rewrite ^/api/(.*)$ /$1 break; root /srv; }",
    "location /chain { rewrite ^/chain$ /chain/1; rewrite ^/chain/(\\d)$ /new/c$1; }",
    "location /away { rewrite ^/away/(.*)$ https://example.com/$1 permanent; rewrite ^ /new/a redirect; }",
    "location /loop { rewrite ^ /loop last; }",
    "location /hop { rewrite '^/hop(x{0,4})$' /hop$1x last; rewrite '^/hopx{5}$' /new/h last; }",
    "location /method { if ($request_method !~ ^(GET|HEAD)$) { return 405; } return 204; }",
    "location /flag { set $mode off; if ($uri ~* /ON$) { set $mode on; } if ($mode = on) { return 202; } return 203; }",
    "location /empty { set $x 0; if ($x) { return 500; } return 206; }",
    "location /maint { root /srv; if (-f $document_root/maintenance) { return 503; } if (!-e $request_filename) "
    "{ rewrite ^ /new/m last; } }",
    "location /if { root /srv; try_files /new/h =404; if ($request_method = GET) { set $y 1; } }",
    "location /raw-uri { if ($request_uri ~ \\?debug$) { return 418; } return 200; }",
)
REWRITE_FILES = frozenset({"/srv/new/doc/fr", "/srv/v1", "/srv/new/c1", "/srv/new/h", "/srv/maint/ok", "/srv/new/m"})
REWRITE_ROWS = [
    (Request("/old/fr/doc", files=REWRITE_FILES), "file(/srv/new/doc/fr) after rewrite"),
    (Request("/old/de/doc", files=REWRITE_FILES), "HTTP 410"),
    (Request("/api/v1", files=REWRITE_FILES), "file(/srv/v1) after rewrite"),
    (Request("/chain", files=REWRITE_FILES), "file(/srv/new/c1) after rewrite"),
    (Request("/away/x"), "HTTP 301"),
    (Request("/away"), "HTTP 302"),
    (Request("/loop"), "HTTP 500 after " + ", ".join(["rewrite"] * 11)),
    (Request("/hop", files=REWRITE_FILES), "file(/srv/new/h) after " + ", ".join(["rewrite"] * 6)),
    (Request("/method"), "HTTP 204"),
    (Request("/method", method="DELETE"), "HTTP 405"),
    (Request("/flag/on"), "HTTP 202"),
    (Request("/flag/x"), "HTTP 203"),
    (Request("/empty"), "HTTP 206"),
    (Request("/maint/ok", files=REWRITE_FILES), "file(/srv/maint/ok)"),
    (Request("/maint/ok", files=REWRITE_FILES | {"/srv/maintenance"}), "HTTP 503"),
    (Request("/maint/none", files=REWRITE_FILES), "file(/srv/new/m) after rewrite"),
    # `try_files` is not inherited by the block of an `if` whose condition is true.
    (Request("/if", files=REWRITE_FILES), "HTTP 404"),
    (Request("/if", method="HEAD", files=REWRITE_FILES), "file(/srv/new/h)"),
    (Request("/raw-uri", request_uri="/raw-uri?debug"), "HTTP 418"),
    (Request("/raw-uri"), "HTTP 200"),
]

ACCESS = make_server(
    "client_max_body_size 1k;",
    "location / { allow 10.1.0.0/16; deny 10.0.0.0/8; allow 192.0.2.7; deny all; proxy_pass http://b; }",
    "location /default/ { deny 192.0.2.0/24; proxy_pass http://b; }",
    f"location /both/ {{ {AUTH} allow 192.0.2.0/24; deny all; proxy_pass http://b; }}",
    f"location /any/ {{ {AUTH} satisfy any; allow 192.0.2.0/24; deny all; proxy_pass http://b; }}",
    "location /any-address/ { satisfy any; deny 192.0.2.0/24; proxy_pass http://b; }",
    "location /read-only/ { limit_except GET { allow 192.0.2.7; deny all; } proxy_pass http://b; }",
    f"location /write-auth/ {{ deny 10.0.0.0/8; limit_except GET POST {{ {AUTH} }} proxy_pass http://b; }}",
    "location /returned/ { deny all; return 200; }",
    "location /internal/ { internal; proxy_pass http://b; }",
    "location /large/ { error_page 413 @large; proxy_pass http://b; }",
    "location @large { proxy_pass http://large; }",
)
PROXIED = "proxy_pass(http://b)"
ACCESS_ROWS = [
    (Request("/", address=address("10.1.2.3")), PROXIED),
    (Request("/", address=address("10.2.0.0")), "HTTP 403"),
    (Request("/", address=address("192.0.2.7")), PROXIED),
    (Request("/", address=address("192.0.2.8")), "HTTP 403"),
    (Request("/default/", address=INSIDE), "HTTP 403"),
    (Request("/default/", address=OUTSIDE), PROXIED),
    # The address is checked before the credentials, and both are required.
    (Request("/both/", address=OUTSIDE), "HTTP 403"),
    (Request("/both/", address=OUTSIDE, has_auth=True), "HTTP 403"),
    (Request("/both/", address=INSIDE), "HTTP 401"),
    (Request("/both/", address=INSIDE, has_auth=True), PROXIED),
    (Request("/any/", address=OUTSIDE), "HTTP 401"),
    (Request("/any/", address=OUTSIDE, has_auth=True), PROXIED),
    (Request("/any/", address=INSIDE), PROXIED),
    (Request("/any-address/", address=INSIDE), "HTTP 403"),
    (Request("/any-address/", address=OUTSIDE), PROXIED),
    (Request("/read-only/", address=OUTSIDE), PROXIED),
    (Request("/read-only/", address=OUTSIDE, method="HEAD"), PROXIED),
    (Request("/read-only/", address=OUTSIDE, method="POST"), "HTTP 403"),
    (Request("/read-only/", address=address("192.0.2.7"), method="POST"), PROXIED),
    # The inner block has no address rule, so it inherits those of the location.
    (Request("/write-auth/", address=address("10.0.0.1"), method="PUT", has_auth=True), "HTTP 403"),
    (Request("/write-auth/", address=OUTSIDE, method="PUT"), "HTTP 401"),
    (Request("/write-auth/", address=OUTSIDE, method="POST"), PROXIED),
    (Request("/returned/", address=INSIDE), "HTTP 200"),
    (Request("/internal/x"), "HTTP 404"),
    (Request("/", body_size=1025, address=OUTSIDE), "HTTP 413"),
    (Request("/", body_size=1025, address=OUTSIDE, has_content_length=False), "HTTP 403"),
    # After a 413, the size is not checked again in the location of the `error_page`.
    (Request("/large/", body_size=1025), "proxy_pass(http://large) after error_page 413"),
    (Request("/large/", body_size=1025, has_content_length=False), "proxy_pass(http://large) after error_page 413"),
]


def lean_outcome(outcome: nginx.Outcome, ids: nginx._IdTable) -> str:
    causes = {"rewrite": ".rewrite", "try_files": ".tryFiles", "index": ".index"}
    via = ", ".join(f"⟨{ids.context(text)}, {causes.get(cause, f'.error {cause}')}⟩" for text, cause in outcome.via)
    kind, _, value = outcome.text.partition("(" if "(" in outcome.text else " ")
    constructor = {"HTTP": ".status", "file": ".file", "proxy_pass": ".proxyPass"}[kind]
    rendered = value if kind == "HTTP" else nginx._lean_path(value.removesuffix(")"))
    return f"{constructor} {rendered} {ids.context(outcome.context)} [{via}]"


def lean_request(request: Request) -> str:
    def oracle(paths: frozenset[str]) -> str:
        return f"fun p => ([{', '.join(map(nginx._lean_bytes, sorted(paths)))}] : List String).contains p"

    uri = request.path if request.request_uri is None else request.request_uri
    flags = " ".join(str(flag).lower() for flag in (request.has_auth, request.has_content_length))
    return (
        f"(@HttpRequest.mk {nginx._lean_path(request.path)} .{request.method} {request.body_size} {flags}\n"
        f"      (@RequestEnv.mk (fun _ => false) 0 ⟨{request.address}, {oracle(request.files)},\n"
        f"        {oracle(request.directories)}, {nginx._lean_path(uri)}, fun _ _ => false⟩))"
    )


class TestOutcomes(ExactTestCase):
    def check(self, conf: str, rows: list[tuple[Request, str]]) -> None:
        """Expected outcomes in the Python mirror, and the same complete outcomes in Lean."""
        server = self.parse(conf).servers[0]
        self.assertEqual([loc.path_prefix for loc in server.routes if loc.opaque], [])
        ids = nginx._IdTable()
        definitions = nginx._emit_loc_list("locs", server.routes, ids)
        parts = ["import DiffProve.Http", "open DiffProve DiffProve.Http", "set_option maxRecDepth 16384", definitions]
        obligations = []
        for i, (request, expected) in enumerate(rows):
            outcome = server.evaluate(request)
            with self.subTest(request=request):
                self.assertEqual(str(outcome), expected)
            parts.append(
                f"theorem row_{i} : evalNginx locs {lean_request(request)} =\n"
                f"    {lean_outcome(outcome, ids)} := by decide"
            )
            obligations.append((f"row_{i}", "Outcome", expected))
        report = run_lean_verification("nginx", "\n".join(parts) + "\n", obligations)
        self.assertTrue(report.passed, report.raw_output)

    def test_files_and_error_pages(self) -> None:
        self.check(SITE, SITE_ROWS)

    def test_rewrites(self) -> None:
        self.check(REWRITES, REWRITE_ROWS)

    def test_access_rules(self) -> None:
        self.check(ACCESS, ACCESS_ROWS)

    def test_redirect_limit(self) -> None:
        """Ten internal redirects are followed, and the eleventh one gives a 500."""
        for count, expected in ((10, "HTTP 200"), (11, "HTTP 500")):
            hops = [f"location = /h{i} {{ rewrite ^ /h{i + 1} last; }}" for i in range(count)]
            server = self.parse(make_server(*hops, f"location = /h{count} {{ return 200; }}")).servers[0]
            outcome = server.evaluate(Request("/h0"))
            self.assertEqual((outcome.text, len(outcome.via)), (expected, count))

    def test_selection_with_interpreted_patterns(self) -> None:
        conf = make_server(
            "location / { return 201; }",
            "location /img/ { return 202; }",
            "location ~ \\.png$ { return 203; }",
            "location ^~ /img/raw/ { return 204; }",
            "location = /img/logo.png { return 205; }",
            "location ~* \\.(png|gif)$ { return 206; }",
        )
        rows = [
            (Request("/x"), "HTTP 201"),
            (Request("/img/x"), "HTTP 202"),
            (Request("/img/x.png"), "HTTP 203"),
            (Request("/img/raw/x.png"), "HTTP 204"),
            (Request("/img/logo.png"), "HTTP 205"),
            (Request("/img/x.PNG"), "HTTP 206"),
            (Request("/x.gif"), "HTTP 206"),
        ]
        self.check(conf, rows)

    def test_names_outside_ascii(self) -> None:
        conf = make_server("location /é/ { root /srv; }", "location ~ ^/..$ { return 200; }")
        files = frozenset({nginx._to_bytes("/srv/é/à")})
        self.check(conf, [
            (Request("/é/à", files=files), "file(/srv/é/à)"),
            (Request("/à"), "HTTP 200"),
            (Request("/a"), "HTTP 404"),
        ])


class TestOpaqueForms(ExactTestCase):
    def test_backreference_stays_on_the_oracle(self) -> None:
        conf = make_server("location ~ ^/(a)\\1$ { return 200; }", "location / { return 404; }")
        loc = self.parse(conf).locations[0]
        self.assertIsNone(loc.pattern)
        self.assertIn("kind := .regex 0", nginx._loc_to_lean(loc))
        server = self.parse(conf).servers[0]
        self.assertIsNone(server.select_definite("/x"))
        self.assertEqual(server.evaluate(Request("/x", matching=frozenset({loc.regex_key}))).text, "HTTP 200")

    def test_unmodeled_arguments(self) -> None:
        """The location stays opaque, and the YAML spec says which directive is the reason."""
        for body, reason in (
            ("root $base;", "`root` not modeled (variable)"),
            ("index $name;", "`index` not modeled (variable)"),
            ("root /srv; try_files $uri /x$cookie_a;", "`try_files` not modeled (variable `$cookie_a`)"),
            ("try_files $uri @absent;", "`try_files` not modeled (unknown location `@absent`)"),
            ("alias /srv/; try_files /x$uri =404;", "`try_files` not modeled (together with `alias`)"),
            ("rewrite ^/(a)\\1 /b last;", "`rewrite` not modeled (regular expression)"),
            ("rewrite ^/(a|())* /b$1 last;", "`rewrite` not modeled (captures of a repeated group)"),
            ("rewrite ^/(.*)$ $1 last;", "`rewrite` not modeled (relative URI)"),
            ("if ($http_x) { return 403; }", "`if` not modeled (variable `$http_x`)"),
            ("if (-x /srv/x) { return 403; }", "`if` not modeled (condition)"),
            ("if ($uri = /a) { add_header X-A b; }", "`if` not modeled (`add_header` inside)"),
            ("set $a $1;", "`set` not modeled (variable `$a`)"),
            ("limit_except GET { deny all; } try_files $uri =404;", "`limit_except` not modeled (together with `try_files`)"),
            ("error_page 302 /b; return 302 /c;", "`error_page` not modeled (redirect status)"),
            ("deny all; error_page 403 /b$uri;", "`error_page` not modeled (variable)"),
        ):
            with self.subTest(body=body):
                conf = make_server(f"location /a/ {{ {body} }}")
                if "return 302 /c" in body:
                    conf = conf.replace("return 302 /c", "return 302 http://example.com/c")
                route = nginx.extract_human_spec(self.write("nginx.conf", conf))["routes"][0]
                self.assertEqual((route["outcome"], route.get("opaque_because")), ("unmodeled", reason))

    def test_variable_set_in_another_location(self) -> None:
        conf = make_server("location /a { set $x 1; }", "location /b { set $x 2; if ($x = 2) { return 403; } }")
        self.assertEqual([loc.opaque for loc in self.parse(conf).locations], [True, True])


# --- Proofs

PRIVATE = "location /private { allow 192.0.2.0/24; deny 198.51.100.0/24; proxy_pass http://web_backend; }"


class TestAccessProofs(ExactTestCase):
    def test_unchanged_rules(self) -> None:
        self.assert_proved(make_server(UPLOAD, PRIVATE, WEB))
        self.assert_proved(make_server("deny 192.0.2.7;", UPLOAD.replace("{", "{ allow all;"), PRIVATE, WEB))

    def test_dropped_deny_names_a_client_address(self) -> None:
        v1 = make_server(UPLOAD, PRIVATE, WEB)
        v2 = v1.replace("4g", "16g").replace("deny 198.51.100.0/24;", "")
        found = self.assert_failed({NON_REGRESSION}, v1, v2)
        self.assertIn("client=198.51.100.0", found[NON_REGRESSION])
        self.assertIn("V1=HTTP 403, V2=proxy_pass(http://web_backend)", found[NON_REGRESSION])

    def test_equivalent_rules(self) -> None:
        """The rules are compared by what they decide, not by their text."""
        v1 = make_server(UPLOAD, PRIVATE, WEB)
        swapped = "deny 198.51.100.0/24; allow 192.0.2.0/25; allow 192.0.2.128/25;"
        v2 = v1.replace("4g", "16g").replace("allow 192.0.2.0/24; deny 198.51.100.0/24;", swapped)
        self.assert_proved(v1, v2)

    def test_dropped_limit_except(self) -> None:
        guard = "limit_except GET { deny all; }"
        v1 = make_server(UPLOAD, f"location /docs {{ {guard} proxy_pass http://docs; }}", WEB)
        self.assert_proved(v1)
        found = self.assert_failed({NON_REGRESSION}, v1, v1.replace("4g", "16g").replace(guard, ""))
        self.assertIn("method=POST", found[NON_REGRESSION])

    def test_satisfy_any_weakens_an_invariant(self) -> None:
        intent = INTENT + "security_invariants:\n  - path: '/admin'\n    unauthenticated_status: 401\n"
        admin = f"location /admin {{ {AUTH} allow 192.0.2.7; proxy_pass http://admin; }}"
        self.assert_proved(make_server(UPLOAD, admin, WEB), intent=intent)
        weaker = admin.replace("allow", "satisfy any; allow")
        found = self.assert_failed(
            {NON_REGRESSION, "nginx_security_invariant_1"},
            make_server(UPLOAD, admin, WEB),
            make_server(UPLOAD.replace("4g", "16g"), weaker, WEB),
            intent,
        )
        self.assertIn("client=192.0.2.7", found["nginx_security_invariant_1"])

    def test_restricted_target(self) -> None:
        """Denied clients do not reach the expected backend, so the safety statement is false."""
        restricted = UPLOAD.replace("{", "{ allow 192.0.2.0/24; deny all;")
        self.assert_failed({SAFETY}, make_server(restricted, WEB))


class TestRedirectProofs(ExactTestCase):
    COMMON = (
        "root /srv;",
        "error_page 404 /404.html;",
        "error_page 500 502 503 504 /50x.html;",
        "location = /50x.html { internal; }",
        "location / { try_files $uri $uri/ /index.php?$args; }",
        "location ~ \\.php$ { fastcgi_pass 192.0.2.1:9000; }",
        "location ~* \\.(css|js)$ { expires 30d; }",
        "location /old/ { rewrite ^/old/(.*)$ /docs/$1 last; }",
        "location /app { try_files $uri @app; }",
        "location @app { proxy_pass http://app; }",
    )

    def test_usual_site(self) -> None:
        self.assert_proved(make_server(UPLOAD, *self.COMMON))
        self.assert_proved(make_server(PREFIX_UPLOAD, *self.COMMON))

    def test_second_server(self) -> None:
        conf = make_server(*self.COMMON) + make_server(UPLOAD, *self.COMMON)
        self.assert_proved(conf, intent=INTENT + "server: 1\n")

    def test_protected_files(self) -> None:
        """Credentials are checked before any file is looked up."""
        intent = INTENT + "security_invariants:\n  - path: '/admin/'\n    unauthenticated_status: 401\n"
        conf = make_server(UPLOAD, f"location /admin/ {{ {AUTH} }}", *self.COMMON)
        self.assert_proved(conf, intent=intent)
        found = self.assert_failed(
            {NON_REGRESSION, "nginx_security_invariant_1"}, conf, conf.replace("4g", "16g").replace(AUTH, ""), intent
        )
        self.assertIn('path="/admin/"', found["nginx_security_invariant_1"])

    def test_changed_redirects(self) -> None:
        conf = make_server(UPLOAD, *self.COMMON)
        for before, after, path in (
            ("$uri $uri/ /index.php?$args", "$uri /index.php?$args", "/"),
            ("/index.php?$args", "/index.php?q=$uri&$args", "/"),
            ("/docs/$1", "/files/$1", "/old/"),
            ("$uri @app", "$uri/ @app", "/app"),
            ("http://app", "http://app2", "/app"),
            ("error_page 404 /404.html", "error_page 404 /index.php", "/"),
            ("root /srv;", "root /data;", "/"),
        ):
            with self.subTest(after=after):
                found = self.assert_failed({NON_REGRESSION}, conf, conf.replace("4g", "16g").replace(before, after))
                self.assertIn(f'path="{path}', found[NON_REGRESSION])

    def test_page_of_a_backend_error(self) -> None:
        """A backend may fail, so the page for its errors belongs to the context of the location."""
        page = "location = /50x.html { return 500 one; }"
        conf = make_server("error_page 502 /50x.html;", UPLOAD, page, WEB)
        self.assert_proved(conf)
        v2 = conf.replace("4g", "16g").replace("500 one", "500 two")
        self.assert_failed({NON_REGRESSION}, conf, v2)
        web = next(loc for loc in self.parse(conf).locations if loc.path_prefix == "/")
        self.assertIn("return 500 one;", web.context)

    def test_error_page_for_the_target(self) -> None:
        conf = make_server(UPLOAD.replace("{", "{ error_page 413 /large.html;"), WEB)
        self.assert_failed({SAFETY}, conf)
        self.assertIn("may be answered from files or after an internal redirect", self.descriptions[SAFETY])

    def test_redirect_into_the_changed_location(self) -> None:
        for redirect in (
            "location /up { rewrite ^/up(.*)$ /api/upload$1 last; }",
            "location /up { try_files /none /api/upload; }",
            "location /up { deny all; error_page 403 /api/upload; }",
            "location /up/ { root /srv; index /api/upload; }",
        ):
            with self.subTest(redirect=redirect):
                found = self.assert_failed({NON_REGRESSION}, make_server(PREFIX_UPLOAD, redirect, WEB))
                self.assertIn("may lead to `/api/upload`", self.descriptions[NON_REGRESSION])
                self.assertIn('path="/up', found[NON_REGRESSION])

    def test_changed_files_location(self) -> None:
        conf = make_server(UPLOAD, "location /f { client_max_body_size 1g; root /srv; }", WEB)
        self.assert_proved(conf)
        found = self.assert_failed({NON_REGRESSION}, conf, conf.replace("4g", "16g").replace("1g", "2g"))
        self.assertIn('path="/f', found[NON_REGRESSION])

    def test_abstract_states_agree_with_lean(self) -> None:
        """`targets` and `avoids` give the same results in the generator and in Lean."""
        server = self.parse(make_server(PREFIX_UPLOAD, *self.COMMON)).servers[0]
        ids = nginx._IdTable()
        uris = [
            ("request",), ("exactly", "/a/"), ("exactly", "/b.php"), ("under", "/api/"), ("requestThen", "index.html")
        ]

        def states(values: list[nginx.AbsState]) -> str:
            return nginx._states_to_lean("x", values).partition(":= ")[2].strip()

        parts = [
            "import DiffProve.Http",
            "open DiffProve DiffProve.Http",
            "set_option maxRecDepth 16384",
            nginx._emit_loc_list("locs", server.routes, ids),
        ]
        obligations = []
        for n, uri in enumerate(uris):
            for what, rendered in (
                ("targets", lambda loc: states(nginx._redirect_targets(loc, uri))),
                ("avoids", lambda loc: str(nginx._avoids(loc, (None, uri))).lower()),
            ):
                state = states([(None, uri)])[1:-1]
                values = ", ".join(rendered(loc) for loc in server.routes)
                kind = "List (List AbsState)" if what == "targets" else "List Bool"
                name = f"{what}_{n}"
                parts.append(f"theorem {name} : locs.map (·.{what} {state}) = ([{values}] : {kind}) := by decide")
                obligations.append((name, "Reach", str(uri)))
        report = run_lean_verification("nginx", "\n".join(parts) + "\n", obligations)
        self.assertTrue(report.passed, report.raw_output)

    def test_500_locations_with_files(self) -> None:
        routes = [f"location = /svc/r_{i} {{ proxy_pass http://s_{i}; }}" for i in range(490)]
        report = self.verify(make_server(*routes, UPLOAD, *self.COMMON))
        self.assertTrue(report.passed, report.raw_output)
        self.assertLess(report.elapsed_ms, 40_000)


if __name__ == "__main__":
    unittest.main()

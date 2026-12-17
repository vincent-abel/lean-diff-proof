"""
Random nginx configurations inside the modeled subset, and random requests against them.

Everything is a function of the seed. The values that are only known when the servers run are
placeholders (`@@DIR@@`, `@@PORT@@`, ...), replaced by `render`.
"""

from __future__ import annotations

import random
import re
import urllib.parse
from collections.abc import Iterable
from dataclasses import asdict, dataclass

BACKENDS = ("backend_a", "backend_b", "backend_c")
USER, PASSWORD = "user", "secret"
MIB = 1024**2

# Files below the work directory. `site` and `data` are the document roots.
FILES = (
    "site/index.html",
    "site/404.html",
    "site/a.txt",
    "site/ab",
    "site/a/index.html",
    "site/a/b.txt",
    "site/a/c.php",
    "site/a/b/inner.txt",
    "site/b/index.php",
    "site/b/c.php",
    "site/docs/index.html",
    "site/docs/x.txt",
    "site/odd/index.html/x.txt",     # a directory with the name of an index file
    "data/index.html",
    "data/b.txt",
    "data/sub/b.txt",
    "data/x/index.php",
)
EMPTY_DIRECTORIES = ("site/empty", "site/up")


@dataclass(frozen=True)
class GeneratedRequest:
    path: str
    method: str = "GET"
    size: int = 0
    content_length: bool = True     # False: the body is sent in chunks
    credentials: str = "none"       # "none", "valid" or "wrong"
    query: str = ""
    server: int = 0

    @property
    def target(self) -> str:
        """The request target as sent: the model has the decoded path."""
        return urllib.parse.quote(self.path) + (f"?{self.query}" if self.query else "")

    def __str__(self) -> str:
        return ", ".join(f"{name}={value!r}" for name, value in asdict(self).items())


@dataclass(frozen=True)
class Case:
    """One configuration, as the contents of an `http` block, and its requests."""

    name: str
    http: str
    requests: tuple[GeneratedRequest, ...]


def server_name(index: int) -> str:
    return f"s{index}.example.com"


def make_server(body: Iterable[str], index: int = 0) -> str:
    lines = ["listen 127.0.0.1:@@PORT@@;", f"server_name {server_name(index)};", *body]
    return "server {\n" + "".join(f"    {line}\n" for line in lines) + "}\n"


def render(text: str, values: dict[str, object]) -> str:
    """Replace the placeholders."""
    return re.sub(r"@@([A-Z_]+)@@", lambda found: str(values[found[1]]), text)


# --- Configurations

PATHS = ("/", "/a", "/a/", "/a/b", "/a/b/", "/ab", "/A", "/A/", "/a/b.txt", "/b", "/b/", "/b/c.php", "/docs/", "/up/")
# Patterns, each with a few paths that it matches or nearly matches.
PATTERNS = {
    r"\.txt$": ("/a/b.txt", "/a.txt", "/a/b.TXT", "/a/b.txt/"),
    r"\.(php|html)$": ("/a/c.php", "/b/index.php", "/404.html", "/a/c.php/x"),
    "^/a": ("/a", "/ab", "/A", "/b/a"),
    "^/a/(.*)$": ("/a/", "/a/b.txt", "/a"),
    "^/A/": ("/A/b", "/a/b", "/b/A/"),
    "^/(a|b)/[^/]+$": ("/a/b", "/b/c.php", "/a/b/c", "/a/"),
    "/$": ("/", "/a/", "/docs/", "/docs"),
    "b": ("/b", "/ab", "/B", "/docs/b"),
    "^/ab?$": ("/a", "/ab", "/abb", "/AB"),
    "^/[a-c]/b": ("/a/b", "/c/b", "/d/b", "/A/b"),
}
REWRITES = (
    "rewrite ^/a/(.*)$ /b/$1",
    "rewrite ^/(a|b)(/.*)?$ /docs$2",
    r"rewrite ^(.*)\.txt$ $uri/",
    r"rewrite ^/(.*)\.txt$ /$1.php",
    "rewrite ^ /a/b.txt",
    "rewrite ^ /docs/",
    "rewrite ^/([^/]*)/?(.*)$ /$2/$1?x=1",
    "rewrite /b$ $uri/b.txt",
    "rewrite ^/(a|b)/ https://example.com/$1?",
    "rewrite '(?:/[a-c]){2}' /A/b",
)
TARGETS = ("/404.html", "/a/b.txt", "/b/c.php", "/docs/", "/a", "/b/index.php", "/none")
CONDITIONS = (
    "$request_method = POST",
    "$request_method !~ ^(GET|HEAD)$",
    r"$uri ~* \.TXT$",
    "$uri ~ ^/a/",
    "$uri = /a/b",
    "$uri != /a",
    "$request_uri ~ q=1",
    "-f $request_filename",
    "!-e $request_filename",
    "-d $document_root$uri",
    "-f $document_root/a.txt",
)


class _Generator:
    """Generates one configuration."""

    def __init__(self, rng: random.Random) -> None:
        self.rng = rng
        self.codes = 210                # `return` statuses that identify their directive
        self.variables = 0
        self.named = 0                  # named locations of the current server
        self.http_error_page = False    # whether the servers inherit an `error_page`
        self.server_error_page = False  # whether the locations do
        self.limits: list[int] = []     # body limits of the configuration
        self.hints: list[str] = []      # request paths of interest

    def chance(self, probability: float) -> bool:
        return self.rng.random() < probability

    def returned(self) -> str:
        """A `return` directive. The text of an answer names its status."""
        if self.chance(0.6):
            self.codes += 1
            return f"return {self.codes} r{self.codes};"
        return self.rng.choice((
            "return 204;", "return 403;", "return 404;", "return 405;", "return 410;", "return 418;",
            "return 404 r404;", "return 403 r403;", "return 444;", "return 301 http://example.com/x;",
            "return 302 http://example.com/$uri;", "return http://example.com/x;",
        ))

    def body_limit(self) -> str:
        size = self.rng.choice(("0", "1", "10", "10", "64", "1k", "2k"))
        self.limits.append(int(size.replace("k", "")) * (1024 if "k" in size else 1))
        return f"client_max_body_size {size};"

    def access_rules(self) -> list[str]:
        options = (
            ["deny all;"],
            ["allow all;"],
            ["deny 127.0.0.1;"],
            ["allow 127.0.0.1;", "deny all;"],
            ["deny 10.0.0.0/8;", "allow 127.0.0.0/8;", "deny all;"],
            ["allow 10.0.0.0/8;", "deny all;"],
            ["deny 10.0.0.0/8;"],
            ["deny 127.0.0.0/30;", "allow all;"],
        )
        return list(self.rng.choice(options))

    def auth(self) -> list[str]:
        return ["auth_basic Private;", "auth_basic_user_file @@DIR@@/htpasswd;"]

    def error_page(self) -> str:
        codes = self.rng.choice(("404", "403", "403 404", "401", "405", "413", "401 403 413", "404 410"))
        answer = self.rng.choice(("", "", "", "=", "=200", "=404", "=290"))
        named = [f"@n{n}" for n in range(self.named)]
        target = self.rng.choice((*TARGETS, *named, *named, *named, *named))
        if self.chance(0.1):
            answer, target = self.rng.choice(("", "=301", "=200")), "http://example.com/error"
        return " ".join(filter(None, ("error_page", codes, answer, target))) + ";"

    def index(self) -> str:
        return self.rng.choice((
            "index index.php index.html;", "index none.html index.html;", "index index.php;", "index b.txt /a/b.txt;",
            "index none.html;",
        ))

    def try_files(self, alias: bool) -> str:
        names = self.rng.choice((
            ["$uri"], ["$uri", "$uri/"], ["$uri/"], ["$uri.txt", "$uri/index.html"], ["/none", "/a/b.txt"],
            ["$uri/b.txt", "$uri"], ["/docs/"], ["$uri", "/docs"],
        ))
        if alias:
            names = self.rng.choice((["$uri"], ["$uri", "$uri/"], ["$uri/"]))
        named = [f"@n{n}" for n in range(self.named)]
        options = ["=404", "=403", *named, *named]
        if not alias:
            options += ["/b/c.php", "/a/b.txt?x=$uri", "/docs/", "/none", "$uri", "/b$uri", "/index.html$is_args$args"]
        return f"try_files {' '.join(names)} {self.rng.choice(options)};"

    def rewrites(self, alias: bool, simple: bool) -> list[str]:
        """Rewrite directives. With `simple`, nothing precedes a `return` that `error_page` may catch."""
        directives = []
        for _ in range(self.rng.choice((1, 1, 2))):
            kind = self.rng.randrange(4)
            flags = ["last", "last", "redirect", "permanent"] + ([] if simple else [""]) + ([] if alias else ["break"])
            rewrite = f"{self.rng.choice(REWRITES)} {self.rng.choice(flags)}".rstrip() + ";"
            condition = self.rng.choice(CONDITIONS[:7] if alias else CONDITIONS)
            if kind == 0:
                directives.append(rewrite)
            elif kind == 1:
                directives.append(f"if ({condition}) {{ {rewrite} }}")
            elif kind == 2:
                directives.append(f"if ({condition}) {{ {self.returned()} }}")
            elif simple:
                directives.append(f"if ({condition}) {{ {self.returned()} }}")
            else:
                self.variables += 1
                name = f"$v{self.variables}"
                value = self.rng.choice(("1", "0", "x$uri", "$request_method"))
                test = self.rng.choice((name, f"{name} = 1", f"{name} != 0", f"{name} ~ ^x/a"))
                directives += [
                    f"if ({condition}) {{ set {name} {value}; }}", f"if ({test}) {{ return 21{self.rng.randrange(10)}; }}"
                ]
        if self.chance(0.15):
            directives.append(self.returned())
        return directives

    def location(self, kind: str, path: str) -> str:
        rng = self.rng
        body: list[str] = []
        static = kind in ("", "=", "^~") and not path.startswith("@")
        content = rng.choice(("return", "proxy", "proxy", "files", "files", "files", "none"))
        has_return = has_alias = has_error_page = False
        if content == "return":
            body.append(self.returned())
            has_return = True
        elif content == "proxy":
            uri = rng.choice(("", "", "/", "/p/")) if static else ""
            body.append(f"proxy_pass http://{rng.choice(BACKENDS)}{uri};")
        elif content == "files":
            has_alias = static and self.chance(0.25)
            if has_alias:
                directory = rng.choice(("data", "site", "site/docs"))
                # Usually the alias ends like the location.
                slash = path.endswith("/") != self.chance(0.15)
                body.append(f"alias @@DIR@@/{directory}{'/' if slash else ''};")
            elif self.chance(0.6):
                body.append(f"root @@DIR@@/{rng.choice(('site', 'site', 'data', 'site/'))};")
            if self.chance(0.3):
                body.append(self.index())
        if self.chance(0.25):
            body.append(self.error_page())
            has_error_page = True
        has_limit_except = self.chance(0.12) and not has_return and not has_alias
        if has_limit_except:
            inner = self.access_rules() if self.chance(0.7) else []
            if not inner or self.chance(0.3):
                inner += self.auth() if self.chance(0.8) else ["auth_basic off;"]
            body.append(f"limit_except {rng.choice(('GET', 'POST', 'GET POST', 'PUT DELETE'))} {{ {' '.join(inner)} }}")
        else:
            if self.chance(0.35 if content in ("files", "none") else 0.1):
                body.append(self.try_files(has_alias))
            if self.chance(0.22):
                body += self.rewrites(has_alias, simple=has_error_page or self.server_error_page)
        if self.chance(0.3):
            body.append(self.body_limit())
        if self.chance(0.2):
            body += self.auth()
        elif self.chance(0.15):
            body.append("auth_basic off;")
        if self.chance(0.2):
            body += self.access_rules()
        if self.chance(0.15):
            body.append(f"satisfy {rng.choice(('any', 'any', 'all'))};")
        if self.chance(0.1):
            body.append("internal;")
        # The order of the directives has no effect, except among those of the rewrite phase.
        phases = [line for line in body if re.match(r"rewrite|if|return|allow|deny", line)]
        others = [line for line in body if line not in phases]
        rng.shuffle(others)
        match = " ".join(filter(None, (kind, path)))
        return f"location {match} {{ {' '.join(others + phases)} }}"

    def settings(self, probability: float) -> list[str]:
        """Directives that the locations inherit."""
        result = []
        if self.chance(probability):
            result.append(self.body_limit())
        if self.chance(probability / 2):
            result += self.auth()
        if self.chance(probability / 2):
            result += self.access_rules()
        if self.chance(probability / 2):
            result.append("satisfy any;")
        if self.chance(probability / 2):
            result.append(self.index())
        return result

    def server(self, index: int) -> str:
        rng = self.rng
        self.named = rng.choice((0, 1, 1, 2))
        body = self.settings(0.3)
        has_error_page = self.chance(0.35)
        self.server_error_page = has_error_page or self.http_error_page
        if self.chance(0.6):
            body.append("root @@DIR@@/site;")
        if has_error_page:
            body += [self.error_page() for _ in range(rng.choice((1, 2)))]
        matches: dict[tuple[str, str], str] = {}
        if self.chance(0.7):
            matches["", "/"] = ""
        # Nested paths and the same path with several modifiers are more likely than distinct ones.
        base = rng.choice(("/a", "/b"))
        family = [path for path in PATHS if path.lower().startswith(base)]
        for _ in range(rng.randint(2, 6)):
            if self.chance(0.3):
                pattern = rng.choice(list(PATTERNS))
                matches.setdefault(("~", pattern), rng.choice(("~", "~*")))
                self.hints += PATTERNS[pattern]
            else:
                path = rng.choice(family if self.chance(0.65) else PATHS)
                kind = rng.choice(("", "", "", "=", "=", "^~"))
                matches.setdefault(("=" if kind == "=" else "", path), kind)
                self.hints += [path, path, path + "x", path.rstrip("/") + "/x", path.swapcase()]
                self.hints += [path.rstrip("/") or "/", path.rstrip("/") + "/", path.rstrip("/") + "/b.txt"]
        locations = [self.location(kind, path) for (_, path), kind in matches.items()]
        locations += [self.location("", f"@n{n}") for n in range(self.named)]
        rng.shuffle(locations)
        return make_server(body + locations, index)

    def request(self, servers: int) -> GeneratedRequest:
        rng = self.rng
        files = ["/" + name.partition("/")[2] for name in FILES]
        path = rng.choice(self.hints if self.chance(0.75) and self.hints else [*files, "/docs", "/docs/", "/empty/", "/odd/"])
        if self.chance(0.06):
            path += rng.choice(("?x", " x", "é", "%41", "\n", "+b"))     # sent percent-encoded
        size = 0
        if self.chance(0.45):
            limit = rng.choice([limit for limit in self.limits if limit] or [64])
            size = rng.choice((limit, limit + 1, limit + 1, max(limit - 1, 0), 2 * limit))
            if self.chance(0.06):
                size = rng.choice((MIB, MIB + 1))       # around the default limit
        return GeneratedRequest(
            path,
            rng.choices(
                ("GET", "HEAD", "POST", "PUT", "DELETE", "OPTIONS", "PATCH", "PROPFIND", "PURGE"),
                (50, 8, 20, 10, 4, 4, 2, 2, 2),
            )[0],
            size,
            self.chance(0.6),
            rng.choice(("none", "valid", "valid", "wrong")),
            rng.choice(("", "", "", "q=1", "x=/a/b.txt")),
            rng.randrange(servers),
        )


def generate_case(seed: int, index: int, requests: int = 10) -> Case:
    """The case number `index` does not depend on how many cases are generated."""
    generator = _Generator(random.Random(f"{seed}:{index}"))
    servers = generator.rng.choice((1, 1, 1, 2))
    settings = generator.settings(0.1)
    if generator.chance(0.1):
        settings.append("root @@DIR@@/data;")
    if generator.chance(0.1):
        settings.append(generator.error_page())
        generator.http_error_page = True
    around = "".join(f"{line}\n" for line in settings)
    http = around + "".join(generator.server(number) for number in range(servers))
    return Case(
        f"random-{seed}-{index}", http, tuple(dict.fromkeys(generator.request(servers) for _ in range(requests)))
    )


def generate_cases(seed: int, count: int, requests: int = 10) -> list[Case]:
    return [generate_case(seed, index, requests) for index in range(count)]

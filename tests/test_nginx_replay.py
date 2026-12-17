"""
Replay on a real nginx of the requests that the symbolic checker gives for the nginx fixtures.

The fixtures are those of `test_symbolic_cli.TestAgainstProofEngine.test_nginx_fixtures`. For each
rejected one, every request of the checker (the counterexamples, and the witness of the change) is
sent to a real nginx that serves V1 and to one that serves V2, in the world of the request: its
files and directories, its client address (through `realip`), its method and its credentials.
Each answer is compared with the outcome of the model, in the format of `nginx_real.observe`.

The checker chooses the world freely, and some of its choices exist on no machine: a path that is
both a file and a directory, or an answer of an uninterpreted pattern that the real pattern does
not give. The model is then also evaluated in the world that the test could build, with the real
answers of the patterns (Python `re` stands for PCRE), and the directories that hold its files. An
answer of nginx that only that world explains is reported, and is not a failure: the request is
not a real counterexample, it is a limit of the model. The test fails when nginx disagrees with
the model in the world that nginx sees. An `unmodeled` outcome is not compared; the answer of
nginx is reported.

The test runs only when a real nginx is found, as `test_nginx_differential` finds it (for
example `DIFFPROVE_NGINX_IMAGE`). Without one, it is skipped before the checker is asked anything.
"""

from __future__ import annotations

import base64
import http.client
import ipaddress
import re
import shutil
import socket
import tempfile
import time
import unittest
import urllib.parse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any
from unittest import mock

import test_nginx_exact
import test_nginx_model
import test_symbolic_cli
from differential import nginx_real
from lean_diff_proof import symbolic
from lean_diff_proof.frontends import nginx

FIXTURE_CLASSES = [
    test_nginx_model.TestProvability, test_nginx_model.TestContext, test_nginx_model.TestOpaqueLocations,
    test_nginx_model.TestInclude, test_nginx_model.TestSeveralServers, test_nginx_model.TestNestedLocations,
    test_nginx_exact.TestAccessProofs,
    test_nginx_exact.TestRedirectProofs,
]  # fmt: skip
FIXTURE_FILES = ("v1.conf", "v2.conf", "intent.yaml")
SENT_BODY = 2 * 1024**2     # larger bodies are announced, and only their start is sent
REFUSED = "127.0.0.1:1"     # where `fastcgi_pass` goes: nothing listens there
# Directives of the `http` block of every configuration. `realip` gives the client address of the
# request; without buffering, a proxied request reaches the backend before its whole body is sent.
HTTP_SETTINGS = (
    "set_real_ip_from 127.0.0.1;\nreal_ip_header X-Real-IP;\n"
    "proxy_request_buffering off;\nproxy_http_version 1.1;\n"
)
START_ATTEMPTS = 3
SAME, UNMODELED, REALIZED, DIFFERS = "same", "unmodeled", "not realizable", "differs"


@dataclass
class Replay:
    """One request of the checker, the outcomes of the model and what nginx answers."""

    fixture: str
    obligation: str                 # the obligation that the request is about, or `witness`
    problem: symbolic.NginxProblem
    raw: dict[str, Any]
    conf: tuple[str, str]           # the configurations of the fixture
    files: Path                     # the included files of the fixture, and `world`
    ports: list[list[int]] = field(default_factory=list)       # by version, then by server
    sizes: dict[str, str] = field(default_factory=dict)         # size of a file -> its path
    real: dict[str, Any] = field(default_factory=dict)          # the request in the world built
    expected: list[str] = field(default_factory=list)           # by the model, in each world
    in_real_world: list[str] = field(default_factory=list)
    observed: list[str] = field(default_factory=list)

    @property
    def world(self) -> Path:
        return self.files / "world"

    @property
    def irs(self) -> tuple[nginx.NginxIR, nginx.NginxIR]:
        return self.problem.ir1, self.problem.ir2

    @property
    def text(self) -> str:
        return nginx.describe_request(symbolic.decode_request(self.raw, self.problem.ids), self.raw["server"])

    def status(self, version: int) -> str:
        if self.expected[version] == nginx.UNMODELED:
            return UNMODELED
        if self.expected[version] == self.observed[version]:
            return SAME
        return REALIZED if self.in_real_world[version] == self.observed[version] else DIFFERS

    def gaps(self) -> list[str]:
        """Why the request of the checker is not the one that nginx gets."""
        found = []
        for name in sorted(set(self.raw["files"]) & set(self.raw["directories"])):
            found.append(f"{name} is a file and a directory; it is a directory on disk")
        for key in ("matching", "matching_at"):
            if self.raw[key] != self.real[key]:
                found.append(
                    f"uninterpreted patterns that match ({key}): {self._labels(self.raw[key])} for the checker, "
                    f"{self._labels(self.real[key])} for the real patterns"
                )
        return found

    def _labels(self, entries: list[Any]) -> list[str]:
        """`matching` holds pattern numbers, `matching_at` pairs of a number and a URI."""
        label = lambda number: nginx._regex_label(self.problem.ids.regex_key(number))  # noqa: E731
        return [label(e) if isinstance(e, int) else f"{label(e[0])} at {e[1]!r}" for e in entries]


# --- Configurations


def served_text(text: str, ports: list[int], world: Path, files: Path) -> str:
    """
    The configuration that nginx serves, as the contents of an `http` block: each server listens on
    its own port, the paths are below `world`, and the upstreams are those of `upstreams`.
    """
    if found := re.fullmatch(r"\s*http\s*\{(.*)\}\s*", text, re.DOTALL):
        text = found[1]
    text = re.sub(r"\bupstream\s+\S+\s*\{[^}]*\}", "", text)
    text = re.sub(r"\blisten\s[^;]*;", "", text)
    numbers = iter(range(len(ports)))
    text = re.sub(r"\bserver\s*\{", lambda _: f"server {{ listen 127.0.0.1:{ports[next(numbers)]};", text)
    text = re.sub(r"\b(root|alias)\s+/", rf"\1 {world}/", text)
    # A server constant that holds a path, as `set $public /var/www/public;` before `root $public;`
    text = re.sub(r"\b(set\s+\$\w+)\s+/", rf"\1 {world}/", text)
    text = re.sub(r"\bauth_basic_user_file\s[^;]*;", f"auth_basic_user_file {files}/htpasswd;", text)
    text = re.sub(r"\bfastcgi_pass\s[^;]*;", f"fastcgi_pass {REFUSED};", text)
    return HTTP_SETTINGS + text


def upstreams(texts: list[str]) -> list[str]:
    return sorted({name for text in texts for name in re.findall(r"\bproxy_pass\s+https?://([\w.-]+)", text)})


def _on_disk(world: Path, name: str) -> Path:
    return world / name.encode("latin-1").decode("utf-8", "surrogateescape").lstrip("/")


def _in_model(world: Path, path: Path) -> str:
    return "/" + str(path.relative_to(world)).encode("utf-8", "surrogateescape").decode("latin-1")


def build_world(replay: Replay) -> None:
    """
    The world of the request, as near as a file system allows: a path that is a file and a
    directory is a directory, and the directories that hold a file exist. `replay.real` is the
    request in this world, with the real answers of the uninterpreted patterns.
    """
    world, raw = replay.world, replay.raw
    world.mkdir()
    for name in raw["directories"]:
        _on_disk(world, name).mkdir(parents=True, exist_ok=True)
    for number, name in enumerate(sorted(raw["files"])):
        path = _on_disk(world, name)
        if path.is_dir():
            continue
        path.parent.mkdir(parents=True, exist_ok=True)
        # The contents start with the path, and the size is unique: `observe` finds the file
        path.write_text(f"file:{name.lstrip('/')}\n".ljust(7000 + number), encoding="utf-8")
        replay.sizes[str(7000 + number)] = name.lstrip("/")
    (replay.files / "htpasswd").write_text(f"{nginx_real.USER}:{{PLAIN}}{nginx_real.PASSWORD}\n", encoding="utf-8")
    found = list(world.rglob("*"))
    ids = replay.problem.ids

    def matches(number: int, uri: str) -> bool:
        pattern, nocase = ids.regex_key(number)
        # A PCRE named group `(?<name>...)` is `(?P<name>...)` in Python
        pattern = re.sub(r"\(\?<(?=[A-Za-z_])", "(?P<", pattern)
        return re.search(pattern, nginx._from_bytes(uri), re.IGNORECASE if nocase else 0) is not None

    replay.real = {
        **raw,
        "files": sorted(_in_model(world, path) for path in found if path.is_file()),
        "directories": sorted(_in_model(world, path) for path in found if path.is_dir()),
        "matching": [number for number in ids.regexes(interpreted=False) if matches(number, raw["path"])],
        "matching_at": [[number, uri] for number, uri in raw["matching_at"] if matches(number, uri)],
    }


# --- Requests


def method_of(raw: dict[str, Any]) -> str:
    """A name that the checker invents (`x0`) stands for a method that the configuration does not name."""
    method = raw["method"]
    return method if re.fullmatch(r"[A-Z]+", method) else "OTHER" + "".join(chr(65 + int(d)) for d in method[1:])


def encode(raw: dict[str, Any]) -> bytes:
    target = urllib.parse.quote(raw["path"].encode("latin-1"), safe="/")
    lines = [
        f"{method_of(raw)} {target} HTTP/1.1", "Host: localhost", "Connection: close",
        f"X-Real-IP: {ipaddress.IPv4Address(raw['client_address'])}",
    ]  # fmt: skip
    if raw["has_auth"]:
        token = base64.b64encode(f"{nginx_real.USER}:{nginx_real.PASSWORD}".encode()).decode()
        lines.append(f"Authorization: Basic {token}")
    size = raw["body_size"]
    sent = b"x" * min(size, SENT_BODY)
    if raw["has_content_length"]:
        lines.append(f"Content-Length: {size}")
        body = sent
    elif size <= SENT_BODY:
        lines.append("Transfer-Encoding: chunked")
        half = size // 2
        chunks = [chunk for chunk in (sent[:half], sent[half:]) if chunk]
        body = b"".join(b"%x\r\n%b\r\n" % (len(chunk), chunk) for chunk in chunks) + b"0\r\n\r\n"
    else:
        lines.append("Transfer-Encoding: chunked")
        body = b"%x\r\n" % size + sent      # one chunk, announced whole: nginx checks its size first
    return "\r\n".join([*lines, "", ""]).encode("latin-1") + body


def send(port: int, raw: dict[str, Any]) -> nginx_real.Response:
    with socket.create_connection(("127.0.0.1", port), timeout=nginx_real.ANSWER_TIMEOUT_S) as sock:
        try:
            sock.sendall(encode(raw))
        except (BrokenPipeError, ConnectionResetError):
            pass    # nginx may answer before it has read the whole body
        response = http.client.HTTPResponse(sock, method=method_of(raw))
        try:
            response.begin()
            return nginx_real.Response(response.status, tuple(response.getheaders()), response.read())
        except (http.client.RemoteDisconnected, ConnectionResetError):
            return nginx_real.Response(444)
        except TimeoutError:
            return nginx_real.Response(0)
        finally:
            response.close()


def observe(response: nginx_real.Response, method: str, sizes: dict[str, str]) -> str:
    seen = nginx_real.observe(response, method)
    length = response.header("Content-Length") or ""
    if method == "HEAD" and seen.startswith("answer ") and length in sizes:
        seen = f"file({sizes[length]}) {response.status}"
    return seen


def expected(outcome: nginx.Outcome, method: str) -> str:
    if outcome.text in (nginx.UNMODELED, nginx.NO_SERVER):
        return outcome.text
    return nginx_real.expected_observation(outcome, method, Path("/"))


# --- Requests of the checker


def collect(work: Path) -> tuple[list[Replay], Counter]:
    """The requests of the checker for the rejected fixtures, and the verdicts."""
    replays: list[Replay] = []
    verdicts: Counter = Counter()
    report = symbolic._report
    current: dict[str, Any] = {}

    def record(problem: symbolic.Problem, answer: dict[str, Any]) -> symbolic.SymbolicReport:
        current["answer"] = (problem, answer)
        return report(problem, answer)

    def compare(files: tuple[Path, Path, Path], _: set[str]) -> None:
        current.pop("answer", None)
        current["count"] += 1
        with mock.patch.object(symbolic, "_report", record):
            result = symbolic.check(symbolic.load("nginx", *files))
        if result.unsupported or result.passed:
            verdicts["unsupported" if result.unsupported else "certified"] += 1
            return
        verdicts["rejected"] += 1
        problem, answer = current["answer"]
        assert isinstance(problem, symbolic.NginxProblem)
        found = answer["obligations"]
        entries = [("safety", entry) for entry in found["safety"] if not entry["holds"]]
        if not found["non_regression"]["holds"]:
            entries.append(("non_regression", found["non_regression"]))
        if found["effectiveness"]["holds"]:
            entries.append(("witness", found["effectiveness"]))
        texts = tuple(path.read_text(encoding="utf-8") for path in files[:2])
        for kind, entry in entries:
            where = work / "fixtures" / str(len(replays))
            shutil.copytree(files[0].parent, where)
            for name in FIXTURE_FILES:
                (where / name).unlink()
            fixture = f"{current['name']}#{current['count']}"
            replays.append(Replay(fixture, kind, problem, entry["request"], texts, where))  # type: ignore[arg-type]

    for case_class in FIXTURE_CLASSES:
        for name in unittest.TestLoader().getTestCaseNames(case_class):
            current["name"], current["count"] = f"{case_class.__name__}.{name}", 0
            test_symbolic_cli.recorder(case_class, compare)(name).run()
    return replays, verdicts


class TestCounterexampleReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        try:
            found = nginx_real.find_nginx()
        except nginx_real.NginxUnavailable as exc:
            raise unittest.SkipTest(f"no replay on a real nginx: {exc}") from None
        tmp = tempfile.TemporaryDirectory(prefix="diffprove-replay-")
        cls.addClassCleanup(tmp.cleanup)
        work = Path(tmp.name).resolve()
        start = time.perf_counter()
        cls.replays, cls.verdicts = collect(work)
        cls.check_s = time.perf_counter() - start
        for number, replay in enumerate(cls.replays):
            build_world(replay)
            for version in (0, 1):
                # nginx reads the included files next to the configuration
                shutil.copytree(replay.files, work / "cases" / str(2 * number + version))
        backends = nginx_real.Backends(upstreams([text for replay in cls.replays for text in replay.conf]))
        cls.addClassCleanup(backends.close)
        for attempt in range(START_ATTEMPTS):
            try:
                cls.servers = cls.start(found, backends, work)
                break
            except nginx_real.NginxUnavailable as exc:
                # Another process may have taken a port since it was found free
                if "Address already in use" not in str(exc) or attempt == START_ATTEMPTS - 1:
                    raise
        cls.addClassCleanup(cls.servers.close)

    @classmethod
    def start(cls, found: nginx_real.Nginx, backends: nginx_real.Backends, work: Path) -> nginx_real.NginxServers:
        ports = iter(nginx_real.free_ports(sum(len(ir.servers) for replay in cls.replays for ir in replay.irs)))
        texts = []
        for replay in cls.replays:
            replay.ports = [[next(ports) for _ in ir.servers] for ir in replay.irs]
            for text, own in zip(replay.conf, replay.ports, strict=True):
                texts.append(served_text(text, own, replay.world, replay.files))
        first = [own[0] for replay in cls.replays for own in replay.ports]
        return nginx_real.NginxServers(found, texts, backends.ports, work, first)

    def replay(self, replay: Replay) -> None:
        method = method_of(replay.raw)
        for ir, ports in zip(replay.irs, replay.ports, strict=True):
            for raw, results in ((replay.raw, replay.expected), (replay.real, replay.in_real_world)):
                results.append(expected(symbolic.evaluate_request(ir, raw, replay.problem.ids), method))
            server = replay.raw["server"]
            seen = observe(send(ports[server], replay.raw), method, replay.sizes) if server < len(ports) else None
            replay.observed.append(seen or nginx.NO_SERVER)

    def test_replay(self) -> None:
        start = time.perf_counter()
        with ThreadPoolExecutor(max_workers=16) as pool:
            list(pool.map(self.replay, self.replays))
        replay_s = time.perf_counter() - start
        rows, failures = [], []
        counts: Counter = Counter()
        for replay in self.replays:
            statuses = [replay.status(version) for version in (0, 1)]
            exact = statuses == [SAME, SAME]
            counts[f"{replay.obligation}: " + ("exact" if exact else " / ".join(statuses))] += 1
            if exact:
                continue
            row = (
                f"  {replay.fixture} [{replay.obligation}] {replay.text}\n"
                f"    model V1={replay.expected[0]}, V2={replay.expected[1]}; "
                f"nginx V1={replay.observed[0]}, V2={replay.observed[1]}"
            )
            if REALIZED in statuses:
                row += f"; model in the world built V1={replay.in_real_world[0]}, V2={replay.in_real_world[1]}"
            rows.append(row + "".join(f"\n    {gap}" for gap in replay.gaps()))
            if DIFFERS in statuses:
                failures.append(row)
        changes = [r for r in self.replays if r.obligation != "safety" and r.status(0) == r.status(1) == SAME]
        visible = sum(r.observed[0] != r.observed[1] for r in changes)
        print(
            f"\nnginx fixtures: {dict(self.verdicts)}; {len(self.replays)} requests of the checker "
            f"(V1 / V2): {dict(counts)}; checker {self.check_s:.1f} s, nginx {replay_s:.1f} s\n"
            f"Changes of the exact non-regression counterexamples and witnesses that a client sees: "
            f"{visible} of {len(changes)}; the others change only the directives in effect"
        )
        print("Not replayed exactly:\n" + "\n".join(rows) if rows else "All replayed exactly.")
        self.assertGreater(sum(count for key, count in counts.items() if key.endswith(": exact")), 0)
        self.maxDiff = None
        self.assertEqual(failures, [], "nginx does not answer as the model says, in the world that nginx sees")


class TestServedText(unittest.TestCase):
    """The rewriting of a fixture for a real nginx, without nginx."""

    def test_rewriting(self) -> None:
        text = (
            "http { upstream web { server 192.0.2.1; } server { listen 443 ssl; root /srv;\n"
            "location /a { auth_basic x; auth_basic_user_file /etc/nginx/htpasswd; proxy_pass http://web; }\n"
            "location ~ \\.php$ { fastcgi_pass 192.0.2.1:9000; } } server { return 204; } }"
        )
        served = served_text(text, [8001, 8002], Path("/home/user/world"), Path("/home/user"))
        self.assertTrue(served.startswith(HTTP_SETTINGS))
        body = served.removeprefix(HTTP_SETTINGS)
        self.assertNotIn("upstream", body)
        self.assertNotIn("443", body)
        self.assertEqual(re.findall(r"listen ([^;]*);", body), ["127.0.0.1:8001", "127.0.0.1:8002"])
        self.assertIn("root /home/user/world/srv;", body)
        self.assertIn("auth_basic_user_file /home/user/htpasswd;", body)
        self.assertIn(f"fastcgi_pass {REFUSED};", body)
        self.assertEqual(upstreams([text]), ["web"])

    def test_invented_method(self) -> None:
        self.assertEqual(method_of({"method": "x0"}), "OTHERA")
        self.assertEqual(method_of({"method": "x12"}), "OTHERBC")
        self.assertEqual(method_of({"method": "PUT"}), "PUT")

    def test_large_bodies_are_announced(self) -> None:
        raw = {
            "path": "/up\n", "method": "POST", "client_address": 3221225991, "has_auth": True,
            "has_content_length": False, "body_size": 2**32 + 1,
        }  # fmt: skip
        head, _, body = encode(raw).partition(b"\r\n\r\n")
        self.assertIn(b"POST /up%0A HTTP/1.1", head)
        self.assertIn(b"X-Real-IP: 192.0.2.7", head)
        self.assertIn(b"Transfer-Encoding: chunked", head)
        self.assertTrue(body.startswith(b"100000001\r\n"))
        self.assertEqual(len(body), len(b"100000001\r\n") + SENT_BODY)


if __name__ == "__main__":
    unittest.main()

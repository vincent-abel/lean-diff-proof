"""A real nginx, the backends behind it, and the comparison of its answers with model outcomes."""

from __future__ import annotations

import base64
import http.client
import http.server
import json
import os
import re
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

from lean_diff_proof.frontends.nginx import Outcome

from .nginx_gen import BACKENDS, EMPTY_DIRECTORIES, FILES, PASSWORD, USER, GeneratedRequest, render, server_name

BIN_ENV_VAR = "DIFFPROVE_NGINX_BIN"
IMAGE_ENV_VAR = "DIFFPROVE_NGINX_IMAGE"
CONFIG_DIR = Path(__file__).resolve().parent.parent
START_TIMEOUT_S = 30.0
ANSWER_TIMEOUT_S = 10.0
BODY_TIMEOUT_S = 1.0
# Writable directory inside the container, for the pid and the temporary files.
CONTAINER_RUN_DIR = "/diffprove-run"

# The contents of a file start with its path, and its size is unique: it identifies the file in
# the answer to a HEAD request.
_FILE_MARK = "file:"
_FIRST_FILE_SIZE = 5000

_TEMP_PATHS = ("client_body", "proxy", "fastcgi", "uwsgi", "scgi")


class NginxUnavailable(Exception):
    """No real nginx can be used. The message says why."""


class NginxConfigRejected(Exception):
    """The real nginx refuses a configuration."""


# --- Discovery


@dataclass(frozen=True)
class Nginx:
    """How to start nginx: a local binary, or else a container image."""

    binary: str | None = None
    image: str | None = None

    def __str__(self) -> str:
        return f"binary {self.binary}" if self.binary else f"image {self.image}"


def load_settings(directory: Path = CONFIG_DIR) -> dict[str, object]:
    """Contents of `differential.local.json`, else of the committed `differential.json`."""
    local = directory / "differential.local.json"
    path = local if local.exists() else directory / "differential.json"
    return {**json.loads(path.read_text(encoding="utf-8")), "source": path.name}


def _has_image(image: str) -> bool:
    """Whether docker works and has the image. Nothing is pulled."""
    try:
        found = subprocess.run(
            ["docker", "image", "inspect", image], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=30
        )
    except (OSError, subprocess.TimeoutExpired):
        return False
    return found.returncode == 0


def find_nginx(environ: Mapping[str, str] = os.environ, directory: Path = CONFIG_DIR) -> Nginx:
    """
    The nginx to test: the one that an environment variable names, else a binary on PATH, else a
    local container image. Raise `NginxUnavailable` if there is none.
    """
    if binary := environ.get(BIN_ENV_VAR):
        found = shutil.which(binary)
        if found is None:
            raise NginxUnavailable(f"{BIN_ENV_VAR} does not name an executable")
        return Nginx(binary=found)
    image = environ.get(IMAGE_ENV_VAR)
    source = IMAGE_ENV_VAR
    if not image:
        if found := shutil.which("nginx", path=environ.get("PATH")):
            return Nginx(binary=found)
        settings = load_settings(directory)
        source = str(settings["source"])
        if not settings.get("use_docker"):
            raise NginxUnavailable(f"no nginx on PATH, and {source} does not allow docker")
        image = str(settings["nginx_image"])
    if not _has_image(image):
        raise NginxUnavailable(f"no nginx on PATH, and docker has no local image {image} (from {source})")
    return Nginx(image=image)


# --- Files and backends


def populate(directory: Path) -> None:
    """Create the document roots and the user file."""
    for number, name in enumerate(FILES):
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(f"{_FILE_MARK}{name}\n".ljust(_FIRST_FILE_SIZE + number), encoding="utf-8")
    for name in EMPTY_DIRECTORIES:
        (directory / name).mkdir(parents=True, exist_ok=True)
    (directory / "htpasswd").write_text(f"{USER}:{{PLAIN}}{PASSWORD}\n", encoding="utf-8")


class PathSet(frozenset[str]):
    """Paths, compared as the file system does: repeated slashes count as one."""

    def __contains__(self, path: object) -> bool:
        return super().__contains__(re.sub("/+", "/", str(path)))


def list_files(directory: Path) -> tuple[PathSet, PathSet]:
    """The files and the directories below the document roots, with their absolute paths."""
    found = [path for root in ("site", "data") for path in (directory / root, *(directory / root).rglob("*"))]
    return PathSet(str(path) for path in found if path.is_file()), PathSet(str(path) for path in found if path.is_dir())


class _BackendHandler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def _read_body(self) -> bool:
        """Read the body of the request. False if it does not come whole in time."""
        try:
            if "chunked" in (self.headers.get("Transfer-Encoding") or "").lower():
                while size := int(self.rfile.readline().split(b";")[0], 16):
                    self.rfile.read(size + 2)
                self.rfile.readline()
            else:
                self.rfile.read(int(self.headers.get("Content-Length") or 0))
        except (TimeoutError, ValueError):
            return False
        return True

    def answer(self) -> None:
        # After a 413, `error_page` may lead to a backend. nginx then announces the length of the
        # body that it has discarded and does not send it. Without request buffering, nginx sends
        # the body while it receives it, and only checks its size on the way: the answer waits
        # for the whole body, as nginx would with buffering.
        self.connection.settimeout(BODY_TIMEOUT_S)
        whole = self._read_body()
        body = self.server.backend_name.encode()    # type: ignore[attr-defined]
        self.send_response(200)
        self.send_header("X-Backend", body.decode())
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)
        if not whole:
            # Close without a reset, which could make nginx lose the answer: it may still be
            # sending the body.
            self.close_connection = True
            self.wfile.flush()
            self.connection.shutdown(socket.SHUT_WR)
            try:
                while self.connection.recv(1 << 16):
                    pass
            except OSError:
                pass

    do_GET = do_HEAD = do_POST = do_PUT = do_DELETE = do_OPTIONS = do_PATCH = do_PROPFIND = do_PURGE = answer

    def __getattr__(self, name: str) -> object:
        # Any other method, such as one that a counterexample invents
        if name.startswith("do_"):
            return self.answer
        raise AttributeError(name)

    def log_message(self, format: str, *args: object) -> None:
        pass


class _BackendServer(http.server.ThreadingHTTPServer):
    daemon_threads = True

    def __init__(self, name: str) -> None:
        super().__init__(("127.0.0.1", 0), _BackendHandler)
        self.backend_name = name

    def handle_error(self, request: object, client_address: object) -> None:
        # nginx closes the connection when the client does not send the whole body
        if not isinstance(sys.exc_info()[1], ConnectionError):
            super().handle_error(request, client_address)    # type: ignore[arg-type]


class Backends:
    """One HTTP server per backend, which answers with its own name."""

    def __init__(self, names: Sequence[str] = BACKENDS) -> None:
        self.servers = [_BackendServer(name) for name in names]
        for server in self.servers:
            threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True).start()

    @property
    def ports(self) -> dict[str, int]:
        return {server.backend_name: server.server_address[1] for server in self.servers}

    def close(self) -> None:
        for server in self.servers:
            server.shutdown()
            server.server_close()


# --- Server


def free_ports(count: int) -> list[int]:
    """Ports of the loopback interface that are free now, all different."""
    sockets = [socket.socket() for _ in range(count)]
    try:
        for sock in sockets:
            sock.bind(("127.0.0.1", 0))
        return [sock.getsockname()[1] for sock in sockets]
    finally:
        for sock in sockets:
            sock.close()


def full_config(http_text: str, number: int, port: int, backends: Mapping[str, int], work: Path, run_dir: str) -> str:
    """The complete configuration file of one case. The model reads the same text."""
    prefix = f"{run_dir}/{number}"
    upstreams = "".join(f"upstream {name} {{ server 127.0.0.1:{value}; }}\n" for name, value in backends.items())
    temp_paths = "".join(f"{name}_temp_path {prefix}-{name};\n" for name in _TEMP_PATHS)
    return (
        f"daemon off;\nmaster_process off;\npid {prefix}.pid;\nerror_log stderr error;\n"
        "events { worker_connections 64; }\n"
        f"http {{\naccess_log off;\n{temp_paths}{upstreams}"
        f"{render(http_text, {'DIR': work, 'PORT': port})}}}\n"
    )


class NginxServers:
    """
    One nginx process per configuration, each on its own port of the loopback interface.

    With an image, all the processes are in one container on the network of the host, so that the
    backends are reachable and the client address is the loopback one. `nginx` may be None: the
    configurations are then only written. `ports` are those of `@@PORT@@`, free ones if not given.
    """

    def __init__(
        self,
        nginx: Nginx | None,
        texts: Sequence[str],
        backends: Mapping[str, int],
        work: Path,
        ports: Sequence[int] | None = None,
    ) -> None:
        self.nginx, self.work = nginx, work
        self.processes: list[subprocess.Popen[bytes]] = []
        self.container: str | None = None
        local_run = work / "run"
        local_run.mkdir(exist_ok=True)
        run_dir = CONTAINER_RUN_DIR if nginx is not None and nginx.image else str(local_run)
        self.ports = list(ports) if ports is not None else free_ports(len(texts))
        self.paths = []
        for number, (text, port) in enumerate(zip(texts, self.ports, strict=True)):
            path = work / "cases" / str(number) / "nginx.conf"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(full_config(text, number, port, backends, work, run_dir), encoding="utf-8")
            self.paths.append(path)
        self._log = tempfile.TemporaryFile()
        if nginx is None:
            return
        try:
            self._start(nginx)
            self._wait()
        except BaseException:
            self.close()
            raise

    def _start(self, nginx: Nginx) -> None:
        if nginx.binary:
            commands = [[nginx.binary, "-p", str(path.parent), "-c", str(path)] for path in self.paths]
        else:
            self.container = f"diffprove-nginx-{secrets.token_hex(6)}"
            script = 'for conf in "$1"/cases/*/nginx.conf; do nginx -p "${conf%/*}" -c "$conf" & done; wait'
            commands = [[
                "docker", "run", "--rm", "--pull", "never", "--name", self.container,
                "--network", "host", "--user", f"{os.getuid()}:{os.getgid()}",
                "--read-only", "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
                "--tmpfs", f"{CONTAINER_RUN_DIR}:mode=1777",
                "--volume", f"{self.work}:{self.work}:ro",
                "--entrypoint", "sh", str(nginx.image), "-c", script, "sh", str(self.work),
            ]]
        for command in commands:
            self.processes.append(
                subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=self._log, stderr=self._log)
            )

    def log(self) -> str:
        # `os.pread` does not move the offset that the processes share.
        return os.pread(self._log.fileno(), 1 << 20, 0).decode("utf-8", "replace")

    def _wait(self) -> None:
        """Wait until every configuration is served."""
        deadline = time.monotonic() + START_TIMEOUT_S
        for port in self.ports:
            while True:
                try:
                    socket.create_connection(("127.0.0.1", port), timeout=1).close()
                    break
                except OSError:
                    pass
                errors = [line for line in self.log().splitlines() if "[emerg]" in line]
                if any("bind()" not in line for line in errors):
                    raise NginxConfigRejected("\n".join(errors[:10]))
                ended = all(process.poll() is not None for process in self.processes)
                if errors or ended or time.monotonic() > deadline:
                    raise NginxUnavailable(f"{self.nginx} does not start: {self.log()[-1000:].strip() or 'no message'}")
                time.sleep(0.05)

    def close(self) -> None:
        try:
            if self.container is not None:
                subprocess.run(
                    ["docker", "rm", "--force", self.container],
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=60,
                )
        finally:
            for process in self.processes:
                process.terminate()
            for process in self.processes:
                try:
                    process.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
            self._log.close()


# --- Client


@dataclass(frozen=True)
class Response:
    status: int     # 444 if the connection is closed without an answer, 0 if nothing happens
    headers: tuple[tuple[str, str], ...] = ()
    body: bytes = b""

    def header(self, name: str) -> str | None:
        return next((value for key, value in self.headers if key.lower() == name.lower()), None)


def _encode(request: GeneratedRequest, target: str | None) -> bytes:
    lines = [
        f"{request.method} {target or request.target} HTTP/1.1",
        f"Host: {server_name(request.server)}",
        "Connection: close",
    ]
    if request.credentials != "none":
        password = PASSWORD if request.credentials == "valid" else "wrong"
        token = base64.b64encode(f"{USER}:{password}".encode()).decode()
        lines.append(f"Authorization: Basic {token}")
    body = b"x" * request.size
    if request.content_length:
        lines.append(f"Content-Length: {request.size}")
    else:
        lines.append("Transfer-Encoding: chunked")
        half = len(body) // 2
        chunks = [chunk for chunk in (body[:half], body[half:]) if chunk]
        body = b"".join(b"%x\r\n%b\r\n" % (len(chunk), chunk) for chunk in chunks) + b"0\r\n\r\n"
    return "\r\n".join([*lines, "", ""]).encode("latin-1") + body


def send(port: int, request: GeneratedRequest, target: str | None = None) -> Response:
    """Send a request. `target` replaces the request target, without any encoding."""
    with socket.create_connection(("127.0.0.1", port), timeout=ANSWER_TIMEOUT_S) as sock:
        try:
            sock.sendall(_encode(request, target))
        except (BrokenPipeError, ConnectionResetError):
            pass    # nginx may answer before it has read the whole body
        response = http.client.HTTPResponse(sock, method=request.method)
        try:
            response.begin()
            return Response(response.status, tuple(response.getheaders()), response.read())
        except (http.client.RemoteDisconnected, ConnectionResetError):
            # Closed without an answer. It is a reset if nginx has not read all of the body.
            return Response(444)
        except TimeoutError:
            return Response(0)
        finally:
            response.close()


# --- Comparison


def observe(response: Response, method: str) -> str:
    """What the answer shows: `proxy_pass(U)`, `file(F)`, `return N` or `answer`, and the status."""
    what = "answer"
    body = response.body.decode("latin-1")
    length = response.header("Content-Length")
    sizes = {str(_FIRST_FILE_SIZE + number): name for number, name in enumerate(FILES)}
    if backend := response.header("X-Backend"):
        what = f"proxy_pass({backend})"
    elif body.startswith(_FILE_MARK):
        what = f"file({body.splitlines()[0].removeprefix(_FILE_MARK)})"
    elif method == "HEAD" and length in sizes:
        what = f"file({sizes[length]})"
    elif re.fullmatch(r"r[0-9]{3}", body):
        what = f"return {body[1:]}"
    return f"{what} {response.status}"


def _error_page_answer(context: str, code: int) -> str | None:
    """The `=` argument of the `error_page` that applies to `code`, None if it has none."""
    for found in re.finditer(r"\berror_page ([^;]*);", context):
        *codes, _ = found[1].split()
        if str(code) in codes:
            return next((word[1:] for word in codes if word.startswith("=")), None)
    raise ValueError(f"no error_page for {code} in {context!r}")


def expected_observation(outcome: Outcome, method: str, work: Path) -> str:
    """
    What a client observes for an outcome of the model, in the format of `observe`.

    The model does not give the final status after an `error_page`: it says which directive was
    applied, in the context of the redirect. nginx then replaces the status of the answer, except
    when the answer is an error or a redirect produced later.
    """
    override = 0
    applied = next(((context, cause) for context, cause in outcome.via if isinstance(cause, int)), None)
    if applied is not None:
        answer = _error_page_answer(*applied)
        override = applied[1] if answer is None else int(answer or 0)
    kind, _, value = outcome.text.partition("(")
    if kind == "proxy_pass":
        backend = value.removesuffix(")").removeprefix("http://").partition("/")[0]
        return f"proxy_pass({backend}) {override or 200}"
    if kind == "file":
        return f"file({Path(value.removesuffix(')')).relative_to(work)}) {override or 200}"
    status = int(outcome.text.removeprefix("HTTP "))
    if f"return {status} r{status};" in outcome.context:
        # A HEAD request does not show the text.
        return f"{'answer' if method == 'HEAD' else f'return {status}'} {override or status}"
    return f"answer {override or status}" if status < 300 else f"answer {status}"

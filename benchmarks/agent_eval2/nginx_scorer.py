"""Running the probes of an Nginx ticket on a real nginx, in the Docker image of the project.

This is the replay code of `tests/baselines/nginx_history.py` and `tests/test_nginx_replay.py`,
turned into a scorer: for every probe of a ticket, the world of the request (its files and
directories) is built once, one nginx serves v1, one serves the reference and one serves the
candidate, and the same request goes to the three. What a client observes -- the backend, the file,
the returned text and the status, in the format of `nginx_real.observe` -- is the outcome the score
compares.

The image comes from `DIFFPROVE_NGINX_IMAGE` (nginx:1.30.6 in the runs of the project) or from a
local binary, as `nginx_real.find_nginx` finds it. A configuration that the real nginx refuses is
an outcome like any other: `config refused`.
"""

from __future__ import annotations

import importlib.util
import os
import re
import subprocess
from pathlib import Path
from typing import Any

from agent_eval2 import ROOT

from differential import nginx_real
import test_nginx_replay as replay


def _load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# The history baseline is a script, not a package module: it is loaded once, for its `flatten`
nginx_history = _load("agent_eval2_nginx_history", ROOT / "tests" / "baselines" / "nginx_history.py")

REFUSED = "config refused"


def build_world(raw: dict[str, Any], files: Path) -> dict[str, str]:
    """The world of a request on disk, as `test_nginx_replay.build_world` does it, less its model part.

    A path that is both a file and a directory is a directory; the contents of a file start with
    its path and its size is unique, so `observe` finds it in an answer. Returns the size of every
    file, by size, as the replay's `sizes` map.
    """
    world = files / "world"
    world.mkdir(parents=True, exist_ok=True)
    for name in raw.get("directories", []):
        _on_disk(world, name).mkdir(parents=True, exist_ok=True)
    sizes: dict[str, str] = {}
    for number, name in enumerate(sorted(raw.get("files", []))):
        path = _on_disk(world, name)
        if path.is_dir():
            continue
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(f"file:{name.lstrip('/')}\n".ljust(7000 + number), encoding="utf-8")
        sizes[str(7000 + number)] = name.lstrip("/")
    (files / "htpasswd").write_text(f"{nginx_real.USER}:{{PLAIN}}{nginx_real.PASSWORD}\n", encoding="utf-8")
    return sizes


def _on_disk(world: Path, name: str) -> Path:
    return world / name.encode("latin-1").decode("utf-8", "surrogateescape").lstrip("/")


def serve_text(main: Path, ports: list[int], world: Path, files: Path) -> str:
    """The configuration a version serves: its `http` level with the includes expanded and the
    machine-bound directives left out (the `flatten` of the history baseline), rewritten for the
    real server (the `served_text` of the replay)."""
    return replay.served_text(_named_addresses(nginx_history.flatten(main)), ports, world, files)


def _named_addresses(text: str) -> str:
    """`proxy_pass` to an address with a port (`http://127.0.0.1:3000`) as a backend of the runner.

    The runner stands one backend in for every upstream name; an address with a port would become
    an upstream named after its host, which nginx refuses (`upstream "127.0.0.1" may not have port
    3000`). It becomes the name `127.0.0.1_3000` instead: the configuration loads, and its requests
    reach a backend of their own.
    """
    return re.sub(r"(\bproxy_pass\s+https?://)([\w.-]+):(\d+)", r"\1\2_\3", text)


def upstreams(texts: list[str]) -> list[str]:
    return sorted({name for text in texts for name in re.findall(r"\bproxy_pass\s+https?://([\w.-]+)", text)})


def observe(port: int, raw: dict[str, Any], sizes: dict[str, str]) -> str:
    """What a client observes for one probe on one port."""
    return replay.observe(replay.send(port, raw), replay.method_of(raw), sizes)


def write_configs(work: Path, texts: list[str], ports: list[list[int]], backends: dict[str, int],
                  run_dir: str, base: str = "cases") -> list[Path]:
    """The complete configuration file of every served configuration, as `NginxServers` writes it.

    `base` is the directory under `work` that holds them: `validate` keeps the trial runs of
    `nginx -t` apart from the `cases` that the servers read once they start.
    """
    paths = []
    for number, (text, own) in enumerate(zip(texts, ports, strict=True)):
        path = work / base / str(number) / "nginx.conf"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(nginx_real.full_config(text, number, own[0], backends, work, run_dir), encoding="utf-8")
        paths.append(path)
    return paths


def validate_configs(found: nginx_real.Nginx, paths: list[Path], base: str = "validate") -> list[bool]:
    """`nginx -t` on every configuration: one answer per configuration, in the order of `paths`."""
    if found.binary:
        (paths[0].parents[2] / "run").mkdir(exist_ok=True)    # where the binary writes its pid
        return [subprocess.run([found.binary, "-t", "-c", str(path)], capture_output=True,
                               text=True, timeout=60).returncode == 0 for path in paths]
    script = (
        f'for conf in "$1"/{base}/*/nginx.conf; do '
        'nginx -t -c "$conf" >/dev/null 2>&1 && echo "1 $conf" || echo "0 $conf"; done'
    )
    done = subprocess.run(
        # the same flags as `NginxServers._start`: as the calling user, so nginx does not chown
        ["docker", "run", "--rm", "--pull", "never", "--user", f"{os.getuid()}:{os.getgid()}",
         "--read-only", "--cap-drop", "ALL",
         "--security-opt", "no-new-privileges", "--tmpfs", f"{nginx_real.CONTAINER_RUN_DIR}:mode=1777",
         "--volume", f"{paths[0].parents[2]}:{paths[0].parents[2]}:ro",
         "--entrypoint", "sh", found.image, "-c", script, "sh", str(paths[0].parents[2])],
        capture_output=True, text=True, timeout=300,
    )
    if done.returncode:
        raise RuntimeError(f"nginx -t could not run: {done.stderr.strip()[-1000:]}")
    answers = {line.split()[1]: line.split()[0] == "1" for line in done.stdout.splitlines() if len(line.split()) == 2}
    return [answers.get(str(path), False) for path in paths]
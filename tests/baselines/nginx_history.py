#!/usr/bin/env python3
"""
The nginx checker on the histories of real, public nginx configurations (`docs/real-nginx-history.md`).

The configurations are not redistributed. `nginx_history.json` lists, for each series, the repository and the
commits that change its configuration, oldest first; `fetch` downloads these versions from GitHub into a cache
directory, outside the repository. `run` checks each pair of consecutive distinct versions, `replay` sends the
requests that show a difference to a real nginx, and `report` prints the tables of the document.

    python3 tests/baselines/nginx_history.py fetch       # needs the network
    python3 tests/baselines/nginx_history.py stock       # stock files of the nginx image (mime.types, ...)
    python3 tests/baselines/nginx_history.py run [--stock]
    python3 tests/baselines/nginx_history.py replay [--stock] [--sample N]
    python3 tests/baselines/nginx_history.py report

The cache directory is `$NGINX_HIST_DIR`, else `~/.cache/nginx-hist`. A step whose input is missing says so and
exits with 0: without network or downloaded versions, nothing runs. `fetch --refresh` lists the commits again
through the GitHub API (`$GITHUB_TOKEN` raises its rate limit) and rewrites `nginx_history.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tarfile
import time
import traceback
import urllib.error
import urllib.request
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from types import SimpleNamespace
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests")]

MANIFEST = HERE / "nginx_history.json"
CACHE_ENV_VAR = "NGINX_HIST_DIR"
DEFAULT_CACHE = Path.home() / ".cache" / "nginx-hist"
API = "https://api.github.com"
PAIR_TIMEOUT_S = 900.0
STOCK_FILES = ("mime.types", "fastcgi_params", "fastcgi.conf", "scgi_params", "uwsgi_params")
# Files of a `tree` series that are kept: the configuration, not the documentation
TREE_SUFFIXES = (".conf", ".types", "_params")


def cache_dir() -> Path:
    return Path(os.environ.get(CACHE_ENV_VAR) or DEFAULT_CACHE)


def load_manifest() -> dict[str, Any]:
    return json.loads(MANIFEST.read_text(encoding="utf-8"))


def slug(url: str) -> str:
    return url.rstrip("/").removeprefix("https://github.com/")


# --- Fetching ---------------------------------------------------------------------------------


def _get(url: str, accept: str = "application/vnd.github+json") -> bytes:
    headers = {"Accept": accept, "User-Agent": "nginx-history-baseline"}
    if token := os.environ.get("GITHUB_TOKEN"):
        headers["Authorization"] = f"Bearer {token}"
    with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=120) as response:
        return response.read()


def list_commits(repo: str, paths: list[str]) -> list[dict[str, Any]]:
    """The commits that change any of the paths, oldest first, as the API lists them."""
    found: dict[str, dict[str, Any]] = {}
    for path in paths:
        page = 1
        while True:
            data = json.loads(_get(f"{API}/repos/{repo}/commits?path={path}&per_page=100&page={page}"))
            for entry in data:
                found[entry["sha"]] = {"sha": entry["sha"], "date": entry["commit"]["committer"]["date"]}
            if len(data) < 100:
                break
            page += 1
    return sorted(found.values(), key=lambda entry: entry["date"])


def snapshot_dir(series: dict[str, Any], sha: str) -> Path:
    return cache_dir() / "snapshots" / slug(series["url"]).replace("/", "__") / sha


def download(series: dict[str, Any], sha: str) -> None:
    """One version of the series, in its snapshot directory. Nothing in it is ever executed."""
    target = snapshot_dir(series, sha)
    if (target / ".complete").exists():
        return
    shutil.rmtree(target, ignore_errors=True)
    target.mkdir(parents=True)
    repo = slug(series["url"])
    if series["kind"] == "file":
        path = series["paths"][0]
        try:
            data = _get(f"https://raw.githubusercontent.com/{repo}/{sha}/{path}", accept="*/*")
        except urllib.error.HTTPError as exc:
            if exc.code != 404:
                raise
            data = None
        if data is not None:
            (target / Path(path).name).write_bytes(data)
    else:
        archive = _get(f"https://codeload.github.com/{repo}/tar.gz/{sha}", accept="*/*")
        with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as tar:
            for member in tar.getmembers():
                name = member.name.partition("/")[2]
                if not member.isfile() or not name or not name.endswith(TREE_SUFFIXES) or name.startswith("."):
                    continue
                if name.split("/")[0] == ".github":
                    continue
                out = target / name
                out.parent.mkdir(parents=True, exist_ok=True)
                source = tar.extractfile(member)
                assert source is not None
                out.write_bytes(source.read())
        # The archive leaves out the files that `.gitattributes` marks `export-ignore`, such as tests
        tree = json.loads(_get(f"{API}/repos/{repo}/git/trees/{sha}?recursive=1"))
        for entry in tree["tree"]:
            name = entry["path"]
            if entry["type"] != "blob" or not name.endswith(TREE_SUFFIXES) or name.startswith((".", "../")):
                continue
            if ".." in name.split("/") or (target / name).exists():
                continue
            out = target / name
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_bytes(_get(f"https://raw.githubusercontent.com/{repo}/{sha}/{name}", accept="*/*"))
    (target / ".complete").write_text("", encoding="utf-8")


def cmd_fetch(args: argparse.Namespace) -> int:
    manifest = load_manifest()
    try:
        _get(f"{API}/rate_limit")
    except (urllib.error.URLError, OSError) as exc:
        print(f"skipped: GitHub is not reachable ({exc})")
        return 0
    if args.refresh:
        listed: dict[tuple[str, tuple[str, ...]], list[dict[str, Any]]] = {}
        for series in manifest["series"]:
            key = (slug(series["url"]), tuple(series["paths"]))
            if key not in listed:
                listed[key] = list_commits(*key[:1], list(key[1]))
            series["commits"] = [entry["sha"] for entry in listed[key]]
            print(f"{series['name']}: {len(series['commits'])} commits")
        MANIFEST.write_text(json.dumps(manifest, indent=1) + "\n", encoding="utf-8")
    jobs = {(series["url"], series["kind"], tuple(series["paths"]), sha) for series in manifest["series"] for sha in series["commits"]}
    with ThreadPoolExecutor(8) as pool:
        list(pool.map(lambda job: download({"url": job[0], "kind": job[1], "paths": list(job[2])}, job[3]), sorted(jobs)))
    print(f"{len(jobs)} versions in {cache_dir() / 'snapshots'}")
    return 0


def cmd_stock(args: argparse.Namespace) -> int:
    """The include files of the stock nginx image, which a real deployment has next to its nginx.conf."""
    image = os.environ.get("DIFFPROVE_NGINX_IMAGE", "nginx:1.30.6")
    target = cache_dir() / "stock"
    target.mkdir(parents=True, exist_ok=True)
    for name in STOCK_FILES:
        try:
            found = subprocess.run(
                ["docker", "run", "--rm", "--pull", "never", "--entrypoint", "cat", image, f"/etc/nginx/{name}"],
                capture_output=True, timeout=120,
            )  # fmt: skip
        except (OSError, subprocess.TimeoutExpired) as exc:
            print(f"skipped: no docker ({exc})")
            return 0
        if found.returncode != 0 and b"No such file" in found.stderr:
            continue        # `fastcgi.conf` is in the Debian package, not in the official image
        if found.returncode != 0:
            print(f"skipped: the image {image} is not available: {found.stderr.decode(errors='replace').strip()}")
            return 0
        (target / name).write_bytes(found.stdout)
    print(f"stock files of {image} in {target}")
    return 0


# --- Versions and pairs -----------------------------------------------------------------------


def materialize(series: dict[str, Any], sha: str, stock: bool) -> Path | None:
    """The main file of a version, in a directory that holds its included files; None if it is absent."""
    source = snapshot_dir(series, sha)
    if not (source / ".complete").exists():
        return None
    main = series.get("main") or Path(series["paths"][0]).name
    overlay = series.get("overlay", {})
    if overlay and not all((source / src).is_dir() for src in overlay.values()):
        return None
    work = cache_dir() / "work" / ("stock" if stock else "plain") / series["name"] / sha
    if not (work / ".complete").exists():
        shutil.rmtree(work, ignore_errors=True)
        # The tests of a repository are not part of its configuration, except through an overlay
        shutil.copytree(source, work, ignore=lambda folder, _: ["test"] if Path(folder) == source else [])
        for dest, src in overlay.items():
            shutil.rmtree(work / dest, ignore_errors=True)
            shutil.copytree(source / src, work / dest)
        if stock:
            for name in STOCK_FILES:
                if (cache_dir() / "stock" / name).exists() and not (work / name).exists():
                    shutil.copy(cache_dir() / "stock" / name, work / name)
        (work / ".complete").write_text("", encoding="utf-8")
    return work / main if (work / main).exists() else None


def digest(main: Path) -> str:
    """The contents of a version: every file of its directory."""
    h = hashlib.sha256()
    for path in sorted(main.parent.rglob("*")):
        if path.is_file() and path.name != ".complete":
            h.update(str(path.relative_to(main.parent)).encode() + b"\0" + path.read_bytes() + b"\0")
    return h.hexdigest()


def versions(series: dict[str, Any], stock: bool) -> list[tuple[str, Path]]:
    """The distinct consecutive versions, oldest first."""
    out: list[tuple[str, Path]] = []
    last = None
    for sha in series["commits"]:
        main = materialize(series, sha, stock)
        if main is None:
            continue
        found = digest(main)
        if found != last:
            out.append((sha, main))
            last = found
    return out


# --- One pair ---------------------------------------------------------------------------------

# The classes of a certified answer, in the `class` field of `infer`
SAME_DIRECTIVES = "same directives"             # text or layout only: no changed outcome, no changed directive
DIRECTIVES_ONLY = "directives only"             # a certified intent whose changes keep every modeled outcome
OUTCOME_CHANGE = "outcome change"               # a certified intent with at least one change of modeled outcome
CLASSES = (SAME_DIRECTIVES, DIRECTIVES_ONLY, OUTCOME_CHANGE)


def answer_class(infer: dict[str, Any]) -> str | None:
    """The class of a certified answer, None for no certified answer. Results written before the field had it
    in the body of the intent."""
    if "class" in infer:
        return infer["class"]
    if infer.get("verdict") == "no changed outcome":
        return SAME_DIRECTIVES
    if infer.get("verdict") != "certified":
        return None
    import yaml

    changes = yaml.safe_load(infer["body"])["changes"]
    return OUTCOME_CHANGE if any("directives" not in change for change in changes) else DIRECTIVES_ONLY



def reason_class(text: str) -> str:
    """A refusal or opacity reason without its line numbers and names, to count them."""
    text = re.sub(r"\(line \d+\)|at line \d+|line \d+", "", text)
    text = re.sub(r"`include [^`]*`", "`include ...`", text)
    text = re.sub(r"in [\w.-]+\.conf\b|in [\w.-]+_params\b|in mime\.types\b", "", text)
    text = re.sub(r"V1 has \d+ servers and V2 has \d+", "V1 and V2 have different numbers of servers", text)
    return " ".join(text.split())


def summarize(ir: Any) -> dict[str, Any]:
    routes = [loc for server in ir.servers for loc in server.locations]
    opaque = [loc for loc in routes if loc.opaque]
    return {
        "servers": len(ir.servers),
        "locations": len(routes),
        "opaque": len(opaque),
        "opaque_reasons": sorted({reason_class(loc.opaque_reason) for loc in opaque if loc.opaque_reason}),
    }


def evaluate_pair(v1: Path, v2: Path) -> dict[str, Any]:
    """Parse both versions, check their equivalence and infer the intent of the change."""
    from lean_diff_proof import nginx_changes, symbolic
    from lean_diff_proof.firewall_changes import OutsideFragment
    from lean_diff_proof.frontends import nginx

    record: dict[str, Any] = {}
    for side, path in (("v1", v1), ("v2", v2)):
        start = time.perf_counter()
        try:
            record[side] = summarize(nginx.parse_nginx_conf(path))
        except nginx.UnsupportedNginxConfigError as exc:
            record[side] = {"refused": str(exc)}
        except Exception:  # noqa: BLE001 - a crash on real input is a finding
            record[side] = {"crash": traceback.format_exc(limit=6)}
        record[side]["parse_s"] = round(time.perf_counter() - start, 3)
    if not all("servers" in record[side] for side in ("v1", "v2")):
        return record

    start = time.perf_counter()
    try:
        evo = nginx_changes.Evolution(v1, v2)
        example = evo.find_change(evo.possible)
        if example is None:
            record["equiv"] = {"verdict": "equivalent"}
        else:
            record["equiv"] = {
                "verdict": "differs", "request": example.text, "raw": example.raw,
                "v1": str(example.before), "v2": str(example.after),
                "visible": example.before.text != example.after.text,
                "unmodeled": nginx.UNMODELED in (example.before.text, example.after.text),
            }  # fmt: skip
    except OutsideFragment as exc:
        record["equiv"] = {"verdict": "unsupported", "reason": str(exc)}
    except ValueError as exc:
        record["equiv"] = {"verdict": "refused", "reason": str(exc)}
    except symbolic.SymbolicEngineError as exc:
        record["equiv"] = {"verdict": "internal error", "reason": str(exc)}
    except Exception:  # noqa: BLE001
        record["equiv"] = {"verdict": "crash", "reason": traceback.format_exc(limit=6)}
    record["equiv"]["time_s"] = round(time.perf_counter() - start, 3)

    # The same question when the directives in effect are left out: a change of status, upstream or file
    start = time.perf_counter()
    if record["equiv"]["verdict"] == "equivalent":
        record["outcome"] = {"verdict": "same outcomes"}
    elif record["equiv"]["verdict"] == "differs":
        try:
            entry = evo.difference(*evo.erased, evo.possible)
            if entry is None:
                record["outcome"] = {"verdict": "same outcomes"}
            else:
                example = evo._confirmed(entry, evo.possible, True, evo._erased_ids, old=0, new=1)
                record["outcome"] = {
                    "verdict": "differs", "request": example.text, "raw": example.raw,
                    "v1": str(example.before), "v2": str(example.after),
                    "unmodeled": nginx.UNMODELED in (example.before.text, example.after.text),
                }  # fmt: skip
        except OutsideFragment as exc:
            record["outcome"] = {"verdict": "unsupported", "reason": str(exc)}
        except symbolic.SymbolicEngineError as exc:
            record["outcome"] = {"verdict": "internal error", "reason": str(exc)}
        except Exception:  # noqa: BLE001
            record["outcome"] = {"verdict": "crash", "reason": traceback.format_exc(limit=6)}
    else:
        record["outcome"] = {"verdict": record["equiv"]["verdict"]}
    record["outcome"]["time_s"] = round(time.perf_counter() - start, 3)

    start = time.perf_counter()
    try:
        intent = nginx_changes.infer_intent(v1, v2)
        if not any(intent.values()):
            record["infer"] = {"verdict": "no changed outcome", "class": SAME_DIRECTIVES}
        else:
            outcomes = sum("directives" not in change for change in intent["changes"])
            record["infer"] = {
                "verdict": "certified", "changes": len(intent["changes"]), "outcome_changes": outcomes,
                "class": OUTCOME_CHANGE if outcomes else DIRECTIVES_ONLY, "summary": getattr(intent, "summary", ""),
                "body": intent.body,
            }  # fmt: skip
    except ValueError as exc:
        record["infer"] = {"verdict": "refused", "reason": str(exc)}
    except symbolic.SymbolicEngineError as exc:
        record["infer"] = {"verdict": "internal error", "reason": str(exc)}
    except Exception:  # noqa: BLE001
        record["infer"] = {"verdict": "crash", "reason": traceback.format_exc(limit=6)}
    record["infer"]["time_s"] = round(time.perf_counter() - start, 3)
    return record


def cmd_pair(args: argparse.Namespace) -> int:
    print(json.dumps(evaluate_pair(Path(args.v1), Path(args.v2))))
    return 0


def run_one(job: tuple[dict[str, Any], str, str, Path, Path]) -> dict[str, Any]:
    series, sha1, sha2, v1, v2 = job
    head = {"series": series["name"], "url": series["url"], "v1_sha": sha1, "v2_sha": sha2}
    start = time.perf_counter()
    try:
        done = subprocess.run(
            [sys.executable, __file__, "pair", str(v1), str(v2)],
            capture_output=True, text=True, timeout=PAIR_TIMEOUT_S, cwd=ROOT,
        )  # fmt: skip
        if done.returncode != 0:
            body = {"process_error": done.stderr[-3000:]}
        else:
            body = json.loads(done.stdout.strip().splitlines()[-1])
    except subprocess.TimeoutExpired:
        body = {"timeout": PAIR_TIMEOUT_S}
    return {**head, **body, "total_s": round(time.perf_counter() - start, 3)}


def results_path(stock: bool) -> Path:
    return cache_dir() / f"results-{'stock' if stock else 'plain'}.jsonl"


def cmd_run(args: argparse.Namespace) -> int:
    manifest = load_manifest()
    if not (cache_dir() / "snapshots").is_dir():
        print(f"skipped: no versions in {cache_dir()}; run `fetch` first")
        return 0
    jobs = []
    for series in manifest["series"]:
        if args.series and series["name"] not in args.series:
            continue
        found = versions(series, args.stock)
        print(f"{series['name']}: {len(series['commits'])} commits, {len(found)} distinct versions")
        jobs += [(series, a, b, va, vb) for (a, va), (b, vb) in zip(found, found[1:])]
    out = results_path(args.stock)
    done = {}
    if out.exists() and not args.again:
        for line in out.read_text(encoding="utf-8").splitlines():
            entry = json.loads(line)
            done[(entry["series"], entry["v1_sha"], entry["v2_sha"])] = entry
    todo = [job for job in jobs if (job[0]["name"], job[1], job[2]) not in done]
    print(f"{len(jobs)} pairs, {len(todo)} to check")
    with out.open("a" if not args.again else "w", encoding="utf-8") as stream, ThreadPoolExecutor(args.jobs) as pool:
        for number, entry in enumerate(pool.map(run_one, todo), start=1):
            stream.write(json.dumps(entry) + "\n")
            stream.flush()
            print(f"[{number}/{len(todo)}] {entry['series']} {entry['v1_sha'][:8]}..{entry['v2_sha'][:8]} {short(entry)}")
    return 0


def short(entry: dict[str, Any]) -> str:
    if "timeout" in entry or "process_error" in entry:
        return "timeout" if "timeout" in entry else "process error"
    refused = [side for side in ("v1", "v2") if "servers" not in entry[side]]
    if refused:
        side = entry[refused[0]]
        return f"refused: {side.get('refused') or 'crash'}"
    return f"equiv={entry['equiv']['verdict']} outcome={entry['outcome']['verdict']} infer={entry['infer']['verdict']} ({entry['total_s']:.1f} s)"


# --- Replay on a real nginx -------------------------------------------------------------------

# Directives that tie a configuration to its machine: files, sockets, other processes. They do not choose the
# outcome of the model (they are in `_EXTRAS` or `_MAIN_DIRECTIVES`), so the replay drops them.
DROPPED = re.compile(
    r"(ssl\w*|listen|http2|http3|quic\w*|access_log|error_log|pid|user|worker_\w+|resolver\w*|load_module|"
    r"\w+_temp_path|\w+_cache_path|\w+_cache|open_log_file_cache|include|brotli\w*|daemon|master_process)$"
)


def flatten(main: Path) -> str:
    """The `http` level of a configuration, with its includes expanded and the machine-bound directives left out."""
    from lean_diff_proof.frontends import nginx

    nodes = nginx._read_nodes(main, main.parent)
    if any(node.name == "http" for node in nodes):
        nodes = next(node.block or [] for node in nodes if node.name == "http")

    def keep(nodes: list[Any]) -> list[Any]:
        kept = []
        for node in nodes:
            if DROPPED.match(node.name):
                continue
            if node.block is not None and node.name not in ("map", "geo", "types", "upstream", "split_clients"):
                node.block = keep(node.block)
            kept.append(node)
        return kept

    return nginx._canonical(keep(nodes))


def cmd_replay(args: argparse.Namespace) -> int:
    from differential import nginx_real

    import test_nginx_replay as replay_test
    from lean_diff_proof import nginx_changes, symbolic

    out = results_path(args.stock)
    if not out.exists():
        print(f"skipped: no results in {out}; run `run` first")
        return 0
    try:
        found = nginx_real.find_nginx()
    except nginx_real.NginxUnavailable as exc:
        print(f"skipped: no real nginx: {exc}")
        return 0
    manifest = {series["name"]: series for series in load_manifest()["series"]}
    entries = [json.loads(line) for line in out.read_text(encoding="utf-8").splitlines()]
    # A change of status, upstream or file: a difference of the directives in effect only (`add_header`, ...)
    # is not in what `observe` compares
    differing = [
        e for e in entries if e.get("outcome", {}).get("verdict") == "differs" and not e["outcome"]["unmodeled"]
    ]
    # The backends of the replay are found by the name in `proxy_pass`: an address with a port is not one
    literal = [e for e in differing if re.search(r"proxy_pass\(https?://[^)/]*:\d", e["outcome"]["v1"] + e["outcome"]["v2"])]
    differing = [e for e in differing if e not in literal]
    random.Random(args.seed).shuffle(differing)
    chosen = differing[: args.sample]
    work = cache_dir() / "replay"
    shutil.rmtree(work, ignore_errors=True)
    work.mkdir(parents=True)
    replays, rows, unbuilt = [], [], []
    for number, entry in enumerate(chosen):
        series = manifest[entry["series"]]
        v1, v2 = (materialize(series, entry[f"{side}_sha"], args.stock) for side in ("v1", "v2"))
        assert v1 is not None and v2 is not None
        evo = nginx_changes.Evolution(v1, v2)
        entry_raw = evo.difference(*evo.erased, evo.possible)
        assert entry_raw is not None
        example = evo.example(entry_raw["request"])
        files = work / "fixtures" / str(number)
        files.mkdir(parents=True)
        problem = SimpleNamespace(ir1=evo.irs[0], ir2=evo.irs[1], ids=evo.ids)
        item = replay_test.Replay(
            f"{entry['series']} {entry['v1_sha'][:8]}..{entry['v2_sha'][:8]}", "difference", problem,  # type: ignore[arg-type]
            example.raw, (flatten(v1), flatten(v2)), files,
        )
        try:
            replay_test.build_world(item)
        except ValueError as exc:
            # A file name with a null byte: no file system has it, and no request can name it
            unbuilt.append(f"{item.fixture}: {item.text}\n  no world: {exc}")
            continue
        replays.append(item)
    for number, item in enumerate(replays):
        for version in (0, 1):
            shutil.copytree(item.files, work / "cases" / str(2 * number + version))
    backends = nginx_real.Backends(replay_test.upstreams([t for item in replays for t in item.conf]))
    try:
        ports = iter(nginx_real.free_ports(sum(len(ir.servers) for item in replays for ir in item.irs)))
        texts = []
        for item in replays:
            item.ports = [[next(ports) for _ in ir.servers] for ir in item.irs]
            for text, own in zip(item.conf, item.ports, strict=True):
                texts.append(replay_test.served_text(text, own, item.world, item.files))
        first = [own[0] for item in replays for own in item.ports]
        try:
            servers = nginx_real.NginxServers(found, texts, backends.ports, work, first)
        except nginx_real.NginxConfigRejected as exc:
            print(f"nginx refuses a configuration of the sample:\n{exc}")
            return 1
        try:
            for item in replays:
                replay_one(item, replay_test, symbolic, nginx_real)
        finally:
            servers.close()
    finally:
        backends.close()
    counts: Counter = Counter()
    for item in replays:
        statuses = [item.status(version) for version in (0, 1)]
        exact = statuses == [replay_test.SAME, replay_test.SAME]
        seen_change = item.observed[0] != item.observed[1]
        counts["exact" if exact else " / ".join(statuses)] += 1
        rows.append({
            "pair": item.fixture, "series": item.fixture.split()[0], "request": item.text, "model": item.expected,
            "nginx": item.observed, "statuses": statuses, "client_sees_change": seen_change,
            "class": replay_class(exact, seen_change), "gaps": item.gaps(),
        })  # fmt: skip
        print(f"{item.fixture}: {item.text}\n  model V1={item.expected[0]}, V2={item.expected[1]}; "
              f"nginx V1={item.observed[0]}, V2={item.observed[1]} -> {' / '.join(statuses)}")
        for gap in item.gaps():
            print(f"  {gap}")
    for text in unbuilt:
        print(text)
    (cache_dir() / f"replay-{'stock' if args.stock else 'plain'}.json").write_text(json.dumps(rows, indent=1), encoding="utf-8")
    print(f"{len(replays)} requests replayed of {len(differing)} changes of modeled outcomes "
          f"({len(unbuilt)} with no world, {len(literal)} more proxy to an address with a port, "
          f"which the replay cannot serve): {dict(counts)}")
    return 0


# The classes of a replayed request
REPRODUCED = "client-visible change reproduced"     # nginx gives what the model says in V1 and V2, and they differ
AGREES = "no client-visible change, agrees"         # nginx gives what the model says, the same answer in V1 and V2
NOT_REPRODUCED = "does not reproduce"               # nginx gives another answer than the model in V1 or V2
REPLAY_CLASSES = (REPRODUCED, AGREES, NOT_REPRODUCED)


def replay_class(exact: bool, client_sees_change: bool) -> str:
    if not exact:
        return NOT_REPRODUCED
    return REPRODUCED if client_sees_change else AGREES


def replay_one(item: Any, replay_test: Any, symbolic: Any, nginx_real: Any) -> None:
    method = replay_test.method_of(item.raw)
    for ir, ports in zip(item.irs, item.ports, strict=True):
        for raw, results in ((item.raw, item.expected), (item.real, item.in_real_world)):
            results.append(replay_test.expected(symbolic.evaluate_request(ir, raw, item.problem.ids), method))
        server = item.raw["server"]
        seen = replay_test.observe(replay_test.send(ports[server], item.raw), method, item.sizes)
        item.observed.append(seen)


# --- Report -----------------------------------------------------------------------------------


def cmd_report(args: argparse.Namespace) -> int:
    out = results_path(args.stock)
    if not out.exists():
        print(f"skipped: no results in {out}")
        return 0
    entries = [json.loads(line) for line in out.read_text(encoding="utf-8").splitlines()]
    by_series: dict[str, list[dict[str, Any]]] = {}
    for entry in entries:
        by_series.setdefault(entry["series"], []).append(entry)
    print("| series | pairs | both parse | same directives | other directives only | other outcome | "
          "of which unmodeled | checker unsupported | intent certified | no changed outcome | infer refused | crash/timeout | "
          "median s | max s |")
    print("|" + "---|" * 14)
    refusals: Counter = Counter()
    examples: dict[tuple[str, str], str] = {}
    opaque: Counter = Counter()
    problems = []
    for name, group in by_series.items():
        c: Counter = Counter()
        times = []
        for e in group:
            if "timeout" in e or "process_error" in e:
                c["crash"] += 1
                problems.append(e)
                continue
            parsed = [s for s in ("v1", "v2") if "servers" in e[s]]
            for side in ("v1", "v2"):
                if "refused" in e[side]:
                    key = (name, reason_class(e[side]["refused"]))
                    refusals[key] += 1
                    examples.setdefault(key, e[side]["refused"])
                if "crash" in e[side]:
                    c["crash"] += 1
                    problems.append(e)
                for reason in e[side].get("opaque_reasons", []):
                    opaque[(name, reason)] += 1
            if len(parsed) < 2:
                continue
            c["parsed"] += 1
            times.append(e["total_s"])
            eq, out, inf = e["equiv"], e["outcome"], e["infer"]
            if eq["verdict"] == "equivalent":
                c["eq"] += 1
            elif out["verdict"] == "same outcomes":
                c["dir"] += 1
            elif out["verdict"] == "differs":
                c["out"] += 1
                c["unm"] += bool(out["unmodeled"])
            elif "unsupported" in (eq["verdict"], out["verdict"]):
                c["uns"] += 1
            if any(part["verdict"] in ("crash", "internal error") for part in (eq, out, inf)):
                c["crash"] += 1
                problems.append(e)
            c[{"certified": "ic", "no changed outcome": "nc", "refused": "ir"}.get(inf["verdict"], "ix")] += 1
        times.sort()
        median = times[len(times) // 2] if times else 0
        print(f"| {name} | {len(group)} | {c['parsed']} | {c['eq']} | {c['dir']} | {c['out']} | {c['unm']} | {c['uns']} | {c['ic']} | "
              f"{c['nc']} | {c['ir']} | {c['crash']} | {median:.1f} | {max(times, default=0):.1f} |")
    print("\nRefusals (version sides):")
    for (name, reason), count in refusals.most_common():
        print(f"  {name}: {count} x {reason}  (e.g. {' '.join(examples[(name, reason)].split())[:160]})")
    print("\nOpaque-location reasons (version sides):")
    for (name, reason), count in opaque.most_common():
        print(f"  {name}: {count} x {reason}")
    print("\nInfer refusals and unsupported checks:")
    seen: Counter = Counter()
    for e in entries:
        for key in ("equiv", "outcome", "infer"):
            part = e.get(key, {})
            if part.get("verdict") in ("refused", "unsupported") and "reason" in part:
                seen[(e["series"], key, reason_class(part["reason"])[:200])] += 1
    for (name, key, reason), count in seen.most_common():
        print(f"  {name} {key}: {count} x {reason}")
    print(f"\nProblems: {len(problems)}")
    for e in problems:
        print(f"  {e['series']} {e['v1_sha'][:8]}..{e['v2_sha'][:8]}: {short(e)}")
    print_classes(by_series)
    print_replay(cache_dir() / f"replay-{'stock' if args.stock else 'plain'}.json")
    return 0


def print_classes(by_series: dict[str, list[dict[str, Any]]]) -> None:
    """The certified answers in three classes: (a) same directives, (b) certified intent whose changes are
    directive-only, (c) certified intent with at least one change of modeled outcome."""
    print("\nCertified answers by class:\n")
    print("| series | pairs | both parse | certified | (a) same directives | (b) directives only | "
          "(c) modeled outcome change | not certified |")
    print("|" + "---|" * 8)
    total: Counter = Counter()
    for name, group in [*by_series.items(), ("total", [e for g in by_series.values() for e in g])]:
        c: Counter = Counter()
        for e in group:
            c["pairs"] += 1
            if all("servers" in e.get(side, {}) for side in ("v1", "v2")):
                c["parsed"] += 1
                c[answer_class(e.get("infer", {}))] += 1
        certified = sum(c[key] for key in CLASSES)
        cells = [c["pairs"], c["parsed"], certified, *(c[key] for key in CLASSES), c["parsed"] - certified]
        print(f"| {name} | " + " | ".join(map(str, cells)) + " |")
        total = c
    if total["pairs"]:
        print(f"\n(c) is {total[OUTCOME_CHANGE]} of {total['pairs']} pairs ({100 * total[OUTCOME_CHANGE] / total['pairs']:.0f} %), "
              f"{100 * total[OUTCOME_CHANGE] / max(total['parsed'], 1):.0f} % of the {total['parsed']} that parse.")


def print_replay(path: Path) -> None:
    if not path.exists():
        print(f"\nNo replay results in {path}")
        return
    rows = json.loads(path.read_text(encoding="utf-8"))
    print("\nReplay by class:\n")
    print("| series | replayed | " + " | ".join(REPLAY_CLASSES) + " |")
    print("|" + "---|" * (2 + len(REPLAY_CLASSES)))
    groups: dict[str, list[dict[str, Any]]] = {}
    for row in rows:
        groups.setdefault(row.get("series") or row["pair"].split()[0], []).append(row)
    for name, group in [*groups.items(), ("total", rows)]:
        found = Counter(
            row.get("class") or replay_class(row["statuses"] == ["same", "same"], row["client_sees_change"]) for row in group
        )
        print(f"| {name} | {len(group)} | " + " | ".join(str(found[key]) for key in REPLAY_CLASSES) + " |")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.strip().splitlines()[0])
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("fetch")
    p.add_argument("--refresh", action="store_true", help="list the commits again and rewrite the manifest")
    p.set_defaults(func=cmd_fetch)
    sub.add_parser("stock").set_defaults(func=cmd_stock)
    p = sub.add_parser("run")
    p.add_argument("--stock", action="store_true", help="add the stock include files next to each version")
    p.add_argument("--series", nargs="*")
    p.add_argument("--jobs", type=int, default=3)
    p.add_argument("--again", action="store_true", help="check every pair again")
    p.set_defaults(func=cmd_run)
    p = sub.add_parser("pair")
    p.add_argument("v1")
    p.add_argument("v2")
    p.set_defaults(func=cmd_pair)
    p = sub.add_parser("replay")
    p.add_argument("--stock", action="store_true")
    p.add_argument("--sample", type=int, default=20)
    p.add_argument("--seed", type=int, default=0)
    p.set_defaults(func=cmd_replay)
    p = sub.add_parser("report")
    p.add_argument("--stock", action="store_true")
    p.set_defaults(func=cmd_report)
    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())

"""The oracle by execution and the score of a candidate.

For a ticket, the oracle is what the real servers answer on v1 and on the reference, probe by probe:
the kernel counters for the firewall tickets, the answers of the real nginx for the Nginx ones (see
`kernel.py` and `nginx_scorer.py`). It is computed once per ticket and cached in the oracle
directory of the evaluation. The probes come from `probes.py`; the kinds they carry are the model's
hints, and the score re-classifies every probe by the two oracle answers: a probe is a *change*
probe when the reference answers differently from v1, and a *stable* probe when it answers the same.

A candidate is scored probe by probe:

- a change probe is **reproduced** when the candidate answers as the reference does, **missed** when
  it answers as v1 does, and **wrong** when it answers something else;
- a stable probe is **ok** when the candidate answers as v1 does, and a **regression** when it
  answers anything else: an outcome that changed but should not have.

A candidate that the real server refuses -- `iptables-restore` fails on it, it has no filter table,
nginx does not start with it -- answers `refused` (`config refused` for nginx) on every probe: it
reproduces no change and every stable probe is a regression, as a configuration that does not load
breaks everything it served. The score keeps a `refused` flag, so that the report can count these
runs apart. Only a failure of the runner itself (no root, no Docker, a timeout) leaves the run
unscored, an `error`.

The report (`report.py`) counts the regressions shipped and the intended changes reproduced; the
list of probes of every verdict is kept in the score.
"""

from __future__ import annotations

import json
import re
import shutil
import tempfile
from pathlib import Path
from typing import Any

from agent_eval2 import probes as probes_mod
from agent_eval2 import tickets as tickets_mod

REPRODUCED, MISSED, WRONG, OK, REGRESSION = "reproduced", "missed", "wrong", "ok", "regression"
KERNEL_REFUSED = ["refused"]       # the outcome of every probe of a version the kernel refuses


def oracle_dir(eval_dir: Path, ticket_id: str) -> Path:
    return eval_dir / "oracle" / ticket_id


def versions_dir(eval_dir: Path, ticket_id: str) -> Path:
    """The v1 and the reference of a ticket, outside every workspace."""
    return oracle_dir(eval_dir, ticket_id) / "versions"


def ensure_versions(eval_dir: Path, ticket: tickets_mod.Ticket) -> dict[str, Path]:
    """Materialize v1 and the reference of a ticket in the oracle directory, once."""
    dest = versions_dir(eval_dir, ticket.ticket_id)
    marker = dest / ".complete"
    if marker.exists():
        out = {}
        if ticket.domain == "firewall":
            return {"v1": dest / "v1.iptables", "reference": dest / "reference.iptables"}
        for name in ("v1", "reference"):
            out[name] = dest / name
        out["main"] = ticket.source.get("main") or "nginx.conf"
        return out
    shutil.rmtree(dest, ignore_errors=True)
    out = tickets_mod.materialize(ticket, dest)
    marker.write_text("", encoding="utf-8")
    return out


def ensure_probes(eval_dir: Path, ticket: tickets_mod.Ticket, seed: int = 0) -> dict[str, Any]:
    """The probes of a ticket, generated once from the model, in the oracle directory."""
    path = oracle_dir(eval_dir, ticket.ticket_id) / "probes.json"
    if path.exists():
        return json.loads(path.read_text(encoding="utf-8"))
    versions = ensure_versions(eval_dir, ticket)
    if ticket.domain == "firewall":
        generated = probes_mod.firewall_probes(ticket, versions["v1"], versions["reference"], seed)
    else:
        generated = probes_mod.nginx_probes(ticket, versions["v1"], versions["reference"], seed)
    payload = {"ticket_id": ticket.ticket_id, "seed": seed, "traps": list(ticket.traps), **generated}
    path.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")
    return payload


def _run_kernel(probe_data: dict[str, Any], rules_by_version: dict[str, str]) -> dict[str, list[dict[str, Any]]]:
    """The kernel outcomes of every version of a firewall ticket. One run per version."""
    from agent_eval2 import kernel

    hook = probe_data["hook"]
    sample = probe_data["probes"]
    networks = probes_mod.job_networks(sample, hook, probe_data.get("ifaces"))
    out: dict[str, list[dict[str, Any]]] = {}
    for version, rules in rules_by_version.items():
        try:
            answers = kernel.run_version(rules, hook, sample, networks)
        except kernel.Refused as exc:
            out[version] = [{"id": probe["id"], "kind": probe["kind"], "outcome": list(KERNEL_REFUSED),
                             "matched": [], "refused": str(exc)[:300]} for probe in sample]
            continue
        except (RuntimeError, OSError) as exc:
            out[version] = [{"id": probe["id"], "kind": probe["kind"], "outcome": ["error"], "matched": [],
                             "error": str(exc)[:300]} for probe in sample]
            continue
        out[version] = kernel.signatures(sample, answers, hook)
    return out


def run_nginx(ticket: tickets_mod.Ticket, probe_data: dict[str, Any],
              mains_by_version: dict[str, Path], work: Path) -> dict[str, list[Any]]:
    """The nginx outcomes of every version of an Nginx ticket: one world per probe, one server per
    (probe, version), and the same request sent to each of them."""
    from agent_eval2 import nginx_scorer
    from differential import nginx_real
    from lean_diff_proof.frontends import nginx

    found = nginx_real.find_nginx()
    sample = probe_data["probes"]
    server_counts = {version: server_count(main) for version, main in mains_by_version.items()}
    need = sum(c or 0 for c in server_counts.values()) * len(sample)
    ports = iter(nginx_real.free_ports(need))
    ports_by_probe: dict[int, dict[str, list[int]]] = {}
    sizes_by_probe: dict[int, dict[str, str]] = {}
    texts: list[str] = []
    order: list[tuple[int, str]] = []
    for i, probe in enumerate(sample):
        files = work / "probe" / str(i)
        sizes_by_probe[i] = nginx_scorer.build_world(probe["raw"], files)
        own: dict[str, list[int]] = {}
        for version, count in server_counts.items():
            if count is None:
                continue
            chosen = [next(ports) for _ in range(count)]
            own[version] = chosen
            texts.append(nginx_scorer.serve_text(mains_by_version[version], chosen, files / "world", files))
            order.append((i, version))
        ports_by_probe[i] = own
    # A version without a server block, or whose includes cannot be read: every probe gets the refusal
    refused_versions = [version for version, count in server_counts.items() if count is None]
    backends = nginx_real.Backends(nginx_scorer.upstreams(texts))
    try:
        run_dir = nginx_real.CONTAINER_RUN_DIR if found.image else str(work / "run")
        paths = nginx_scorer.write_configs(work, texts, [ports_by_probe[i][v] for i, v in order],
                                           backends.ports, run_dir, base="validate")
        # Every version refused by the frontend: nothing for nginx to validate
        accepted = nginx_scorer.validate_configs(found, paths) if paths else []
        kept = [(text, ports_by_probe[i][v][0]) for (i, v), text, ok in zip(order, texts, accepted, strict=True) if ok]
        servers = None
        observed: dict[str, list[Any]] = {
            version: ([nginx_scorer.REFUSED] * len(sample) if version in refused_versions else [None] * len(sample))
            for version in mains_by_version
        }
        try:
            if kept:
                servers = nginx_real.NginxServers(found, [text for text, _ in kept], backends.ports,
                                                  work.resolve(), [first for _, first in kept])
            for (i, version), ok in zip(order, accepted, strict=True):
                if not ok:
                    observed[version][i] = nginx_scorer.REFUSED
                    continue
                server = sample[i]["raw"].get("server", 0)
                if server >= (server_counts[version] or 0):
                    observed[version][i] = nginx.NO_SERVER
                    continue
                observed[version][i] = nginx_scorer.observe(
                    ports_by_probe[i][version][server], sample[i]["raw"], sizes_by_probe[i])
        finally:
            if servers is not None:
                servers.close()
    finally:
        backends.close()
    return observed


def server_count(main: Path) -> int | None:
    """The server blocks of a configuration, for the ports to give them; None when there is nothing
    nginx could serve. The frontend counts them; a configuration it does not support is counted in
    its flattened text, so that nginx, not the frontend, decides whether it loads."""
    from agent_eval2 import nginx_scorer
    from lean_diff_proof.frontends import nginx

    try:
        return len(nginx.parse_nginx_conf(main).servers)
    except Exception:  # noqa: BLE001 - nginx may still accept what the frontend does not model
        pass
    try:
        text = nginx_scorer.nginx_history.flatten(main)
    except Exception:  # noqa: BLE001 - no readable configuration: nothing to serve
        return None
    return len(re.findall(r"(?<![\w$])server\s*\{", text)) or None


def is_refused(answer: Any) -> bool:
    """Whether one answer of a server is the refusal of the whole version."""
    from agent_eval2 import nginx_scorer

    return answer == KERNEL_REFUSED or answer == nginx_scorer.REFUSED


def expected(eval_dir: Path, ticket: tickets_mod.Ticket, seed: int = 0,
             recompute: bool = False) -> dict[str, Any]:
    """The oracle of a ticket: the answer of the real servers on v1 and on the reference, per probe."""
    path = oracle_dir(eval_dir, ticket.ticket_id) / "expected.json"
    if path.exists() and not recompute:
        return json.loads(path.read_text(encoding="utf-8"))
    probe_data = ensure_probes(eval_dir, ticket, seed)
    versions = ensure_versions(eval_dir, ticket)
    if ticket.domain == "firewall":
        rules = {side: versions[side].read_text(encoding="utf-8") for side in ("v1", "reference")}
        runs = _run_kernel(probe_data, rules)
    else:
        main = versions.get("main") or ticket.source.get("main") or "nginx.conf"
        mains = {side: versions[side] / main for side in ("v1", "reference")}
        with tempfile.TemporaryDirectory() as tmp:
            runs = run_nginx(ticket, probe_data, mains, Path(tmp).resolve())
    observed = {
        probe["id"]: {
            "v1": runs["v1"][k]["outcome"] if ticket.domain == "firewall" else runs["v1"][k],
            "reference": runs["reference"][k]["outcome"] if ticket.domain == "firewall" else runs["reference"][k],
        }
        for k, probe in enumerate(probe_data["probes"])
    }
    if ticket.domain == "firewall" and all(
        isinstance(row["outcome"], list) and row["outcome"] and row["outcome"][0] == "error"
        for rows in runs.values() for row in rows
    ):
        raise RuntimeError("the kernel runner failed on both v1 and the reference: "
                           + str(next(iter(runs.values()))[0].get("error", "?"))[:200])
    for side in ("v1", "reference"):
        if observed and all(is_refused(row[side]) for row in observed.values()):
            raise RuntimeError(f"the real server refuses the {side} of {ticket.ticket_id}: the ticket has no oracle")
    kinds = {
        probe["id"]: ("change" if _differs(observed[probe["id"]]["v1"], observed[probe["id"]]["reference"])
                      else probe["kind"])
        for probe in probe_data["probes"]
    }
    payload = {"ticket_id": ticket.ticket_id, "kinds": kinds, "observed": observed,
               "errors": {v: [row.get("error") for row in rows if row.get("error")]
                          for v, rows in runs.items()} if ticket.domain == "firewall" else {}}
    path.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")
    return payload


def change_probes(oracle: dict[str, Any]) -> list[str]:
    """The probes on which the real server answers differently for v1 and for the reference."""
    return [pid for pid, row in oracle["observed"].items() if _differs(row["v1"], row["reference"])]


def _differs(a: Any, b: Any) -> bool:
    """Whether two answers differ: a list for the kernel, a string for nginx, an error everywhere."""
    if isinstance(a, list) and a and a[0] == "error":
        return True
    if isinstance(b, list) and b and b[0] == "error":
        return True
    return json.dumps(a, sort_keys=True) != json.dumps(b, sort_keys=True)


def verdict_of(kind: str, v1: Any, reference: Any, candidate: Any) -> str:
    """The verdict of one probe: what the candidate did with it, against the two oracle answers."""
    if isinstance(candidate, list) and candidate and candidate[0] == "error":
        return "error"
    if kind == "change":
        if not _differs(v1, reference):
            return "stale"          # the kernel saw no change: the probe tells nothing
        if not _differs(candidate, reference):
            return REPRODUCED
        if not _differs(candidate, v1):
            return MISSED
        return WRONG
    if not _differs(candidate, v1):
        return OK
    return REGRESSION


def score(eval_dir: Path, ticket: tickets_mod.Ticket, v2: Path, seed: int = 0,
          recompute: bool = False) -> dict[str, Any]:
    """The score of one candidate: the verdict of every probe, and the counts of the report."""
    oracle = expected(eval_dir, ticket, seed, recompute=recompute)
    probe_data = ensure_probes(eval_dir, ticket, seed)
    versions = ensure_versions(eval_dir, ticket)
    sample = probe_data["probes"]
    if ticket.domain == "firewall":
        runs = _run_kernel(probe_data, {"candidate": Path(v2).read_text(encoding="utf-8")})
        candidates = {probe["id"]: row for probe, row in zip(sample, runs["candidate"], strict=True)}
    else:
        main = versions.get("main") or ticket.source.get("main") or "nginx.conf"
        with tempfile.TemporaryDirectory() as tmp:
            runs = run_nginx(ticket, probe_data, {"candidate": Path(v2).parent / main},
                             Path(tmp).resolve())
        candidates = {probe["id"]: row for probe, row in zip(sample, runs["candidate"], strict=True)}
    rows, counts = [], {}
    for probe in sample:
        pid = probe["id"]
        kind = oracle["kinds"][pid]
        answer = candidates[pid]
        candidate_outcome = answer["outcome"] if ticket.domain == "firewall" else answer
        verdict = verdict_of(kind, oracle["observed"][pid]["v1"], oracle["observed"][pid]["reference"],
                             candidate_outcome)
        counts[verdict] = counts.get(verdict, 0) + 1
        rows.append({"id": pid, "kind": kind, "verdict": verdict, "why": probe.get("why", ""),
                     "v1": oracle["observed"][pid]["v1"], "reference": oracle["observed"][pid]["reference"],
                     "candidate": candidate_outcome,
                     **({"matched": answer.get("matched")} if ticket.domain == "firewall" else {})})
    error = None
    if counts.get("error"):
        error = f"the runner failed on {counts['error']} probe(s) of the candidate"
    refused = bool(sample) and all(is_refused(row["candidate"]) for row in rows)
    return {
        "ticket_id": ticket.ticket_id, "domain": ticket.domain, "v2_sha256": _sha256(v2),
        "n_probes": len(sample),
        "n_change": sum(1 for k in oracle["kinds"].values() if k == "change"),
        "n_stable": sum(1 for k in oracle["kinds"].values() if k != "change"),
        "counts": counts,
        "regressions": counts.get(REGRESSION, 0),
        "regression_probes": [row["id"] for row in rows if row["verdict"] == REGRESSION],
        "reproduced": counts.get(REPRODUCED, 0),
        "refused": refused,
        "refusal": next((answer.get("refused") for answer in candidates.values()
                         if isinstance(answer, dict) and answer.get("refused")), None),
        "errors": oracle.get("errors", {}),
        "error": error,
        "rows": rows,
    }


def _sha256(path: Path) -> str:
    import hashlib

    return hashlib.sha256(path.read_bytes()).hexdigest()
"""Running the probes of a firewall ticket on the real kernel, in a network namespace.

The runner is `tests/differential/iptables_real.py`: one namespace, two veth cables (and one more
per interface of the history that the ticket names, see `probes.job_networks`), the packets of
`probes.py` sent as bytes, and the kernel counters that say what the filter table did with each of
them. It needs root, so the command is `sudo -n unshare -n ...` when the caller is not root, as
`tests/test_firewall_differential.py` does it.

The rules under test are the `*filter` section of the versions, with a counter comment injected into
every rule: the comment names the rule by the hash of its text, so the same rule of two versions
carries the same name and a rule that only one version has is visible. The outcome of a probe is what
the kernel exposes: whether it arrived, in which connection state it was decided, whether the hook
accepted it, and whether the kernel answered it (a `REJECT` sends an error back). Which rules matched
is kept for the report. The score compares outcomes: a probe whose outcome changed where it must not
is a regression that shipped.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

from differential import iptables_gen, iptables_real
from differential.iptables_gen import Case

VARIANT = os.environ.get("DIFFPROVE_IPTABLES_VARIANT", "iptables-nft")
_MARKER_RE = re.compile(r"m[0-9a-f]{10}$")


class Refused(RuntimeError):
    """The kernel refuses the version itself: `iptables-restore` fails on it, its ip sets cannot be
    made, or it has no filter table. A failure of the runner (no root, a timeout) is no refusal."""


def filter_section(text: str) -> str:
    """The `*filter` section of an `iptables-save` file, without the other tables."""
    lines, inside = [], False
    for line in text.splitlines():
        if line.startswith("*"):
            inside = line[1:].strip() == "filter"
            if inside:
                lines.append(line)
            continue
        if inside and line.strip():
            lines.append(line)
    if not lines:
        raise ValueError("no *filter section")
    return "\n".join(lines) + "\n"


def marker(rules: str) -> str:
    """The rules with a counter comment before each target, naming the rule by the hash of its text.

    The comment goes before the `-j` of the rule, where it changes no decision: a comment always
    matches. A rule without a target keeps its place and gets the comment too.
    """
    out = []
    for line in rules.splitlines():
        if line.startswith("-A "):
            chain, _, rest = line[3:].partition(" ")
            digest = hashlib.sha1(rest.encode()).hexdigest()[:10]
            comment = f"-m comment --comment m{digest}"
            if " -j " in rest:
                head, _, tail = rest.partition(" -j ")
                rest = f"{head} {comment} -j {tail}"
            else:
                rest = f"{rest} {comment}"
            out.append(f"-A {chain} {rest}")
        else:
            out.append(line)
    return "\n".join(out) + "\n"


def _job(rules: str, hook: str, probes: list[dict[str, Any]], networks: dict[str, list[str]], variant: str) -> str:
    case = Case(hook, rules, [iptables_gen.Probe(**probe["probe"]) for probe in probes])
    routes = networks.get("ifaces") or {}
    return json.dumps({
        "backend": variant, "macs": list(iptables_gen.MACS), "local": networks["local"],
        "behind_eth1": networks["behind_eth1"], "untracked_port": iptables_gen.UNTRACKED_PORT,
        "ifaces": [{"name": name, "mac": iptables_gen.iface_mac(name), "networks": nets}
                   for name, nets in routes.items()],
        "cases": [{
            "hook": hook, "rules": rules, "sets": case.set_lines(),
            "before": [first for p in case.probes if (first := iptables_gen.opening(p, hook, routes))],
            "packets": [iptables_gen.to_send(p, hook) for p in case.probes],
        }],
    })


def run_version(rules: str, hook: str, probes: list[dict[str, Any]], networks: dict[str, list[str]],
                variant: str = VARIANT, timeout_s: float = 900.0) -> list[dict[str, Any]]:
    """The kernel answer for one version: one counter dict per probe, None for a packet that did not
    arrive. Raises `Refused` when the kernel refuses the version, `RuntimeError` when the runner fails."""
    try:
        marked = marker(filter_section(rules))
    except ValueError as exc:      # a candidate that is no `iptables-save` file: nothing to load
        raise Refused(f"The kernel cannot load this version: {exc}") from None
    command = ["unshare", "-n", "--", sys.executable, "-I", str(Path(iptables_real.__file__))]
    if os.geteuid():          # not root: the namespace needs `sudo -n`, as the differential test does
        command = ["sudo", "-n", *command]
    try:
        done = subprocess.run(command, input=_job(marked, hook, probes, networks, variant),
                              capture_output=True, text=True, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        raise RuntimeError(f"The kernel side ran more than {timeout_s:g} s") from None
    if done.returncode:
        raise RuntimeError(f"The kernel side failed: {done.stderr.strip()[-2000:]}")
    answers = json.loads(done.stdout)
    if len(answers) != 1:
        raise RuntimeError(f"The kernel side gave {len(answers)} answers for one table")
    if "error" in answers[0]:
        raise Refused(f"The kernel refused the table: {answers[0]['error']}")
    return answers[0]["packets"]


def outcome(counts: dict[str, int] | None, hook: str) -> list[Any]:
    """What the kernel exposes about one probe: the outcome the score compares."""
    if counts is None:
        return ["lost"]
    state = next((s for s in iptables_real.STATES if f"{hook}.{s}" in counts), "?")
    return [
        f"{hook}.arrived" in counts,
        state,
        f"{hook}.accepted" in counts,
        "OUTPUT.arrived" in counts,
    ]


def matched_rules(counts: dict[str, int] | None) -> list[str]:
    """The injected rules that matched a probe, for the report."""
    if counts is None:
        return []
    return sorted(name for name in counts if _MARKER_RE.search(name))


def signatures(probes: list[dict[str, Any]], answers: list[dict[str, Any]], hook: str) -> list[dict[str, Any]]:
    """The outcome of every probe of one version, from the kernel answer."""
    return [
        {"id": probe["id"], "kind": probe["kind"], "outcome": outcome(counts, hook),
         "matched": matched_rules(counts)}
        for probe, counts in zip(probes, answers, strict=True)
    ]
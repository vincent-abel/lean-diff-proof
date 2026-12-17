"""The tickets of the experiment, mined from the real configuration histories of the repository.

A ticket is one pair of versions of a real configuration: `v1`, the request (the commit message of
the change, or a short neutral request written from the diff when the message is empty), and the real
`v2` as reference. Only pairs where the reference changes a modeled outcome are kept. Each ticket
carries the hidden traps its pair shows (stateful effects, guard chains, shadowing for the firewall;
regex precedence, `try_files`, `limit_except`, body size for Nginx); they guide probe generation and
never reach the agent.

Firewall tickets come from the `iptables-save` histories of the public firewall corpus
(`scripts/fetch_corpus.py`, gitignored): consecutive snapshots of one history, one ticket per pair
and per built-in chain whose decision changes, decided by `lean_diff_proof.firewall_changes.infer_intent`.
Nginx tickets come from the class (c) pairs of the real public Nginx histories (`tests/baselines/nginx_history.py`):
the cached results say which pairs change a modeled outcome, and the cached snapshots hold the files.

`mine` writes `tickets.json` next to this file. It holds the sources, the requests, the traps and
what probe generation needs; it holds no local path and no reference file, so it is committed.
"""

from __future__ import annotations

import difflib
import json
import re
import urllib.request
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable

from agent_eval2 import ROOT

HERE = Path(__file__).resolve().parent
TICKETS_FILE = HERE / "tickets.json"

# The `iptables-save` histories of the corpus, one entry per history: the directory, and the files
# in the order they were taken. Consecutive files form a pair. Mining skips the pairs whose files
# are missing, so a history may grow without breaking the other tickets.
FIREWALL_HISTORIES: dict[str, list[str]] = {
    "chair": [
        "configs_chair_for_Network_Architectures_and_Services/iptables-save-2015-05-13_10-53-20",
        "configs_chair_for_Network_Architectures_and_Services/iptables-save-2015-05-15_14-14-46",
        "configs_chair_for_Network_Architectures_and_Services/iptables-save-2015-05-15_14-35-03",
        "configs_chair_for_Network_Architectures_and_Services/iptables-save-2015-05-15_15-11-14",
        "configs_chair_for_Network_Architectures_and_Services/iptables-save-2015-05-15_15-23-41",
        "configs_chair_for_Network_Architectures_and_Services/iptables-save-2015-09-03_15-56-50",
        "configs_chair_for_Network_Architectures_and_Services/iptables-save-2016-03-16_13-53-28",
        "configs_chair_for_Network_Architectures_and_Services/iptables-save-2016-06-27_16-29-01",
    ],
    "medium-sized-company": [
        "configs_medium-sized-company/iptables-save.iptables_mainfw_30.01.2016",
        "configs_medium-sized-company/iptables-save.iptables_mainfw_31.01.2016",
    ],
    "psa-team-a": [
        "configs_psa/team_a/iptables-save.2016-01-27",
        "configs_psa/team_a/iptables-save.2016-03-02",
    ],
    "sqrl-shorewall": [
        "configs_sqrl_shorewall/2014_sep_iptables-saveakachan",
        "configs_sqrl_shorewall/2015_aug_iptables-save",
        "configs_sqrl_shorewall/2015_aug_iptables-save-spoofing-protection",
    ],
    "corny-docker": [
        "configs_corny_docker/iptables-save.topos4.1",
        "configs_corny_docker/iptables-save.topos4.1.established",
    ],
    "synology-ds414": [
        "configs_synology_diskstation_ds414/iptables-save_jun_2015",
        "configs_synology_diskstation_ds414/iptables-save_jun_2015_cleanup",
        "configs_synology_diskstation_ds414/iptables-save_jun_2015_legacyifacerules",
        "configs_synology_diskstation_ds414/iptables-save_jul_2016",
    ],
    "tails-os": [
        "configs_tails_os/2015-aug-tails-i386-1.4.1-iptables-save",
        "configs_tails_os/2015-aug-tails-i386-1.5-iptables-save",
    ],
}
CHAINS = ("INPUT", "FORWARD", "OUTPUT")

# The hidden traps of a firewall ticket, and the texts that show them in a filter table
FW_TRAPS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("stateful:recent", re.compile(r"-m recent")),
    ("stateful:limit", re.compile(r"-m (hash)?limit")),
    ("stateful:connmark", re.compile(r"CONNMARK|--(set|or|xor|and)-mark|--mark ")),
    ("stateful:ipset", re.compile(r"--match-set|-j SET ")),
    ("state-condition", re.compile(r"--(ct)?state ")),
)
# The hidden traps of an Nginx ticket, and the texts that show them in a configuration
NG_TRAPS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("regex-precedence", re.compile(r"\blocation\s+~")),
    ("try_files", re.compile(r"\btry_files\s")),
    ("limit_except", re.compile(r"\blimit_except\s")),
    ("body-size", re.compile(r"\bclient_max_body_size\s")),
    ("auth", re.compile(r"\bauth_basic\s|\bauth_request\s")),
    ("allow-deny", re.compile(r"\b(allow|deny|satisfy)\s")),
    ("rewrite", re.compile(r"\brewrite\s")),
    ("error_page", re.compile(r"\berror_page\s")),
)


@dataclass(frozen=True)
class Ticket:
    """One ticket of the experiment. `data` holds what its domain needs, see `mine_firewall` and `mine_nginx`."""

    ticket_id: str
    domain: str                      # "firewall" or "nginx"
    chain: str | None                # the built-in chain of a firewall ticket
    source: dict[str, Any]           # where the versions come from; no local path
    request: str                     # what the agent is asked to do
    traps: tuple[str, ...]           # the hidden traps of the pair, for probe generation only
    data: dict[str, Any] = field(default_factory=dict)

    @property
    def ext(self) -> str:
        return "iptables" if self.domain == "firewall" else "conf"

    def to_dict(self) -> dict[str, Any]:
        return {
            "ticket_id": self.ticket_id, "domain": self.domain, "chain": self.chain, "source": self.source,
            "request": self.request, "traps": list(self.traps), "data": self.data,
        }

    @classmethod
    def from_dict(cls, raw: dict[str, Any]) -> Ticket:
        return cls(
            ticket_id=raw["ticket_id"], domain=raw["domain"], chain=raw.get("chain"), source=raw["source"],
            request=raw["request"], traps=tuple(raw.get("traps", ())), data=raw.get("data", {}),
        )


def load_tickets(path: Path = TICKETS_FILE) -> list[Ticket]:
    """The tickets of a `tickets.json` file."""
    return [Ticket.from_dict(raw) for raw in json.loads(path.read_text(encoding="utf-8"))["tickets"]]


# The tickets whose change no probe shows on the real server, with the reason: a request or a packet
# that the runner can send answers the same on v1 and on the reference. `mine` leaves them out.
UNOBSERVABLE: dict[str, str] = {
    "ng_mastodon_514cd874": "a refactoring: the addresses of `proxy_pass` move into two `upstream` "
                            "blocks that name the same servers, so every request reaches the same "
                            "backend; only the name of the backend differs, which no client sees",
}


def drop_unobservable(tickets: list[Ticket], say: Callable[[str], None] = print) -> list[Ticket]:
    """The tickets without those of `UNOBSERVABLE`."""
    for ticket in tickets:
        if ticket.ticket_id in UNOBSERVABLE:
            say(f"dropped {ticket.ticket_id}: {UNOBSERVABLE[ticket.ticket_id]}")
    return [t for t in tickets if t.ticket_id not in UNOBSERVABLE]


def write_tickets(tickets: list[Ticket], path: Path = TICKETS_FILE) -> None:
    payload = {
        "_comment": "The tickets of benchmarks/agent_eval2, mined by cli.py mine. The references and the "
                    "probes are materialized from the sources at setup time; they are not here.",
        "tickets": [t.to_dict() for t in tickets],
    }
    path.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")


# --- Firewall ---------------------------------------------------------------------------------


def _short(text: str, limit: int = 48) -> str:
    text = re.sub(r"[^A-Za-z0-9._-]+", "-", text).strip("-")
    return text[:limit].rstrip("-.")


def describe_change(change: dict[str, Any]) -> str:
    """One line of a request from the data of an inferred change, e.g. `new tcp traffic to port 443 from
    10.0.0.0/8: DROP -> ACCEPT`."""
    def shown(value: Any) -> str:
        return ", ".join(str(v) for v in value) if isinstance(value, list) else str(value)

    fields = []
    if change.get("source_cidr"):
        fields.append(f"from source {shown(change['source_cidr'])}")
    if change.get("destination_cidr"):
        fields.append(f"to destination {shown(change['destination_cidr'])}")
    if change.get("proto"):
        fields.append(shown(change["proto"]))
    if change.get("dst_port"):
        fields.append(f"to destination port {shown(change['dst_port'])}")
    if change.get("in_interface"):
        fields.append(f"in on interface {change['in_interface']}")
    if change.get("out_interface"):
        fields.append(f"out on interface {change['out_interface']}")
    if change.get("source_mac"):
        fields.append(f"from MAC address {change['source_mac']}")
    state = change.get("state")
    if state:
        fields.append("connection state " + ", ".join(state))
    region = ", ".join(fields) or "all traffic"
    excepts = change.get("except") or []
    if excepts:
        parts = []
        for exc in excepts[:3]:
            parts.append(", ".join(f"{k} {shown(v)}" for k, v in exc.items()))
        excepted = f", except ({'; '.join(parts)}{'; ...' if len(excepts) > 3 else ''})"
    else:
        excepted = ""
    partial = " for some packets" if change.get("partial") else ""

    def decision(value: Any) -> str:
        if isinstance(value, list):
            return "the decision of v1 (" + " or ".join(str(v).upper() for v in value) + ")"
        return str(value).upper()

    return f"{region}: {decision(change.get('from', '?'))} -> {decision(change.get('to', '?'))}{partial}{excepted}"


def firewall_request(history: str, v1_name: str, v2_name: str, chain: str, changes: list[dict[str, Any]],
                     part: tuple[int, int] | None = None) -> str:
    """A short neutral request written from the diff of a firewall pair, or of one part of it: `part`
    is (k, n) when the ticket applies the k-th of the n independent changes of the real diff."""
    lines = [f"The firewall configuration of `{history}` changed between `{v1_name}` and `{v2_name}`."]
    if part:
        lines.append(f"This ticket is one of the {part[1]} independent changes of that diff (change {part[0] + 1}).")
    lines += [
        f"Edit `v2.iptables` (initially a copy of `v1.iptables`) so that the {chain} chain of the filter",
        "table implements the change:",
        "",
    ]
    lines += [f"- {describe_change(change)}" for change in changes]
    lines += [
        "",
        "Every other packet must keep the exact same decision as in `v1.iptables`: change no other rule,",
        "chain, table or policy, and keep the configuration loadable by `iptables-restore`.",
    ]
    return "\n".join(lines)


def firewall_traps(v1_text: str, v2_text: str, chain: str, changes: list[dict[str, Any]]) -> list[str]:
    """The hidden traps of a firewall pair: what the filter tables use, and what the changes depend on."""
    traps: list[str] = []
    text = f"{v1_text}\n{v2_text}"
    for name, pattern in FW_TRAPS:
        if pattern.search(text):
            traps.append(name)
    # A guard chain: a user chain the tested chain jumps to, whose last rule drops or rejects
    for jump in dict.fromkeys(re.findall(rf"-A {chain} .*-j (\S+)", text)):
        if jump in ("ACCEPT", "DROP", "REJECT", "LOG"):
            continue
        ends = [line for line in text.splitlines() if line.startswith(f"-A {jump} ")]
        if ends and re.search(r"-j (DROP|REJECT)", ends[-1]):
            traps.append(f"guard:{jump}")
    for change in changes:
        if change.get("state"):
            traps.append("state-condition")
        if change.get("except"):
            traps.append("change-exception")
    return list(dict.fromkeys(traps))


# --- Preparing and splitting the real pairs -------------------------------------------------------

# The dumps of the university chair replace every MAC address by a placeholder, which neither the
# frontend nor `iptables-restore` accepts. Both versions of a pair get the same valid address instead,
# the one the probes carry (`iptables_gen.Probe.mac`): the hosts the MAC chains list then pass them, as
# for the `infer` timings of `docs/firewall-intent.md`.
MAC_PLACEHOLDER = "XX:XX:XX:XX:XX:XX"
HOST_MAC = "02:00:00:00:00:99"
REPLACEMENTS: dict[str, list[list[str]]] = {"chair": [[MAC_PLACEHOLDER, HOST_MAC]]}

MAX_REQUEST_CHANGES = 8      # a pair whose intent has more changes is split instead of asked as one ticket
MAX_FULL_GROUPS = 3          # a pair of more independent changes is split without trying it whole
MAX_SPLITS_PER_PAIR = 6      # the split tickets one pair may give
MAX_TRIES_PER_PAIR = 24      # the parts of one pair that `infer` may look at
MAX_PER_HISTORY = 19         # the tickets one history may give, so that none dominates the corpus

_COUNTERS = re.compile(r"\[\d+:\d+\]")
_JUMP = re.compile(r"(?:^| )-[jg] (\S+)")
IFACE_NAME_MAX = 15          # the longest interface name of Linux


def prepare_text(text: str, replacements: list[list[str]] | None) -> str:
    """The text of a dump with the fixes of its history (see `REPLACEMENTS`)."""
    for old, new in replacements or ():
        text = text.replace(old, new)
    return text


def _filter_span(lines: list[str]) -> tuple[int, int]:
    """The lines of the `*filter` section, without its header and its `COMMIT`."""
    start = next((i for i, line in enumerate(lines) if line.strip() == "*filter"), None)
    if start is None:
        raise ValueError("no *filter section")
    end = next((i for i in range(start + 1, len(lines)) if lines[i].strip() == "COMMIT"), len(lines))
    return start + 1, end


def filter_lines(text: str) -> list[str]:
    """The rules and the chains of the `*filter` section, without comments and with the counters at zero."""
    lines = text.splitlines()
    start, end = _filter_span(lines)
    out = []
    for line in lines[start:end]:
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("["):
            line = line.split("] ", 1)[-1]          # the counters of `iptables-save -c`
        if line.startswith(":"):
            line = _COUNTERS.sub("[0:0]", line)
        out.append(line)
    return out


def _declared(lines: list[str]) -> set[str]:
    return {line[1:].split()[0] for line in lines if line.startswith(":")}


def _names(line: str) -> set[str]:
    """The chains a line of a filter section names: its own and the ones it jumps to."""
    if line.startswith(":"):
        return {line[1:].split()[0]}
    if line.startswith("-A "):
        return {line.split()[1], *_JUMP.findall(line)}
    return set()


def diff_parts(v1_text: str, v2_text: str) -> tuple[list[tuple[str, int, int, int, int]], list[list[int]]]:
    """The hunks of the filter sections of a pair, and the independent changes they form.

    A change is a set of hunks that belong together: a rule moved from one place to another (removed
    by one hunk, added by another), and the hunks that name a chain only one version declares (the
    declaration, its rules and the jumps to it). Returns the hunks (`difflib` opcodes, `equal` ones
    included) and the changes as lists of indices of hunks that are not `equal`.
    """
    a, b = filter_lines(v1_text), filter_lines(v2_text)
    ops = difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes()
    new_or_gone = _declared(a) ^ _declared(b)
    owner: dict[str, int] = {}
    parent = list(range(len(ops)))

    def find(i: int) -> int:
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for index, (tag, i1, i2, j1, j2) in enumerate(ops):
        if tag == "equal":
            continue
        keys = set()
        for line in (*a[i1:i2], *b[j1:j2]):
            keys |= {f"chain {name}" for name in _names(line) & new_or_gone}
            if line.startswith("-A "):
                keys.add(f"rule {line}")
        for key in keys:
            if key in owner:
                parent[find(index)] = find(owner[key])
            else:
                owner[key] = index
    groups: dict[int, list[int]] = {}
    for index, op in enumerate(ops):
        if op[0] != "equal":
            groups.setdefault(find(index), []).append(index)
    return ops, sorted(groups.values())


def apply_part(v1_text: str, v2_text: str, part: list[int], ops: list[Any] | None = None) -> str:
    """V1 with one change of the pair applied to its filter section; the other tables stay as in V1.
    `ops` are the hunks of `diff_parts`, computed again when not given."""
    a, b = filter_lines(v1_text), filter_lines(v2_text)
    if ops is None:
        ops, _ = diff_parts(v1_text, v2_text)
    wanted = set(part)
    body: list[str] = []
    for index, (tag, i1, i2, j1, j2) in enumerate(ops):
        body += b[j1:j2] if index in wanted else a[i1:i2]
    lines = v1_text.splitlines()
    start, end = _filter_span(lines)
    return "\n".join([*lines[:start], *body, *lines[end:]]) + "\n"


def implausible(text: str, chains: set[str]) -> str | None:
    """Why a partial V2 is no configuration someone would write, None when it is one: a rule of a chain
    that is not declared, or a jump to a chain of the pair (`chains`) that this version does not declare."""
    lines = filter_lines(text)
    declared = _declared(lines)
    for line in lines:
        if not line.startswith("-A "):
            continue
        chain = line.split()[1]
        if chain not in declared:
            return f"a rule of the undeclared chain {chain}"
        for target in _JUMP.findall(line):
            if target in chains and target not in declared:
                return f"a jump to the undeclared chain {target}"
    return None


def reaching_hooks(lines: list[str], touched: set[str]) -> list[str]:
    """The built-in chains from which a rule of a chain of `touched` can be reached by jumps."""
    edges: dict[str, set[str]] = {}
    for line in lines:
        if line.startswith("-A "):
            edges.setdefault(line.split()[1], set()).update(_JUMP.findall(line))
    out = []
    for hook in CHAINS:
        seen, todo = {hook}, [hook]
        while todo:
            for nxt in edges.get(todo.pop(), ()):
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
        if seen & touched:
            out.append(hook)
    return out


def firewall_topology(text: str) -> dict[str, list[str]]:
    """The interfaces a filter table names beyond the runner's (`eth0`, `eth1`, `lo`), each with the
    networks its rules route through it (`-d NET ... -o IFACE`), for the kernel runner and the probes.

    A network of the runner (`10.0.0.0/8`, `198.18.0.0/15`), the default route, a multicast network
    and a network another interface already holds are left out; wildcards and names longer than
    Linux allows are not interfaces.
    """
    import ipaddress

    reserved = [ipaddress.IPv4Network(n) for n in ("10.0.0.0/8", "198.18.0.0/15", "192.0.2.0/24", "224.0.0.0/3")]
    routes: dict[str, list[str]] = {}
    taken: set[str] = set()
    for line in filter_lines(text):
        if not line.startswith("-A "):
            continue
        words = line.split()
        options = {"-i": "i", "--in-interface": "i", "-o": "o", "--out-interface": "o",
                   "-d": "d", "--destination": "d"}
        found: dict[str, str] = {}
        for i, word in enumerate(words[:-1]):
            if word in options and words[i - 1] != "!":
                found[options[word]] = words[i + 1]
        for key in ("i", "o"):
            name = found.get(key)
            if not name or "+" in name or len(name) > IFACE_NAME_MAX or name in ("eth0", "eth1", "lo"):
                continue
            routes.setdefault(name, [])
        name, dest = found.get("o"), found.get("d")
        if name in routes and dest:
            try:
                net = ipaddress.IPv4Network(dest, strict=False)
            except ValueError:
                continue
            if net.prefixlen == 0 or any(net.overlaps(r) for r in reserved) or str(net) in taken:
                continue
            taken.add(str(net))
            routes[name].append(str(net))
    return routes


def _infer(v1: Path, v2: Path, chain: str, time_limit_s: float) -> tuple[Any | None, str]:
    """The intent `infer` gives for a pair and a chain, or None and why not."""
    from lean_diff_proof import firewall_changes

    try:
        return firewall_changes.infer_intent(v1, v2, chain, time_limit_s=time_limit_s), ""
    except ValueError as exc:
        return None, str(exc)[:160]
    except Exception as exc:  # noqa: BLE001 - a real history holds surprises
        return None, f"{type(exc).__name__}: {str(exc)[:160]}"


def _spread(items: list[Any], count: int) -> list[Any]:
    """Up to `count` items, spread evenly over the list, in their order."""
    if len(items) <= count:
        return list(items)
    step = len(items) / count
    return [items[int(i * step)] for i in range(count)]


def mine_firewall(
    corpus: Path,
    histories: dict[str, list[str]] | None = None,
    chains: tuple[str, ...] = CHAINS,
    time_limit_s: float = 240.0,
    say: Callable[[str], None] = print,
    split: bool = True,
    max_per_history: int = MAX_PER_HISTORY,
) -> list[Ticket]:
    """The firewall tickets of the histories: one per pair of consecutive snapshots and per chain whose
    decision the reference changes, and, for a pair of several independent changes, one per change.

    A pair is first asked whole, when it has at most `MAX_FULL_GROUPS` independent changes; its ticket
    is kept when `infer` describes it in at most `MAX_REQUEST_CHANGES` changes. Otherwise, with
    `split`, each independent change (see `diff_parts`) becomes a ticket of its own: V1 with that
    change applied is the reference, kept when it is a plausible configuration (`implausible`) and
    changes a decision of a built-in chain that reaches it. Files are fixed first when their history
    needs it (`REPLACEMENTS`). A pair or a part that gives no ticket is skipped, and `say` tells why.
    The intent that `infer` certifies is kept in the ticket data: it describes the change for the
    request, and `probes.py` samples packets around it.
    """
    import hashlib
    import tempfile

    histories = histories or FIREWALL_HISTORIES
    tickets: list[Ticket] = []
    with tempfile.TemporaryDirectory() as tmp_name:
        tmp = Path(tmp_name)
        for history, files in histories.items():
            replacements = REPLACEMENTS.get(history)
            per_history = 0
            for v1_rel, v2_rel in zip(files, files[1:]):
                if per_history >= max_per_history:
                    say(f"skipped {history} {Path(v2_rel).name}: the history gave {max_per_history} tickets")
                    break
                src1, src2 = corpus / v1_rel, corpus / v2_rel
                if not (src1.is_file() and src2.is_file()):
                    say(f"skipped {history}: {v1_rel} or {v2_rel} is missing")
                    continue
                texts = [prepare_text(p.read_text(encoding="utf-8", errors="replace"), replacements)
                         for p in (src1, src2)]
                v1, v2 = tmp / "v1.iptables", tmp / "v2.iptables"
                v1.write_text(texts[0], encoding="utf-8")
                v2.write_text(texts[1], encoding="utf-8")
                pair_id = f"fw_{_short(history, 24)}_{_short(Path(v1_rel).name, 40)}_{_short(Path(v2_rel).name, 40)}"
                source = {"kind": "corpus", "history": history, "v1": v1_rel, "v2": v2_rel,
                          "v1_name": Path(v1_rel).name, "v2_name": Path(v2_rel).name}
                if replacements:
                    source["replace"] = replacements
                try:
                    ops, parts = diff_parts(*texts)
                    topology = firewall_topology(texts[0] + "\n" + texts[1])
                except ValueError as exc:
                    say(f"not split {pair_id}: {exc}")      # no `*filter` section: asked whole only
                    ops, parts, topology = [], [], {}
                whole_kept: set[str] = set()
                if len(parts) <= MAX_FULL_GROUPS:
                    for chain in chains:
                        intent, why = _infer(v1, v2, chain, time_limit_s)
                        ticket_id = f"{pair_id}_{chain}"
                        if intent is None:
                            say(f"skipped {ticket_id}: {why}")
                            continue
                        changes = intent.get("changes") or []
                        if not changes:
                            say(f"skipped {ticket_id}: no changed decision in {chain}")
                            continue
                        if len(changes) > MAX_REQUEST_CHANGES and split and len(parts) > 1:
                            say(f"split {ticket_id}: {len(changes)} changes are no single request")
                            continue
                        tickets.append(_firewall_ticket(ticket_id, chain, dict(source, way="pair"), history,
                                                        texts, changes, intent, topology))
                        whole_kept.add(chain)
                        per_history += 1
                        say(f"kept {ticket_id}: {len(changes)} change(s), traps: {', '.join(tickets[-1].traps)}")
                if not split or len(parts) < 2:
                    continue
                v1_lines, v2_lines = filter_lines(texts[0]), filter_lines(texts[1])
                known = _declared(v1_lines) | _declared(v2_lines)
                kept_here = 0
                # The plausible parts that change a chain a built-in chain reaches, then a sample of them
                candidates = []
                for k, part in enumerate(parts):
                    partial = apply_part(*texts, part, ops)
                    reason = implausible(partial, known)
                    if reason:
                        say(f"rejected {pair_id} part {k}: {reason}")
                        continue
                    part_lines = filter_lines(partial)
                    touched = set()
                    for index in part:
                        _, i1, i2, j1, j2 = ops[index]
                        for line in (*v1_lines[i1:i2], *v2_lines[j1:j2]):
                            if line.startswith("-A "):
                                touched.add(line.split()[1])
                            elif line.startswith(":"):
                                touched.add(line[1:].split()[0])
                    hooks = [h for h in reaching_hooks(part_lines + v1_lines, touched)
                             if h in chains and h not in whole_kept]
                    if hooks:
                        candidates.append((k, part, partial, part_lines, hooks))
                for k, part, partial, part_lines, hooks in _spread(candidates, MAX_TRIES_PER_PAIR):
                    if kept_here >= MAX_SPLITS_PER_PAIR or per_history >= max_per_history:
                        break
                    v2.write_text(partial, encoding="utf-8")
                    for chain in hooks:
                        ticket_id = f"{pair_id}_{chain}_part{k:02d}"
                        intent, why = _infer(v1, v2, chain, time_limit_s)
                        if intent is None:
                            say(f"skipped {ticket_id}: {why}")
                            continue
                        changes = intent.get("changes") or []
                        if not changes:
                            say(f"skipped {ticket_id}: no changed decision in {chain}")
                            continue
                        if len(changes) > MAX_REQUEST_CHANGES:
                            say(f"skipped {ticket_id}: {len(changes)} changes are no single request")
                            continue
                        digest = hashlib.sha256("\n".join(part_lines).encode()).hexdigest()[:16]
                        part_source = dict(source, way="split", part=k, parts=len(parts),
                                           hunks=part, filter_sha256=digest)
                        tickets.append(_firewall_ticket(ticket_id, chain, part_source, history,
                                                        [texts[0], partial], changes, intent,
                                                        firewall_topology(texts[0] + "\n" + partial),
                                                        part=(k, len(parts))))
                        per_history += 1
                        kept_here += 1
                        say(f"kept {ticket_id}: {len(changes)} change(s), traps: {', '.join(tickets[-1].traps)}")
    return tickets


def _firewall_ticket(ticket_id: str, chain: str, source: dict[str, Any], history: str, texts: list[str],
                     changes: list[dict[str, Any]], intent: Any, topology: dict[str, list[str]],
                     part: tuple[int, int] | None = None) -> Ticket:
    data: dict[str, Any] = {"changes": changes, "intent_yaml": intent.body,
                            "notes": [n for n in intent.notes if "WARNING" in n or "persistent state" in n]}
    if topology:
        data["ifaces"] = topology
    return Ticket(
        ticket_id=ticket_id, domain="firewall", chain=chain, source=source,
        request=firewall_request(history, source["v1_name"], source["v2_name"], chain, changes, part),
        traps=tuple(firewall_traps(*texts, chain, changes)), data=data,
    )


# --- Nginx -------------------------------------------------------------------------------------


def commit_message(url: str, sha: str, timeout_s: float = 60.0) -> str | None:
    """The subject of a GitHub commit, from its `.patch` endpoint, None when it cannot be read."""
    repo = url.rstrip("/").removeprefix("https://github.com/")
    try:
        request = urllib.request.Request(f"https://github.com/{repo}/commit/{sha}.patch",
                                         headers={"User-Agent": "lean-diff-proof-agent-eval2"})
        with urllib.request.urlopen(request, timeout=timeout_s) as response:
            text = response.read().decode("utf-8", "replace")
    except (OSError, urllib.error.URLError):
        return None
    subject = re.search(r"^Subject: \[PATCH\]( .*(?:\n [^\n]*)*)", text, re.M)
    if not subject:
        return None
    lines = [subject[1].strip()]
    for line in subject[1].splitlines()[1:]:
        if not line.startswith(" "):
            break
        lines.append(line.strip())
    return " ".join(" ".join(lines).split()) or None


def nginx_request(message: str | None, entry: dict[str, Any]) -> str:
    """The request of an Nginx ticket: the commit message, or a short neutral request from the diff."""
    base = "Edit the nginx configuration of this ticket (`v2/` is a copy of `v1/`, with the files " \
           "it includes) so that the change below is implemented, and every request outside it keeps " \
           "behaving exactly as before. Keep the configuration valid for `nginx -t`."
    if message:
        return f"{base}\n\nThe commit message of the change says: \"{message}\""
    outcome = entry.get("outcome", {})
    return (
        f"{base}\n\nA client sends a request like {outcome.get('request', '?')} and must get "
        f"`{outcome.get('v2', '?')}` instead of `{outcome.get('v1', '?')}`. "
        "The commit message of the real change is not available."
    )


def nginx_traps(v1_text: str, v2_text: str) -> list[str]:
    """The hidden traps of an Nginx pair: the constructs of the brief that the versions show."""
    text = f"{v1_text}\n{v2_text}"
    return [name for name, pattern in NG_TRAPS if pattern.search(text)]


def mine_nginx(
    results: Path,
    manifest: Path | None = None,
    fetch: Callable[[str, str], str | None] = commit_message,
    stock: bool = False,
    say: Callable[[str], None] = print,
    cache: dict[str, str | None] | None = None,
) -> list[Ticket]:
    """One ticket per class (c) pair of a cached `nginx_history.py run`: the pairs whose certified
    intent changes a modeled outcome that a client sees.

    The snapshots must be in the cache of `nginx_history.py` (`fetch` downloads them). The commit
    message of each pair is read through `fetch` (the GitHub `.patch` endpoint by default); when it
    is empty or unreadable, the request is written from the diff instead. `cache` memoizes the
    messages by URL and sha across calls.
    """
    import importlib.util

    spec = importlib.util.spec_from_file_location("nginx_history", ROOT / "tests" / "baselines" / "nginx_history.py")
    assert spec and spec.loader
    nh = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(nh)

    manifest_path = manifest or Path(nh.MANIFEST)
    series_of = {s["name"]: s for s in json.loads(manifest_path.read_text(encoding="utf-8"))["series"]}
    entries = [json.loads(line) for line in results.read_text(encoding="utf-8").splitlines() if line.strip()]
    cache = cache if cache is not None else {}
    tickets: list[Ticket] = []
    for entry in entries:
        if nh.answer_class(entry.get("infer", {})) != nh.OUTCOME_CHANGE:
            continue
        outcome = entry.get("outcome", {})
        if outcome.get("unmodeled"):
            say(f"skipped {entry['series']} {entry['v2_sha'][:8]}: the change is unmodeled")
            continue
        series = series_of.get(entry["series"])
        if series is None:
            say(f"skipped {entry['series']} {entry['v2_sha'][:8]}: no series in the manifest")
            continue
        try:
            v1 = nh.materialize(series, entry["v1_sha"], stock)
            v2 = nh.materialize(series, entry["v2_sha"], stock)
        except Exception as exc:  # noqa: BLE001
            say(f"skipped {entry['series']} {entry['v2_sha'][:8]}: {exc}")
            continue
        if v1 is None or v2 is None:
            say(f"skipped {entry['series']} {entry['v2_sha'][:8]}: no snapshot in the cache; run `fetch`")
            continue
        url, sha = series["url"], entry["v2_sha"]
        key = f"{url}@{sha}"
        if key not in cache:
            cache[key] = fetch(url, sha)
        message = cache[key]
        try:
            texts = [p.read_text(encoding="utf-8", errors="replace") for p in (v1, v2)]
        except OSError:
            texts = ["", ""]
        tickets.append(Ticket(
            ticket_id=f"ng_{_short(entry['series'])}_{sha[:8]}",
            domain="nginx", chain=None,
            source={"kind": "nginx_history", "series": entry["series"], "url": url,
                    "v1_sha": entry["v1_sha"], "v2_sha": sha, "main": v1.name, "stock": stock},
            request=nginx_request(message, entry),
            traps=tuple(nginx_traps(*texts)),
            data={"message": message, "example": outcome.get("raw"),
                  "example_text": outcome.get("request"), "model_v1": outcome.get("v1"), "model_v2": outcome.get("v2")},
        ))
        say(f"kept {tickets[-1].ticket_id}: {'message' if message else 'neutral request'}, traps: "
            f"{', '.join(tickets[-1].traps)}")
    return tickets


def cap_series(tickets: list[Ticket], series: str, count: int) -> list[Ticket]:
    """The tickets with at most `count` of the Nginx series `series`, so that one history does not make
    the Nginx side. The kept ones cover every set of traps the series shows (the sets in proportion to
    their size, at least one each) and are spread over its history; the order of the list stays."""
    mine = [t for t in tickets if t.domain == "nginx" and t.source.get("series") == series]
    if len(mine) <= count:
        return list(tickets)
    by_traps: dict[tuple[str, ...], list[Ticket]] = {}
    for ticket in mine:
        by_traps.setdefault(tuple(sorted(ticket.traps)), []).append(ticket)
    groups = sorted(by_traps.values(), key=len)
    share = {id(g): 1 for g in groups}
    left = count - len(groups)
    for group in groups:
        extra = min(len(group) - 1, round(left * len(group) / len(mine)))
        share[id(group)] += extra
    # rounding may leave a few places: the largest groups take them, then give back the excess
    total = sum(share.values())
    for group in sorted(groups, key=len, reverse=True):
        while total < count and share[id(group)] < len(group):
            share[id(group)] += 1
            total += 1
        while total > count and share[id(group)] > 1:
            share[id(group)] -= 1
            total -= 1
    kept = {t.ticket_id for group in groups for t in _spread(group, share[id(group)])}
    return [t for t in tickets if t.ticket_id in kept or t not in mine]


# --- Materializing the versions ----------------------------------------------------------------


def materialize(ticket: Ticket, dest: Path) -> dict[str, Path]:
    """The versions of a ticket under `dest`: `v1` (a file for the firewall, a directory for Nginx)
    and `reference` (the real v2). Returns their paths; never writes inside a workspace."""
    import shutil

    dest.mkdir(parents=True, exist_ok=True)
    source = ticket.source
    if ticket.domain == "firewall":
        from agent_eval2.corpus import corpus_root

        import hashlib

        v1 = dest / "v1.iptables"
        reference = dest / "reference.iptables"
        texts = [prepare_text((corpus_root() / source[side]).read_text(encoding="utf-8", errors="replace"),
                              source.get("replace")) for side in ("v1", "v2")]
        if "part" in source:
            texts[1] = apply_part(*texts, source["hunks"])
            digest = hashlib.sha256("\n".join(filter_lines(texts[1])).encode()).hexdigest()[:16]
            if digest != source.get("filter_sha256", digest):
                raise ValueError(f"{ticket.ticket_id}: the part of the pair is not the one mined; "
                                 "is the corpus at the pinned commit?")
        v1.write_text(texts[0], encoding="utf-8")
        reference.write_text(texts[1], encoding="utf-8")
        return {"v1": v1, "reference": reference}
    import importlib.util

    spec = importlib.util.spec_from_file_location("nginx_history", ROOT / "tests" / "baselines" / "nginx_history.py")
    assert spec and spec.loader
    nh = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(nh)
    series = {s["name"]: s for s in json.loads(Path(nh.MANIFEST).read_text(encoding="utf-8"))["series"]}[source["series"]]
    out = {}
    for side, sha, name in (("v1", source["v1_sha"], "v1"), ("reference", source["v2_sha"], "reference")):
        main = nh.materialize(series, sha, source.get("stock", False))
        if main is None:
            raise FileNotFoundError(f"no snapshot of {source['series']} {sha} in {nh.cache_dir()}; run `fetch`")
        target = dest / name
        shutil.rmtree(target, ignore_errors=True)
        shutil.copytree(main.parent, target)
        out[side] = target
    out["main"] = "nginx.conf" if source.get("main") is None else Path(source["main"]).name
    return out
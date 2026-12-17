"""
Nginx intents with several changes: schema, verification and inference (`docs/nginx-intent.md`).

A change is a set of requests, less its exceptions, with the outcomes of V1 and those of V2, or with the
text of the directives that differ when the outcome is the same. `ChangesProblem` verifies a list of them with
the verified checker `diffprove-check`. `infer_intent` proposes such a list from two configurations. Nothing
in the inference is trusted: the result is returned only if `ChangesProblem` certifies it.

The checker answers two questions, for every request and environment of a region:
  - are all the outcomes of a configuration among some statuses and upstreams, without internal redirect;
  - do two configurations have the same outcomes.
The first one does not cover static files and internal redirects. `_altered` covers them with the second one:
it gives a copy of a configuration in which every outcome that is not expected is another one, so the two are
equal in a region exactly when all the outcomes are expected. Each example of the checker is evaluated again with
the reference evaluator, as in `symbolic.py`.

The requests that count are those that a client can send: a path that starts with `/`, and an IPv4 address.
"""

from __future__ import annotations

import difflib
import ipaddress
import itertools
import re
import time
from collections.abc import Callable, Iterable, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any

import yaml

from lean_diff_proof import product_cert, symbolic
from lean_diff_proof.firewall_changes import (
    BASELINE,
    DEFAULT_MAX_CHANGES,
    InferredIntent,
    OutsideFragment,
    _check_keys,
    _comment,
    _numbers,
    _parse_cidrs,
    _union,
    field_value,
)
from lean_diff_proof.frontends import nginx
from lean_diff_proof.frontends.firewall import MAX_IP
from lean_diff_proof.frontends.nginx import EXACT, NO_REGEX, PREFIX, NginxIR, NginxLocation, NginxServer
from lean_diff_proof.runner import ObligationResult

_MAX_OUTCOMES = 12                  # for one version of a change, in the inference
_LISTED = 3                         # locations, exceptions or outcomes named in one sentence
_WORKERS = 8                        # checkers that run at the same time
_ALTERED = 1000                     # added to the statuses that are not expected

_FIELDS = ("server", "path", "path_prefix", "method", "authenticated", "body_larger_than", "body_up_to", "client")
_CHANGE_KEYS = (*_FIELDS, "from", "to", "except", "partial", "directives")
_INTENT_KEYS = ("changes", "security_invariants")

# The tested fields, the others may be anything: `server` (indices), `paths` ((is_prefix, path), any of them),
# `method` (names), `authenticated`, `body` (bounds, None for no upper one) and `client` (ranges of addresses)
Header = dict[str, Any]
Place = tuple[bool, str]            # (is_prefix, path), with one character per byte

# The requests that a client can send
_POSSIBLE: symbolic.Region = ["and", ["path_prefix", "/"], ["client_address", 0, MAX_IP]]


# --- Outcomes ---------------------------------------------------------------------------------


@dataclass(frozen=True, order=True)
class Answer:
    """What a client gets. A file is described by the directory that it is in, if it is known."""

    kind: str                       # "proxy", "status" or "file"
    value: Any = None
    redirected: bool | None = None  # whether an internal redirect leads to it, None if it does not matter

    def __str__(self) -> str:
        text = "file" if self.kind == "file" else f"{self.kind} {self.value}"
        if self.kind == "file" and self.value is not None:
            text = f"file in {nginx._from_bytes(self.value) or '/'}"
        match self.redirected:
            case True:
                return f"{text} after an internal redirect"
            case False:
                return f"{text} without internal redirect"
        return text

    def covers(self, outcome: nginx.Outcome) -> bool:
        if self.redirected is not None and self.redirected != bool(outcome.via):
            return False
        if self.kind == "file":
            return outcome.path is not None and outcome.path.startswith(self.value or "")
        return outcome.path is None and outcome.text == _outcome_text(self)

    def data(self) -> Any:
        """The outcome as an intent file holds it."""
        value = nginx._from_bytes(self.value) if self.kind == "file" and self.value is not None else self.value
        if self.redirected is not None:
            return {self.kind: True if value is None else value, "redirected": self.redirected}
        if self.kind == "file":
            return "file" if value is None else {"file": value}
        return f"{self.kind} {value}"


Answers = tuple[Answer, ...]


def _outcome_text(answer: Answer) -> str:
    return f"HTTP {answer.value}" if answer.kind == "status" else f"proxy_pass({answer.value})"


def _answers_text(answers: Iterable[Answer]) -> str:
    return " or ".join(map(str, answers))


def _covers(answers: Iterable[Answer], outcome: nginx.Outcome) -> bool:
    return any(answer.covers(outcome) for answer in answers)


def _answers_data(answers: Answers) -> Any:
    items = [answer.data() for answer in answers]
    return items[0] if len(items) == 1 else items


# --- Headers ----------------------------------------------------------------------------------


def _any_of(regions: Iterable[symbolic.Region]) -> symbolic.Region:
    items = list(regions)
    return items[0] if len(items) == 1 else ["or", *items]


def header_region(header: Header, servers: int) -> symbolic.Region:
    """The region, as the checker reads it. It names its servers, as no server has another index."""
    parts = [_any_of(["server", index] for index in header.get("server", range(servers)))]
    if "paths" in header:
        parts.append(_any_of(["path_prefix" if prefix else "path", path] for prefix, path in header["paths"]))
    if "method" in header:
        parts.append(["method", [*header["method"]]])
    if "authenticated" in header:
        parts.append(["has_auth", header["authenticated"]])
    if "body" in header:
        parts.append(["body_size", *header["body"]])
    if "client" in header:
        parts.append(_any_of(["client_address", lo, hi] for lo, hi in header["client"]))
    return ["and", _POSSIBLE, *parts]


def _size_text(size: int) -> str:
    """A size with a suffix of nginx, if it is a round one."""
    for suffix, unit in (("g", 1024**3), ("m", 1024**2), ("k", 1024)):
        if size and size % unit == 0:
            return f"{size // unit}{suffix}"
    return str(size)


def _one_or_list(items: Sequence[Any]) -> Any:
    return items[0] if len(items) == 1 else [*items]


def _header_data(header: Header, names: Sequence[str | int]) -> dict[str, Any]:
    """The header as an intent file holds it. `names` is how each server is designated."""
    data: dict[str, Any] = {}
    if "server" in header:
        data["server"] = _one_or_list([names[index] for index in header["server"]])
    for key, is_prefix in (("path", False), ("path_prefix", True)):
        if paths := [nginx._from_bytes(path) for prefix, path in header.get("paths", ()) if prefix == is_prefix]:
            data[key] = _one_or_list(paths)
    if "method" in header:
        data["method"] = _one_or_list(header["method"])
    if "authenticated" in header:
        data["authenticated"] = header["authenticated"]
    if "body" in header:
        lo, hi = header["body"]
        if lo:
            data["body_larger_than"] = _size_text(lo - 1)
        if hi is not None:
            data["body_up_to"] = _size_text(hi)
    if "client" in header:
        data["client"] = field_value("source_cidr", header["client"])
    return data


def _describe_data(data: dict[str, Any]) -> str:
    labels = {
        "server": "server {}", "path": "path {}", "path_prefix": "paths under {}", "method": "method {}",
        "body_larger_than": "body larger than {}", "body_up_to": "body up to {}", "client": "client {}",
    }  # fmt: skip
    parts = []
    for name, value in data.items():
        if name == "authenticated":
            parts.append("with credentials" if value else "without credentials")
        else:
            items = [str(item) for item in (value if isinstance(value, list) else [value])]
            more = f" and {len(items) - _LISTED} more" if len(items) > _LISTED else ""
            parts.append(labels[name].format(", ".join(items[:_LISTED]) + more))
    if "path" in data and "path_prefix" in data:
        index = list(data).index("path")
        parts[index : index + 2] = [" or ".join(parts[index : index + 2])]
    return ", ".join(parts)


# --- Changes ----------------------------------------------------------------------------------


@dataclass(frozen=True)
class Change:
    header: Header
    before: Answers = ()            # the outcomes of V1
    after: Answers = ()             # the outcomes of V2
    exceptions: tuple[Header, ...] = ()
    partial: bool = False           # some requests may keep their outcome
    directives: tuple[tuple[str, ...], tuple[str, ...]] | None = None   # removed and added, with the same outcome
    witnesses: tuple[Example, ...] = field(default=(), compare=False)

    def region(self, servers: int) -> symbolic.Region:
        return [
            *header_region(self.header, servers), *(["not", header_region(h, servers)] for h in self.exceptions)
        ]  # fmt: skip

    def describe(self, names: Sequence[str | int]) -> str:
        text = _describe_data(_header_data(self.header, names)) or "all requests"
        shown = [_describe_data(_header_data(header, names)) for header in self.exceptions[:_LISTED]]
        if len(self.exceptions) > len(shown):
            shown.append(f"{len(self.exceptions) - len(shown)} more")
        return text + (f", except ({'), ('.join(shown)})" if shown else "")

    def outcomes_text(self) -> str:
        if self.directives is not None:
            return "same outcome, other directives"
        return f"{_answers_text(self.before)} -> {_answers_text(self.after)}" + (
            " for some requests" if self.partial else ""
        )


# --- Intent files -----------------------------------------------------------------------------


def _strings(value: Any, expected: str) -> list[str]:
    items = value if isinstance(value, list) else [value]
    if not items or not all(isinstance(item, str) and item for item in items):
        raise ValueError(expected)
    return items


def _parse_paths(value: Any) -> tuple[str, ...]:
    expected = "a path that starts with `/`, or a list of them"
    items = _strings(value, expected)
    if not all(item.startswith("/") for item in items):
        raise ValueError(expected)
    return tuple(dict.fromkeys(map(nginx._to_bytes, items)))


def _parse_methods(value: Any) -> tuple[str, ...]:
    expected = "the name of a method such as POST, or a list of them"
    items = _strings(value, expected)
    if not all(re.fullmatch(r"[A-Za-z_-]+", item) for item in items):
        raise ValueError(expected)
    return tuple(sorted({item.upper() for item in items}))


def _parse_size(value: Any) -> int:
    try:
        if isinstance(value, bool) or not isinstance(value, int | str):
            raise ValueError
        return nginx.parse_nginx_size(str(value))
    except ValueError:
        raise ValueError("a size such as 1024, 512k, 10m or 4g") from None


def _parse_authenticated(value: Any) -> bool:
    if not isinstance(value, bool):
        raise ValueError("true or false")
    return value


def _parse_servers(value: Any, irs: tuple[NginxIR, NginxIR]) -> tuple[int, ...]:
    count = len(irs[0].servers)
    found = set()
    for item in value if isinstance(value, list) and value else [value]:
        if isinstance(item, str):
            indices = [i for i in range(count) if all(item in ir.servers[i].names for ir in irs)]
            if len(indices) != 1:
                what = "no server" if not indices else "several servers"
                raise ValueError(
                    f"a `server_name` of one server, at the same position in V1 and V2, or an index from 0 "
                    f"({what} with this name)"
                )
            found.add(indices[0])
        elif type(item) is int and 0 <= item < count:
            found.add(item)
        else:
            raise ValueError(f"a `server_name`, or an index between 0 and {count - 1}")
    return tuple(sorted(found))


def _parse_header(entry: dict[str, Any], where: str, irs: tuple[NginxIR, NginxIR]) -> Header:
    parsed: dict[str, Any] = {}
    parsers: dict[str, Callable[[Any], Any]] = {
        "server": lambda value: _parse_servers(value, irs), "path": _parse_paths, "path_prefix": _parse_paths,
        "method": _parse_methods, "authenticated": _parse_authenticated, "body_larger_than": _parse_size,
        "body_up_to": _parse_size, "client": _parse_cidrs,
    }  # fmt: skip
    for name, parse in parsers.items():
        if name in entry:
            try:
                parsed[name] = parse(entry[name])
            except ValueError as exc:
                raise ValueError(f"Intent field `{where}.{name}` must be {exc}; got {entry[name]!r}") from None
    header: Header = {name: parsed[name] for name in ("server", "method", "authenticated", "client") if name in parsed}
    if paths := [(key == "path_prefix", path) for key in ("path", "path_prefix") for path in parsed.get(key, ())]:
        header["paths"] = tuple(paths)
    if "body_larger_than" in parsed or "body_up_to" in parsed:
        lo, hi = parsed.get("body_larger_than", -1) + 1, parsed.get("body_up_to")
        if hi is not None and lo > hi:
            raise ValueError(f"Intent field `{where}`: no body is larger than `body_larger_than` and up to `body_up_to`")
        header["body"] = (lo, hi)
    return header


def _parse_answer(raw: Any) -> Answer:
    expected = (
        "`proxy http://...`, `status 403`, `file`, or a mapping with one of `proxy`, `status` and `file`, and "
        "optionally `redirected`"
    )
    redirected = None
    if isinstance(raw, str):
        kind, _, value = raw.strip().partition(" ")
        value = value.strip() or None
    elif isinstance(raw, dict):
        rest = dict(raw)
        redirected = rest.pop("redirected", None)
        if len(rest) != 1 or not isinstance(redirected, bool | None):
            raise ValueError(expected)
        ((kind, value),) = rest.items()
        if kind == "file":
            if value is not True and not isinstance(value, str):
                raise ValueError(expected)
            return Answer("file", None if value is True else nginx._to_bytes(value), redirected)
    else:
        raise ValueError(expected)
    match kind:
        case "proxy" if isinstance(value, str) and value:
            return Answer("proxy", value, redirected)
        case "status" if not isinstance(value, bool) and re.fullmatch(r"[1-9][0-9]{2}", str(value)):
            return Answer("status", int(str(value)), redirected)
        case "file" if value is None:
            return Answer("file", None, redirected)
    raise ValueError(expected)


def _parse_directives(raw: Any, where: str) -> tuple[tuple[str, ...], tuple[str, ...]]:
    _check_keys(raw, where, ("removed", "added"))
    texts = []
    for key in ("removed", "added"):
        items = raw.get(key, [])
        found = []
        for item in items if isinstance(items, list) else [items]:
            nodes = []
            if isinstance(item, str):
                try:
                    text = item.strip()
                    nodes = nginx._parse_block(nginx._tokenize(text + ("" if text.endswith((";", "}")) else ";")), 0, 0)[0]
                except nginx.UnsupportedNginxConfigError:
                    nodes = []
            if len(nodes) != 1:
                raise ValueError(f"Intent field `{where}.{key}` must be a list of nginx directives; got {item!r}")
            found.append(nginx._canonical(nodes))
        texts.append(tuple(dict.fromkeys(found)))
    if not any(texts):
        raise ValueError(f"Intent field `{where}` must have a directive in `removed` or `added`")
    return texts[0], texts[1]


def _parse_change(entry: Any, where: str, irs: tuple[NginxIR, NginxIR]) -> Change:
    _check_keys(entry, where, _CHANGE_KEYS)
    raw_exceptions = entry.get("except", [])
    if not isinstance(raw_exceptions, list):
        raise ValueError(f"Intent field `{where}.except` must be a list")
    exceptions = []
    for index, item in enumerate(raw_exceptions):
        _check_keys(item, f"{where}.except[{index}]", _FIELDS)
        if not item:
            raise ValueError(f"Intent field `{where}.except[{index}]` must test at least one field")
        exceptions.append(_parse_header(item, f"{where}.except[{index}]", irs))
    header = _parse_header(entry, where, irs)

    partial = entry.get("partial", False)
    if not isinstance(partial, bool):
        raise ValueError(f"Intent field `{where}.partial` must be true or false; got {partial!r}")

    if "directives" in entry:
        if other := next((key for key in ("from", "to") if key in entry), None):
            raise ValueError(f"Intent field `{where}` has `directives`, so the outcome is the same, and also `{other}`")
        directives = _parse_directives(entry["directives"], f"{where}.directives")
        return Change(header, exceptions=tuple(exceptions), partial=partial, directives=directives)

    sides = []
    for key in ("from", "to"):
        value = entry.get(key)
        try:
            items = value if isinstance(value, list) and value else [value]
            sides.append(tuple(dict.fromkeys(map(_parse_answer, items))))
        except ValueError as exc:
            raise ValueError(f"Intent field `{where}.{key}` must be {exc}, or a list of them; got {value!r}") from None
    common = next((a for a, b in itertools.product(*sides) if _overlap(a, b)), None)
    if common is not None and not partial:
        raise ValueError(
            f"Intent field `{where}` has `{common}` in both `from` and `to`: a request may then keep its outcome, "
            "which needs `partial: true`"
        )
    if sides[0] == sides[1] and len(sides[0]) == 1 and sides[0][0].kind != "file":
        raise ValueError(f"Intent field `{where}` changes nothing: `from` and `to` are both {sides[0][0]}")
    return Change(header, sides[0], sides[1], tuple(exceptions), partial)


def _overlap(a: Answer, b: Answer) -> bool:
    if a.kind != b.kind or {a.redirected, b.redirected} == {True, False}:
        return False
    if a.kind == "file":
        first, second = a.value or "", b.value or ""
        return first.startswith(second) or second.startswith(first)
    return a.value == b.value


@dataclass(frozen=True)
class Intent:
    changes: tuple[Change, ...]
    invariants: tuple[tuple[int, str, int], ...] = ()       # (server, path, status)


def parse_intent(raw: dict[str, Any], irs: tuple[NginxIR, NginxIR], v2_name: str = "V2") -> Intent:
    """Validate an intent with `changes`. Raises `ValueError` naming the invalid field."""
    if "delta" in raw:
        raise ValueError("An intent has either `delta` or `changes`, not both")
    _check_keys(raw, "intent", _INTENT_KEYS)
    changes = raw["changes"]
    if not isinstance(changes, list) or not changes:
        raise ValueError("Intent field `changes` must be a non-empty list")
    invariants = raw.get("security_invariants") or []
    if not isinstance(invariants, list):
        raise ValueError("Intent field `security_invariants` must be a list")
    for index, inv in enumerate(invariants):
        where = f"security_invariants[{index}]"
        _check_keys(inv, where, ("server", "path", "unauthenticated_status"))
        for key in ("path", "unauthenticated_status"):
            if key not in inv:
                raise ValueError(f"Intent field `{where}` needs the key `{key}`")
        if not isinstance(inv["path"], str) or not re.fullmatch(r"[1-9][0-9]{2}", str(inv["unauthenticated_status"])):
            raise ValueError(f"Intent field `{where}` must have a path and a status such as 401")
        if "server" not in inv and len(irs[1].servers) > 1:
            raise ValueError(f"The configuration has several servers: `{where}` needs a `server` key (index from 0)")
    default = nginx._Delta(0, "/", True, None, None, 0, None)       # only its server is used
    return Intent(
        tuple(_parse_change(entry, f"changes[{index}]", irs) for index, entry in enumerate(changes)),
        tuple(nginx._resolve_invariants(raw, default, irs[1], v2_name)),
    )


# --- The text that the model does not interpret -----------------------------------------------


def _directives_of(text: str) -> tuple[tuple[str, str], ...]:
    """The directives of the text of a context, each one with the part of the context that it is in."""
    try:
        nodes = nginx._parse_block(nginx._tokenize(text), 0, 0)[0]
    except nginx.UnsupportedNginxConfigError:
        return (("", text),)
    out: list[tuple[str, str]] = []
    for node in nodes:
        for child in node.block or []:
            inner = child.block if node.name == "surroundings" and child.block is not None else None
            out += [(child.name if inner is not None else node.name, nginx._canonical([n])) for n in inner or [child]]
    return tuple(out)


def _texts_of(outcome: nginx.Outcome) -> list[str]:
    return [outcome.context, *(text for text, _ in outcome.via)]


def _directive_change(before: nginx.Outcome, after: nginx.Outcome) -> tuple[tuple[str, ...], tuple[str, ...]]:
    """The directives to leave out of the contexts of two outcomes for them to be equal."""
    removed: dict[str, None] = {}
    added: dict[str, None] = {}
    for old, new in zip(_texts_of(before), _texts_of(after), strict=True):
        a, b = _directives_of(old), _directives_of(new)
        for tag, i, j, k, m in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
            if tag != "equal":
                removed.update(dict.fromkeys(text for _, text in a[i:j]))
                added.update(dict.fromkeys(text for _, text in b[k:m]))
        rest_a, rest_b = (
            [item for item in items if item[1] not in left_out] for items, left_out in ((a, removed), (b, added))
        )
        if rest_a != rest_b:        # one more or one less of the same directive
            removed.update(dict.fromkeys(text for _, text in rest_a if text in added))
            added.update(dict.fromkeys(text for _, text in rest_b if text in removed))
    return tuple(removed), tuple(added)


class _Ids:
    """Numbers for the contexts of a model, after a function of their text. The patterns keep their numbers."""

    def __init__(self, table: nginx._IdTable, key: Callable[[str], Any], numbers: dict[Any, int]) -> None:
        self._key, self._numbers, self.regex = key, numbers, table.regex

    def context(self, text: str) -> int:
        return self._numbers.setdefault(self._key(text), len(self._numbers))


# --- A copy in which the outcomes that are not expected are other ones ------------------------


_MARK = "altered"                   # the only context that a model without contexts keeps


def _constant(template: nginx.Template) -> str | None:
    return "".join(part[1] for part in template) if all(part[0] == "lit" for part in template) else None


def _moves(loc: NginxLocation) -> list[tuple[str, str | None]]:
    """
    The internal redirects of a location besides `error_page` and `index`: ("uri", uri) or ("named", name),
    the value being None when it depends on the request.
    """
    moves: list[tuple[str, str | None]] = [
        ("uri", _constant(instr[2])) for instr in loc.program if instr[0] == "rewrite" and instr[3] in ("next", "last")
    ]
    if len(moves) > 1:
        moves = [("uri", None)]     # the pattern of the second one is about the result of the first one
    if loc.try_files is not None and loc.try_files.fallback[0] != "code":
        what, value = loc.try_files.fallback
        moves.append(("named", value) if what == "named" else ("uri", _constant(value)))
    return moves


def _reached(server: NginxServer, what: str, value: str | None) -> tuple[list[NginxLocation], bool]:
    """
    The locations that may answer after an internal redirect, without those that `error_page` leads to, and
    whether the redirects may go on for ever.
    """
    todo = [(what, value)]
    seen: set[tuple[str, str | None]] = set()
    found: list[NginxLocation] = []
    while todo:
        what, value = todo.pop()
        if (what, value) in seen:
            continue
        seen.add((what, value))
        loc = server.find_named(value) if what == "named" and value else None
        if what == "uri" and value is not None:
            loc = server.select_definite(nginx._from_bytes(value.partition("?")[0]))
        if loc is None or (loc.root is not None and _may_index(loc, what, value or "")):
            return server.routes, True
        found.append(loc)
        todo += _moves(loc)
    # A location that comes twice is a loop, unless two paths only meet there
    edges = {(w, v): [] if (w, v) not in seen else _next_moves(server, w, v) for w, v in seen}
    return found, _has_cycle(edges)


def _may_index(loc: NginxLocation, what: str, uri: str) -> bool:
    """Whether the URI that a location serves can end with `/`, so that `index` applies."""
    candidates = [template for template, _ in loc.try_files.candidates] if loc.try_files is not None else []
    return (
        what == "named" or uri.endswith("/") or any(instr[0] == "rewrite" for instr in loc.program)
        or any(template and template[-1][0] == "lit" and template[-1][1].endswith("/") for template in candidates)
    )  # fmt: skip


def _next_moves(server: NginxServer, what: str, value: str | None) -> list[tuple[str, str | None]]:
    uri = nginx._from_bytes((value or "").partition("?")[0])
    loc = server.find_named(value or "") if what == "named" else server.select_definite(uri)
    return _moves(loc) if loc is not None else []


def _has_cycle(edges: dict[Any, list[Any]]) -> bool:
    left = dict(edges)
    while left:
        ends = [node for node, targets in left.items() if not any(target in left for target in targets)]
        if not ends:
            return True
        for node in ends:
            del left[node]
    return False


def _may_loop(server: NginxServer) -> bool:
    """Whether too many internal redirects, which give HTTP 500, cannot be excluded."""
    return any(_reached(server, *move)[1] for loc in server.routes if not loc.opaque for move in _moves(loc))


def _statuses_after_error(server: NginxServer, owner: NginxLocation, page: nginx.ErrorPage) -> set[int]:
    """The statuses that can end a request after an `error_page`, which no other one then replaces."""
    what, value = page.target[:2]
    locations, _ = _reached(server, what, value)
    limits = {loc.max_body_bytes for loc in server.routes if not loc.opaque}
    # The size of the body is checked once, after `internal`
    unchecked = len(limits) > 1 or (owner.internal and 404 in page.codes)
    codes: set[int] = set()
    for loc in locations:
        if loc.opaque:
            continue
        rules, require_auth = loc.rules, loc.require_auth
        if loc.limit_except is not None:
            rules, require_auth = rules + loc.limit_except.rules, require_auth or loc.limit_except.require_auth
        codes |= {instr[1] for instr in loc.program if instr[0] == "ret" and instr[3]}
        if loc.max_body_bytes is not None and (unchecked or loc.upstream is not None):
            codes.add(413)
        if loc.return_status is not None:
            continue
        codes |= {401} if require_auth else set()
        codes |= {403} if any(not rule.allow for rule in rules) else set()
        if loc.try_files is not None and loc.try_files.fallback[0] == "code":
            codes.add(loc.try_files.fallback[1])
        if loc.upstream is None:
            codes.add(404)
            codes |= {405} if what == "named" else set()
            if loc.root is not None and (len(locations) > 1 or what == "named" or value.endswith("/")):
                codes.add(403)
    return codes if locations else codes | {404}


def _altered(server: NginxServer, answers: Answers) -> list[NginxLocation]:
    """
    The locations of a server in which every outcome that is not one of `answers` is another one. The converse
    does not always hold: an expected outcome may be altered too, when nothing tells it from another one.
    """
    statuses = {answer.value for answer in answers if answer.kind == "status"}
    upstreams = {answer.value for answer in answers if answer.kind == "proxy"}

    def status(code: int) -> int:
        return code if code in statuses else code + _ALTERED

    out = []
    for loc in server.routes:
        if loc.opaque:
            out.append(replace(loc, context=_MARK))
            continue
        program = []
        for instr in loc.program:
            if instr[0] == "ret" and not instr[3]:
                instr = (instr[0], status(instr[1]), *instr[2:])
            elif instr[0] == "rewrite" and instr[3] == "redirect":
                instr = (*instr[:4], status(instr[4]), *instr[5:])
            program.append(instr)
        pages = []
        for page in loc.error_pages:
            if page.target[0] == "redirect":
                target = ("redirect", status(page.target[1]), page.target[2])
            elif _statuses_after_error(server, loc, page) <= statuses:
                target = page.target
            else:
                target = ("redirect", _ALTERED, _MARK)
            pages.append(replace(page, target=target))
        # The errors of the location itself. The directives above come first
        own = {401, 403, 404, 405, 413} | {instr[1] for instr in loc.program if instr[0] == "ret" and instr[3]}
        if loc.try_files is not None and loc.try_files.fallback[0] == "code":
            own.add(loc.try_files.fallback[1])
        pages += [
            nginx.ErrorPage((code,), ("redirect", code + _ALTERED, _MARK)) for code in sorted(own - statuses)
        ]
        altered = replace(loc, program=tuple(program), error_pages=tuple(pages))
        if loc.return_status is not None:
            altered.return_status = status(loc.return_status)
        if loc.upstream is not None and loc.upstream not in upstreams:
            altered.upstream = f"{_MARK} {loc.upstream}"
        if loc.upstream is None and loc.root is not None and not _serves_expected(loc, answers):
            altered.context = _MARK
        out.append(altered)
    if 404 not in statuses and not any(loc.kind in (PREFIX, NO_REGEX) and not loc.path_prefix for loc in out):
        # No location for the URI of an internal redirect
        out.append(NginxLocation("", PREFIX, None, return_status=404 + _ALTERED, context=_MARK))
    return out


def _serves_expected(loc: NginxLocation, answers: Answers) -> bool:
    """Whether the files of a location, and the 301 for its directories, are expected."""
    assert loc.root is not None
    return Answer("status", 301) in answers and any(
        answer.kind == "file" and loc.root.dir.startswith(answer.value or "") for answer in answers
    )


# --- Two configurations, and the questions about them -----------------------------------------


@dataclass(frozen=True)
class Example:
    """A request of the checker, in its environment, with its outcomes."""

    raw: symbolic.Answer = field(compare=False)
    text: str
    before: nginx.Outcome
    after: nginx.Outcome

    def outcome(self, of_v1: bool) -> nginx.Outcome:
        return self.before if of_v1 else self.after


@dataclass(frozen=True)
class Undecided:
    """No answer about some outcomes, for want of a way to tell them from `missing`."""

    example: Example
    missing: Answers
    reason: str


@dataclass(frozen=True)
class Query:
    """Whether V1, or V2, only has some outcomes in a region."""

    region: symbolic.Region
    answers: Answers
    of_v1: bool = False


class Evolution:
    """Two versions of a configuration. Every answer about them comes from the checker."""

    def __init__(self, v1: Path, v2: Path) -> None:
        self.irs = (nginx.parse_nginx_conf(v1), nginx.parse_nginx_conf(v2))
        counts = [len(ir.servers) for ir in self.irs]
        if counts[0] != counts[1]:
            raise ValueError(
                f"V1 has {counts[0]} servers and V2 has {counts[1]}, so they cannot be matched, and an intent with "
                "`changes` cannot describe the difference"
            )
        self.count = counts[0]
        self.possible = header_region({}, self.count)
        self.ids = nginx._IdTable()
        self.full = tuple(self._model([server.routes for server in ir.servers], self.ids) for ir in self.irs)
        self._erased_ids = _Ids(self.ids, lambda text: text == _MARK, {False: 0, True: 1})
        self.erased = tuple(
            self._model([server.routes for server in ir.servers], self._erased_ids) for ir in self.irs
        )
        self._may_loop = [[_may_loop(server) for server in ir.servers] for ir in self.irs]
        self.names: list[str | int] = []
        for index in range(self.count):
            own = [
                name for name in self.irs[0].servers[index].names
                if name not in ("", "_") and all(
                    [i for i, server in enumerate(ir.servers) if name in server.names] == [index] for ir in self.irs
                )
            ]  # fmt: skip
            self.names.append(own[0] if own else index)

    @staticmethod
    def _model(servers: Iterable[list[NginxLocation]], ids: Any) -> list[list[dict[str, Any]]]:
        return [[nginx.location_to_json(loc, ids) for loc in routes] for routes in servers]

    # --- Requests to the checker

    def _ask(
        self, old: Any, new: Any, delta: symbolic.Region, safety: list[dict[str, Any]], timeout_s: float | None
    ) -> symbolic.Answer:
        # The checker also looks for a change in the delta, and gives no answer if no client can send the requests that
        # show one. One more server, that no region names, always shows one
        wrapped = getattr(self, "_wrapped_models", None)
        if wrapped is None:
            wrapped = {}
            self._wrapped_models = wrapped
        pair_key = (id(old), id(new))
        cached = wrapped.get(pair_key)
        if cached is None or cached[0] is not old or cached[1] is not new:
            w_old = [*old, [{"path": "/", "kind": ["plain"], "return_status": 200}]]
            w_new = [*new, [{"path": "/", "kind": ["plain"], "return_status": 204}]]
            wrapped[pair_key] = (old, new, w_old, w_new)
        else:
            _, _, w_old, w_new = cached
        request = {"kind": "nginx", "mode": "evolution", "old": w_old, "new": w_new, "delta": delta, "safety": safety}
        answer = symbolic.run_checker(request, timeout_s, keep=True)
        if answer["status"] == "unsupported":
            raise OutsideFragment(answer["reason"])
        return answer

    def example(self, raw: symbolic.Answer) -> Example:
        before, after = (symbolic.evaluate_request(ir, raw, self.ids) for ir in self.irs)
        request = symbolic.decode_request(raw, self.ids)
        return Example(raw, nginx.describe_request(request, raw["server"] if self.count > 1 else None), before, after)

    def _confirmed(
        self, entry: symbolic.Answer, region: symbolic.Region, inside: bool, ids: Any, **expected: int
    ) -> Example:
        """The example of an entry, if the reference evaluator gives the same outcomes: `expected` is the version of each."""
        example = self.example(entry["request"])
        for side, version in expected.items():
            found = symbolic.outcome_to_json(example.outcome(version == 0), ids)
            if found != entry[side]:
                raise symbolic.SymbolicEngineError(
                    f"internal error: the reference evaluator does not confirm the checker on {example.text}: the "
                    f"checker has {entry[side]} for V{version + 1}, and the evaluator {found}"
                )
        if symbolic.is_in_request_region(region, entry["request"]) != inside:
            raise symbolic.SymbolicEngineError(f"internal error: {example.text} is no answer to the question")
        return example

    def difference(
        self, old: Any, new: Any, region: symbolic.Region, timeout_s: float | None = None
    ) -> symbolic.Answer | None:
        """An entry of the checker for a request of the region with other outcomes, or None."""
        answer = self._ask(old, new, ["not", region], [], timeout_s)
        entry = answer["obligations"]["non_regression"]
        return None if entry["holds"] else entry

    def find_change(self, region: symbolic.Region, timeout_s: float | None = None) -> Example | None:
        """A request of the region whose outcome changes, the text of the directives included."""
        entry = self.difference(*self.full, region, timeout_s)
        if entry is None:
            return None
        example = self._confirmed(entry, region, True, self.ids, old=0, new=1)
        if example.before == example.after:
            raise symbolic.SymbolicEngineError(f"internal error: {example.text} shows no change")
        return example

    def in_parallel(self, function: Callable[[Any], Any], items: Iterable[Any]) -> list[Any]:
        with ThreadPoolExecutor(_WORKERS) as pool:
            return list(pool.map(function, items))

    def find_changes(self, regions: Iterable[symbolic.Region], timeout_s: float | None = None) -> list[Example | None]:
        return self.in_parallel(lambda region: self.find_change(region, timeout_s), regions)

    def find(self, queries: Sequence[Query], timeout_s: float | None = None) -> list[Example | Undecided | None]:
        """For each query, a request of the region with another outcome, or None when there is none."""
        out: list[Example | Undecided | None] = [None] * len(queries)
        left = []
        for of_v1 in (True, False):
            chosen = [(index, query) for index, query in enumerate(queries) if query.of_v1 == of_v1]
            if not chosen:
                continue
            # Nothing is outside this delta, so the checker only looks at the queries
            safety = [
                {"region": query.region, "allowed": [
                    ["status" if a.kind == "status" else "proxy_pass", a.value, 0]
                    for a in query.answers if a.kind != "file" and a.redirected is not True
                ]}
                for _, query in chosen
            ]  # fmt: skip
            old, new = self.erased[::-1] if of_v1 else self.erased
            answer = self._ask(old, new, ["all"], safety, timeout_s)
            for (index, query), entry in zip(chosen, answer["obligations"]["safety"], strict=True):
                if not entry["holds"]:
                    version = 0 if of_v1 else 1
                    example = self._confirmed(entry, query.region, True, self._erased_ids, new=version, old=1 - version)
                    out[index] = example
                    if _covers(query.answers, example.outcome(of_v1)):
                        left.append((index, query, example))
        results = self.in_parallel(lambda item: self._find_indirect(item[1], item[2], timeout_s), left)
        for (index, _, _), result in zip(left, results, strict=True):
            out[index] = result
        return out

    def _find_indirect(self, query: Query, example: Example, timeout_s: float | None) -> Example | Undecided | None:
        """The same, when static files or internal redirects, as in `example`, are among the expected outcomes."""
        version = 0 if query.of_v1 else 1
        for answer in query.answers:
            if answer.redirected is not None and not {
                replace(answer, redirected=None), replace(answer, redirected=not answer.redirected)
            } & {*query.answers}:
                reason = f"the checker cannot tell whether every `{answer}` is one; `partial: true` may be needed"
                return Undecided(example, (), reason)
        answers = tuple(dict.fromkeys(replace(answer, redirected=None) for answer in query.answers))
        servers = self.irs[version].servers
        used = [
            index for index in range(self.count)
            if self._may_loop[version][index] and symbolic.is_in_request_region(
                query.region, {**example.raw, "server": index}
            )
        ]  # fmt: skip
        error = Answer("status", 500)
        if used and example.outcome(query.of_v1).via and error not in answers:
            return Undecided(example, (error,), "internal redirects may go on until nginx answers HTTP 500")
        altered = self._model([_altered(server, answers) for server in servers], self._erased_ids)
        entry = self.difference(self.erased[version], altered, query.region, timeout_s)
        if entry is None:
            return None
        found = self._confirmed(entry, query.region, True, self._erased_ids, old=version)
        if not _covers(answers, found.outcome(query.of_v1)):
            return found
        # This outcome is expected, and other ones of the same location are not
        missing: set[Answer] = set()
        server = servers[found.raw["server"]]
        visited = self.visited(found, query.of_v1)
        for loc in visited:
            if not loc.opaque and loc.root is not None and loc.upstream is None and not _serves_expected(loc, answers):
                missing |= {Answer("file", loc.root.dir), Answer("status", 301)}
            for page in loc.error_pages:
                if page.target[0] != "redirect":
                    missing |= {Answer("status", code) for code in _statuses_after_error(server, loc, page)}
        new = tuple(sorted((a for a in missing if a not in answers), key=_answer_key))
        return Undecided(found, new, f"the same location may also give {_answers_text(new)}")

    def visited(self, example: Example, of_v1: bool) -> list[NginxLocation]:
        """The locations that a request goes through."""
        server = self.irs[0 if of_v1 else 1].servers[example.raw["server"]]
        request = symbolic.decode_request(example.raw, self.ids)
        state = nginx._State(example.raw["path"], request.method)
        out: list[NginxLocation] = []
        while len(out) <= nginx._MAX_REDIRECTS:
            loc = (
                server.find_named(state.name) if state.name is not None
                else server.select_uri(state.uri, request.oracle(state))
            )  # fmt: skip
            if loc is None:
                break
            out.append(loc)
            result = loc.step(request, state)
            if isinstance(result, nginx.Outcome):
                break
            state = result
        return out

    # --- Claims about changes

    def check_directives(
        self, change: Change, region: symbolic.Region, timeout_s: float | None = None
    ) -> Example | None:
        """
        A request whose outcomes differ by more than the directives of the change, or None. If the change is partial,
        a directive of either list may also be in both versions.
        """
        assert change.directives is not None
        both = change.directives[0] + change.directives[1]
        numbers: dict[Any, int] = {(): 0}
        ids = [
            _Ids(
                self.ids,
                lambda text, left_out=frozenset(texts): tuple(i for i in _directives_of(text) if i[1] not in left_out),
                numbers,
            )
            for texts in ((both, both) if change.partial else change.directives)
        ]
        models = [
            self._model([server.routes for server in ir.servers], table) for ir, table in zip(self.irs, ids, strict=True)
        ]
        entry = self.difference(*models, region, timeout_s)
        if entry is None:
            return None
        example = self._confirmed(entry, region, True, ids[0], old=0)
        return self._confirmed(entry, region, True, ids[1], new=1) and example

    def check_replacement(self, change: Change, region: symbolic.Region, timeout_s: float | None = None) -> bool:
        """
        Whether every request that changes goes from the only outcome of `before` to the only one of `after`: V1
        with one put in the place of the other is then V2.
        """
        if len(change.before) != 1 or len(change.after) != 1:
            return False
        ((old,), (new,)) = change.before, change.after
        if old.kind != new.kind or old.kind == "file" or (old.redirected, new.redirected) != (None, None):
            return False

        def status(code: Any) -> Any:
            return new.value if old.kind == "status" and code == old.value else code

        servers = []
        for server in self.irs[0].servers:
            routes = []
            for loc in server.routes:
                program = tuple(
                    (instr[0], status(instr[1]), *instr[2:]) if instr[0] == "ret" and not instr[3] else instr
                    for instr in loc.program
                )
                moved = replace(loc, program=program, return_status=status(loc.return_status))
                if old.kind == "proxy" and loc.upstream == old.value:
                    moved.upstream = new.value
                routes.append(moved)
            servers.append(routes)
        # An opaque location keeps its context, since nothing is known about its outcome
        models = []
        ids = _Ids(self.ids, lambda text: text if text in opaque else "", {"": 0})
        opaque = {loc.context for ir in self.irs for server in ir.servers for loc in server.routes if loc.opaque}
        for routes_of in (servers, [server.routes for server in self.irs[1].servers]):
            models.append(self._model(routes_of, ids))
        return self.difference(*models, region, timeout_s) is None


def _answer_key(answer: Answer) -> tuple[Any, ...]:
    return ("proxy", "file", "status").index(answer.kind), answer.value or 0 if answer.kind == "status" else 0, str(answer)


# --- Verification -----------------------------------------------------------------------------


def _answer_json(answer: Answer) -> dict[str, Any]:
    """An outcome, as the request `nginx_intent` holds it."""
    value = (answer.value or "") if answer.kind == "file" else answer.value
    out: dict[str, Any] = {answer.kind: value}
    if answer.redirected is not None:
        out["redirected"] = answer.redirected
    return out


def _header_json(header: Header) -> dict[str, Any]:
    """The fields of a change or of an exception, with their values resolved, for `nginx_intent`."""
    out: dict[str, Any] = {}
    if "server" in header:
        out["server"] = [*header["server"]]
    for key, is_prefix in (("path", False), ("path_prefix", True)):
        if paths := [path for prefix, path in header.get("paths", ()) if prefix == is_prefix]:
            out[key] = paths
    if "method" in header:
        out["method"] = [*header["method"]]
    if "authenticated" in header:
        out["authenticated"] = header["authenticated"]
    if "body" in header:
        lo, hi = header["body"]
        if lo:
            out["body_larger_than"] = lo - 1
        if hi is not None:
            out["body_up_to"] = hi
    if "client" in header:
        out["client"] = [[lo, hi] for lo, hi in header["client"]]
    return out


def _directive_tables(evo: Evolution, left_out: tuple[tuple[str, ...], tuple[str, ...]]) -> list[list[list[int]]]:
    """
    For V1 and V2, the context id of each text of the model, and the number of the text without the directives
    left out: two texts get the same number when they only differ by these directives.
    """
    numbers: dict[Any, int] = {(): 0}
    tables = []
    for texts in left_out:
        skipped = frozenset(texts)
        tables.append([
            [number, numbers.setdefault(tuple(i for i in _directives_of(text) if i[1] not in skipped), len(numbers))]
            for text, number in evo.ids._contexts.items()
        ])  # fmt: skip
    return tables


def _relabelled(outcome: dict[str, Any], table: list[list[int]]) -> dict[str, Any]:
    """An outcome of the checker with its context ids renamed by a table."""
    names = {number: name for number, name in table}
    via = [[names.get(ctx, ctx), cause] for ctx, cause in outcome["via"]]
    return {**outcome, "ctx": names.get(outcome["ctx"], outcome["ctx"]), "via": via}


# The largest size (`ChangesProblem.kernel_obstacle`) for which the kernel engine evaluates the checker of
# an Nginx intent with `changes` whose configurations the certificate checker does not read (a location
# that is not direct). The certificate path has its own bounds (`product_cert.MAX_KERNEL_CERT_ENTRIES`,
# `product_cert.MAX_KERNEL_CERT_PAIRS`). Both measured on the fixtures of `tests/test_infer_nginx.py`,
# see `docs/diffprove-check.md`
MAX_KERNEL_CHANGES_SIZE = 7

_METHODS = ("GET", "POST", "PUT", "DELETE", "HEAD", "OPTIONS", "PATCH")


def _lean_char(char: str) -> str:
    if char in "'\\":
        return f"'\\{char}'"
    if ord(char) < 0x20 or ord(char) == 0x7F:
        return f"'\\x{ord(char):02x}'"
    return f"'{char}'"


def _request_to_lean(raw: dict[str, Any]) -> str:
    """A request of the checker (`Cli.requestJson`), as a `SymHttpRequest`."""
    method = raw["method"]
    method_term = f".{method}" if method in _METHODS else f"(.other {symbolic.lean_string(method)})"
    strings = lambda values: "[" + ", ".join(map(symbolic.lean_string, values)) + "]"  # noqa: E731
    at = ", ".join(f"({number}, {symbolic.lean_string(uri)})" for number, uri in raw["matching_at"])
    return (
        f"{{ path := [{', '.join(map(_lean_char, raw['path']))}], method := {method_term}, "
        f"bodySize := {raw['body_size']}, hasContentLength := {str(raw['has_content_length']).lower()}, "
        f"hasAuth := {str(raw['has_auth']).lower()}, clientAddr := {raw['client_address']}, server := {raw['server']}, "
        f"files := {strings(raw['files'])}, dirs := {strings(raw['directories'])}, regexes := {raw['matching']}, "
        f"regexAts := [{at}] }}"
    )


class ChangesProblem(symbolic.Problem):
    """An intent with `changes`. `symbolic.check` calls `verify`, since one request is not enough."""

    writes_lean = True      # `verify` takes the path of the Lean file of the kernel engine

    domain = prefix = "nginx"

    def __init__(self, v1: Path, v2: Path, intent: Path) -> None:
        self.evo = Evolution(v1, v2)
        self.intent = parse_intent(yaml.safe_load(intent.read_text(encoding="utf-8")), self.evo.irs, v2.name)
        self.claims = []

    @classmethod
    def of(cls, evo: Evolution, intent: Intent) -> ChangesProblem:
        problem = cls.__new__(cls)
        problem.evo, problem.intent, problem.claims = evo, intent, []
        return problem

    def verify(
        self, engine: str, timeout_s: float | None = None, keep_lean: Path | None = None
    ) -> symbolic.SymbolicReport:
        """
        The report of the checker: compiled, or with `symbolic.KERNEL` evaluated by the Lean kernel
        (`symbolic.kernel_answer`), whose counterexamples the kernel checks too (`counterexample_theorems`).
        """
        started = time.perf_counter()
        runs: list[symbolic.KernelAnswer] = []

        def ask(request: dict[str, Any]) -> symbolic.Answer:
            if engine != symbolic.KERNEL:
                return symbolic.run_checker(request, timeout_s)
            run, reason = product_cert.cert_kernel_answer(
                request, _request_to_lean, timeout_s, keep_lean, self.counterexample_theorems
            )
            if run is None:
                if obstacle := self.kernel_obstacle():
                    raise OutsideFragment(f"{reason}; {obstacle}")
                run = symbolic.kernel_answer(self.domain, request, timeout_s, keep_lean, self.counterexample_theorems)
            runs.append(run)
            return run.answer

        try:
            results = self._obligations(ask)
        except (OutsideFragment, symbolic.KernelTimeout) as exc:
            elapsed_ms = (time.perf_counter() - started) * 1000.0
            return symbolic._unsupported_report(self, engine, str(exc), elapsed_ms)
        elapsed_ms = (time.perf_counter() - started) * 1000.0
        passed = all(result.passed for result in results)
        report = symbolic.SymbolicReport(self.domain, passed, elapsed_ms, results, engine=engine)
        if runs:
            symbolic.with_kernel_run(report, runs[-1], self.kernel_names)
        return report

    def kernel_obstacle(self) -> str:
        """
        Why the kernel would not evaluate the checker on this intent in a bounded time: the size of the
        configurations (`symbolic.NginxProblem.kernel_obstacle`), with the paths of the changes.
        """
        routes = [loc for ir in self.evo.irs for server in ir.servers for loc in server.routes]
        paths = {nginx._to_bytes(loc.path_prefix) for loc in routes}
        for change in self.intent.changes:
            for header in (change.header, *change.exceptions):
                paths |= {nginx._to_bytes(path) for _, path in header.get("paths", ())}
        size = sum(map(len, paths))
        size += symbolic.DIRECTIVE_SIZE * len({
            (loc.path_prefix, what)
            for loc in routes
            for what in ("root", "try_files", "program", "limit_except", "error_pages")
            if getattr(loc, what)
        })  # fmt: skip
        if size <= MAX_KERNEL_CHANGES_SIZE:
            return ""
        return (
            f"the configuration is too large for an evaluation in the kernel (size {size}, limit "
            f"{MAX_KERNEL_CHANGES_SIZE}); the compiled checker accepts it, see the engine `compiled`"
        )

    def counterexample_theorems(self, answer: symbolic.Answer) -> list[tuple[str, str, str]]:
        """
        For an answer of the checker, a theorem for each request that shows a rejected obligation:
        `KernelRun.NgCounterexample`, proved by the kernel on the concrete request. Their names are those
        of the obligations of the report, with `_counterexample` (`kernel_names` maps them back).
        """
        entries = iter(answer.get("obligations", []))
        found: list[tuple[str, str, symbolic.Answer]] = []      # obligation, claim, entry with the request
        lists = {"from": ".before", "to": ".after", "both": ".both"}
        for index, change in enumerate(self.intent.changes):
            name = f"nginx_change_{index + 1}"
            if change.directives is not None:
                entry = next(entries)
                found.append((f"{name}_directives", f"(.directives {index})", entry))
            elif change.partial:
                entry = next(entries)
                if not entry.get("replacement"):
                    for key, of_v1 in (("baseline", True), ("safety", False)):
                        part = entry[key]
                        claim = f"(.decides {str(of_v1).lower()} {index} {lists[part['allowed']]})"
                        found.append((f"{name}_{key}", claim, part))
            else:
                for key, of_v1 in (("baseline", True), ("safety", False)):
                    part = next(entries)
                    claim = f"(.decides {str(of_v1).lower()} {index} {lists[part['allowed']]})"
                    found.append((f"{name}_{key}", claim, part))
            next(entries)       # the effect
        for index, _ in enumerate(self.intent.invariants):
            found.append((f"nginx_security_invariant_{index + 1}", f"(.invariant {index})", next(entries)))
        found.append(("nginx_non_regression", ".regression", next(entries)))

        theorems: list[tuple[str, str, str]] = []
        self.kernel_names: dict[str, str] = {}
        for obligation, claim, entry in found:
            if entry.get("holds", True) or "request" not in entry:
                continue
            name = f"{obligation}_counterexample"
            self.kernel_names[name] = obligation
            source = "\n".join([
                f"def {name}_request : NginxSym.SymHttpRequest :=",
                f"  {_request_to_lean(entry['request'])}",
                "",
                f"theorem {name} : NgCounterexample req {claim} {name}_request :=",
                "  ngCounterexample_of (by decide +kernel)",
            ])  # fmt: skip
            theorems.append((name, source, f"The request of {obligation}, checked by the kernel"))
        return theorems

    def request(self) -> dict[str, Any]:
        """
        The request `nginx_intent`: the intent with its values resolved. The checker states its claims and
        translates them to searches in Lean (`Intent.lean`, `CliSpec.nginxIntent_complete`).
        """
        evo = self.evo
        changes = []
        for change in self.intent.changes:
            entry = {
                **_header_json(change.header), "except": [_header_json(h) for h in change.exceptions],
                "partial": change.partial,
            }  # fmt: skip
            if change.directives is not None:
                removed, added = change.directives
                tables = _directive_tables(evo, (removed + added, removed + added) if change.partial else change.directives)
                entry["directives"] = {
                    "removed": [*removed], "added": [*added], "old_contexts": tables[0], "new_contexts": tables[1],
                }  # fmt: skip
            else:
                entry["from"] = [_answer_json(a) for a in change.before]
                entry["to"] = [_answer_json(a) for a in change.after]
            changes.append(entry)
        invariants = [
            {"server": server, "path": nginx._to_bytes(path), "unauthenticated_status": status,
             "max_body_bytes": self._limit(server, path)}
            for server, path, status in self.intent.invariants
        ]  # fmt: skip
        intent = {"changes": changes, "security_invariants": invariants}
        return {"kind": "nginx_intent", "old": evo.full[0], "new": evo.full[1], "intent": intent}

    def _obligations(self, ask: Callable[[dict[str, Any]], symbolic.Answer]) -> list[ObligationResult]:
        """The obligations of the answer, each request of which is evaluated again here."""
        evo, changes = self.evo, self.intent.changes
        answer = ask(self.request())
        if answer["status"] == "unsupported":
            raise OutsideFragment(answer["reason"])
        entries = iter(answer["obligations"])
        regions = [change.region(evo.count) for change in changes]
        results: list[ObligationResult] = []

        def add(name: str, stage: str, description: str, passed: bool, example: str = "", detail: str = "") -> None:
            results.append(ObligationResult(name, stage, description, passed, "" if passed else detail, example))

        def claim(name: str, stage: str, text: str, entry: dict[str, Any], region: symbolic.Region,
                  answers: Answers, of_v1: bool) -> None:  # fmt: skip
            example = ""
            if not entry["holds"]:
                found = evo._confirmed(entry, region, True, evo.ids, old=0, new=1)
                if _covers(answers, found.outcome(of_v1)):
                    raise symbolic.SymbolicEngineError(f"internal error: {found.text} gives an expected outcome")
                example = (
                    f"{found.text} -> {'V1' if of_v1 else 'V2'}={found.outcome(of_v1)} (expected "
                    f"{_answers_text(answers)}), by {self._decider(found, of_v1)}"
                )
            add(name, stage, text, entry["holds"], example, "violated")

        for index, (change, region) in enumerate(zip(changes, regions, strict=True), start=1):
            name, text = f"nginx_change_{index}", f"Change {index}, {change.describe(evo.names)}"
            both = tuple(dict.fromkeys((*change.before, *change.after)))
            if change.directives is not None:
                entry = next(entries)
                example = ""
                if not entry["holds"]:
                    other = evo._confirmed(entry, region, True, evo.ids, old=0, new=1)
                    removed, added = change.directives
                    tables = _directive_tables(evo, (removed + added,) * 2 if change.partial else change.directives)
                    if _relabelled(entry["old"], tables[0]) == _relabelled(entry["new"], tables[1]):
                        raise symbolic.SymbolicEngineError(f"internal error: {other.text} shows no other directives")
                    example = f"{other.text} -> {_change_text(other)}"
                removed, added = (", ".join(f"`{item}`" for item in texts) or "nothing" for texts in change.directives)
                add(
                    f"{name}_directives", symbolic.SAFETY,
                    f"{text}: V1 and V2 have the same outcome, and only differ by the text of directives that the model "
                    f"does not interpret: {removed} removed, {added} added"
                    + (" (partial change: some requests may keep theirs)" if change.partial else ""),
                    entry["holds"], example, "violated",
                )  # fmt: skip
            elif change.partial:
                entry = next(entries)
                lists = {"from": change.before, "to": change.after, "both": both}
                first, second = entry["baseline"], entry["safety"]
                if entry["holds"] != (entry["replacement"] or (first["holds"] and second["holds"])):
                    raise symbolic.SymbolicEngineError("internal error: the claims of a partial change do not agree")
                if entry["replacement"]:
                    add(
                        f"{name}_replacement", symbolic.SAFETY,
                        f"{text}: every request that changes goes from {_answers_text(change.before)} to "
                        f"{_answers_text(change.after)}, and the others keep their outcome, possibly under other "
                        "directives (partial change)", True,
                    )  # fmt: skip
                else:
                    weaker = " (partial change: some requests may keep their outcome)"
                    for key, stage, version, part in (
                        ("baseline", BASELINE, "V1", first), ("safety", symbolic.SAFETY, "V2", second)
                    ):
                        answers = lists[part["allowed"]]
                        claim(f"{name}_{key}", stage, f"{text}: {version} gives {_answers_text(answers)}{weaker}", part,
                              region, answers, version == "V1")  # fmt: skip
            else:
                for key, stage, version, answers in (
                    ("baseline", BASELINE, "V1", change.before), ("safety", symbolic.SAFETY, "V2", change.after)
                ):
                    claim(f"{name}_{key}", stage, f"{text}: {version} gives {_answers_text(answers)}", next(entries),
                          region, answers, version == "V1")  # fmt: skip
            entry = next(entries)
            description = f"Change {index} has an effect"
            if entry["holds"]:
                effect = evo._confirmed(entry, region, True, evo.ids, old=0, new=1)
                if effect.before == effect.after:
                    raise symbolic.SymbolicEngineError(f"internal error: {effect.text} shows no change")
                description += f": {effect.text} -> {_change_text(effect)}"
            add(f"{name}_effectiveness", symbolic.EFFECTIVENESS, description, entry["holds"],
                detail="no request of the region changes")  # fmt: skip

        for index, invariant in enumerate(self.intent.invariants, start=1):
            entry = next(entries)
            description, parts = self._invariant(*invariant)
            example = ""
            if not entry["holds"]:
                part = next((q for q in parts if symbolic.is_in_request_region(q.region, entry["request"])), parts[0])
                found = evo._confirmed(entry, part.region, True, evo.ids, old=0, new=1)
                if _covers(part.answers, found.after):
                    raise symbolic.SymbolicEngineError(f"internal error: {found.text} gives an expected outcome")
                example = (
                    f"{found.text} -> V2={found.after} (expected {_answers_text(part.answers)}), "
                    f"by {self._decider(found, False)}"
                )
            add(f"nginx_security_invariant_{index}", symbolic.SAFETY, description, entry["holds"], example, "violated")

        entry = next(entries)
        example = ""
        if not entry["holds"]:
            outside = evo._confirmed(entry, ["and", evo.possible, *(["not", r] for r in regions)], True, evo.ids,
                                     old=0, new=1)  # fmt: skip
            if outside.before == outside.after:
                raise symbolic.SymbolicEngineError(f"internal error: {outside.text} shows no change")
            example = f"{outside.text} -> {_change_text(outside)} (unintended change)"
        add(
            "nginx_non_regression", symbolic.NON_REGRESSION,
            "Every request outside the changes keeps its outcome, for all paths, methods, sizes, clients and files",
            entry["holds"], example, "violated",
        )  # fmt: skip
        expected = "certified" if all(result.passed for result in results) else "counterexample"
        if next(entries, None) is not None or answer["status"] != expected:
            raise symbolic.SymbolicEngineError("internal error: the answer of the checker does not match the intent")
        return results

    def _limit(self, server: int, path: str) -> int | None:
        """The body limit of the location of an invariant in V2, as the proof engine finds it."""
        after = self.evo.irs[1].servers[server]
        loc = after.select_definite(path) or nginx._static_location(after, path)
        return loc.max_body_bytes if loc is not None else None

    def _invariant(self, server: int, path: str, status: int) -> tuple[str, list[Query]]:
        """The claim, as the report describes it and as the requests it shows are checked again."""
        limit = self._limit(server, path)
        region = ["and", _POSSIBLE, ["server", server], ["path", nginx._to_bytes(path)], ["has_auth", False]]
        refused, too_large = (Answer("status", code, False) for code in (status, 413))
        description = f"Unauthenticated requests to `{path}` get HTTP {status}"
        if limit is None:
            return f"{description} for any body size", [Query(region, (refused,))]
        return f"{description}, or possibly HTTP 413 when the body is over {limit:,} B", [
            Query([*region, ["body_size", 0, limit]], (refused,)),
            Query([*region, ["body_size", limit + 1, None]], (refused, too_large)),
        ]

    def _decider(self, example: Example, of_v1: bool) -> str:
        return _location_text(next(iter(self.evo.visited(example, of_v1)), None))

    # `verify` does without the other parts of `Problem`
    def replay(self, entry: symbolic.Answer) -> symbolic.Example:
        raise NotImplementedError

    def in_region(self, region: symbolic.Region, value: Any) -> bool:
        raise NotImplementedError

    def decision_text(self, decision: symbolic.Decision) -> str:
        raise NotImplementedError

    def lean_source(self, kind: str) -> str:
        raise NotImplementedError


def _change_text(example: Example) -> str:
    before, after = example.before, example.after
    if str(before) != str(after):
        return f"V1={before}, V2={after}"
    texts = [" ".join(_texts_of(outcome)) for outcome in (before, after)]
    return f"{after} in V1 and V2, under different directives: {nginx._text_change(*texts)}"


def _location_text(loc: NginxLocation | None) -> str:
    if loc is None:
        return "no location"
    modifier = f"{loc.kind} " if loc.kind not in (PREFIX, nginx.NAMED) else ""
    return f"`location {modifier}{loc.path_prefix}`"


# --- Inference --------------------------------------------------------------------------------


_OTHER = "*"                        # stands for the methods that no version names
_ATOM_FIELDS = ("body", "method", "client", "authenticated", "server", "paths")
Selection = dict[str, tuple[Any, ...]]      # the classes of values of each field


class _Classes:
    """
    The classes of requests that the two versions name: in each field, values that no static part of a location tells
    apart. A path is in the class of its exact location or, if there is none, of its longest prefix.
    """

    def __init__(self, irs: tuple[NginxIR, NginxIR]) -> None:
        servers = [server for ir in irs for server in ir.servers]
        locations = [loc for server in servers for loc in server.routes if not loc.opaque]
        places = {
            (loc.kind != EXACT, nginx._to_bytes(loc.path_prefix))
            for server in servers for loc in server.routes
            if loc.kind in nginx._STATIC_KINDS and loc.path_prefix.startswith("/")
        }  # fmt: skip
        limits = {loc.max_body_bytes for loc in locations} - {None}
        starts = sorted({0, *(limit + 1 for limit in limits)})
        methods = {"GET", "HEAD", "POST", *(m for loc in locations if loc.limit_except for m in loc.limit_except.methods)}
        for condition in (instr[2] for loc in locations for instr in loc.program if instr[0] == "branch"):
            if condition[0] == "equal" and condition[1] == (("method",),) and (text := _constant(condition[2])):
                methods.add(text)
        rules = [r for loc in locations for r in (*loc.rules, *(loc.limit_except.rules if loc.limit_except else ()))]
        cuts = sorted({0, MAX_IP + 1, *(cut for r in rules if r.range for cut in (r.range[0], r.range[1] + 1))})
        self.values: Selection = {
            "server": tuple(range(len(irs[0].servers))),
            "paths": tuple(sorted(places | {(True, "/")}, key=lambda place: (place[1], not place[0]))),
            "body": tuple(
                (lo, hi - 1 if hi is not None else None) for lo, hi in itertools.zip_longest(starts, starts[1:])
            ),
            "method": (*sorted(methods), _OTHER),
            "client": tuple((lo, hi - 1) for lo, hi in itertools.pairwise(cuts)),
            "authenticated": (False, True),
        }  # fmt: skip
        self._parents = {place: self._parent(place) for place in self.values["paths"]}

    def _parent(self, place: Place) -> Place | None:
        """The place that has the requests of `place` when it is not named."""
        prefix, path = place
        above = [
            other for other in self.values["paths"]
            if other[0] and path.startswith(other[1]) and (other[1] != path or not prefix)
        ]  # fmt: skip
        return max(above, key=lambda other: len(other[1]), default=None)

    def of(self, raw: symbolic.Answer) -> Selection:
        """The class of a request."""
        place = (False, raw["path"])
        if place not in self._parents:
            place = self._parent(place) or (True, "/")
        return {
            "server": (raw["server"],),
            "paths": (place,),
            "body": tuple(v for v in self.values["body"] if v[0] <= raw["body_size"] and (v[1] is None or raw["body_size"] <= v[1])),
            "method": (raw["method"] if raw["method"] in self.values["method"] else _OTHER,),
            "client": tuple(v for v in self.values["client"] if v[0] <= raw["client_address"] <= v[1]),
            "authenticated": (raw["has_auth"],),
        }  # fmt: skip

    def joined(self, name: str, current: tuple[Any, ...], holding: set[Any]) -> tuple[Any, ...]:
        """The values of `holding` that one change can have with `current`, which is in it."""
        values = self.values[name]
        if name == "body":
            start = end = values.index(current[0])
            while start > 0 and values[start - 1] in holding:
                start -= 1
            while end + 1 < len(values) and values[end + 1] in holding:
                end += 1
            return values[start : end + 1]
        if name != "paths":
            return tuple(value for value in values if value in holding)
        # Exceptions are removed from the whole region, so no place of it may be under one of them
        trees: dict[Place, list[Place]] = {}
        for place in values:
            if place in holding:
                root = place
                while (parent := self._parents[root]) in holding:
                    root = parent
                trees.setdefault(root, []).append(place)
        first = next(root for root, places in trees.items() if current[0] in places)
        chosen = list(trees.pop(first))
        for places in trees.values():
            if self._are_compatible([*chosen, *places]):
                chosen += places
        return tuple(place for place in values if place in chosen)

    def _exceptions(self, places: Iterable[Place]) -> list[Place]:
        chosen = {*places}
        return [p for p in self.values["paths"] if p not in chosen and self._parents[p] in chosen]

    def _are_compatible(self, places: list[Place]) -> bool:
        under = [path for prefix, path in self._exceptions(places) if prefix]
        return not any(place[1].startswith(path) for place in places for path in under if self._parents[place] not in places)

    def header(self, selection: Selection) -> tuple[Header, tuple[Header, ...]]:
        """The fields and the exceptions for these classes."""
        header: Header = {}
        exceptions: list[Header] = []
        for name in ("server", "paths", "method", "authenticated", "body", "client"):
            chosen, values = selection[name], self.values[name]
            if len(chosen) == len(values):
                continue
            rest = tuple(value for value in values if value not in chosen)
            match name:
                case "paths":
                    roots = tuple(p for p in chosen if self._parents[p] not in chosen)
                    if roots != ((True, "/"),):
                        header["paths"] = roots
                    if left_out := self._exceptions(chosen):
                        exceptions.append({"paths": tuple(left_out)})
                case "method" if _OTHER in chosen:
                    exceptions.append({"method": rest})
                case "client":
                    inside, outside = _union(chosen), _union(rest)
                    sizes = [len(v) if isinstance(v := field_value("source_cidr", r), list) else 1 for r in (inside, outside)]
                    if sizes[0] <= sizes[1]:
                        header["client"] = inside
                    else:
                        exceptions.append({"client": outside})
                case "body":
                    header["body"] = (chosen[0][0], chosen[-1][1])
                case "authenticated":
                    header["authenticated"] = chosen[0]
                case _:
                    header[name] = chosen
        return header, tuple(exceptions)


class _Inference:
    # V1 only gives outcomes of `from`, V2 only those of `to`, or one outcome replaces another one
    _WAYS = ("from", "to", "replacement")

    def __init__(self, evo: Evolution, max_changes: int) -> None:
        self.evo, self.max_changes = evo, max_changes
        self.classes = _Classes(evo.irs)
        self.changes: list[Change] = []

    def run(self) -> list[Change]:
        while (example := self.evo.find_change(self._outside(self.changes))) is not None:
            self.changes.append(self._generalise(example))
            if len(self.changes) > self.max_changes:
                self._drop_redundant()      # one of them may be covered by the others
            if len(self.changes) > self.max_changes:
                found = "; ".join(
                    f"({index}) {change.describe(self.evo.names)}: {change.outcomes_text()}"
                    for index, change in enumerate(_sorted_changes(self.changes), start=1)
                )
                raise ValueError(
                    f"The difference needs more than {self.max_changes} changes, so no intent is written. Raise "
                    f"`--max-changes`, or compare versions that are closer. Changes found so far: {found}"
                )
        self._drop_redundant()
        return _sorted_changes(self.changes)

    def _outside(self, changes: Iterable[Change]) -> symbolic.Region:
        return ["and", self.evo.possible, *(["not", change.region(self.evo.count)] for change in changes)]

    def _drop_redundant(self) -> None:
        """Remove the changes without any request of their own that changes, the least precise ones first."""
        for change in sorted(self.changes, key=lambda c: (c.directives is None, not c.partial, -len(c.header))):
            others = [
                other for other in self.changes
                if other is not change and (not other.partial or change.partial or change.directives is not None)
            ]  # fmt: skip
            region = ["and", change.region(self.evo.count), self._outside(others)]
            if others and self.evo.find_change(region) is None:
                self.changes = [other for other in self.changes if other is not change]

    # --- One change

    def _generalise(self, example: Example) -> Change:
        """A change that holds the request of the example, for as many classes of requests as possible."""
        for outcome, version in ((example.before, "V1"), (example.after, "V2")):
            if outcome.text == nginx.UNMODELED:
                loc = self.evo.visited(example, version == "V1")[-1]
                raise ValueError(
                    f"Cannot infer an intent: the outcome of {_location_text(loc)} is not modeled in {version} "
                    f"({loc.opaque_reason}), and its directives, or those around it, change"
                )
        selection = self.classes.of(example.raw)
        try:
            change, selection, way = self._describe(example, selection)
        except OutsideFragment:
            # The checker has requests whose method is another one with the name GET. It gives no answer when
            # they are the only ones that do not follow a statement about GET, as with static files
            change, selection, way = self._describe(example, {**selection, "method": self.classes.values["method"]})
        for name in _ATOM_FIELDS:
            others = [value for value in self.classes.values[name] if value not in selection[name]]
            tries = [self._with(change, {**selection, name: (value,)}) for value in others]
            holding = {value for value, holds in zip(others, self._hold_each(tries, way), strict=True) if holds}
            holding |= {*selection[name]}
            selection = {**selection, name: self.classes.joined(name, selection[name], holding)}
        return self._with(change, selection)

    def _with(self, change: Change, selection: Selection) -> Change:
        header, exceptions = self.classes.header(selection)
        return replace(change, header=header, exceptions=exceptions)

    def _give(self, regions: list[symbolic.Region], before: Answers, after: Answers) -> list[bool]:
        """Whether V1 only has the outcomes `before` in each region, and V2 only `after`."""
        found = self.evo.find([Query(r, before, True) for r in regions] + [Query(r, after) for r in regions])
        return [old is None and new is None for old, new in zip(found[: len(regions)], found[len(regions) :], strict=True)]

    def _hold(self, changes: list[Change], way: str = "", widened: bool = False) -> list[bool]:
        """
        Whether each change is true. One that some requests do not follow needs an effect too. A partial change
        is verified in one `way` (`_WAYS`), the same one for all its classes of requests.
        """
        if not changes:
            return []
        evo, first = self.evo, changes[0]       # they only differ by their regions
        regions = [change.region(evo.count) for change in changes]
        if first.directives is not None:
            holds = evo.in_parallel(lambda region: evo.check_directives(first, region) is None, regions)
            if first.partial:
                whole = replace(first, partial=False)
                exact = evo.in_parallel(lambda region: evo.check_directives(whole, region) is None, regions)
                holds = [a and not b for a, b in zip(holds, exact, strict=True)]
        else:
            both = tuple(dict.fromkeys((*first.before, *first.after)))
            if not first.partial:
                return self._give(regions, first.before, first.after)
            match way:
                case "from":
                    holds = self._give(regions, first.before, both)
                case "to":
                    holds = self._give(regions, both, first.after)
                case _:
                    holds = evo.in_parallel(lambda region: evo.check_replacement(first, region), regions)
            if widened:
                # A change that is not partial says more about the requests that all change
                old = tuple(a for a in first.before if a not in first.after)
                new = tuple(a for a in first.after if a not in first.before)
                holds = [a and not b for a, b in zip(holds, self._give(regions, old, new), strict=True)]
        effects = iter(evo.find_changes(region for region, held in zip(regions, holds, strict=True) if held))
        return [held and next(effects) is not None for held in holds]

    def _hold_each(self, changes: list[Change], way: str) -> list[bool]:
        """The same for wider changes. One for which the checker gives no answer does not count as true."""

        def holds(change: Change) -> bool:
            try:
                return self._hold([change], way, True) == [True]
            except OutsideFragment:
                return False

        try:
            return self._hold(changes, way, True)
        except OutsideFragment:
            return self.evo.in_parallel(holds, changes)

    def _way(self, change: Change) -> str | None:
        """How a change is true, None if it is not."""
        ways = self._WAYS if change.partial else ("",)
        return next((way for way in ways if self._hold([change], way) == [True]), None)

    def _describe(self, example: Example, selection: Selection) -> tuple[Change, Selection, str]:
        """What changes for the class of the example, perhaps without its method, and in which way it is verified."""
        before, after = example.before, example.after
        region = self._with(Change({}), selection).region(self.evo.count)
        if before.text == after.text:
            if _same_causes(example):
                for partial in (False, True):
                    # The other requests of the class may be under other directives that differ too
                    other: Example | None = example
                    directives: tuple[tuple[str, ...], tuple[str, ...]] = ((), ())
                    while other is not None and other.before.text == other.after.text and _same_causes(other):
                        found = _directive_change(other.before, other.after)
                        wider = tuple(tuple(dict.fromkeys(a + b)) for a, b in zip(directives, found, strict=True))
                        if wider == directives:
                            break
                        directives = wider
                        change = Change({}, partial=partial, directives=directives, witnesses=(example,))
                        other = self.evo.check_directives(change, region)
                    if other is None:
                        return self._with(change, selection), selection, ""
            elif bool(before.via) != bool(after.via) and before.path is None:
                old, new = (replace(_answer_of(o), redirected=bool(o.via)) for o in (before, after))
                change = self._with(Change({}, (old,), (new,), partial=True, witnesses=(example,)), selection)
                if (way := self._way(change)) is not None:
                    return change, selection, way
            # The outcome changes for other requests of the class

        sets = [self._outcomes(example, region, of_v1) for of_v1 in (True, False)]
        if any(answer.kind == "file" for answers in sets for answer in answers):
            # Files are only for some methods, so the other ones are part of the same change
            wide = {**selection, "method": self.classes.values["method"]}
            wide_region = self._with(Change({}), wide).region(self.evo.count)
            wide_sets = [self._outcomes(example, wide_region, of_v1) for of_v1 in (True, False)]
            if {*sets[0]} & {*sets[1]} or not {*wide_sets[0]} & {*wide_sets[1]}:
                selection, sets = wide, wide_sets
        for old, new, partial in self._descriptions(example, *sets):
            change = self._with(Change({}, old, new, partial=partial, witnesses=(example,)), selection)
            if (way := self._way(change)) is not None:
                return change, selection, way
        raise self._failure(example, "the outcomes of the requests to the same location differ in too many ways")

    def _failure(self, example: Example, reason: str) -> ValueError:
        return ValueError(
            f"Cannot infer an intent: no description of the change was found for {example.text} -> "
            f"{_change_text(example)}, because {reason}"
        )

    def _descriptions(self, example: Example, old: Answers, new: Answers) -> Iterable[tuple[Answers, Answers, bool]]:
        if not {*old} & {*new}:
            yield old, new, False
            return
        first, second = (next(a for a in answers if a.covers(outcome)) for answers, outcome in
                         ((old, example.before), (new, example.after)))  # fmt: skip
        if first != second:
            yield (first,), (second,), True
        rest = [tuple(a for a in answers if a not in others) for answers, others in ((old, new), (new, old))]
        if len(old) == 1 and rest[1]:
            yield old, rest[1], True
        if len(new) == 1 and rest[0]:
            yield rest[0], new, True
        if old != new or len(old) > 1 or old[0].kind == "file":
            yield old, new, True

    def _outcomes(self, example: Example, region: symbolic.Region, of_v1: bool) -> Answers:
        """All the outcomes of a version in a region."""
        answers: dict[Answer, None] = {}
        while len(answers) <= _MAX_OUTCOMES:
            (found,) = self.evo.find([Query(region, tuple(answers), of_v1)])
            if found is None:
                return tuple(sorted(answers, key=_answer_key))
            if isinstance(found, Undecided):
                if not found.missing:
                    break
                answers.update(dict.fromkeys(found.missing))
                continue
            outcome = found.outcome(of_v1)
            if outcome.text == nginx.UNMODELED:
                raise self._failure(example, f"{_location_text(self.evo.visited(found, of_v1)[-1])} is not modeled")
            answer = _answer_of(outcome)
            if answer.kind == "file":
                root = self.evo.visited(found, of_v1)[-1].root
                answer = Answer("file", root.dir if root is not None else None)
            answers[answer] = None
        raise self._failure(example, "its outcomes depend on too many things")


def _same_causes(example: Example) -> bool:
    """Whether the same kinds of internal redirects lead to both outcomes."""
    return [cause for _, cause in example.before.via] == [cause for _, cause in example.after.via]


def _answer_of(outcome: nginx.Outcome) -> Answer:
    if outcome.path is not None:
        return Answer("file")
    if outcome.text.startswith("HTTP "):
        return Answer("status", int(outcome.text[5:]))
    return Answer("proxy", outcome.text[len("proxy_pass(") : -1])


def _opened(change: Change) -> set[int]:
    """The refusals of V1 that a content, or a redirect to another URL, may replace in V2."""
    served = {answer for answer in change.after if answer.kind != "status" or answer.value < 400}
    old, new = ({a.value for a in side if a.kind == "status"} for side in (change.before, change.after))
    if served <= {*change.before}:      # the same contents, and perhaps a protection less
        return (old - new) & {401, 403} if served else set()
    return old & {401, 403, 404, 405}


def _sorted_changes(changes: Iterable[Change]) -> list[Change]:
    """What becomes reachable first, and the changes of text last."""

    def key(change: Change) -> tuple[Any, ...]:
        opens = bool(_opened(change))
        return (
            change.directives is not None, not opens, change.partial, change.header.get("server", ()),
            [path for _, path in change.header.get("paths", ())], repr((change.header, change.exceptions)),
        )  # fmt: skip

    return sorted(changes, key=key)


# --- What a reviewer reads --------------------------------------------------------------------


def _simplified(change: Change) -> Change:
    """`file` without its directory, unless the two versions serve files of different ones."""
    sides = (change.before, change.after)
    directories = [{answer.value for answer in side if answer.kind == "file"} for side in sides]
    if all(directories) and directories[0] != directories[1]:
        return change
    if sides[0] == sides[1] and len(sides[0]) == 1:
        return change
    old, new = (
        tuple(dict.fromkeys(replace(a, value=None) if a.kind == "file" else a for a in side)) for side in sides
    )
    return replace(change, before=old, after=new)


def _change_data(change: Change, names: Sequence[str | int]) -> dict[str, Any]:
    data = _header_data(change.header, names)
    if change.directives is not None:
        data["directives"] = {
            key: [*texts] for key, texts in zip(("removed", "added"), change.directives, strict=True) if texts
        }
    else:
        data |= {"from": _answers_data(change.before), "to": _answers_data(change.after)}
    if change.partial:
        data["partial"] = True
    if change.exceptions:
        data["except"] = [_header_data(header, names) for header in change.exceptions]
    return data


def _scalar(value: Any) -> str:
    """A value on one line of YAML, with its keys in their order."""
    text = yaml.safe_dump(value, default_flow_style=True, width=float("inf"), allow_unicode=True, sort_keys=False)
    return text.split("\n")[0]


def _change_lines(data: dict[str, Any], comments: list[str]) -> str:
    lines: list[str] = []
    for name, value in data.items():
        if name == "directives":
            lines.append("directives:")
            for key, texts in value.items():
                lines += [f"  {key}:", *(f"    - {_scalar(text)}" for text in texts)]
        elif name == "except":
            lines += ["except:", *(f"  - {_scalar(item)}" for item in value)]
        else:
            lines.append(f"{name}: {_scalar(value)}")
    return "\n".join([*(f"  {_comment(text)}" for text in comments), f"  - {lines[0]}", *(f"    {t}" for t in lines[1:])])


def _samples(evo: Evolution, change: Change, places: Iterable[Any]) -> list[Example]:
    """Requests of the change whose outcome changes, with one for each place that it names, if it is easy to find."""
    region = change.region(evo.count)
    out = list(change.witnesses)
    for server, (_, path), start in itertools.product(
        change.header.get("server", range(evo.count)), places, change.witnesses
    ):
        raw = {**start.raw, "server": server, "path": path}
        if symbolic.is_in_request_region(region, raw):
            example = evo.example(raw)
            if example.before != example.after:
                out.append(example)
    return out


def _deciders_text(evo: Evolution, samples: list[Example], of_v1: bool) -> str:
    several = len({example.raw["server"] for example in samples}) > 1
    texts: dict[str, None] = {}
    for example in samples:
        server = example.raw["server"]
        visited = evo.visited(example, of_v1)
        text = _location_text(visited[0] if visited else None)
        if len(visited) > 1 and visited[-1] is not visited[0]:
            text += f", then {_location_text(visited[-1])}"
        texts[text + (f" of server {evo.names[server]}" if several else "")] = None
    shown = [*texts]
    more = f" and {len(shown) - _LISTED} more" if len(shown) > _LISTED else ""
    return ", ".join(shown[:_LISTED]) + more


def _shadowed(evo: Evolution) -> list[str]:
    """The locations of V2 that no request reaches, when they are new or when V1 reaches them."""

    def unreached(version: int, server: int, loc: NginxLocation) -> bool:
        servers = [[*s.routes] for s in evo.irs[version].servers]
        servers[server] = [
            NginxLocation(o.path_prefix, o.kind, None, return_status=_ALTERED, context=_MARK) if o is loc else o
            for o in servers[server]
        ]
        model = evo._model(servers, evo._erased_ids)
        return evo.difference(evo.erased[version], model, ["and", _POSSIBLE, ["server", server]]) is None

    def remark(item: tuple[int, NginxLocation]) -> str | None:
        server, loc = item
        if not unreached(1, server, loc):
            return None
        old = next(
            (o for o in evo.irs[0].servers[server].locations if (o.kind, o.path_prefix) == (loc.kind, loc.path_prefix)), None
        )
        if old is not None and unreached(0, server, old):
            return None
        text = f"WARNING: no request reaches {_location_text(loc)} in V2"
        if loc.kind in nginx._STATIC_KINDS:
            winner = evo.irs[1].servers[server].select_uri(nginx._to_bytes(loc.path_prefix))
            if winner is not None and winner is not loc:
                text += f", because {_location_text(winner)} comes first"
        return text + (f" (server {evo.names[server]})" if evo.count > 1 else "")

    locations = [
        (index, loc)
        for index, (old, new) in enumerate(zip(evo.irs[0].servers, evo.irs[1].servers, strict=True))
        if [(o.kind, o.path_prefix) for o in old.locations] != [(o.kind, o.path_prefix) for o in new.locations]
        for loc in new.locations
        if (loc.kind, loc.path_prefix) != (PREFIX, "/")
    ]
    return [text for text in evo.in_parallel(remark, locations) if text]


def _render(evo: Evolution, changes: list[Change]) -> InferredIntent:
    """The intent as a reviewer reads it."""
    changes = [_simplified(change) for change in changes]
    auth: list[int] = []
    addresses: list[int] = []
    reachable: list[int] = []
    blocks = []
    places = _Classes(evo.irs).values["paths"]
    for index, change in enumerate(changes, start=1):
        samples = _samples(evo, change, places)
        comments = [
            f"{index}. V1: {_deciders_text(evo, samples, True)}", f"V2: {_deciders_text(evo, samples, False)}"
        ]  # fmt: skip
        opened = _opened(change)
        if 401 in opened:
            auth.append(index)
        if 403 in opened and not any(answer.kind == "file" for answer in change.before):
            addresses.append(index)
        if opened & {404, 405}:
            reachable.append(index)
        if change.partial:
            kept = "directives" if change.directives is not None else "outcome"
            comments.append(f"Partial: some requests of this region may keep their {kept}, for a reason that no field shows")
        blocks.append(_change_lines(_change_data(change, evo.names), comments))
    warnings = [
        f"WARNING: {_numbers(indices)}: {text}"
        for indices, text in (
            (auth, "requests without credentials are no longer refused"),
            (addresses, "requests that V1 refuses (HTTP 403), for instance because of the client address, are accepted"),
            (reachable, "a path that V1 does not serve becomes reachable"),
        )
        if indices
    ]
    data = {"changes": [_change_data(change, evo.names) for change in changes]}
    summary = _directives_only(changes, evo.names)
    intent = InferredIntent(
        data, [*([summary] if summary else []), *warnings, *_shadowed(evo)], "changes:\n" + "\n\n".join(blocks) + "\n"
    )
    intent.summary = summary
    return intent


def _directives_only(changes: Sequence[Change], names: Sequence[str | int]) -> str:
    """
    A remark when no change has a modeled outcome: only directives that the model does not interpret differ
    (`ignored` in `docs/coverage.md`), so the intent certifies text, not behaviour. Empty otherwise.
    """
    if not changes or any(change.directives is None for change in changes):
        return ""
    parts = []
    for change in changes:
        texts = [*change.directives[0], *change.directives[1]]  # type: ignore[index]
        directives = dict.fromkeys(text.split(" ", 1)[0].rstrip(";") for text in texts)
        parts.append(f"{', '.join(directives)} on {change.describe(names)}")
    more = f"; and {len(parts) - _LISTED} more" if len(parts) > _LISTED else ""
    return (
        "No modeled outcome changes; directives changed: " + "; ".join(parts[:_LISTED]) + more + ". The model does "
        "not interpret these directives: this intent certifies which directives changed, not a change of behaviour."
    )


def infer_intent(v1: Path, v2: Path, max_changes: int = DEFAULT_MAX_CHANGES) -> InferredIntent:
    """
    The changes between two configurations, as an intent for a developer to review. It is empty when no
    outcome changes. Raises `ValueError` when no certified intent is found.
    """
    if max_changes < 1:
        raise ValueError(f"The limit on the number of changes must be at least 1; got {max_changes}")
    evo = Evolution(v1, v2)
    try:
        changes = _Inference(evo, max_changes).run()
        if not changes:
            intent = InferredIntent({}, _shadowed(evo))
            intent.nothing = "No changed outcome"
            return intent
        intent = _render(evo, changes)
    except OutsideFragment as exc:
        raise ValueError(f"Cannot infer an intent, because the symbolic checker does not cover the input: {exc}") from None
    # Verify what the file says, not what the inference holds
    written = parse_intent(yaml.safe_load(intent.body), evo.irs, v2.name)
    report = ChangesProblem.of(evo, written).verify(symbolic.COMPILED)
    if not report.passed:
        failed = "; ".join(f"{o.description}: {o.counterexample or o.error_detail}" for o in report.obligations if not o.passed)
        raise ValueError(f"The inferred intent is not certified, so it is not written. {failed}")
    return intent

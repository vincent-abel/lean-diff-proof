"""
Frontend 3: Real nginx.conf Server Configuration -> Human YAML Spec + Lean 4 Proofs.

Modeling policy: every valid configuration is accepted, and theorems hold for every environment.
The files on disk, the client address, the method and `$request_uri` are parameters of a request,
the same ones for V1 and V2. Each directive is either
  - modeled exactly, as a function of the request and of its environment: `location` with the
    patterns that `parse_regex` covers, body limits, `auth_basic`, `allow`/`deny`, `satisfy`,
    `limit_except`, `internal`, `return`, `proxy_pass`, `root`, `alias`, `index`, `try_files`,
    `error_page`, and, in a location, `rewrite`, `if`, `set` and a first `break`; a `return` that
    comes first at server level answers every request of the server, before any location, and a
    `set` of a constant text there is the value of its variable in the whole server. Nested
    locations are moved next to their parent when nginx selects among them in the same way,
    see `_Hoisting`; otherwise they are opaque,
  - kept as text (`_EXTRAS`): it does not change which status or upstream is chosen, and its
    canonical text becomes part of the context id of the outcomes it applies to,
  - or a control directive (everything else, unknown directives included): the locations it can
    influence become opaque, their only outcome being "unmodeled" plus a context id.
A modeled directive makes its location opaque too when one of its arguments is outside the model,
such as an unknown variable. The YAML spec gives the reason.

A context id stands for one canonical text, and two outcomes are equal only if their ids are.
The context of an opaque location is the whole server block plus the text around the servers,
because an internal redirect may reach any location of the server. Without any directive that can
start such a redirect, the context is limited to the location and to what it inherits. An outcome
reached by internal redirects also carries the text of the directives that decided them, which
stands for the query string, the URI sent to a backend and the status set by `error_page`.

A pattern that is not interpreted is an oracle: the request says whether it matches.

Outside the model:
  - the responses of the backends, including `X-Accel-Redirect`. "Proxied to U" is the outcome.
    The page that `error_page` gives for a backend failure is part of the context.
  - files in the default document root: without a handler and without `root`, the outcome is 404,
    or 405 for a method other than GET, HEAD and POST.
  - files and directories that exist and that nginx cannot read, and IPv6 clients.
  - the normalization of the request target. The path of a request is `$uri`, its result, and the
    YAML spec says so. `docs/model-gap.md` lists the other known limits.

Every generated Lean file instantiates `DiffProve.DiffContract` and proves
`DiffProve.CertifiedEvolution` using:
  - `evalNginx_replace_congr` / `evalNginx_agree_congr` (Stage 2, O(1) per changed location)
  - `evalNginx_reach_congr` (the same for servers with files or internal redirects)
  - `evalNginx_select_target_decide` (Stage 1a & security invariants, O(N) via `by decide`)
  - `evalNginx_select_early` (security invariants of locations with files or redirects)
"""

from __future__ import annotations

import functools
import glob
import ipaddress
import itertools
import os
import re
import unicodedata
from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any

import yaml


class UnsupportedNginxConfigError(ValueError):
    """Raised when nginx.conf is invalid, or when it cannot be read completely."""


_DEFAULT_MAX_BODY = 1_048_576   # Nginx default: 1m

# Location kinds. The values are the modifiers of the configuration file.
PREFIX, EXACT, NO_REGEX, REGEX, REGEX_NOCASE, NAMED = "", "=", "^~", "~", "~*", "@"
_STATIC_KINDS = (PREFIX, EXACT, NO_REGEX)
_KIND_LABELS = {
    PREFIX: "prefix",
    EXACT: "exact",
    NO_REGEX: "prefix, regular expressions skipped (^~)",
    REGEX: "regex",
    REGEX_NOCASE: "regex, case-insensitive",
    NAMED: "named, never selected by a request path",
}

# A regular expression is identified by its pattern and its case flag (`nocase`).
RegexKey = tuple[str, bool]
UNMODELED = "unmodeled"
NO_SERVER = "no such server"


# Strings of the processing phases (URIs, patterns, templates, file names) hold one character per
# byte, as nginx works on bytes. `_to_bytes` gives this form, the same text if it is ASCII.
#
# A template is a tuple of parts: ("lit", text), ("capture", n), ("uri",), ("requestUri",),
# ("method",), ("var", name). An instruction of the rewrite phase is one of
#   ("set", name, template), ("ret", status, context, plain), ("branch", negated, condition, size)
#   and ("rewrite", regex, template, flag, status, context),
# and a condition is ("truthy", t), ("equal", t, u), ("search", t, regex, nocase), ("file", t),
# ("dir", t) or ("entry", t). They mirror `Part`, `Instr` and `Cond` in Http.lean.
Template = tuple[tuple[Any, ...], ...]
Instr = tuple[Any, ...]

# Cause of an internal redirect: "rewrite", "try_files", "index", or the status of an `error_page`.
Hop = tuple[str, "str | int"]


@dataclass(frozen=True)
class AccessRule:
    """`allow` or `deny`, for an inclusive range of IPv4 addresses or, without range, for all."""

    allow: bool
    range: tuple[int, int] | None = None

    def covers(self, address: int) -> bool:
        return self.range is None or self.range[0] <= address <= self.range[1]


@dataclass(frozen=True)
class LimitExcept:
    methods: tuple[str, ...]        # the methods that keep the settings of the location
    rules: tuple[AccessRule, ...]
    require_auth: bool


@dataclass(frozen=True)
class Root:
    """`root`, or `alias` when `strip` characters of the URI are replaced."""

    dir: str
    strip: int = 0

    def path(self, uri: str) -> str:
        return self.dir + uri[self.strip :]


@dataclass(frozen=True)
class TryFiles:
    candidates: tuple[tuple[Template, bool], ...]   # True for a directory
    fallback: tuple[str, Any]       # ("code", status), ("uri", template) or ("named", name)


@dataclass(frozen=True)
class ErrorPage:
    codes: tuple[int, ...]
    target: tuple[Any, ...]         # ("uri", uri), ("named", name) or ("redirect", status, context)


@dataclass(frozen=True)
class Request:
    """A request and its environment. Mirror of `HttpRequest` and `World` in Http.lean."""

    path: str                       # normalized, as in `$uri`
    body_size: int = 0
    has_auth: bool = False
    has_content_length: bool = True
    method: str = "GET"
    address: int = 0                # IPv4 address of the client
    files: frozenset[str] | None = frozenset()          # None: every file exists
    directories: frozenset[str] | None = frozenset()    # None: every directory exists
    request_uri: str | None = None  # `$request_uri`, the path if not given
    matching: frozenset[RegexKey] = frozenset()     # uninterpreted patterns that match every URI
    # With this set, `matching` is about the path of the request only, and these are the matches of the
    # URIs that internal redirects give
    matching_at: frozenset[tuple[RegexKey, str]] | None = None

    def oracle(self, state: _State) -> frozenset[RegexKey]:
        """Mirror of `State.regex`: the uninterpreted patterns that match the current URI."""
        if self.matching_at is None or not state.internal:
            return self.matching
        return frozenset(key for key, uri in self.matching_at if uri == state.uri)

    def is_file(self, path: str) -> bool:
        return not path.endswith("/") and (self.files is None or path in self.files)

    def is_dir(self, path: str) -> bool:
        return self.directories is None or path.rstrip("/") in self.directories


@dataclass(frozen=True)
class Outcome:
    """Mirror of `HttpOutcome`. `text` does not show the context nor the internal redirects."""

    text: str
    context: str = ""
    via: tuple[Hop, ...] = ()       # (context, cause), latest first
    path: str | None = None         # name of a static file, one character per byte

    def __str__(self) -> str:
        causes = [f"error_page {cause}" if isinstance(cause, int) else cause for _, cause in reversed(self.via)]
        return f"{self.text} after {', '.join(causes)}" if causes else self.text


@dataclass(frozen=True)
class _State:
    """State of a request when a location is about to be selected for it."""

    uri: str
    method: str
    name: str | None = None         # named location to enter
    internal: bool = False
    body_done: bool = False         # a 413 was produced: the size is not checked any more
    error_used: bool = False        # an `error_page` was applied: no other one is
    variables: tuple[tuple[str, str], ...] = ()
    via: tuple[Hop, ...] = ()


_MAX_REDIRECTS = 10
_STATIC_METHODS = ("GET", "HEAD", "POST")       # mirror of `Method.canRead`
_REQUEST_FORM = (("uri",),)     # the template `$uri`


@dataclass(eq=True)
class NginxLocation:
    path_prefix: str    # the pattern of a regex location, the name of a named one
    kind: str = PREFIX
    max_body_bytes: int | None = _DEFAULT_MAX_BODY   # None = unlimited
    require_auth: bool = False
    upstream: str | None = None
    return_status: int | None = None
    opaque: bool = False
    context: str = ""   # canonical text of what applies here without being modeled
    internal: bool = False
    rules: tuple[AccessRule, ...] = ()
    satisfy_any: bool = False
    limit_except: LimitExcept | None = None
    program: tuple[Instr, ...] = ()     # rewrite directives, unless `return_status` is enough
    try_files: TryFiles | None = None
    root: Root | None = None            # None: nothing is served from files
    index: tuple[str, ...] = ("index.html",)
    error_pages: tuple[ErrorPage, ...] = ()
    hop_context: str = ""               # canonical text of the directives that can redirect
    # Explanations, not part of the behavior:
    opaque_reason: str = field(default="", compare=False)
    whole_server: bool = field(default=False, compare=False)    # extent of an opaque context
    has_handler: bool = field(default=False, compare=False)     # `proxy_pass`, `fastcgi_pass`, ...
    notes: dict[str, Any] = field(default_factory=dict, compare=False)      # for the YAML spec

    @property
    def exact(self) -> bool:
        return self.kind == EXACT

    @property
    def regex_key(self) -> RegexKey | None:
        return (self.path_prefix, self.kind == REGEX_NOCASE) if self.kind in (REGEX, REGEX_NOCASE) else None

    @property
    def pattern(self) -> Regex | None:
        """The interpreted pattern of a regex location, None if it stays an oracle."""
        return parse_regex(self.path_prefix) if self.kind in (REGEX, REGEX_NOCASE) else None

    @property
    def direct(self) -> bool:
        """Mirror of `LocationBlock.isDirect`: no internal redirect and no static file."""
        return self.opaque or not (self.program or self.try_files or self.root or self.error_pages)

    @property
    def answers_early(self) -> bool:
        """Mirror of `LocationBlock.answersEarly`."""
        codes = {code for page in self.error_pages for code in page.codes}
        return not (self.opaque or self.internal or self.program or codes & {401, 403, 413})

    def matches_prefix(self, path: str) -> bool:
        return self.kind in (PREFIX, NO_REGEX) and path.startswith(_to_bytes(self.path_prefix))

    def too_large(self, size: int) -> bool:
        return self.max_body_bytes is not None and size > self.max_body_bytes

    def refusal(self, request: Request, method: str) -> int | None:
        """Mirror of `LocationBlock.refusal`: status of the access phase, None if it accepts."""
        rules, require_auth = self.rules, self.require_auth
        if self.limit_except is not None and method not in self.limit_except.methods:
            rules, require_auth = self.limit_except.rules, self.limit_except.require_auth
        verdict = next((rule.allow for rule in rules if rule.covers(request.address)), None)
        unauthorized = require_auth and not request.has_auth
        if self.satisfy_any:
            if verdict is True or (require_auth and request.has_auth):
                return None
            return 401 if require_auth else 403 if verdict is False else None
        return 403 if verdict is False else 401 if unauthorized else None

    # `step` and its helpers return the outcome, or the state after an internal redirect.

    def _fail(self, state: _State, code: int, context: str) -> Outcome | _State:
        pages = () if state.error_used else self.error_pages
        page = next((page for page in pages if code in page.codes), None)
        if page is None:
            return Outcome(f"HTTP {code}", context, state.via)
        via = ((self.hop_context, code), *state.via)
        if page.target[0] == "redirect":
            return Outcome(f"HTTP {page.target[1]}", page.target[2], via)
        moved = replace(state, internal=True, error_used=True, via=via)
        if page.target[0] == "named":
            return replace(moved, name=page.target[1])
        return replace(moved, name=None, uri=page.target[1], method="HEAD" if state.method == "HEAD" else "GET")

    def _serve_file(self, request: Request, root: Root, state: _State) -> Outcome | _State:
        path = root.path(state.uri)
        if state.method not in _STATIC_METHODS:
            return self._fail(state, 405, self.context)
        if state.uri.endswith("/"):
            for position, name in enumerate(self.index):
                found = path + name
                if name.startswith("/") or request.is_file(found) or request.is_dir(found):
                    uri = name if name.startswith("/") else state.uri + name
                    via = ((self.hop_context, "index"), *state.via)
                    return replace(state, uri=uri, name=None, internal=True, via=via)
                if position == 0 and not request.is_dir(path):
                    return self._fail(state, 404, self.context)
            return self._fail(state, 403, self.context)
        if request.is_file(path):
            if state.method == "POST":
                return self._fail(state, 405, self.context)
            return Outcome(f"file({_from_bytes(path)})", self.context, state.via, path)
        if request.is_dir(path):
            return Outcome("HTTP 301", self.context, state.via)
        return self._fail(state, 404, self.context)

    def _serve(self, request: Request, state: _State, try_files: TryFiles | None) -> Outcome | _State:
        if try_files is not None:
            root = self.root or _DEFAULT_ROOT
            found = None
            for template, want_dir in try_files.candidates:
                uri = _eval_template(template, request, state)
                path = root.path(uri) if template == _REQUEST_FORM else root.dir + uri
                if request.is_dir(path) if want_dir else request.is_file(path):
                    found = uri
                    break
            if found is None:
                what, value = try_files.fallback
                if what == "code":
                    return self._fail(state, value, self.context)
                moved = replace(state, internal=True, via=((self.hop_context, "try_files"), *state.via))
                if what == "named":
                    return replace(moved, name=value)
                return replace(moved, name=None, uri=_eval_template(value, request, state).partition("?")[0])
            state = replace(state, uri=found)
        if self.upstream is not None:
            if not state.body_done and not request.has_content_length and self.too_large(request.body_size):
                return self._fail(replace(state, body_done=True), 413, self.context)
            return Outcome(f"proxy_pass({self.upstream})", self.context, state.via)
        if self.root is not None:
            return self._serve_file(request, self.root, state)
        # The static module also runs on the default document root.
        return self._fail(state, 404 if state.method in _STATIC_METHODS else 405, self.context)

    def _rewrite(self, request: Request, state: _State) -> tuple[Instr | None, _State, bool, bool]:
        """Mirror of `exec`: `(the directive that answers, state, changed, inside an if)`."""
        changed = rewrote = taken = False
        skip = 0
        for instr in self.program:
            if skip:
                skip -= 1
            elif instr[0] == "set":
                value = _eval_template(instr[2], request, state)
                state = replace(state, variables=((instr[1], value), *state.variables))
            elif instr[0] == "ret":
                return instr, state, False, taken
            elif instr[0] == "branch":
                if _eval_condition(instr[2], request, state) != instr[1]:
                    taken = True
                else:
                    skip = instr[3]
            elif (captures := search_regex(instr[1], False, state.uri)) is not None:
                _, _, replacement, flag, status, context = instr
                if flag == "redirect":
                    return ("ret", status, context, False), state, False, taken
                state = replace(state, uri=_eval_template(replacement, request, state, captures))
                changed, rewrote = flag != "stop", True
                if flag != "next":
                    break
        if rewrote:
            state = replace(state, via=((self.hop_context, "rewrite"), *state.via))
        return None, state, changed, taken

    def step(self, request: Request, state: _State) -> Outcome | _State:
        """Mirror of `LocationBlock.step`."""
        if self.opaque:
            return Outcome(UNMODELED, self.context, state.via)
        if state.name is None:
            if self.internal and not state.internal:
                return self._fail(state, 404, self.context)
            if not state.body_done and request.has_content_length and self.too_large(request.body_size):
                return self._fail(replace(state, body_done=True), 413, self.context)
        if self.return_status is not None:
            return Outcome(f"HTTP {self.return_status}", self.context, state.via)
        answer, after, changed, taken = self._rewrite(request, state)
        if answer is not None:
            _, status, context, plain = answer
            return self._fail(state, status, context) if plain else Outcome(f"HTTP {status}", context, state.via)
        if changed:
            return replace(after, name=None, internal=True)
        if (status := self.refusal(request, state.method)) is not None:
            return self._fail(after, status, self.context)
        return self._serve(request, after, None if taken else self.try_files)


_DEFAULT_ROOT = Root("html")


def _eval_template(
    template: Template, request: Request, state: _State, captures: dict[int, str] | None = None
) -> str:
    values = []
    for part in template:
        match part[0]:
            case "lit":
                values.append(part[1])
            case "capture":
                values.append((captures or {}).get(part[1], ""))
            case "uri":
                values.append(state.uri)
            case "requestUri":
                values.append(_to_bytes(request.path if request.request_uri is None else request.request_uri))
            case "method":
                values.append(state.method)
            case _:
                values.append(next((value for name, value in state.variables if name == part[1]), ""))
    return "".join(values)


def _eval_condition(condition: tuple[Any, ...], request: Request, state: _State) -> bool:
    value = _eval_template(condition[1], request, state)
    match condition[0]:
        case "truthy":
            return value not in ("", "0")
        case "equal":
            return value == _eval_template(condition[2], request, state)
        case "search":
            return search_regex(condition[2], condition[3], value) is not None
        case "file":
            return request.is_file(value)
        case "dir":
            return request.is_dir(value)
        case _:
            return request.is_file(value) or request.is_dir(value)


@dataclass
class NginxServer:
    locations: list[NginxLocation] = field(default_factory=list)
    # Locations that nginx adds by itself: the 301 from `/dir` to `/dir/`, and the server
    # settings for the requests that match no location.
    implicit: list[NginxLocation] = field(default_factory=list)
    names: list[str] = field(default_factory=list)
    opaque_context: str = ""    # whole server block plus the text around the servers

    @property
    def routes(self) -> list[NginxLocation]:
        return self.locations + self.implicit

    @property
    def direct(self) -> bool:
        return all(loc.direct for loc in self.routes)

    def _select_static(self, uri: str) -> NginxLocation | None:
        """Exact match, else longest matching prefix."""
        best: NginxLocation | None = None
        for loc in self.routes:
            if loc.exact and _to_bytes(loc.path_prefix) == uri:
                return loc
            if loc.matches_prefix(uri) and (best is None or len(loc.path_prefix) > len(best.path_prefix)):
                best = loc
        return best

    def _select(self, uri: str, matches: Callable[[NginxLocation], bool]) -> NginxLocation | None:
        best = self._select_static(uri)
        if best is None or best.kind == PREFIX:
            return next((loc for loc in self.routes if loc.regex_key is not None and matches(loc)), best)
        return best

    def select_location(self, path: str, matching: Iterable[RegexKey] = ()) -> NginxLocation | None:
        """
        The location for `path` when the regular expressions that match it are those of
        `matching`, whether they are interpreted or not.
        """
        keys = set(matching)
        return self._select(_to_bytes(path), lambda loc: loc.regex_key in keys)

    def select_uri(self, uri: str, oracle: Iterable[RegexKey] = ()) -> NginxLocation | None:
        """Mirror of `selectLocation`: only the uninterpreted patterns are looked up in `oracle`."""

        def matches(loc: NginxLocation) -> bool:
            pattern = loc.pattern
            if pattern is None:
                return loc.regex_key in oracle
            return search_regex(pattern, loc.kind == REGEX_NOCASE, uri) is not None

        return self._select(uri, matches)

    def select_definite(self, path: str) -> NginxLocation | None:
        """Mirror of `selectDefinite`: the location, if no uninterpreted pattern can change it."""
        uri = _to_bytes(path)
        without, with_all = (self.select_uri(uri, oracle) for oracle in ((), set(self.regexes())))
        return without if without is with_all else None

    def regexes(self) -> list[RegexKey]:
        return [key for loc in self.locations if (key := loc.regex_key) is not None]

    def oracles(self) -> list[RegexKey]:
        """The regular expressions that are not interpreted."""
        return [key for loc in self.locations if (key := loc.regex_key) is not None and loc.pattern is None]

    def find_named(self, name: str) -> NginxLocation | None:
        return next((loc for loc in self.routes if loc.kind == NAMED and loc.path_prefix == name), None)

    def evaluate(
        self,
        request: Request,
        select: Callable[[str], NginxLocation | None] | None = None,
        uri: str | None = None,
    ) -> Outcome:
        """
        Mirror of `evalNginx`. `select` can replace the selection of a location by URI, and `uri`
        the path of the request, with one character per byte.
        """
        state = _State(_to_bytes(request.path) if uri is None else uri, request.method)
        for left in range(_MAX_REDIRECTS, -1, -1):
            if state.name is not None:
                loc = self.find_named(state.name)
            else:
                loc = select(state.uri) if select else self.select_uri(state.uri, request.oracle(state))
            if loc is None:
                return Outcome("HTTP 404" if state.name is None else "HTTP 500", "", state.via)
            result = loc.step(request, state)
            if isinstance(result, Outcome):
                return result
            state = result
        return Outcome("HTTP 500", "", state.via)

    def make_opaque(self, reason: str) -> None:
        for loc in self.routes:
            loc.opaque, loc.context, loc.whole_server = True, self.opaque_context, True
            loc.opaque_reason = reason


BAD_REQUEST = "HTTP 400"


def has_null_byte(path: str) -> bool:
    """Mirror of `Http.hasNullByte`: nginx answers 400 to such a path before it selects a server."""
    return "\x00" in path


@dataclass
class NginxIR:
    servers: list[NginxServer] = field(default_factory=list)

    @property
    def locations(self) -> list[NginxLocation]:
        """Locations of the first server."""
        return self.servers[0].locations

    def select_location(
        self, path: str, matching: Iterable[RegexKey] = (), server: int = 0
    ) -> NginxLocation | None:
        return self.servers[server].select_location(path, matching)

    def eval_request(
        self,
        path: str,
        body_size: int,
        has_auth: bool,
        has_content_length: bool = True,
        matching: Iterable[RegexKey] = (),
        server: int = 0,
    ) -> str:
        """
        Outcome without its context, for a GET in an environment without any file. `matching`
        lists the regular expressions taken as matching, see `NginxServer.select_location`.
        """
        if has_null_byte(path):
            return BAD_REQUEST
        if server >= len(self.servers):
            return NO_SERVER
        selected = self.servers[server]
        request = Request(path, body_size, has_auth, has_content_length)
        return selected.evaluate(request, lambda uri: selected.select_location(_from_bytes(uri), matching)).text

    def evaluate(self, request: Request, server: int = 0) -> Outcome:
        """
        Mirror of `evalServers`: the outcome of a request in its environment, with the interpreted
        patterns evaluated.
        """
        if has_null_byte(request.path):
            return Outcome(BAD_REQUEST)
        return self.servers[server].evaluate(request) if server < len(self.servers) else Outcome(NO_SERVER)


# --- Regular expressions ----------------------------------------------------------------------

# Mirror of `DiffProve.Regex`. A regex is a tuple: ("empty",), ("lit", text), ("cls", negated,
# ranges), ("bol",), ("eol",), ("seq", a, b), ("alt", a, b), ("rep", r, min, max, greedy) or
# ("group", index, r).
Regex = tuple[Any, ...]

_DIGITS = ((48, 57),)
_WORD = ((48, 57), (65, 90), (95, 95), (97, 122))
_BLANK = ((9, 13), (32, 32))
_CLASS_ESCAPES = {"d": _DIGITS, "w": _WORD, "s": _BLANK}
_CHAR_ESCAPES = {"n": "\n", "r": "\r", "t": "\t", "f": "\f"}
_MAX_REPEAT = 1000
_MAX_REGEX_STEPS = 200_000


class _UnsupportedRegexError(ValueError):
    """The pattern uses a construct that is not interpreted."""


def _to_bytes(text: str) -> str:
    return text if text.isascii() else text.encode("utf-8", "surrogateescape").decode("latin-1")


def _from_bytes(text: str) -> str:
    # The symbolic checker can give characters that stand for no byte: they are kept
    if text.isascii() or max(text) > "\xff":
        return text
    return text.encode("latin-1").decode("utf-8", "replace")


def _complement(ranges: tuple[tuple[int, int], ...]) -> tuple[tuple[int, int], ...]:
    result, start = [], 0
    for lo, hi in ranges:
        if start < lo:
            result.append((start, lo - 1))
        start = hi + 1
    return (*result, (start, 255))


class _RegexParser:
    """
    Recursive descent parser for the subset of PCRE that `DiffProve.Regex` interprets.

    Everything whose meaning depends on the PCRE version or on options is refused.
    """

    def __init__(self, pattern: str) -> None:
        self.text, self.pos, self.groups = pattern, 0, 0

    def parse(self) -> Regex:
        result = self.alternatives()
        if self.pos < len(self.text):
            raise _UnsupportedRegexError("unmatched `)`")
        return result

    def peek(self) -> str:
        return self.text[self.pos : self.pos + 1]

    def alternatives(self) -> Regex:
        branches = [self.sequence()]
        while self.peek() == "|":
            self.pos += 1
            branches.append(self.sequence())
        result = branches.pop()
        while branches:
            result = ("alt", branches.pop(), result)
        return result

    def sequence(self) -> Regex:
        items: list[Regex] = []
        while self.peek() not in ("", "|", ")"):
            atom = self.atom()
            quantifier = self.quantifier()
            if quantifier is not None:
                if atom[0] in ("bol", "eol"):
                    raise _UnsupportedRegexError("repeated anchor")
                items.append(("rep", atom, *quantifier))
            elif atom[0] == "lit" and items and items[-1][0] == "lit":
                items[-1] = ("lit", items[-1][1] + atom[1])
            else:
                items.append(atom)
        if not items:
            return ("empty",)
        result = items.pop()
        while items:
            result = ("seq", items.pop(), result)
        return result

    def quantifier(self) -> tuple[int, int | None, bool] | None:
        bounds: tuple[int, int | None]
        match self.peek():
            case "*":
                bounds, size = (0, None), 1
            case "+":
                bounds, size = (1, None), 1
            case "?":
                bounds, size = (0, 1), 1
            case "{":
                found = re.compile(r"\{([0-9]{1,5})(,([0-9]{1,5})?)?\}").match(self.text, self.pos)
                if found is None:
                    raise _UnsupportedRegexError("`{` outside a quantifier")
                low = int(found[1])
                high = low if found[2] is None else int(found[3]) if found[3] else None
                if max(low, high or 0) > _MAX_REPEAT or (high is not None and high < low):
                    raise _UnsupportedRegexError("bounds of a quantifier")
                bounds, size = (low, high), len(found[0])
            case _:
                return None
        self.pos += size
        greedy = self.peek() != "?"
        self.pos += not greedy
        if self.peek() in ("*", "+", "?", "{"):
            raise _UnsupportedRegexError("possessive or repeated quantifier")
        return (*bounds, greedy)

    def atom(self) -> Regex:
        c = self.text[self.pos]
        self.pos += 1
        match c:
            case "(":
                return self.group()
            case "[":
                return self.char_class()
            case ".":
                return ("cls", True, ((10, 10),))
            case "^":
                return ("bol",)
            case "$":
                return ("eol",)
            case "\\":
                escaped = self.escape()
                return ("lit", escaped) if isinstance(escaped, str) else ("cls", False, escaped)
            case "*" | "+" | "?" | "{":
                raise _UnsupportedRegexError("nothing to repeat")
        return ("lit", c)

    def group(self) -> Regex:
        index = None
        named = re.match(r"\?P?<[A-Za-z_]\w*>", self.text[self.pos :])
        if self.text.startswith("?:", self.pos):
            self.pos += 2
        elif named:
            # A named group of PCRE is numbered with the others: only its name is new
            self.pos += named.end()
            self.groups += 1
            index = self.groups
        elif self.peek() in ("?", "*"):
            raise _UnsupportedRegexError("special group")
        else:
            self.groups += 1
            index = self.groups
        body = self.alternatives()
        if self.peek() != ")":
            raise _UnsupportedRegexError("unmatched `(`")
        self.pos += 1
        if index is not None:
            return ("group", index, body)
        # Kept as one item, so that a quantifier applies to all of it.
        return ("seq", body, ("empty",)) if body[0] == "lit" and len(body[1]) > 1 else body

    def escape(self) -> str | tuple[tuple[int, int], ...]:
        """After a backslash: the literal character, or the ranges of a class."""
        c = self.peek()
        self.pos += 1
        if c in _CHAR_ESCAPES:
            return _CHAR_ESCAPES[c]
        if c and c in "dws":
            return _CLASS_ESCAPES[c]
        if c and c in "DWS":
            return _complement(_CLASS_ESCAPES[c.lower()])
        if not c or not c.isascii() or c.isalnum() or not c.isprintable():
            raise _UnsupportedRegexError(f"escape `\\{c}`")
        return c

    def char_class(self) -> Regex:
        negated = self.peek() == "^"
        self.pos += negated
        ranges: list[tuple[int, int]] = []
        first, after_range = True, False
        while True:
            c = self.peek()
            if not c:
                raise _UnsupportedRegexError("unmatched `[`")
            if c == "]" and not first:
                self.pos += 1
                return ("cls", negated, tuple(ranges))
            if c == "[" and self.text[self.pos + 1 : self.pos + 2] in (":", ".", "="):
                raise _UnsupportedRegexError("POSIX class")
            self.pos += 1
            item: str | tuple[tuple[int, int], ...] = self.escape() if c == "\\" else c
            first = False
            has_dash = self.peek() == "-" and self.text[self.pos + 1 : self.pos + 2] != "]"
            if after_range and c == "-" and self.peek() != "]":
                raise _UnsupportedRegexError("`-` after a range")
            after_range = False
            if not isinstance(item, str):
                if has_dash:
                    raise _UnsupportedRegexError("range from a class")
                ranges.extend(item)
                continue
            if not has_dash:
                ranges.append((ord(item), ord(item)))
                continue
            self.pos += 1
            end = self.peek()
            self.pos += 1
            if end == "[" and self.peek() in (":", ".", "="):
                raise _UnsupportedRegexError("POSIX class")
            last = self.escape() if end == "\\" else end
            if not isinstance(last, str) or not last or ord(last) < ord(item):
                raise _UnsupportedRegexError("range")
            ranges.append((ord(item), ord(last)))
            after_range = True


@functools.lru_cache(maxsize=4096)
def parse_regex(pattern: str) -> Regex | None:
    """The interpreted form of a pattern, or None if it uses anything that is not covered."""
    try:
        regex = _RegexParser(_to_bytes(pattern)).parse()
    except (_UnsupportedRegexError, RecursionError):
        return None
    return None if _has_nested_repetition(regex) else regex


def _children(regex: Regex) -> list[Regex]:
    return [child for child in regex[1:] if isinstance(child, tuple) and child and isinstance(child[0], str)]


def _has_nested_repetition(regex: Regex) -> bool:
    """Whether an unbounded repetition directly repeats another one, as in `(a+)+`: too slow."""
    if regex[0] == "rep" and regex[3] is None:
        body = regex[1]
        while body[0] == "group":
            body = body[2]
        if body[0] == "rep" and body[3] is None:
            return True
    return any(map(_has_nested_repetition, _children(regex)))


def _can_be_empty(regex: Regex) -> bool:
    match regex[0]:
        case "lit" | "cls":
            return regex[0] == "lit" and not regex[1]
        case "seq":
            return _can_be_empty(regex[1]) and _can_be_empty(regex[2])
        case "alt":
            return _can_be_empty(regex[1]) or _can_be_empty(regex[2])
        case "rep":
            return regex[2] == 0 or _can_be_empty(regex[1])
        case "group":
            return _can_be_empty(regex[2])
    return True


def _has_group(regex: Regex) -> bool:
    return regex[0] == "group" or any(map(_has_group, _children(regex)))


def _has_exact_captures(regex: Regex) -> bool:
    """False if a group is inside a repetition that can match nothing: engines differ there."""
    if regex[0] == "rep" and _can_be_empty(regex[1]) and _has_group(regex[1]):
        return False
    return all(map(_has_exact_captures, _children(regex)))


def _in_ranges(ranges: tuple[tuple[int, int], ...], code: int) -> bool:
    return any(lo <= code <= hi for lo, hi in ranges)


def _ascii_lower(text: str) -> str:
    return "".join(chr(ord(c) + 32) if "A" <= c <= "Z" else c for c in text)


class _Matcher:
    """Backtracking matcher: yields the ends of the matches in the order of `Regex.run`."""

    def __init__(self, nocase: bool, subject: str) -> None:
        self.nocase, self.subject, self.steps = nocase, subject, 0

    def single(self, regex: Regex, pos: int) -> bool:
        """Whether the class `regex` matches the character at `pos`."""
        if pos >= len(self.subject):
            return False
        c = self.subject[pos]
        codes = {ord(c), ord(c.swapcase())} if self.nocase and c.isascii() else {ord(c)}
        return any(_in_ranges(regex[2], code) for code in codes) != regex[1]

    def run(self, regex: Regex, pos: int, captures: dict[int, str]) -> Iterator[tuple[int, dict[int, str]]]:
        self.steps += 1
        if self.steps > _MAX_REGEX_STEPS:
            raise UnsupportedNginxConfigError("A regular expression takes too many steps to evaluate")
        subject = self.subject
        match regex[0]:
            case "empty":
                yield pos, captures
            case "lit":
                text, found = regex[1], subject[pos : pos + len(regex[1])]
                if text == found or (self.nocase and _ascii_lower(text) == _ascii_lower(found)):
                    yield pos + len(text), captures
            case "cls":
                if self.single(regex, pos):
                    yield pos + 1, captures
            case "bol":
                if pos == 0:
                    yield pos, captures
            case "eol":
                if subject[pos:] in ("", "\n"):
                    yield pos, captures
            case "seq":
                for middle, found_captures in self.run(regex[1], pos, captures):
                    yield from self.run(regex[2], middle, found_captures)
            case "alt":
                yield from self.run(regex[1], pos, captures)
                yield from self.run(regex[2], pos, captures)
            case "group":
                for end, found_captures in self.run(regex[2], pos, captures):
                    yield end, {**found_captures, regex[1]: subject[pos:end]}
            case "rep" if regex[1][0] == "cls":
                _, body, low, high, greedy = regex
                count = 0
                while (high is None or count < high) and self.single(body, pos + count):
                    count += 1
                for length in range(count, low - 1, -1) if greedy else range(low, count + 1):
                    yield pos + length, captures
            case "rep":
                yield from self.repeat(regex, 0, pos, captures)

    def repeat(
        self, regex: Regex, done: int, pos: int, captures: dict[int, str]
    ) -> Iterator[tuple[int, dict[int, str]]]:
        _, body, low, high, greedy = regex
        if done < low:
            for end, found in self.run(body, pos, captures):
                yield from self.repeat(regex, done + 1, end, found)
            return
        if not greedy:
            yield pos, captures
        if high is None or done < high:
            for end, found in self.run(body, pos, captures):
                if end > pos:
                    yield from self.repeat(regex, done + 1, end, found)
        if greedy:
            yield pos, captures


def search_regex(regex: Regex, nocase: bool, subject: str) -> dict[int, str] | None:
    """Mirror of `Regex.search`: the captures of the first match, None if there is none."""
    matcher = _Matcher(nocase, subject)
    for start in range(len(subject) + 1):
        for _, captures in matcher.run(regex, start, {}):
            return captures
    return None


def _regex_samples(regex: Regex) -> list[str]:
    """A few strings that the regex is likely to match."""
    match regex[0]:
        case "lit":
            return [regex[1]]
        case "cls":
            wanted = [ord(c) for c in "ax0A-_/. "] + [lo for lo, _ in regex[2]]
            return [chr(code) for code in wanted if _in_ranges(regex[2], code) != regex[1]][:1]
        case "seq":
            return [a + b for a in _regex_samples(regex[1]) for b in _regex_samples(regex[2])][:6]
        case "alt":
            return (_regex_samples(regex[1]) + _regex_samples(regex[2]))[:6]
        case "rep":
            return [sample * max(regex[2], 1) for sample in _regex_samples(regex[1])] + [""] * (regex[2] == 0)
        case "group":
            return _regex_samples(regex[2])
    return [""]


def _matching_paths(regex: Regex, nocase: bool) -> list[str]:
    """Request paths that match the regex, for the search of counterexamples."""
    samples = _regex_samples(regex)
    candidates = [prefix + sample for sample in samples for prefix in ("", "/", "/x")]
    paths = [path for path in candidates if path.startswith("/") and path.isprintable()]
    return list(dict.fromkeys(path for path in paths if search_regex(regex, nocase, path) is not None))[:6]


def parse_nginx_size(raw: str) -> int:
    """Parse Nginx size literals like '4g', '16G', '10m', '512k', '1024'."""
    s = raw.strip().lower()
    m = re.fullmatch(r"([0-9]+)([kmg])?", s)
    if not m:
        raise UnsupportedNginxConfigError(f"Unsupported Nginx size literal: {raw!r}")
    val = int(m.group(1))
    unit = m.group(2)
    mult = {None: 1, "k": 1024, "m": 1024**2, "g": 1024**3}[unit]
    return val * mult


def _parse_body_limit(raw: str) -> int | None:
    """Parse a `client_max_body_size` value, where 0 means unlimited (`None`)."""
    return parse_nginx_size(raw) or None


# --- Reading: tokens, blocks, includes --------------------------------------------------------


@dataclass
class _Node:
    """One directive (`block is None`) or one block of the configuration tree."""

    name: str
    args: list[str]
    line: int
    block: list[_Node] | None = None


_SPACES = " \t\r\n"
_ESCAPES = {'"': '"', "'": "'", "\\": "\\", "t": "\t", "r": "\r", "n": "\n"}
_MAX_DEPTH = 16


def _tokenize(text: str) -> list[tuple[str, str, int]]:
    """
    Split nginx.conf text into `(kind, value, line)` tokens, following nginx's own lexer.

    `kind` is "word" or one of `;`, `{`, `}`. As in nginx, `#`, quotes and `}` are special only
    at the beginning of a token, `${` does not end a word, and a backslash escapes the next
    character.
    """
    tokens: list[tuple[str, str, int]] = []
    i, line, n = 0, 1, len(text)
    while i < n:
        c = text[i]
        if c in _SPACES:
            line += c == "\n"
            i += 1
            continue
        if c == "#":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if c in ";{}":
            tokens.append((c, c, line))
            i += 1
            continue

        start_line = line
        quote = c if c in "\"'" else None
        if quote:
            i += 1
        chars: list[str] = []
        after_dollar = False
        while True:
            if i >= n:
                what = "quoted string" if quote else "directive"
                raise UnsupportedNginxConfigError(f"Unterminated {what} starting at line {start_line}")
            c = text[i]
            if c == "\\":
                if i + 1 >= n:
                    raise UnsupportedNginxConfigError(f"Dangling backslash at line {line}")
                nxt = text[i + 1]
                chars.append(_ESCAPES.get(nxt, "\\" + nxt))
                line += nxt == "\n"
                i += 2
                after_dollar = False
                continue
            if quote:
                i += 1
                if c == quote:
                    break
            elif c in _SPACES or c == ";" or (c == "{" and not after_dollar):
                break
            else:
                i += 1
            chars.append(c)
            line += c == "\n"
            after_dollar = c == "$"
        # nginx allows `)` right after a quoted string, as in `if ($a = "b")`.
        if quote and i < n and text[i] not in _SPACES and text[i] not in ";{)":
            raise UnsupportedNginxConfigError(
                f"Unexpected `{text[i]}` after a quoted string at line {line}"
            )
        tokens.append(("word", "".join(chars), start_line))
    return tokens


def _parse_block(
    tokens: list[tuple[str, str, int]], pos: int, depth: int
) -> tuple[list[_Node], int]:
    """Parse nodes from `pos` to the matching `}` (or to the end of the file at depth 0)."""
    if depth > _MAX_DEPTH:
        raise UnsupportedNginxConfigError(f"Blocks nested deeper than {_MAX_DEPTH} levels")
    nodes: list[_Node] = []
    words: list[str] = []
    first_line = 0
    while pos < len(tokens):
        kind, value, line = tokens[pos]
        pos += 1
        if kind == "word":
            if not words:
                first_line = line
            words.append(value)
        elif kind == "}":
            if words:
                raise UnsupportedNginxConfigError(
                    f"Directive `{words[0]}` at line {first_line} is not terminated by `;`"
                )
            if depth == 0:
                raise UnsupportedNginxConfigError(f"Unexpected `}}` at line {line}")
            return nodes, pos
        else:
            if not words:
                raise UnsupportedNginxConfigError(f"Unexpected `{kind}` at line {line}")
            node = _Node(words[0], words[1:], first_line)
            if kind == "{":
                node.block, pos = _parse_block(tokens, pos, depth + 1)
            nodes.append(node)
            words = []
    if words:
        raise UnsupportedNginxConfigError(
            f"Directive `{words[0]}` at line {first_line} is not terminated by `;`"
        )
    if depth > 0:
        raise UnsupportedNginxConfigError("Unexpected end of file: missing `}`")
    return nodes, pos


def _find_included(pattern: str, including_dir: Path, main_dir: Path, where: str) -> list[Path]:
    """
    Files named by an `include`, in the order of glob(3).

    Paths are relative to the directory of the including file. nginx itself uses the directory
    of the main file, so a path that designates different files in the two is rejected.
    """
    is_glob = any(c in pattern for c in "*?[")
    found: list[list[Path]] = []
    for base in (including_dir, main_dir):
        full = os.path.join(glob.escape(str(base)) if is_glob else str(base), pattern)
        if is_glob:
            names = sorted(glob.glob(full.replace("[^", "[!")), key=os.fsencode)
        else:
            names = [full] if os.path.exists(full) else []
        found.append([Path(name) for name in names])
    if all(found) and [p.resolve() for p in found[0]] != [p.resolve() for p in found[1]]:
        raise UnsupportedNginxConfigError(
            f"Ambiguous `include {pattern}` {where}: it designates different files relative to "
            "the including file and relative to the main configuration file"
        )
    if not is_glob and not any(found):
        raise UnsupportedNginxConfigError(f"Included file not found: `include {pattern}` {where}")
    return found[0] or found[1]


def _read_nodes(path: Path, main_dir: Path, depth: int = 0) -> list[_Node]:
    """Parse a file and replace every `include` by the contents of the files it names."""
    if depth > _MAX_DEPTH:
        raise UnsupportedNginxConfigError(f"`include` nested deeper than {_MAX_DEPTH} levels")
    try:
        # Bytes, not read_text: universal newlines would end a comment at a lone CR.
        text = path.read_bytes().decode("utf-8")
    except UnicodeDecodeError as exc:
        raise UnsupportedNginxConfigError(f"{path.name} is not valid UTF-8") from exc
    except OSError as exc:
        if depth == 0:
            raise
        raise UnsupportedNginxConfigError(f"Cannot read the included file {path.name}") from exc
    nodes, _ = _parse_block(_tokenize(text), 0, 0)

    def expand(nodes: list[_Node]) -> list[_Node]:
        result: list[_Node] = []
        for node in nodes:
            if node.name != "include":
                if node.block is not None:
                    node.block = expand(node.block)
                result.append(node)
                continue
            where = f"in {path.name} (line {node.line})"
            if node.block is not None or len(node.args) != 1 or not node.args[0]:
                raise UnsupportedNginxConfigError(f"Invalid `include` {where}")
            for included in _find_included(node.args[0], path.parent, main_dir, where):
                result.extend(_read_nodes(included, main_dir, depth + 1))
        return result

    return expand(nodes)


def _canonical_word(word: str) -> str:
    if re.fullmatch(r"""[^\s;{}"'\\#]+""", word) and word.isprintable():
        return word
    escaped = word.replace("\\", "\\\\").replace('"', '\\"')
    for char, code in (("\n", "\\n"), ("\r", "\\r"), ("\t", "\\t")):
        escaped = escaped.replace(char, code)
    return f'"{escaped}"'


def _canonical(nodes: Iterable[_Node]) -> str:
    """One-line text of a list of nodes. Different token sequences give different texts."""
    parts = []
    for node in nodes:
        words = " ".join(_canonical_word(word) for word in [node.name, *node.args])
        parts.append(f"{words};" if node.block is None else f"{words} {{ {_canonical(node.block)} }}")
    return " ".join(parts)


def _sections(*sections: tuple[str, str]) -> str:
    return " ".join(f"{name} {{ {text} }}" for name, text in sections if text)


# --- Directive classes ------------------------------------------------------------------------


# Settings whose invalid uses are errors, and all the inherited settings that are modeled.
_CHECKED = frozenset({"client_max_body_size", "auth_basic", "auth_basic_user_file"})
_INHERITED = _CHECKED | {"allow", "deny", "satisfy", "root", "index", "error_page"}

# Directives of a location that are modeled, at least for some of their arguments.
_REWRITE_DIRECTIVES = frozenset({"rewrite", "if", "set", "return"})
_LOCATION_DIRECTIVES = (
    _INHERITED | _REWRITE_DIRECTIVES | {"proxy_pass", "internal", "alias", "try_files", "limit_except"}
)

# (min, max) argument counts of the modeled directives and of the blocks that structure a file.
_ARG_COUNTS = {
    "client_max_body_size": (1, 1),
    "auth_basic": (1, 1),
    "auth_basic_user_file": (1, 1),
    "proxy_pass": (1, 1),
    "return": (1, 2),
    "http": (0, 0),
    "server": (0, 0),
    "location": (1, 2),
}

# Settings shared by the proxying modules, after the `proxy_`, `fastcgi_`, ... prefix.
_PROXY_TUNING = """
    bind buffer_size buffering buffers busy_buffers_size cache cache_background_update cache_bypass
    cache_convert_head cache_key cache_lock cache_lock_age cache_lock_timeout cache_max_range_offset
    cache_methods cache_min_uses cache_revalidate cache_use_stale cache_valid catch_stderr
    connect_timeout cookie_domain cookie_flags cookie_path force_ranges headers_hash_bucket_size
    headers_hash_max_size hide_header http_version ignore_client_abort ignore_headers index
    intercept_errors keep_conn limit_rate max_temp_file_size method next_upstream
    next_upstream_timeout next_upstream_tries no_cache param pass_header pass_request_body
    pass_request_headers pass_trailers read_timeout redirect request_buffering send_lowat
    send_timeout set_body set_header socket_keepalive split_path_info ssl_certificate
    ssl_certificate_cache ssl_certificate_key ssl_ciphers ssl_conf_command ssl_crl ssl_key_log
    ssl_name ssl_password_file ssl_protocols ssl_server_name ssl_session_reuse
    ssl_trusted_certificate ssl_verify ssl_verify_depth store store_access temp_file_write_size
    temp_path
""".split()

# Directives that do not affect which status or upstream is chosen. `ssl_verify_client` and
# `ssl_reject_handshake` are absent on purpose: they refuse requests.
_EXTRAS = frozenset("""
    listen server_name server_tokens types default_type
    access_log error_log log_not_found log_subrequest open_log_file_cache status_zone
    add_header add_trailer expires etag
    charset charset_types override_charset source_charset
    gzip gzip_buffers gzip_comp_level gzip_disable gzip_hash gzip_http_version gzip_min_length
    gzip_no_buffer gzip_proxied gzip_static gzip_types gzip_vary gzip_window gunzip gunzip_buffers
    brotli brotli_buffers brotli_comp_level brotli_min_length brotli_static brotli_types brotli_window
    sub_filter sub_filter_last_modified sub_filter_once sub_filter_types
    client_body_buffer_size client_body_in_file_only client_body_in_single_buffer
    client_body_temp_path client_body_timeout client_header_buffer_size client_header_timeout
    large_client_header_buffers connection_pool_size request_pool_size output_buffers
    postpone_output subrequest_output_buffer_size read_ahead
    keepalive_disable keepalive_min_timeout keepalive_requests keepalive_time keepalive_timeout
    lingering_close lingering_time lingering_timeout reset_timedout_connection send_lowat send_timeout
    chunked_transfer_encoding limit_rate limit_rate_after
    aio aio_write directio directio_alignment sendfile sendfile_max_chunk tcp_nodelay tcp_nopush
    open_file_cache open_file_cache_errors open_file_cache_min_uses open_file_cache_valid
    absolute_redirect port_in_redirect server_name_in_redirect
    ignore_invalid_headers underscores_in_headers resolver resolver_timeout
    set_real_ip_from real_ip_header real_ip_recursive
    http2 http2_body_preread_size http2_chunk_size http2_max_concurrent_streams http2_recv_buffer_size
    http3 http3_hq http3_max_concurrent_streams http3_stream_buffer_size quic_active_connection_id_limit
    quic_bpf quic_gso quic_host_key quic_retry
    ssl ssl_buffer_size ssl_certificate ssl_certificate_cache ssl_certificate_key ssl_ciphers
    ssl_client_certificate ssl_crl ssl_dhparam ssl_early_data ssl_ecdh_curve ssl_password_file
    ssl_prefer_server_ciphers ssl_protocols ssl_session_cache ssl_session_ticket_key
    ssl_session_tickets ssl_session_timeout ssl_stapling ssl_stapling_file ssl_stapling_responder
    ssl_stapling_verify ssl_trusted_certificate ssl_verify_depth
""".split()) | {
    f"{module}_{name}" for module in ("proxy", "fastcgi", "uwsgi", "scgi", "grpc") for name in _PROXY_TUNING
}

# Definitions next to the servers: without effect until a directive refers to them.
_HTTP_DEFINITIONS = frozenset("""
    upstream map map_hash_bucket_size map_hash_max_size geo split_clients charset_map log_format
    limit_req_zone limit_conn_zone proxy_cache_path fastcgi_cache_path uwsgi_cache_path scgi_cache_path
    server_names_hash_bucket_size server_names_hash_max_size types_hash_bucket_size types_hash_max_size
    variables_hash_bucket_size variables_hash_max_size
""".split())

_MAIN_DIRECTIVES = frozenset("""
    events user pid daemon master_process worker_processes worker_cpu_affinity worker_priority
    worker_rlimit_core worker_rlimit_nofile worker_shutdown_timeout working_directory error_log
    load_module env lock_file pcre_jit ssl_engine ssl_object_cache_inheritable thread_pool
    timer_resolution debug_points stream mail
""".split())

_PASS_DIRECTIVES = frozenset(
    {"proxy_pass", "fastcgi_pass", "uwsgi_pass", "scgi_pass", "grpc_pass", "memcached_pass"}
)

# Control directives that never send a request to another location. `error_page` can do so for the
# statuses they produce, see `_ServerScope.reachable_text`.
_LOCAL_CONTROL = (_PASS_DIRECTIVES - {"proxy_pass"}) | frozenset("""
    allow deny satisfy internal stub_status empty_gif
    limit_req limit_req_status limit_req_log_level limit_req_dry_run
    limit_conn limit_conn_status limit_conn_log_level limit_conn_dry_run
""".split())

# Statuses that the model produces by itself. The other ones (500, 502, ...) also have causes
# outside the model, such as a backend that does not answer.
_MODELED_STATUSES = frozenset({401, 403, 404, 405, 413})
_REDIRECT_STATUSES = frozenset({301, 302, 303, 307, 308})
_HTTP_METHODS = frozenset(
    "GET HEAD POST PUT DELETE MKCOL COPY MOVE OPTIONS PROPFIND PROPPATCH LOCK UNLOCK PATCH".split()
)
_ROOT_VARIABLES = re.compile(r"\$\{?(?:document_root|realpath_root|request_filename)\b")


class _NotModeledError(ValueError):
    """A directive is used in a way that the model does not cover."""

    def __init__(self, node: _Node, detail: str = "") -> None:
        super().__init__(f"`{node.name}` not modeled" + (f" ({detail})" if detail else ""))


@dataclass(frozen=True)
class DirectiveCoverage:
    """How the model treats a directive, or a family of directives."""

    status: str         # "exact", "environment", "ignored" or "opaque"
    description: str


_DIRECTIVE_COVERAGE: dict[str, tuple[str, str]] = {
    "location": ("exact", "`=`, `^~`, prefix, `~` and `~*` patterns, and named `@` locations; nested in a prefix location when the selection is the same at one level, else opaque"),
    "server": ("exact", "the server is an input of the model (its index), not chosen from `Host`"),
    "http": ("exact", "container"),
    "client_max_body_size": ("exact", "declared and chunked bodies, `0` for unlimited"),
    "auth_basic": ("exact", "without a user file nginx does not protect, and the tool refuses the file"),
    "auth_basic_user_file": ("exact", "whether the request carries valid credentials is an input"),
    "allow": ("exact", "IPv4 addresses and ranges, `all`; the address of the client is an input"),
    "deny": ("exact", "same as `allow`"),
    "satisfy": ("exact", "`all` and `any`, with `auth_basic` and `allow`/`deny`"),
    "return": ("exact", "code with text or URL; at server level when it is the first directive of the rewrite module"),
    "rewrite": ("exact", "`last`, `break`, `redirect`, `permanent`, with captures in the replacement"),
    "if": ("exact", "a variable alone, `=`, `!=`, `~`, `~*` and their negations, `-f`, `-d`, `-e`; a pattern with a capture is opaque"),
    "set": ("exact", "a variable made of text and variables of the request; at server level, a constant text first"),
    "break": ("exact", "in a location, when it is the first directive of the rewrite module"),
    "internal": ("exact", "only an internal redirect reaches the location"),
    "limit_except": ("exact", "methods outside the list go through the `allow`/`deny` of the block"),
    "proxy_pass": ("exact", "the upstream is the outcome; the answer of the upstream is not modeled"),
    "error_page": ("exact", "internal redirects to a location, with the new status"),
    "root": ("environment", "which files exist is an input of the model, identical for V1 and V2"),
    "alias": ("environment", "same as `root`; `alias` with a `try_files` URI fallback is opaque"),
    "index": ("environment", "which files exist is an input"),
    "try_files": ("environment", "files, directories, `=code` and `@name`; a URI fallback with `alias` is opaque"),
}
_IGNORED_COVERAGE = {
    "listen, logs, gzip, SSL, buffers, timeouts": (
        _EXTRAS,
        "directives that do not choose the status or the upstream: logging, compression, headers, caching, "
        "timeouts, TLS and HTTP/2 settings, `proxy_*` tuning and the same for `fastcgi_`, `uwsgi_`, `scgi_`, `grpc_`",
    ),
    "upstream, map, geo, log_format": (_HTTP_DEFINITIONS, "definitions with no effect until a directive uses them"),
    "events, worker_processes, user": (_MAIN_DIRECTIVES, "main context directives"),
}
_OPAQUE_COVERAGE = {
    "fastcgi_pass, uwsgi_pass, scgi_pass, grpc_pass, memcached_pass": (
        _PASS_DIRECTIVES - {"proxy_pass"}, "the location is opaque: its outcome is `unmodeled`, the same in both versions",
    ),
    "limit_req, limit_conn, stub_status, empty_gif": (
        frozenset(
            "limit_req limit_req_status limit_req_log_level limit_req_dry_run limit_conn limit_conn_status "
            "limit_conn_log_level limit_conn_dry_run stub_status empty_gif".split()
        ),
        "the location is opaque",
    ),
}


def directive_coverage() -> dict[str, DirectiveCoverage]:
    """
    Every directive or family that the frontend knows, by name, with its status. A directive that is
    not listed makes the location it appears in opaque: its outcome is `unmodeled`.
    """
    found = {name: DirectiveCoverage(*entry) for name, entry in _DIRECTIVE_COVERAGE.items()}
    for table, status in ((_IGNORED_COVERAGE, "ignored"), (_OPAQUE_COVERAGE, "opaque")):
        for name, (_, text) in table.items():
            found[name] = DirectiveCoverage(status, text)
    return found


def covered_directives() -> dict[str, str]:
    """The status of each single directive name, to check the table against the parser."""
    status = {name: entry[0] for name, entry in _DIRECTIVE_COVERAGE.items()}
    for table, label in ((_IGNORED_COVERAGE, "ignored"), (_OPAQUE_COVERAGE, "opaque")):
        status.update({name: label for names, _ in table.values() for name in names})
    return status


def _is_extra(node: _Node) -> bool:
    return node.name in _EXTRAS and (node.block is None or node.name == "types")


def _is_modeled_setting(node: _Node) -> bool:
    """Whether the model covers this occurrence of an inherited directive."""
    if node.name not in _INHERITED:
        return False
    try:
        _parse_setting(node)
    except _NotModeledError:
        return False
    return True


def _parse_setting(node: _Node) -> Any:
    """Value of an inherited directive. Raise `_NotModeledError` if the model does not cover it."""
    if node.block is not None or not node.args:
        raise _NotModeledError(node, "invalid arguments")
    match node.name:
        case "allow" | "deny":
            return _parse_access_rule(node)
        case "satisfy":
            if node.args not in (["any"], ["all"]):
                raise _NotModeledError(node, "invalid arguments")
        case "root" if any("$" in arg or not arg for arg in node.args):
            raise _NotModeledError(node, "variable")
        case "index" if any(not arg for arg in node.args):
            raise _NotModeledError(node, "invalid arguments")
        case "root" if len(node.args) != 1:
            raise _NotModeledError(node, "invalid arguments")
        case "auth_basic" if "$" in node.args[0]:
            raise _NotModeledError(node, "variable")    # it may evaluate to `off`
        case "error_page":
            return _parse_error_page(node)
    return node.args


def _parse_access_rule(node: _Node) -> AccessRule:
    if len(node.args) != 1:
        raise _NotModeledError(node, "invalid arguments")
    if node.args[0] == "all":
        return AccessRule(node.name == "allow")
    try:
        # As in nginx, the low bits of the address are ignored.
        network = ipaddress.IPv4Network(node.args[0], strict=False)
    except ValueError:
        raise _NotModeledError(node, "only IPv4 addresses are") from None
    if "/" in node.args[0] and not re.fullmatch(r"[0-9.]+/[0-9]+", node.args[0]):
        raise _NotModeledError(node, "netmask")
    if network.prefixlen == 0:
        return AccessRule(node.name == "allow")
    return AccessRule(
        node.name == "allow", (int(network.network_address), int(network.broadcast_address))
    )


def _parse_error_page(node: _Node) -> ErrorPage:
    """The context of a redirect to the client is left empty."""
    *codes, target = node.args
    answer = codes.pop() if codes and codes[-1].startswith("=") else None
    if not codes or not all(re.fullmatch(r"[345][0-9][0-9]", code) for code in codes):
        raise _NotModeledError(node, "invalid arguments")
    if answer is not None and not re.fullmatch(r"=([1-9][0-9][0-9])?", answer):
        raise _NotModeledError(node, "invalid arguments")
    if any(code.startswith("3") for code in codes):
        raise _NotModeledError(node, "redirect status")
    if "$" in target or not target:
        raise _NotModeledError(node, "variable")
    statuses = tuple(map(int, codes))
    if target.startswith("/"):
        return ErrorPage(statuses, ("uri", _to_bytes(target.partition("?")[0])))
    if target.startswith("@"):
        return ErrorPage(statuses, ("named", target))
    status = int(answer[1:]) if answer and answer[1:] else 0
    return ErrorPage(statuses, ("redirect", status if status in _REDIRECT_STATUSES else 302, ""))


def _parse_template(node: _Node, text: str, variables: dict[str, Template]) -> Template:
    """
    Split a string with variables into parts. `variables` gives those that the location knows in
    addition to the variables of the request.
    """
    parts: list[tuple[Any, ...]] = []

    def add(part: tuple[Any, ...]) -> None:
        if part[0] == "lit" and parts and parts[-1][0] == "lit":
            parts[-1] = ("lit", parts[-1][1] + part[1])
        elif part != ("lit", ""):
            parts.append(part)

    end = 0
    for found in re.finditer(r"\$(?:([1-9])|\{([A-Za-z0-9_]+)\}|([A-Za-z0-9_]+))?", text):
        add(("lit", _to_bytes(text[end : found.start()])))
        end = found.end()
        name = (found[2] or found[3] or "").lower()     # nginx ignores the case of variable names
        known: dict[str, Template] = {
            "uri": (("uri",),),
            "document_uri": (("uri",),),
            "request_method": (("method",),),
            "request_uri": (("requestUri",),),
            **variables,
        }
        if found[1]:
            add(("capture", int(found[1])))
        elif name in known:
            for part in known[name]:
                add(part)
        else:
            raise _NotModeledError(node, f"variable `{found[0]}`")
    add(("lit", _to_bytes(text[end:])))
    return tuple(parts)


def _has_captures(template: Template) -> bool:
    return any(part[0] == "capture" for part in template)


def _starts_with_slash(template: Template) -> bool:
    """Whether every value is an absolute URI. Nginx matches other ones against no location."""
    return bool(template) and (template[0] == ("uri",) or (template[0][0] == "lit" and template[0][1][:1] == "/"))


def _check_nodes(nodes: list[_Node], names: Iterable[str], label: str) -> None:
    """Raise on invalid uses of the directives `names` in one block."""
    seen: set[str] = set()
    for node in nodes:
        if node.name not in names:
            continue
        where = f"in {label} context (line {node.line})"
        is_block = node.name in ("http", "server", "location")
        if (node.block is not None) != is_block:
            raise UnsupportedNginxConfigError(
                f"`{node.name}` must {'' if is_block else 'not '}be a block {where}"
            )
        lo, hi = _ARG_COUNTS[node.name]
        if not lo <= len(node.args) <= hi:
            raise UnsupportedNginxConfigError(f"Invalid number of arguments for `{node.name}` {where}")
        if node.name in seen and node.name not in ("server", "location", "return"):
            raise UnsupportedNginxConfigError(f"More than one `{node.name}` {where}")
        seen.add(node.name)
        if node.name == "return":
            _return_status(node)


def _return_status(node: _Node) -> int | None:
    """Status of `return <code> [text-or-url]` or `return <url>` (302); None if not modeled."""
    first = node.args[0]
    if re.fullmatch(r"[0-9]{1,3}", first):
        return int(first) if int(first) >= 100 else None
    if len(node.args) == 1 and first.startswith(("http://", "https://", "$scheme")):
        return 302
    raise UnsupportedNginxConfigError(f"Invalid `return {' '.join(node.args)}` (line {node.line})")


# --- Building the model -----------------------------------------------------------------------


@dataclass(frozen=True)
class _Settings:
    """Settings inherited from http to server to location."""

    max_body_bytes: int | None = _DEFAULT_MAX_BODY   # None = unlimited
    auth_realm: str = "off"
    auth_user_file: str = ""
    access: tuple[_Node, ...] = ()          # `allow` and `deny`
    satisfy: tuple[_Node, ...] = ()
    root: tuple[_Node, ...] = ()
    index: tuple[_Node, ...] = ()
    error_pages: tuple[_Node, ...] = ()

    @property
    def exact_nodes(self) -> tuple[_Node, ...]:
        """The directives in effect that only appear in a context when their location is opaque."""
        return self.access + self.satisfy + self.root + self.index + self.error_pages

    @property
    def auth_enabled(self) -> bool:
        # Case-sensitive, as in nginx: `auth_basic OFF;` enables a realm named "OFF".
        return self.auth_realm != "off"

    def auth_text(self) -> str:
        if not self.auth_enabled:
            return ""
        return _canonical(
            [_Node("auth_basic", [self.auth_realm], 0), _Node("auth_basic_user_file", [self.auth_user_file], 0)]
        )


def _resolve_settings(nodes: list[_Node], parent: _Settings) -> _Settings:
    """Apply the inheritable directives of one level on top of the parent level."""
    max_body, realm, user_file = parent.max_body_bytes, parent.auth_realm, parent.auth_user_file
    for node in nodes:
        if node.name == "client_max_body_size":
            max_body = _parse_body_limit(node.args[0])
        elif node.name == "auth_basic":
            realm = node.args[0]
        elif node.name == "auth_basic_user_file":
            user_file = node.args[0]

    def own(inherited: tuple[_Node, ...], *names: str) -> tuple[_Node, ...]:
        """A level that has one of these directives replaces all of the parent level."""
        return tuple(node for node in nodes if node.name in names) or inherited

    return _Settings(
        max_body,
        realm,
        user_file,
        own(parent.access, "allow", "deny"),
        own(parent.satisfy, "satisfy"),
        own(parent.root, "root"),
        own(parent.index, "index"),
        own(parent.error_pages, "error_page"),
    )


def _parse_location_match(node: _Node) -> tuple[str, str]:
    """Return `(kind, path)`; a modifier may be glued to the path."""
    if len(node.args) == 2:
        kind, path = node.args
        if kind not in (EXACT, NO_REGEX, REGEX, REGEX_NOCASE):
            raise UnsupportedNginxConfigError(
                f"Invalid modifier in `location {' '.join(node.args)}` (line {node.line})"
            )
        return kind, path
    path = node.args[0]
    for kind in (EXACT, NO_REGEX, REGEX_NOCASE, REGEX):
        if path.startswith(kind):
            return kind, path[len(kind):]
    return (NAMED if path.startswith("@") else PREFIX), path


def _parse_condition(node: _Node, variables: dict[str, Template]) -> tuple[bool, tuple[Any, ...]]:
    """Condition of an `if`, as `(negated, condition)`."""
    words = list(node.args)
    if not words or not words[0].startswith("(") or not words[-1].endswith(")"):
        raise _NotModeledError(node, "invalid condition")
    words[0] = words[0][1:]
    words[-1] = words[-1][:-1]
    words = words[not words[0] :]
    if len(words) > 1 and not words[-1]:
        words.pop()

    def value(text: str) -> Template:
        template = _parse_template(node, text, variables)
        if _has_captures(template):
            raise _NotModeledError(node, "capture")
        return template

    is_variable = bool(words) and re.fullmatch(r"\$(?:\w+|\{\w+\})", words[0], re.ASCII) is not None
    match words:
        case [name] if is_variable:
            return False, ("truthy", value(name))
        case ["-f" | "!-f" | "-d" | "!-d" | "-e" | "!-e" as test, path]:
            kinds = {"f": "file", "d": "dir", "e": "entry"}
            return test.startswith("!"), (kinds[test[-1]], value(path))
        case [name, "=" | "!=" as test, expected] if is_variable:
            return test == "!=", ("equal", value(name), value(expected))
        case [name, "~" | "~*" | "!~" | "!~*" as test, pattern] if is_variable:
            if (regex := parse_regex(pattern)) is None:
                raise _NotModeledError(node, "regular expression")
            return test.startswith("!"), ("search", value(name), regex, test.endswith("*"))
    raise _NotModeledError(node, "condition")


def _is_plain_return(node: _Node) -> bool:
    """Whether `error_page` applies to the answer of a `return`."""
    status = _return_status(node)
    return status is not None and status >= 400 and status != 444 and len(node.args) == 1


def _parse_program(
    nodes: list[_Node], variables: dict[str, Template], context: Callable[[str], str], program_text: str
) -> tuple[Instr, ...]:
    """The rewrite directives of a location. `context` adds a text to the context of the location."""
    program: list[Instr] = []
    for node in nodes:
        if (node.block is not None) != (node.name == "if"):
            raise _NotModeledError(node, "invalid arguments")
        match node.name:
            case "if":
                assert node.block is not None
                other = next((child for child in node.block if child.name not in ("rewrite", "return", "set")), None)
                if other is not None:
                    raise _NotModeledError(node, f"`{other.name}` inside")
                inner = _parse_program(node.block, variables, context, program_text)
                program += [("branch", *_parse_condition(node, variables), len(inner)), *inner]
            case "set":
                if len(node.args) != 2 or not re.fullmatch(r"\$\w+", node.args[0], re.ASCII):
                    raise _NotModeledError(node, "invalid arguments")
                name = node.args[0][1:].lower()
                value = _parse_template(node, node.args[1], variables)
                if variables.get(name) != (("var", name),) or _has_captures(value):
                    raise _NotModeledError(node, f"variable `${name}`")
                program.append(("set", name, value))
            case "return":
                try:
                    status = _return_status(node)
                except (UnsupportedNginxConfigError, IndexError):
                    status = None
                if status is None or len(node.args) > 2:
                    raise _NotModeledError(node, "invalid arguments")
                text = "" if node.args == [str(status)] else _canonical([node])     # a text or a URL
                # The values of its variables depend on the directives executed before.
                text += f" {program_text}" if "$" in text else ""
                program.append(("ret", status, context(text), _is_plain_return(node)))
            case _:
                program.append(_parse_rewrite(node, variables, context, program_text))
    return tuple(program)


def _parse_rewrite(
    node: _Node, variables: dict[str, Template], context: Callable[[str], str], program_text: str
) -> Instr:
    if len(node.args) not in (2, 3) or not node.args[0]:
        raise _NotModeledError(node, "invalid arguments")
    pattern, replacement, *flags = node.args
    flag = flags[0] if flags else ""
    if flag not in ("", "last", "break", "redirect", "permanent"):
        raise _NotModeledError(node, "invalid arguments")
    if (regex := parse_regex(pattern)) is None:
        raise _NotModeledError(node, "regular expression")
    if replacement.startswith(("http://", "https://", "$scheme")) or flag in ("redirect", "permanent"):
        status = 301 if flag == "permanent" else 302
        return ("rewrite", regex, (), "redirect", status, context(f"{_canonical([node])} {program_text}"))
    # The arguments are not part of the URI. They are in the text that identifies the redirect.
    template = _parse_template(node, replacement.partition("?")[0], variables)
    if not _starts_with_slash(template):
        raise _NotModeledError(node, "relative URI")
    if _has_captures(template) and not _has_exact_captures(regex):
        raise _NotModeledError(node, "captures of a repeated group")
    return ("rewrite", regex, template, {"": "next", "last": "last", "break": "stop"}[flag], 0, "")


@dataclass(frozen=True)
class _ServerScope:
    """What the locations of one server inherit, and what they can refer to."""

    settings: _Settings
    surroundings: str       # text around the servers, without the modeled directives
    extras: str             # extras of the server block
    opaque_context: str     # whole server block plus the complete text around the servers
    opaque_reason: str      # why every location is opaque, or ""
    bodies: dict[tuple[str, str], list[_Node]]  # location blocks by kind and path
    hoisted: frozenset[tuple[str, str]] = frozenset()   # nested locations, moved to the server level
    constants: tuple[tuple[str, str], ...] = ()     # variables that `set` gives a constant value at server level

    def context(self, texts: Iterable[str]) -> str:
        return _sections(
            ("surroundings", self.surroundings),
            ("server-settings", self.extras),
            ("location-settings", " ".join(filter(None, texts))),
        )

    def build_location(self, kind: str, path: str, body: list[_Node]) -> NginxLocation:
        label = f"`location {f'{kind} ' if kind not in (PREFIX, NAMED) else ''}{path}`"
        body = _without_break(body)
        _check_nodes(body, _CHECKED | {"proxy_pass", "return"}, label)
        settings = _resolve_settings(body, self.settings)
        if settings.auth_enabled and not settings.auth_user_file:
            raise UnsupportedNginxConfigError(
                f"`auth_basic` without `auth_basic_user_file` in effect in {label}: "
                "nginx serves such requests without authentication"
            )
        for node in body:
            if node.name == "proxy_pass" and not node.args[0]:
                raise UnsupportedNginxConfigError(f"Empty `proxy_pass` in {label} (line {node.line})")

        unknown = [node.name for node in body if not _is_extra(node) and node.name not in _LOCATION_DIRECTIVES]
        reason = self.opaque_reason
        if unknown and not reason:
            reason = f"{', '.join(f'`{name}`' for name in dict.fromkeys(unknown))} not modeled"
        if not reason:
            try:
                return self._model(kind, path, body, settings)
            except _NotModeledError as exc:
                reason = str(exc)
        return self._opaque(kind, path, body, settings, reason)

    def _new_location(self, kind: str, path: str, body: list[_Node], settings: _Settings) -> NginxLocation:
        loc = NginxLocation(path, kind, settings.max_body_bytes, settings.auth_enabled)
        loc.has_handler = any(node.name in _PASS_DIRECTIVES for node in body)
        loc.upstream = next((node.args[0] for node in body if node.name == "proxy_pass"), None)
        shown = [node for node in body if node.name in _LOCATION_DIRECTIVES - _CHECKED - {"proxy_pass", "return"}]
        shown += [node for node in settings.exact_nodes if node not in shown]
        for node in shown:
            loc.notes.setdefault(node.name, []).append(_canonical([node]))
        return loc

    # --- Opaque locations

    def _opaque(
        self, kind: str, path: str, body: list[_Node], settings: _Settings, reason: str
    ) -> NginxLocation:
        loc = self._new_location(kind, path, body, settings)
        loc.opaque, loc.opaque_reason = True, reason
        handlers = _PASS_DIRECTIVES | {"stub_status", "empty_gif"}
        pages = settings.error_pages
        names = {node.name for node in body}
        around = " ".join([self.surroundings, self.extras, _canonical(body)])
        if names & _PASS_DIRECTIVES and not (
            names & (_REWRITE_DIRECTIVES | {"try_files", "internal", "location"})
            or re.search(r"_intercept_errors on;", around)
        ):
            # Nginx itself does not answer 404 or 405 when it passes a request to a backend.
            pages = tuple(node for node in pages if not set(node.args[:-1]) <= {"404", "405"})
        reached = self._reachable_text(pages)
        # Without a handler, the index file of a directory may be in another location.
        has_index = bool(settings.root) or any(node.name == "alias" for node in body)
        stays = not has_index or any(node.name in handlers for node in body)
        local = all(self._is_local(node) or self._is_local_location(node, has_index) for node in body)
        if self.opaque_reason or reached is None or not stays or not local:
            loc.whole_server = True
            loc.context = self.opaque_context
            return loc
        limit = "0" if settings.max_body_bytes is None else str(settings.max_body_bytes)
        loc.context = self.context([
            f"client_max_body_size {limit};",
            settings.auth_text(),
            _canonical(settings.exact_nodes),
            _canonical([_Node("location", [kind, path], 0, body)]),
            reached,
        ])
        return loc

    @staticmethod
    def _is_local(node: _Node) -> bool:
        """Whether a directive sends no request to another location, `error_page` aside."""
        if _is_extra(node) or node.name in ("error_page", "break"):
            return True
        if node.block is not None:
            return False
        if node.name == "try_files":
            return bool(node.args) and node.args[-1].startswith("=")
        return (
            node.name in _LOCAL_CONTROL
            or node.name in ("proxy_pass", "return", "root", "alias", "index", "satisfy")
            or (node.name in _CHECKED and _is_modeled_setting(node))
        )

    @classmethod
    def _is_local_location(cls, node: _Node, has_index: bool) -> bool:
        """
        Whether a nested location sends no request to another location: its directives are local, it
        has no `error_page` of its own, and it serves no index file, which may be in another location.
        """
        if node.name != "location" or node.block is None:
            return False
        body = node.block
        if _contains_location(body) or not all(map(cls._is_local, body)) or any(n.name == "error_page" for n in body):
            return False
        files_only = any(
            n.name == "try_files" and not any(arg.endswith("/") for arg in n.args[:-1]) for n in body
        )
        handlers = _PASS_DIRECTIVES | {"stub_status", "empty_gif", "return"}
        has_index = has_index or any(n.name in ("root", "alias") for n in body)
        return not has_index or files_only or any(n.name in handlers for n in body)

    def _reachable_text(self, error_pages: Iterable[_Node]) -> str | None:
        """
        Text of the locations that answer for these `error_page` directives, or None if it is not
        known which ones do.
        """
        texts = []
        skeleton = NginxServer([NginxLocation(path, kind) for kind, path in self.bodies])
        for node in error_pages:
            try:
                what, value = _parse_error_page(node).target[:2]
            except _NotModeledError:
                return None
            if what == "redirect":
                continue
            found = skeleton.find_named(value) if what == "named" else skeleton.select_uri(value)
            if found is None or (what == "uri" and skeleton.select_definite(_from_bytes(value)) is not found):
                return None
            if (found.kind, found.path_prefix) in self.hoisted:
                return None     # its settings come from the location around it
            body = self.bodies[found.kind, found.path_prefix]
            if not all(map(self._is_local, body)) or (what == "uri" and value.endswith("/")):
                return None
            settings = _resolve_settings(body, self.settings)
            limit = "0" if settings.max_body_bytes is None else str(settings.max_body_bytes)
            texts += [
                f"client_max_body_size {limit};",
                settings.auth_text(),
                _canonical(settings.exact_nodes),
                _canonical([_Node("location", [found.kind, found.path_prefix], 0, body)]),
            ]
        return " ".join(filter(None, dict.fromkeys(texts)))

    # --- Modeled locations

    def _model(self, kind: str, path: str, body: list[_Node], settings: _Settings) -> NginxLocation:
        """Raise `_NotModeledError` if an argument or a combination is outside the model."""
        loc = self._new_location(kind, path, body, settings)
        nodes: dict[str, list[_Node]] = {}
        for node in body:
            nodes.setdefault(node.name, []).append(node)
            if node.name in _INHERITED:
                _parse_setting(node)
        for name in ("internal", "satisfy", "root", "alias", "try_files", "limit_except"):
            if len(nodes.get(name, [])) > 1:
                raise _NotModeledError(nodes[name][1], "more than one")
        for node in nodes.get("internal", []):
            if node.args or node.block is not None:
                raise _NotModeledError(node, "invalid arguments")
            loc.internal = True

        loc.rules = tuple(map(_parse_access_rule, settings.access))
        loc.satisfy_any = any(node.args == ["any"] for node in settings.satisfy)
        root = self._parse_root(kind, path, nodes, settings)
        try_node = nodes.get("try_files", [None])[0]
        rewrites = [node for node in body if node.name in _REWRITE_DIRECTIVES]
        variables = self._variables(rewrites, root or _DEFAULT_ROOT)
        if limits := nodes.get("limit_except"):
            for other in (*rewrites, try_node, *nodes.get("alias", [])):
                if other is not None:
                    raise _NotModeledError(limits[0], f"together with `{other.name}`")
            loc.limit_except = self._parse_limit_except(limits[0], settings)
        if try_node is not None:
            loc.try_files = self._parse_try_files(try_node, variables, bool(nodes.get("alias")))
        for idx_node in nodes.get("index", []):
            if any("$" in arg for arg in idx_node.args):
                raise _NotModeledError(idx_node, "variable")
        if loc.upstream is None:
            loc.root = root
            if root is not None or try_node is not None:
                unconditional_return = bool(rewrites) and rewrites[0].name == "return"
                no_trailing_slash = kind == EXACT and not path.endswith("/")
                try_files_no_dir = loc.try_files is not None and not any(
                    is_dir for _, is_dir in loc.try_files.candidates
                )
                if unconditional_return or no_trailing_slash or try_files_no_dir:
                    loc.index = ()
                else:
                    for idx_node in settings.index:
                        if any("$" in arg for arg in idx_node.args):
                            raise _NotModeledError(idx_node, "variable")
                    loc.index = tuple(
                        _to_bytes(name) for node in settings.index for name in node.args
                    ) or NginxLocation.index
        if try_node is not None:
            loc.root = root or _DEFAULT_ROOT
            if loc.upstream is not None:
                loc.index = ()

        texts = self._texts(loc, nodes, settings, rewrites)
        program_text = _canonical(rewrites)

        def context(extra: str = "") -> str:
            return self.context([*texts, extra])

        self._apply_program(loc, settings, rewrites, variables, texts, context, program_text)
        loc.context = context()
        self._apply_error_pages(loc, settings, context)
        if not loc.direct:
            match = [f"match {_canonical_word(kind)} {_canonical_word(path)};"] if loc.regex_key else []
            client = [node for node in body if node.name.startswith(("set_real_ip", "real_ip"))]
            hop_nodes = [*rewrites, *nodes.get("try_files", []), *nodes.get("alias", []), *client]
            hop_nodes += [*settings.root, *settings.index, *settings.error_pages]
            loc.hop_context = _sections(("redirect", " ".join([*match, _canonical(hop_nodes)])))
        return loc

    def _parse_root(
        self, kind: str, path: str, nodes: dict[str, list[_Node]], settings: _Settings
    ) -> Root | None:
        """The directory in effect, None if there is none (files are then not modeled)."""
        if aliases := nodes.get("alias"):
            node = aliases[0]
            if nodes.get("root") or node.block is not None or len(node.args) != 1 or not node.args[0]:
                raise _NotModeledError(node, "invalid arguments")
            if "$" in node.args[0]:
                raise _NotModeledError(node, "variable")
            if kind not in _STATIC_KINDS or not path:
                raise _NotModeledError(node, "location without a path")
            if any(rewrite.args[-1:] == ["break"] for rewrite in self._rewrites_of(nodes)):
                raise _NotModeledError(node, "together with `rewrite ... break`")
            return Root(_to_bytes(node.args[0]), len(_to_bytes(path)))
        if not settings.root:
            return None
        return Root(_to_bytes(settings.root[0].args[0].removesuffix("/")))

    @staticmethod
    def _rewrites_of(nodes: dict[str, list[_Node]]) -> list[_Node]:
        """The `rewrite` directives of a location, with those inside `if` blocks."""
        inner = [child for node in nodes.get("if", []) for child in node.block or []]
        return nodes.get("rewrite", []) + [node for node in inner if node.name == "rewrite"]

    def _variables(self, rewrites: list[_Node], root: Root) -> dict[str, Template]:
        """Variables known in a location besides those of the request."""
        result: dict[str, Template] = {name: (("lit", _to_bytes(value)),) for name, value in self.constants}
        if not root.strip:
            directory = (("lit", root.dir),) if root.dir else ()
            result.update({"document_root": directory, "request_filename": (*directory, ("uri",))})

        def names(nodes: Iterable[_Node]) -> list[str]:
            return [
                name
                for node in nodes
                for name in (
                    [node.args[0].lstrip("$").lower()] if node.name == "set" and node.args else names(node.block or [])
                )
            ]

        everywhere = [name for body in self.bodies.values() for name in names(body)]
        reserved = {"uri", "document_uri", "request_method", "request_uri", "document_root", "request_filename"}
        reserved |= set(result)
        for name in dict.fromkeys(own := names(rewrites)):
            # Another location, `map` or `geo` may also give it a value.
            elsewhere = re.search(rf"\${re.escape(name)}\b", self.surroundings, re.IGNORECASE)
            if name not in reserved and everywhere.count(name) == own.count(name) and not elsewhere:
                result[name] = (("var", name),)
        return result

    def _parse_limit_except(self, node: _Node, settings: _Settings) -> LimitExcept:
        methods = {method.upper() for method in node.args}
        if node.block is None or not methods or not methods <= _HTTP_METHODS:
            raise _NotModeledError(node, "invalid arguments")
        for child in node.block:
            if child.name not in ("allow", "deny", "auth_basic", "auth_basic_user_file"):
                raise _NotModeledError(node, f"`{child.name}` inside")
            _parse_setting(child)
        inner = _resolve_settings(node.block, settings)
        if inner.auth_enabled and not inner.auth_user_file:
            raise _NotModeledError(node, "`auth_basic` without `auth_basic_user_file`")
        if "GET" in methods:
            methods.add("HEAD")
        return LimitExcept(tuple(sorted(methods)), tuple(map(_parse_access_rule, inner.access)), inner.auth_enabled)

    def _parse_try_files(self, node: _Node, variables: dict[str, Template], is_alias: bool) -> TryFiles:
        if node.block is not None or len(node.args) < 2:
            raise _NotModeledError(node, "invalid arguments")

        def parse_uri(text: str) -> Template:
            template = _parse_template(node, text, variables)
            if not _starts_with_slash(template):
                raise _NotModeledError(node, "relative URI")
            if _has_captures(template):
                raise _NotModeledError(node, "capture")
            if any(part == ("requestUri",) for part in template):
                raise _NotModeledError(node, "variable `$request_uri`")
            return template

        *names, last = node.args
        candidates = []
        for name in names:
            template = parse_uri(name.removesuffix("/"))
            if is_alias and template != _REQUEST_FORM:
                raise _NotModeledError(node, "together with `alias`")
            candidates.append((template, name.endswith("/")))
        if last.startswith("="):
            status = int(last[1:]) if re.fullmatch(r"=[45][0-9][0-9]", last) else 0
            if status in (0, 444, 499):
                raise _NotModeledError(node, f"answer `{last}`")
            return TryFiles(tuple(candidates), ("code", status))
        if last.startswith("@"):
            self._check_named(node, last)
            return TryFiles(tuple(candidates), ("named", last))
        # Nginx cuts the value at the first `?`, which may come from `$is_args`.
        if found := re.search(r"\?|\$is_args\b|\$\{is_args\}", last):
            arguments = last[found.end() :].replace("{", "").replace("}", "")
            if found[0] != "?" and arguments not in ("", "$args", "$query_string"):
                raise _NotModeledError(node, "variable `$is_args`")
            last = last[: found.start()]
        template = parse_uri(last)
        if is_alias:
            raise _NotModeledError(node, "together with `alias`")
        return TryFiles(tuple(candidates), ("uri", template))

    def _check_named(self, node: _Node, name: str) -> None:
        if (NAMED, name) not in self.bodies:
            raise _NotModeledError(node, f"unknown location `{name}`")

    def _texts(
        self, loc: NginxLocation, nodes: dict[str, list[_Node]], settings: _Settings, rewrites: list[_Node]
    ) -> list[str]:
        """The texts that are in effect in a modeled location and that the model does not interpret."""
        extras = [node for group in nodes.values() for node in group if _is_extra(node)]
        texts = [_canonical([node]) for node in extras]
        has_upstream_uri = loc.upstream is not None and "/" in loc.upstream.partition("://")[2]
        if loc.regex_key is not None:
            texts.append(f"match {_canonical_word(loc.kind)} {_canonical_word(loc.path_prefix)};")   # captures
        elif has_upstream_uri:
            # The URI sent upstream then depends on the path of the location.
            texts.append(f"match {_canonical_word(loc.path_prefix)};")
        texts.append(settings.auth_text())
        for node in nodes.get("limit_except", []):
            if any(child.name.startswith("auth_basic") for child in node.block or []):
                texts.append(_canonical([node]))
        if loc.upstream is not None and loc.try_files is not None:
            texts.append(_canonical([*nodes["try_files"], *nodes.get("alias", []), *settings.root]))
        if loc.upstream is None and loc.root is None:
            texts.append(_canonical(settings.index))

        # Variables of these texts whose values depend on directives that are modeled.
        used = " ".join([self.surroundings, self.extras, *texts, loc.upstream or ""])
        if _ROOT_VARIABLES.search(used):
            texts.append(_canonical([*nodes.get("alias", []), *settings.root]))
        program_text = _canonical(rewrites)
        names = re.findall(r"set \$(\w+)", program_text)
        reads_program = any(re.search(rf"\$\{{?{name}\b", used, re.IGNORECASE) for name in names)
        if reads_program or re.search(r"\$[1-9]", used) or (has_upstream_uri and " break;" in program_text):
            texts.append(program_text)

        # Errors with causes outside the model, such as a backend that does not answer.
        intercepts = re.search(r"\bproxy_intercept_errors on;", used) is not None
        pages = [
            node
            for node in settings.error_pages
            if (intercepts and loc.upstream is not None)
            or not set(_parse_error_page(node).codes) <= _MODELED_STATUSES
        ]
        if pages:
            reached = self._reachable_text(pages) if loc.upstream is not None else ""
            texts += [_canonical(pages), self.opaque_context if reached is None else reached]
        return texts

    def _apply_program(
        self,
        loc: NginxLocation,
        settings: _Settings,
        rewrites: list[_Node],
        variables: dict[str, Template],
        texts: list[str],
        context: Callable[[str], str],
        program_text: str,
    ) -> None:
        first = rewrites[0] if rewrites else None
        if first is not None and first.name == "return":    # nginx stops at the first one
            status = _return_status(first)
            if status is None:
                raise _NotModeledError(first, "invalid arguments")
            # Nothing after the rewrite phase is reached.
            loc.try_files, loc.root, loc.index = None, None, NginxLocation.index
            caught = {code for node in settings.error_pages for code in _parse_error_page(node).codes}
            if not (_is_plain_return(first) and status in caught):
                loc.return_status = status
                if first.args != [str(status)]:
                    texts.append(_canonical([first]))   # a text or a URL
                return
        loc.program = _parse_program(rewrites, variables, context, program_text)

    def _apply_error_pages(
        self, loc: NginxLocation, settings: _Settings, context: Callable[[str], str]
    ) -> None:
        """Keep the `error_page` directives for the statuses that the location can produce."""
        plain = {instr[1] for instr in loc.program if instr[0] == "ret" and instr[3]}
        possible = set(plain)
        possible |= {413} if loc.max_body_bytes is not None else set()
        possible |= {404} if loc.internal else set()
        if loc.return_status is None:
            rules, require_auth = loc.rules, loc.require_auth
            if loc.limit_except is not None:
                rules, require_auth = rules + loc.limit_except.rules, require_auth or loc.limit_except.require_auth
            possible |= {401} if require_auth else set()
            possible |= {403} if rules else set()
            if loc.try_files is not None and loc.try_files.fallback[0] == "code":
                possible.add(loc.try_files.fallback[1])
            if loc.upstream is None:
                possible |= {403, 404, 405} if loc.root is not None else {404, 405}
        pages = []
        for node in settings.error_pages:
            page = _parse_error_page(node)
            codes = tuple(code for code in page.codes if code in possible)
            if not codes:
                continue
            if page.target[0] == "named":
                self._check_named(node, page.target[1])
            if page.target[0] == "redirect":
                page = replace(page, target=(*page.target[:2], context(_canonical([node]))))
            pages.append(replace(page, codes=codes))
            if plain & set(codes) and any(
                instr[0] == "set" or (instr[0] == "rewrite" and instr[3] == "next") for instr in loc.program
            ):
                # The URI and the variables at the time of the `return` are not kept.
                raise _NotModeledError(node, "after `rewrite` or `set`")
        loc.error_pages = tuple(pages)

    def slash_redirects(self, locations: list[NginxLocation]) -> Iterator[NginxLocation]:
        """
        Answers to `/dir` when only `/dir/` is a location and it passes requests to a backend.

        nginx then sends a 301, after checking the body limit of `/dir/`, without trying the
        regular expressions.
        """
        nodes: dict[str, list[NginxLocation]] = {}
        for loc in locations:
            if loc.kind in _STATIC_KINDS:
                nodes.setdefault(loc.path_prefix, []).append(loc)
        for path, group in nodes.items():
            short = path[:-1]
            if not path.endswith("/") or not short or short in nodes:
                continue
            owner = next((loc for loc in group if loc.exact), group[0])
            if any(loc.has_handler for loc in group):
                if owner.opaque and owner.notes.keys() & {"error_page", "internal"}:
                    yield NginxLocation(
                        short, EXACT, opaque=True, context=owner.context, whole_server=owner.whole_server,
                        opaque_reason=f"redirected to `{path}`, which is opaque",
                    )
                    continue
                pages = [
                    replace(page, codes=tuple(code for code in page.codes if code == 413 or owner.internal))
                    for page in owner.error_pages
                ]
                yield NginxLocation(
                    short, EXACT, owner.max_body_bytes, return_status=301, context=owner.context,
                    internal=owner.internal, hop_context=owner.hop_context,
                    error_pages=tuple(page for page in pages if page.codes),
                )
            elif any(loc.whole_server for loc in group):    # an unknown directive may be a handler
                yield NginxLocation(
                    short, EXACT, opaque=True, context=self.opaque_context, whole_server=True,
                    opaque_reason=f"may be redirected to `{path}`, which is opaque",
                )


_SERVER_REWRITE = frozenset({"return", "rewrite", "if", "set", "break"})

# Variables of nginx and of its usual modules. `set` may change some of them, such as `$args`.
_BUILTIN_VARIABLES = frozenset("""
    ancient_browser arg args binary_remote_addr body_bytes_sent bytes_received bytes_sent connection
    connection_requests connection_time connections_active connections_reading connections_waiting
    connections_writing content_length content_type cookie date_gmt date_local document_root
    document_uri fastcgi_path_info fastcgi_script_name gzip_ratio host hostname http https invalid_referer
    is_args limit_conn_status limit_rate limit_req_status modern_browser msec msie nginx_version pid pipe
    proxy_add_x_forwarded_for proxy_host proxy_port proxy_protocol_addr proxy_protocol_port
    proxy_protocol_server_addr proxy_protocol_server_port query_string realip_remote_addr
    realip_remote_port realpath_root remote_addr remote_port remote_user request request_body
    request_body_file request_completion request_filename request_id request_length request_method
    request_time request_uri scheme secure_link secure_link_expires sent_http server_addr server_name
    server_port server_protocol status tcpinfo_rtt tcpinfo_rttvar tcpinfo_snd_cwnd tcpinfo_rcv_space
    time_iso8601 time_local uid_got uid_reset uid_set upstream uri
""".split())
_BUILTIN_PREFIXES = ("arg_", "cookie_", "http_", "sent_http_", "sent_trailer_", "upstream_", "ssl_", "jwt_", "geoip")


def _set_names(nodes: Iterable[_Node]) -> list[str]:
    """The variables of every `set`, at any depth."""
    return [
        name
        for node in nodes
        for name in (
            [node.args[0].lstrip("$").lower()] if node.name == "set" and node.args else _set_names(node.block or [])
        )
    ]


def _server_constants(body: list[_Node], around: str) -> dict[str, str]:
    """
    The variables that the first directives of the rewrite module at server level set to a text
    without variables (`set $public /var/www/public;`). Nginx runs them before it selects a location,
    and again after an internal redirect, so every directive of the server that reads such a
    variable reads this text. A variable that is set anywhere else in the server, defined around the
    servers (`map`, `geo`), or known to nginx is not one of them.
    """
    found: dict[str, str] = {}
    everywhere = _set_names(body)
    for node in body:
        if node.name not in _SERVER_REWRITE:
            continue
        if node.name != "set" or node.block is not None or len(node.args) != 2:
            break
        target, value = node.args
        if not re.fullmatch(r"\$\w+", target, re.ASCII) or "$" in value:
            break
        name = target[1:].lower()
        if (
            name in found or everywhere.count(name) != 1 or name in _BUILTIN_VARIABLES
            or name.startswith(_BUILTIN_PREFIXES) or re.search(rf"\${{?{name}\b", around, re.IGNORECASE)
        ):  # fmt: skip
            break
        found[name] = value
    return found


def _substitute(nodes: list[_Node], constants: dict[str, str]) -> list[_Node]:
    """The same nodes with the constants written out in `root`, `alias` and `index`, at any depth."""
    if not constants:
        return nodes
    pattern = re.compile(r"\$(?:\{(\w+)\}|(\w+))", re.ASCII)

    def value(found: re.Match[str]) -> str:
        return constants.get((found[1] or found[2]).lower(), found[0])

    result = []
    for node in nodes:
        args = [pattern.sub(value, arg) for arg in node.args] if node.name in ("root", "alias", "index") else node.args
        block = None if node.block is None else _substitute(node.block, constants)
        result.append(_Node(node.name, args, node.line, block))
    return result


def _without_break(body: list[_Node]) -> list[_Node]:
    """
    A location without its `break`, when it is the first directive of the rewrite module: `break`
    then only stops the directives of the module that come after it, which never run.
    """
    for index, node in enumerate(body):
        if node.name not in _SERVER_REWRITE:
            continue
        if node.name != "break" or node.args or node.block is not None:
            return body
        return body[:index] + [other for other in body[index + 1 :] if other.name not in _SERVER_REWRITE]
    return body


def _server_return(
    body: list[_Node], settings: _Settings, skipped: Iterable[_Node] = ()
) -> tuple[int, _Node] | None:
    """
    The `return` that answers every request of a server, as `(status, directive)`. Nginx runs the
    directives of the rewrite module at server level before it selects a location, so a `return`
    that comes first answers before any location, body limit, access rule or file. None if the
    first of these directives is not a `return`, or if the model does not cover the server.
    `skipped` are directives of the module whose only effect is known (a constant `set`).
    """
    ids = {id(node) for node in skipped}
    rewrites = [node for node in body if node.name in _SERVER_REWRITE and id(node) not in ids]
    if not rewrites or rewrites[0].name != "return" or rewrites[0].block is not None:
        return None
    node = rewrites[0]
    # A directive that the model does not know may act before the rewrite phase
    for child in body:
        if child.name not in _SERVER_REWRITE | {"location"} and not _is_extra(child) and not _is_modeled_setting(child):
            return None
    if not 1 <= len(node.args) <= 2:
        return None
    status = _return_status(node)
    if status is None:
        return None
    try:
        caught = {code for page in settings.error_pages for code in _parse_error_page(page).codes}
    except _NotModeledError:
        return None
    if _is_plain_return(node) and status in caught:
        return None     # `error_page` redirects again to the server, whose `return` runs again
    return status, node


@dataclass
class _Hoisting:
    """
    The nested locations of one location, moved to the server level with the same selection.

    Nginx first selects among the locations of the server by their static paths. When the result is
    a prefix location with nested ones, it selects among them in the same way, and their regular
    expressions come before those of the server. Without regular expressions at server level, and
    when no other location at server level competes with the nested paths, this is the selection of
    one level where the nested locations are next to their parent, and the other prefix locations
    of the server are `^~`: for their paths, nginx never looks at the nested regular expressions.
    """

    parent: int                                 # index of the location with nested ones
    own: list[_Node]                            # its directives without the nested locations
    children: list[tuple[str, str, _Node]]      # kind, path and block of each nested location
    noregex: bool                               # the other prefix locations become `^~`


# Directives of the parent that the nested locations inherit in a way that is not modeled
_HOISTING_EXCLUDED = frozenset({"internal", "alias", "limit_except", "if"})


def _competes(kind: str, path: str, other_kind: str, other_path: str, parent: str) -> bool:
    """Whether a location of the server can take a request from the nested location `path`."""
    if kind == EXACT:
        if other_kind == EXACT:
            return other_path == path
        return len(other_path) > len(parent) and other_path.startswith(parent) and path.startswith(other_path)
    if other_kind == EXACT:
        return False
    longer = len(other_path) > len(parent) and other_path.startswith(parent)
    return longer and (path.startswith(other_path) or other_path.startswith(path))


def _hoisting(location_nodes: list[_Node], matches: list[tuple[str, str]]) -> tuple[_Hoisting | None, str]:
    """
    The nested locations of the server moved to its level, or the reason why they are not. Those in
    a regular expression location stay in it: nginx looks at them only once it has selected their
    parent, which stays opaque.
    """
    parents = [
        index
        for index, node in enumerate(location_nodes)
        if _contains_location(node.block or []) and matches[index][0] not in (REGEX, REGEX_NOCASE)
    ]
    if not parents:
        return None, ""
    index = parents[0]
    first = location_nodes[index]
    reason = f"nested `location` (line {first.line}) not modeled"
    if len(parents) > 1:
        return None, f"{reason}: nested locations in more than one location"
    kind, path = matches[index]
    if kind not in (PREFIX, NO_REGEX):
        return None, f"{reason}: they are in a location that is not a prefix one"
    has_server_regex = any(other in (REGEX, REGEX_NOCASE) for other, _ in matches)
    if has_server_regex and kind != NO_REGEX:
        return None, f"{reason}: regular expressions at server level"
    if any(_contains_location(node.block or []) for node in location_nodes[index].block or [] if node.name != "location"):
        return None, f"{reason}: in a block"
    own, children = [], []
    for node in first.block or []:
        if node.name != "location":
            if node.name in _HOISTING_EXCLUDED or (node.block is not None and node.name != "types") or (
                not _is_extra(node) and node.name not in _LOCATION_DIRECTIVES | {"break"}
            ):
                return None, f"{reason}: `{node.name}` around them"
            own.append(node)
            continue
        child_kind, child_path = _parse_location_match(node)
        if child_kind == NAMED:
            return None, reason
        if child_kind in (REGEX, REGEX_NOCASE) and has_server_regex:
            return None, f"{reason}: regular expressions at server level"
        if child_kind in _STATIC_KINDS:
            if not child_path.startswith(path) or _contains_location(node.block or []):
                return None, reason
            for (other_kind, other_path), other in zip(matches, location_nodes, strict=True):
                if other is not first and other_kind in _STATIC_KINDS and _competes(
                    child_kind, child_path, other_kind, other_path, path
                ):
                    return None, f"{reason}: `{child_path}` competes with `{other_path}` at server level"
            if kind == NO_REGEX and child_kind == PREFIX:
                child_kind = NO_REGEX
        children.append((child_kind, child_path, node))
    keys = [(PREFIX if k == NO_REGEX else k, p) for k, p, _ in children]
    if len(set(keys)) != len(keys):
        return None, reason
    noregex = any(k in (REGEX, REGEX_NOCASE) for k, _, _ in children)
    return _Hoisting(index, own, children, noregex), ""


def _has_top_level_alt(pattern: str) -> bool:
    """Whether `pattern` contains an unparenthesized `|`."""
    depth = 0
    in_class = False
    i = 0
    while i < len(pattern):
        c = pattern[i]
        if c == "\\":
            i += 2
            continue
        if in_class:
            if c == "]":
                in_class = False
        elif c == "[":
            in_class = True
        elif c == "(":
            depth += 1
        elif c == ")":
            depth = max(0, depth - 1)
        elif c == "|" and depth == 0:
            return True
        i += 1
    return False


def _nocase_to_case_sensitive(pattern: str) -> str | None:
    """Rewrite an ASCII case-insensitive regex into an equivalent case-sensitive one, or None."""
    out: list[str] = []
    in_class = False
    i = 0
    while i < len(pattern):
        c = pattern[i]
        if c == "\\":
            if i + 1 >= len(pattern):
                return None
            out.append(pattern[i : i + 2])
            i += 2
            continue
        if in_class:
            if c == "]":
                in_class = False
                out.append(c)
                i += 1
                continue
            if i + 2 < len(pattern) and pattern[i + 1] == "-" and pattern[i + 2] != "]":
                lo, hi = c, pattern[i + 2]
                if lo.isascii() and lo.isalpha() and hi.isascii() and hi.isalpha():
                    out.append(f"{lo.lower()}-{hi.lower()}{lo.upper()}-{hi.upper()}")
                else:
                    out.append(pattern[i : i + 3])
                i += 3
                continue
            if c.isascii() and c.isalpha():
                out.append(c.lower() + c.upper())
            else:
                out.append(c)
            i += 1
            continue
        if c == "[":
            in_class = True
            out.append(c)
            i += 1
            continue
        if c == "(" and i + 1 < len(pattern) and pattern[i + 1] == "?":
            if pattern[i : i + 3] == "(?:":
                out.append("(?:")
                i += 3
                continue
            return None
        if c.isascii() and c.isalpha():
            out.append(f"[{c.lower()}{c.upper()}]")
        else:
            out.append(c)
        i += 1
    return "".join(out)


def _expand_regex_nested(
    kind: str, path: str, block: list[_Node]
) -> tuple[list[_Node], list[tuple[str, str, list[_Node], _Node]]] | None:
    """
    Flatten nested regex locations inside an anchored literal prefix regex such as
    `location ~ ^/uploads/ { location ~ /_?optimized/ { ... } }`.
    Children are placed immediately before the parent with intersected patterns, preserving nginx's
    selection order (earlier server regexes still win; inside the parent, children are tried in
    file order before falling back to the parent).
    """
    if kind != REGEX or not re.fullmatch(r"\^/[A-Za-z0-9_./-]+/", path):
        return None
    prefix = path[1:]
    if any(_contains_location(n.block or []) for n in block if n.name != "location"):
        return None
    own: list[_Node] = []
    children: list[tuple[str, str, list[_Node], _Node]] = []
    for node in block:
        if node.name != "location":
            if (
                node.name in _HOISTING_EXCLUDED
                or (node.block is not None and node.name != "types")
                or (not _is_extra(node) and node.name not in _LOCATION_DIRECTIVES | {"break"})
            ):
                return None
            own.append(node)
            continue
        child_kind, child_path = _parse_location_match(node)
        if child_kind not in (REGEX, REGEX_NOCASE) or _contains_location(node.block or []):
            return None
        if "^" in child_path or _has_top_level_alt(child_path):
            return None
        rewritten = _nocase_to_case_sensitive(child_path) if child_kind == REGEX_NOCASE else child_path
        if rewritten is None:
            return None
        if child_path.startswith("/"):
            combined = f"^{prefix}(?:.*/)?{rewritten[1:]}"
        elif child_path.startswith(r"\.") and "." not in prefix:
            combined = f"^{prefix}.*{rewritten}"
        else:
            return None
        children.append((REGEX, combined, node.block or [], node))
    if not children:
        return None
    return own, children


# Nginx answers 400 to a request whose path does not start with `/`, before it selects a location.
# Every other path has a longer prefix location (`/`, given or implicit), so this one takes only those.
def _not_absolute() -> NginxLocation:
    return NginxLocation("", NO_REGEX, None, return_status=400)


def _build_server(
    node: _Node, parent: _Settings, surroundings: str, all_surroundings: str, inherited_reason: str
) -> NginxServer:
    body = node.block or []
    _check_nodes(body, _CHECKED | {"location"}, "server")
    constants = {} if inherited_reason else _server_constants(body, all_surroundings)
    body = _substitute(body, constants)
    constant_sets = [
        child for child in body if child.name == "set" and child.args and child.args[0][1:].lower() in constants
    ]
    is_constant = {id(child) for child in constant_sets}
    location_nodes = [child for child in body if child.name == "location"]
    matches = [_parse_location_match(child) for child in location_nodes]
    # The constant `set` directives are in every context of the server
    extras = [child for child in body if _is_extra(child) or id(child) in is_constant]

    settings = _resolve_settings(body, parent)
    answer = None if inherited_reason else _server_return(body, settings, constant_sets)
    reason = inherited_reason
    hoisting = None
    if not reason and answer is None:
        for child in body:
            if id(child) in is_constant:
                continue
            if child.name != "location" and not _is_extra(child) and not _is_modeled_setting(child):
                reason = f"`{child.name}` at server level (line {child.line}) not modeled"
                break
        if not reason:
            hoisting, reason = _hoisting(location_nodes, matches)

    # The locations at one level, in the order of the file: kind, path, body, and the nested location
    entries: list[tuple[str, str, list[_Node], _Node | None]] = []
    for index, (child, (kind, path)) in enumerate(zip(location_nodes, matches, strict=True)):
        if hoisting is not None and index == hoisting.parent:
            entries.append((kind, path, hoisting.own, None))
            entries += [(k, p, c.block or [], c) for k, p, c in hoisting.children]
        else:
            noregex = hoisting is not None and hoisting.noregex and kind == PREFIX
            entries.append((NO_REGEX if noregex else kind, path, child.block or [], None))

    scope = _ServerScope(
        settings=settings,
        surroundings=surroundings,
        extras=_canonical(extras),
        opaque_context=_sections(("surroundings", all_surroundings), ("server", _canonical(body) or ";")),
        opaque_reason=reason,
        bodies={(kind, path): block for kind, path, block, _ in entries},
        hoisted=frozenset((kind, path) for kind, path, _, nested in entries if nested is not None),
        constants=tuple(constants.items()),
    )
    inner = scope
    if hoisting is not None:
        # The nested locations inherit the settings of their parent, and its other directives
        around = _canonical(child for child in hoisting.own if _is_extra(child))
        parent_path = matches[hoisting.parent][1]
        inner = replace(
            scope,
            settings=_resolve_settings(hoisting.own, settings),
            extras=" ".join(filter(None, [scope.extras, f"nested-in {_canonical_word(parent_path)} {{ {around} }}"])),
        )
    server = NginxServer(
        names=[name for child in body if child.name == "server_name" for name in child.args],
        opaque_context=scope.opaque_context,
    )
    seen: set[tuple[str, str]] = set()
    for kind, path, block, nested in entries:
        key = (PREFIX if kind == NO_REGEX else kind, path)   # `/a` and `^~ /a` conflict in nginx
        if key in seen:
            line = f" (line {nested.line})" if nested is not None else ""
            raise UnsupportedNginxConfigError(
                f"Duplicate `location {' '.join(filter(None, (kind, path)))}` in server context{line}"
            )
        seen.add(key)
        if answer is None:
            base_scope = scope if nested is None else inner
            expanded = (
                _expand_regex_nested(kind, path, block)
                if not reason and kind == REGEX and _contains_location(block)
                else None
            )
            if expanded is not None:
                own_block, child_entries = expanded
                if not any((ck, cp) in seen for ck, cp, _, _ in child_entries):
                    around = _canonical(n for n in own_block if _is_extra(n))
                    child_scope = replace(
                        base_scope,
                        settings=_resolve_settings(own_block, base_scope.settings),
                        extras=" ".join(
                            filter(None, [base_scope.extras, f"nested-in {_canonical_word(path)} {{ {around} }}"])
                        ),
                    )
                    for ck, cp, cblock, _ in child_entries:
                        seen.add((ck, cp))
                        cloc = child_scope.build_location(ck, cp, cblock)
                        cloc.notes["nested in"] = [f"location {kind} {path}"]
                        server.locations.append(cloc)
                    loc = base_scope.build_location(kind, path, own_block)
                    if nested is not None:
                        loc.notes["nested in"] = [f"location {matches[hoisting.parent][1]}"] if hoisting else []
                    server.locations.append(loc)
                    continue
            loc = base_scope.build_location(kind, path, block)
            if nested is not None:
                loc.notes["nested in"] = [f"location {matches[hoisting.parent][1]}"] if hoisting else []
            server.locations.append(loc)

    if answer is not None:
        # The `return` of the server answers before a location is selected: one location stands for all
        status, node = answer
        text = "" if node.args == [str(status)] else _canonical([node])
        texts = [("surroundings", surroundings), ("server-settings", scope.extras), ("server-return", text)]
        if "$" in text:    # its variables may read any directive of the server or around it
            server_text = _canonical(child for child in body if child.name != "location")
            texts = [("surroundings", all_surroundings), ("server", server_text), ("server-return", text)]
        loc = NginxLocation("/", PREFIX, None, return_status=status, context=_sections(*texts))
        loc.notes["return"] = [f"{_canonical([node])} (server level, before any location)"]
        server.locations.append(loc)
        server.implicit.append(_not_absolute())
        return server
    if not reason:
        server.implicit.extend(scope.slash_redirects(server.locations))
    # Nginx applies the server settings to requests that match no location. Without a
    # `location /`, represent them by an explicit one, so that removing a server-level
    # `auth_basic` is also visible on those paths.
    if (PREFIX, "/") not in seen and (PREFIX, "") not in seen:
        kind = NO_REGEX if hoisting is not None and hoisting.noregex else PREFIX
        unmatched = scope.build_location(kind, "/", [])
        is_default = unmatched == NginxLocation("/", context=unmatched.context)
        (server.implicit if is_default else server.locations).append(unmatched)
    if (PREFIX, "") not in seen:
        server.implicit.append(_not_absolute())
    return server


def _contains_location(nodes: list[_Node]) -> bool:
    return any(node.name == "location" or _contains_location(node.block or []) for node in nodes)


def parse_nginx_conf(path: Path) -> NginxIR:
    """Parse an nginx.conf, or a fragment of one that starts at the http level."""
    nodes = _read_nodes(path, path.parent)
    main: list[_Node] = []
    neutral = _HTTP_DEFINITIONS | _MAIN_DIRECTIVES
    if any(node.name == "http" for node in nodes):
        _check_nodes(nodes, {"http"}, "top-level")
        main = [node for node in nodes if node.name != "http"]
        if any(node.name == "server" for node in main):
            raise UnsupportedNginxConfigError("Unsupported `server` in top-level context next to an `http` block")
        nodes = next(node.block or [] for node in nodes if node.name == "http")
        neutral = _HTTP_DEFINITIONS
    _check_nodes(nodes, _CHECKED | {"server"}, "http")

    around = [node for node in nodes if node.name != "server"]
    unknown = [node for node in main if node.name not in _MAIN_DIRECTIVES] + [
        node
        for node in around
        if node.name not in neutral and not _is_extra(node) and not _is_modeled_setting(node)
    ]
    reason = f"`{unknown[0].name}` outside the servers (line {unknown[0].line}) not modeled" if unknown else ""
    surroundings, all_surroundings = (
        _sections(("main", _canonical(main)), ("http", _canonical(kept)))
        for kept in ([node for node in around if node.name not in _INHERITED], around)
    )

    settings = _resolve_settings(around, _Settings())
    ir = NginxIR(
        [
            _build_server(node, settings, surroundings, all_surroundings, reason)
            for node in nodes
            if node.name == "server"
        ]
    )
    if not ir.servers:
        raise UnsupportedNginxConfigError("No `server` block found")
    return ir


def _load_versions(v1_path: Path, v2_path: Path) -> tuple[NginxIR, NginxIR]:
    """Parse V1 and V2. Servers correspond by position, so a different count makes all opaque."""
    ir1, ir2 = parse_nginx_conf(v1_path), parse_nginx_conf(v2_path)
    if len(ir1.servers) != len(ir2.servers):
        for server in ir1.servers + ir2.servers:
            server.make_opaque(
                f"V1 has {len(ir1.servers)} servers and V2 has {len(ir2.servers)}, so they cannot be matched"
            )
    return ir1, ir2


class _IdTable:
    """Numbers the context texts and the regular expressions. Id 0 is the empty context."""

    def __init__(self) -> None:
        self._contexts: dict[str, int] = {"": 0}
        self._regexes: dict[RegexKey, int] = {}

    def context(self, text: str) -> int:
        return self._contexts.setdefault(text, len(self._contexts))

    def regex(self, key: RegexKey) -> int:
        return self._regexes.setdefault(key, len(self._regexes))

    def regex_key(self, number: int) -> RegexKey:
        return list(self._regexes)[number]

    def contexts(self) -> dict[int, str]:
        return {number: text for text, number in self._contexts.items() if text}

    def regexes(self, interpreted: bool | None = None) -> dict[int, str]:
        """The patterns by number: all of them, or those that are or are not interpreted."""
        return {
            number: _regex_label(key)
            for key, number in self._regexes.items()
            if interpreted is None or (parse_regex(key[0]) is not None) == interpreted
        }


def _regex_label(key: RegexKey) -> str:
    pattern, nocase = key
    return f"{REGEX_NOCASE if nocase else REGEX} {pattern}"


# How the paths of the spec, of the intent and of the theorems relate to what a client sends.
_REQUEST_PATH_NOTE = (
    "Paths are compared with the request path after nginx has normalized it: percent-decoded, with "
    "`.` and `..` segments resolved and repeated slashes merged. A request for `/a//b` or `/a%2Fb` "
    "is a request for `/a/b`."
)


def _path_note(loc: NginxLocation) -> str:
    """Warning about the path of a location that a normalized request path cannot match as written."""
    if loc.kind not in _STATIC_KINDS:
        return ""
    if re.search(r"//|/\.\.?/" + (r"|/\.\.?$" if loc.exact else ""), loc.path_prefix):
        return "no client request has this path after normalization, only an internal redirect can"
    if re.search(r"%[0-9A-Fa-f]{2}", loc.path_prefix):
        return "compared as written with the decoded request path, so `%` has to be sent as `%25`"
    return ""


def _describe_location(loc: NginxLocation, ids: _IdTable) -> dict[str, Any]:
    entry: dict[str, Any] = {"path": loc.path_prefix, "match": _KIND_LABELS[loc.kind]}
    if note := _path_note(loc):
        entry["path_note"] = note
    if loc.regex_key is not None:
        entry["regex"] = ids.regex(loc.regex_key)
        entry["regex_interpreted"] = loc.pattern is not None
    entry["max_body_bytes"] = "unlimited" if loc.max_body_bytes is None else loc.max_body_bytes
    entry["require_auth"] = loc.require_auth
    if loc.upstream:
        entry["proxy_pass"] = loc.upstream
    if loc.return_status is not None:
        entry["return_status"] = loc.return_status
    if loc.notes:
        entry["directives"] = {name: list(texts) for name, texts in loc.notes.items()}
    if loc.opaque:
        entry["outcome"] = UNMODELED
    elif loc.return_status is not None:
        entry["outcome"] = "return"
    elif loc.upstream:
        entry["outcome"] = "proxy_pass"
    else:
        entry["outcome"] = "static_files" if loc.root is not None else "not_found"
    entry["opaque"] = loc.opaque
    if loc.opaque:
        entry["opaque_because"] = loc.opaque_reason
    entry["context"] = ids.context(loc.context)
    return entry


def extract_human_spec(path: Path) -> dict[str, Any]:
    """Generate a developer/sysadmin-readable YAML specification of nginx.conf."""
    ir = parse_nginx_conf(path)
    ids = _IdTable()
    servers: list[dict[str, Any]] = []
    for index, server in enumerate(ir.servers):
        entry: dict[str, Any] = {"server": index, "server_name": server.names}
        entry["routes"] = [_describe_location(loc, ids) for loc in server.locations]
        redirects = [loc.path_prefix for loc in server.implicit if loc.return_status is not None]
        if redirects:
            entry["redirected_to_trailing_slash"] = redirects
        servers.append(entry)
    spec: dict[str, Any] = {"domain": "nginx", "source": path.name, "request_paths": _REQUEST_PATH_NOTE}
    if len(servers) == 1:
        spec.update((key, value) for key, value in servers[0].items() if not key.startswith("server"))
    else:
        spec["servers"] = servers
    if regexes := ids.regexes():
        spec["regexes"] = regexes
    if contexts := ids.contexts():
        spec["contexts"] = contexts
    return spec


# --- Lean generation --------------------------------------------------------------------------


def _reject_control_chars(value: str) -> str:
    """Return `value` unchanged, or raise if it holds control or line-separator characters."""
    if any(unicodedata.category(c) in ("Cc", "Cs", "Zl", "Zp") for c in value):
        raise UnsupportedNginxConfigError(f"Control character in {value!r} is not supported")
    return value


def _lean_str(value: Any) -> str:
    """Render `value` as a quoted Lean string literal."""
    if not isinstance(value, str):
        raise ValueError(f"Expected a string, got {value!r}")
    escaped = _reject_control_chars(value).replace("\\", "\\\\").replace('"', '\\"')
    return f'"{escaped}"'


def _comment_text(text: str) -> str:
    """Text for a one-line Lean comment, with the non-printable characters escaped."""
    return "".join(c if c.isprintable() else c.encode("unicode_escape").decode("ascii") for c in text)


_LEAN_KINDS = {PREFIX: ".plain", EXACT: ".exact", NO_REGEX: ".noRegex", NAMED: ".named"}


def _lean_bytes(text: str) -> str:
    """Render a string that holds one character per byte."""
    parts = []
    for c in text:
        if c in '"\\':
            parts.append("\\" + c)
        elif " " <= c <= "~":
            parts.append(c)
        else:
            parts.append(f"\\x{ord(c):02x}")
    return '"' + "".join(parts) + '"'


def _lean_path(path: Any) -> str:
    """Render a path of the configuration or of the intent."""
    literal = _lean_str(path)
    return literal if path.isascii() else _lean_bytes(_to_bytes(path))


def _lean_bool(value: bool) -> str:
    return "true" if value else "false"


def _lean_list(items: Iterable[str]) -> str:
    return f"[{', '.join(items)}]"


def _lean_option(value: str | None) -> str:
    return "none" if value is None else f"(some {value})"


def _regex_to_lean(regex: Regex) -> str:
    match regex[0]:
        case "lit":
            return f"(.lit {_lean_bytes(regex[1])})"
        case "cls":
            ranges = _lean_list(f"({lo}, {hi})" for lo, hi in regex[2])
            return f"(.cls {_lean_bool(regex[1])} {ranges})"
        case "rep":
            _, body, low, high, greedy = regex
            bound = _lean_option(None if high is None else str(high))
            return f"(.rep {_regex_to_lean(body)} {low} {bound} {_lean_bool(greedy)})"
        case "group":
            return f"(.group {regex[1]} {_regex_to_lean(regex[2])})"
        case "seq" | "alt":
            return f"(.{regex[0]} {_regex_to_lean(regex[1])} {_regex_to_lean(regex[2])})"
    return f".{regex[0]}"


def _template_to_lean(template: Template) -> str:
    parts = []
    for part in template:
        match part[0]:
            case "lit" | "var":
                parts.append(f".{part[0]} {_lean_bytes(part[1])}")
            case "capture":
                parts.append(f".capture {part[1]}")
            case _:
                parts.append(f".{part[0]}")
    return _lean_list(parts)


def _instr_to_lean(instr: Instr, ids: _IdTable) -> str:
    match instr:
        case ("set", name, value):
            return f".set {_lean_bytes(name)} {_template_to_lean(value)}"
        case ("ret", status, context, plain):
            return f".ret {status} {ids.context(context)} {_lean_bool(plain)}"
        case ("branch", negated, condition, size):
            what, value, *rest = condition
            args = [_template_to_lean(value)]
            if what == "equal":
                args.append(_template_to_lean(rest[0]))
            elif what == "search":
                args += [_regex_to_lean(rest[0]), _lean_bool(rest[1])]
            return f".branch {_lean_bool(negated)} (.{what} {' '.join(args)}) {size}"
    _, regex, template, flag, status, context = instr
    lean_flag = f"(.redirect {status} {ids.context(context)})" if flag == "redirect" else f".{flag}"
    return f".rewrite {_regex_to_lean(regex)} {_template_to_lean(template)} {lean_flag}"


def _rules_to_lean(rules: Iterable[AccessRule]) -> str:
    return _lean_list(
        f"⟨{_lean_bool(rule.allow)}, {_lean_option(str(rule.range) if rule.range else None)}⟩" for rule in rules
    )


def _error_page_to_lean(page: ErrorPage, ids: _IdTable) -> str:
    match page.target:
        case ("uri", uri):
            target = f".uri {_lean_bytes(uri)}"
        case ("named", name):
            target = f".named {_lean_path(name)}"
        case (_, status, context):
            target = f".redirect {status} {ids.context(context)}"
    return f"⟨{_lean_list(map(str, page.codes))}, {target}⟩"


def _exact_fields(loc: NginxLocation, ids: _IdTable) -> Iterator[str]:
    """The fields of a location whose value is not the default one of `LocationBlock`."""
    if loc.internal:
        yield "isInternal := true"
    if loc.rules:
        yield f"rules := {_rules_to_lean(loc.rules)}"
    if loc.satisfy_any:
        yield "satisfyAny := true"
    if (limits := loc.limit_except) is not None:
        methods = _lean_list(map(_lean_str, limits.methods))
        yield f"limitExcept := some ⟨{methods}, {_rules_to_lean(limits.rules)}, {_lean_bool(limits.require_auth)}⟩"
    if loc.program:
        yield f"program := {_lean_list(_instr_to_lean(instr, ids) for instr in loc.program)}"
    if loc.try_files is not None:
        candidates = _lean_list(
            f"({_template_to_lean(template)}, {_lean_bool(is_dir)})" for template, is_dir in loc.try_files.candidates
        )
        what, value = loc.try_files.fallback
        rendered = (
            str(value) if what == "code" else _lean_path(value) if what == "named" else _template_to_lean(value)
        )
        yield f"tryFiles := some ⟨{candidates}, .{what} {rendered}⟩"
    if loc.root is not None:
        yield f"root := some ⟨{_lean_bytes(loc.root.dir)}, {loc.root.strip}⟩"
    if loc.index != NginxLocation.index:
        yield f"index := {_lean_list(map(_lean_bytes, loc.index))}"
    if loc.error_pages:
        yield f"errorPages := {_lean_list(_error_page_to_lean(page, ids) for page in loc.error_pages)}"
    if loc.hop_context:
        yield f"hopCtx := {ids.context(loc.hop_context)}"


def _loc_to_lean(loc: NginxLocation, ids: _IdTable | None = None) -> str:
    """Render a location. Without an id table the context is left out (id 0)."""
    ctx = f", ctx := {ids.context(loc.context)}" if ids is not None else ""
    ids = ids or _IdTable()
    if loc.regex_key is not None:
        number, pattern = ids.regex(loc.regex_key), loc.pattern
        if pattern is None:
            kind = f".regex {number}"
        else:
            kind = f".pattern {_regex_to_lean(pattern)} {_lean_bool(loc.kind == REGEX_NOCASE)}"
    else:
        kind = _LEAN_KINDS[loc.kind]
    head = f"{{ pathPrefix := {_lean_path(loc.path_prefix)}, kind := {kind}"
    if loc.opaque:
        return f"{head}, isOpaque := true{ctx} }}"
    up = f"some {_lean_str(loc.upstream)}" if loc.upstream else "none"
    ret = f"some {loc.return_status}" if loc.return_status is not None else "none"
    limit = f"some {loc.max_body_bytes}" if loc.max_body_bytes is not None else "none"
    exact = "".join(f", {text}" for text in _exact_fields(loc, ids))
    return (
        f"{head}, maxBodyBytes := {limit}, requireAuth := {_lean_bool(loc.require_auth)}, "
        f"upstream := {up}, returnStatus := {ret}{exact}{ctx} }}"
    )


def _instr_to_json(instr: Instr, ids: _IdTable) -> list[Any]:
    """The same term as `_instr_to_lean`."""
    match instr:
        case ("ret", status, context, plain):
            return ["ret", status, ids.context(context), plain]
        case ("rewrite", regex, template, flag, status, context):
            redirect = [status, ids.context(context)] if flag == "redirect" else []
            return ["rewrite", regex, template, [flag, *redirect]]
    return list(instr)


def location_to_json(loc: NginxLocation, ids: _IdTable) -> dict[str, Any]:
    """The same term as `_loc_to_lean`, for the protocol of `diffprove-check`."""
    kind: list[Any] = [_LEAN_KINDS.get(loc.kind, "")[1:]]
    if loc.regex_key is not None:
        pattern = loc.pattern
        kind = ["regex", ids.regex(loc.regex_key)] if pattern is None else ["pattern", pattern, loc.kind == REGEX_NOCASE]
    head = {"path": _to_bytes(loc.path_prefix), "kind": kind, "ctx": ids.context(loc.context)}
    if loc.opaque:
        return {**head, "opaque": True}

    def rules(items: Iterable[AccessRule]) -> list[Any]:
        return [[rule.allow, rule.range] for rule in items]

    def target(page: ErrorPage) -> list[Any]:
        match page.target:
            case ("redirect", status, context):
                return ["redirect", status, ids.context(context)]
            case (what, value):
                return [what, _to_bytes(value) if what == "named" else value]
        raise ValueError(f"unknown error page target {page.target!r}")

    limits, files = loc.limit_except, loc.try_files
    return {
        **head,
        "max_body_bytes": loc.max_body_bytes,
        "require_auth": loc.require_auth,
        "upstream": loc.upstream or None,
        "return_status": loc.return_status,
        "internal": loc.internal,
        "rules": rules(loc.rules),
        "satisfy_any": loc.satisfy_any,
        "limit_except": limits and [limits.methods, rules(limits.rules), limits.require_auth],
        "program": [_instr_to_json(instr, ids) for instr in loc.program],
        "try_files": files and [
            files.candidates,
            [files.fallback[0], _to_bytes(files.fallback[1]) if files.fallback[0] == "named" else files.fallback[1]],
        ],
        "root": loc.root and [loc.root.dir, loc.root.strip],
        "index": loc.index,
        "error_pages": [[page.codes, target(page)] for page in loc.error_pages],
        "hop_ctx": ids.context(loc.hop_context),
    }  # fmt: skip


def _emit_loc_list(name: str, locs: list[NginxLocation], ids: _IdTable | None = None) -> str:
    if not locs:
        return f"def {name} : List LocationBlock := []\n"
    items = ",\n  ".join(_loc_to_lean(loc, ids) for loc in locs)
    return f"def {name} : List LocationBlock := [\n  {items}\n]\n"


def _changed_indices(l1: list[NginxLocation], l2: list[NginxLocation]) -> list[int] | None:
    """Positions where l1 and l2 differ, or None if their locations do not match one to one."""
    if [(loc.kind, loc.path_prefix) for loc in l1] != [(loc.kind, loc.path_prefix) for loc in l2]:
        return None
    return [i for i, (a, b) in enumerate(zip(l1, l2, strict=True)) if a != b]


_HANDLE_DEFS = (
    "LocationBlock.handle, LocationBlock.refusal, refusal, addressAllowed, AccessRule.covers, exceedsLimit,\n"
    "    Method.canRead"
)
_SELECTION_DEFS = (
    "evalDirect, selectLocation, selectRegex, longestPrefix, List.find?, LocationBlock.matchesExact,\n"
    f"    LocationBlock.matchesPrefix, LocationBlock.matchesRegex, {_HANDLE_DEFS}"
)

# States that an internal redirect can lead to, as in section 7 of Http.lean: a named location or
# None, and one of ("request",), ("exactly", uri), ("under", start) and ("requestThen", suffix).
AbsUri = tuple[str, ...]
AbsState = tuple["str | None", AbsUri]
_MAX_STATES = 200


def _template_uri(template: Template) -> AbsUri | None:
    """Mirror of `templateUri`: None for the current URI."""
    if template == _REQUEST_FORM:
        return None
    if not template or template[0][0] != "lit":
        return ("under", "")
    return ("exactly" if len(template) == 1 else "under", template[0][1])


def _index_uri(uri: AbsUri, name: str) -> AbsUri | None:
    """Mirror of `AbsUri.index`."""
    if name.startswith("/"):
        return ("exactly", name)
    match uri:
        case ("request",):
            return ("requestThen", name)
        case ("exactly", value):
            return ("exactly", value + name) if value.endswith("/") else None
        case ("under", _):
            return uri
    return ("under", "") if not uri[1] or uri[1].endswith("/") else None


def _redirect_targets(loc: NginxLocation, uri: AbsUri) -> list[AbsState]:
    """Mirror of `LocationBlock.targets`."""
    if loc.opaque:
        return []
    rewritten = [_template_uri(instr[2]) or uri for instr in loc.program if instr[0] == "rewrite"]
    candidates = [_template_uri(template) for template, _ in loc.try_files.candidates] if loc.try_files else []
    uris = [uri, *rewritten, *(candidate for candidate in candidates if candidate is not None)]
    result: list[AbsState] = []
    for page in loc.error_pages:
        if page.target[0] == "uri":
            result.append((None, ("exactly", page.target[1])))
        elif page.target[0] == "named":
            result += [(page.target[1], value) for value in uris]
    result += [(None, value) for value in rewritten]
    if loc.try_files is not None:
        what, value = loc.try_files.fallback
        if what == "uri":
            kind, *text = _template_uri(value) or ("under", "")
            result.append((None, (kind, text[0].partition("?")[0])))
        elif what == "named":
            result += [(value, current) for current in uris]
    if loc.root is not None:
        indexes = (_index_uri(value, name) for value in uris for name in loc.index)
        result += [(None, value) for value in indexes if value is not None]
    return result


def _reachable_states(server: NginxServer) -> list[AbsState] | None:
    """A list of states closed under the redirects of the server, None if it is too long."""
    reach: dict[AbsState, None] = {}
    todo: list[AbsUri] = [("request",)]
    while todo:
        uri = todo.pop()
        for loc in server.routes:
            for state in _redirect_targets(loc, uri):
                if state not in reach:
                    reach[state] = None
                    todo.append(state[1])
        if len(reach) > _MAX_STATES:
            return None
    return list(reach)


def _is_settled(s1: NginxServer, s2: NginxServer, state: AbsState) -> bool:
    """Mirror of `isSettled`: both versions select the same location in this state."""
    name, uri = state
    if name is not None:
        return s1.find_named(name) == s2.find_named(name)
    if uri[0] != "exactly":
        return False
    selected = s1.select_definite(_from_bytes(uri[1]))
    return selected is not None and selected == s2.select_definite(_from_bytes(uri[1]))


def _avoids(loc: NginxLocation, state: AbsState) -> bool:
    """Mirror of `LocationBlock.avoids`."""
    name, uri = state
    path = _to_bytes(loc.path_prefix)
    if name is not None:
        return not (loc.kind == NAMED and loc.path_prefix == name)
    if loc.kind == NAMED:
        return True
    if loc.regex_key is not None:
        pattern = loc.pattern
        if pattern is None:
            return False
        return uri[0] == "request" or (
            uri[0] == "exactly" and search_regex(pattern, loc.kind == REGEX_NOCASE, uri[1]) is None
        )
    match uri:
        case ("exactly", value):
            return value != path if loc.exact else not value.startswith(path)
        case ("under", start):
            return not path.startswith(start) and (loc.exact or not start.startswith(path))
        case ("requestThen", suffix):
            if loc.exact:
                return not path.endswith(suffix)
            return not any(path.endswith(suffix[: size + 1]) for size in range(len(suffix)))
    return True


def _states_to_lean(name: str, states: Iterable[AbsState]) -> str:
    items = []
    for named, uri in states:
        value = f".{uri[0]}" + "".join(f" {_lean_bytes(text)}" for text in uri[1:])
        items.append(f"⟨{_lean_option(_lean_path(named) if named is not None else None)}, {value}⟩")
    return f"def {name} : List AbsState := {_lean_list(items)}\n"


def _limit_only(old: NginxLocation, new: NginxLocation) -> bool:
    return replace(old, max_body_bytes=new.max_body_bytes) == new


def _redirect_obstacle(s1: NginxServer, s2: NginxServer) -> str:
    """
    Why non-regression cannot be proved for a server with internal redirects, or an empty string.
    """
    if s1.direct and s2.direct:
        return ""
    changed = _changed_indices(s1.routes, s2.routes)
    if changed is None:
        return "the locations of V1 and V2 differ in a server with internal redirects"
    if not changed:
        return ""
    reach = _reachable_states(s1)
    if reach is None:
        return "the internal redirects can lead to too many places"
    loose = [state for state in reach if not _is_settled(s1, s2, state)]
    for index in changed:
        old, new = s1.routes[index], s2.routes[index]
        name = f"`{_comment_text(old.path_prefix)}`"
        if old.kind != NAMED and not _limit_only(old, new):
            return f"{name} changes by more than its body limit in a server with internal redirects"
        if not all(_avoids(old, state) for state in loose):
            return f"an internal redirect may lead to {name}, which changes"
    return ""


def _under_facts(loc: NginxLocation, delta: _Delta) -> list[str]:
    """Tactics that say whether the paths of a location are under the path of the delta."""
    path, target = _to_bytes(loc.path_prefix), _to_bytes(delta.path)
    if not delta.prefix or path == target:
        return []
    under = path.startswith(target)
    fact = f"strStartsWith {_lean_bytes(path)} {_lean_bytes(target)} = {_lean_bool(under)}"
    if loc.exact:
        return [f"have hUnder : {fact} := by decide"]
    if under and loc.kind in _STATIC_KINDS:
        return [f"have hUnder := strStartsWith_trans hMatch (show {fact} by decide)"]
    return []


def _same_step(old: str, new: str, loc: NginxLocation, limit: int | None, delta: _Delta) -> list[str]:
    """Tactics for `old.matchesRequest req = true → ∀ s, old.step req s = new.step req s`."""
    if loc.kind == NAMED:   # no request path selects it
        return ["intro hMatch", f"simp [{old}, LocationBlock.matchesRequest] at hMatch"]
    value = "none" if limit is None else f"(some {limit})"
    return [
        "intro hMatch",
        f"simp only [{old}, LocationBlock.matchesRequest] at hMatch",
        *_under_facts(loc, delta),
        f"have hLimit : exceedsLimit req.bodySize {old}.maxBodyBytes = exceedsLimit req.bodySize {value} := by",
        f"  simp only [{old}, exceedsLimit] <;> grind",
        f"exact fun s => step_limit_congr {old} {value} req hLimit s",
    ]


def _same_handling(old: str, new: str, loc: NginxLocation, delta: _Delta) -> list[str]:
    """Tactics for `old.matchesRequest req = true → old.handle req = new.handle req`."""
    tactics = ["intro hMatch", f"simp only [{old}, LocationBlock.matchesRequest] at hMatch"]
    tactics += _under_facts(loc, delta)
    return [*tactics, f"simp only [SameHandling, {old}, {new}, {_HANDLE_DEFS}] <;> grind"]


def _is_simple(server: NginxServer) -> bool:
    """Whether the whole server can be evaluated at once, as the non-compositional mode does."""
    return not any(
        loc.regex_key or loc.rules or loc.limit_except or loc.internal or not loc.direct for loc in server.routes
    )


def _emit_server_pair(
    names: tuple[str, str],
    suffix: str,
    servers: tuple[NginxServer, NginxServer],
    delta: _Delta,
    ids: _IdTable,
    compositional: bool,
) -> tuple[list[str], list[str]]:
    """
    Lean definitions of one server in V1 and V2, and the tactics proving that they handle a
    request `req` outside the delta (`hOut`) alike. There are no tactics if `_redirect_obstacle`
    says that it cannot be proved.
    """
    routes = (servers[0].routes, servers[1].routes)
    direct = servers[0].direct and servers[1].direct
    changed = _changed_indices(*routes) if compositional or not all(map(_is_simple, servers)) else None
    if changed is None:
        defs = [_emit_loc_list(name, locs, ids) for name, locs in zip(names, routes, strict=True)]
        return defs, [
            f"rw [evalNginx_direct {names[0]} req (by decide), evalNginx_direct {names[1]} req (by decide)]",
            f"simp only [{names[0]}, {names[1]}, {_SELECTION_DEFS}] <;> grind",
        ]
    if not changed:
        shared = f"def {names[1]} : List LocationBlock := {names[0]}\n"
        return [_emit_loc_list(names[0], routes[0], ids), shared], ["rfl"]

    # v1 = seg0 ++ (old0 :: (seg1 ++ (old1 :: ... segN))), and v2 likewise with new0, new1, ...
    defs = []
    bounds = [-1, *changed, len(routes[0])]
    segments = [f"seg{n}{suffix}" for n in range(len(changed) + 1)]
    for name, start, end in zip(segments, bounds, bounds[1:]):
        defs.append(_emit_loc_list(name, routes[0][start + 1 : end], ids))
    for n, index in enumerate(changed):
        for side, locs in zip(("old", "new"), routes, strict=True):
            defs.append(f"def {side}Loc{n}{suffix} : LocationBlock := {_loc_to_lean(locs[index], ids)}")
    for side, name in zip(("old", "new"), names, strict=True):
        value = segments[-1]
        for n in reversed(range(len(changed))):
            value = f"{segments[n]} ++ ({side}Loc{n}{suffix} :: {value})"
            value = f"({value})" if n else value
        defs.append(f"def {name} : List LocationBlock := {value}")
    defs[-1] += "\n"

    tactics = [f"unfold {names[0]} {names[1]}"]
    pairs = [(f"oldLoc{n}{suffix}", f"newLoc{n}{suffix}", routes[0][index]) for n, index in enumerate(changed)]
    if not direct:
        if _redirect_obstacle(*servers):
            return defs, []
        reach = _reachable_states(servers[0]) or []
        loose = [state for state in reach if not _is_settled(*servers, state)]
        defs += [_states_to_lean(f"reach{suffix}", reach), _states_to_lean(f"loose{suffix}", loose)]
        tactics.append(f"refine evalNginx_reach_congr req reach{suffix} loose{suffix} (by decide) (by decide) ?_")
        for segment, (old, new, loc), index in zip(segments, pairs, changed):
            tactics.append(f"refine Changes.append {segment} (Changes.swap ⟨rfl, rfl⟩ (by decide) ?_ ?_)")
            proof = _same_step(old, new, loc, routes[1][index].max_body_bytes, delta)
            tactics += [f"· {proof[0]}", *(f"  {tactic}" for tactic in proof[1:])]
        tactics.append(f"exact Changes.refl {segments[-1]}")
        return defs, tactics
    same_handling = [_same_handling(*pair, delta) for pair in pairs]
    if len(changed) == 1:
        tactics.append("refine evalNginx_replace_congr _ _ _ _ req (by decide) (by decide) ⟨rfl, rfl⟩ ?_")
        tactics += same_handling[0]
    else:
        tactics.append("refine evalNginx_agree_congr req (by decide) (by decide) ?_")
        for segment, proof in zip(segments, same_handling):
            tactics.append(f"refine RequestAgree.append req {segment} (LocsAgree.swap ⟨rfl, rfl⟩ ?_ ?_)")
            tactics += proof
        tactics.append(f"exact RequestAgree.refl req {segments[-1]}")
    return defs, tactics


@dataclass(frozen=True)
class _Delta:
    """The change declared by an intent file."""

    server: int
    path: str
    prefix: bool
    redirected: str | None      # `/dir`, when the target `/dir/` also answers it with a 301
    new_max: int | None
    lower: int                  # sizes in (lower, upper] are affected
    upper: int | None

    def contains(self, server: int, path: str, size: int) -> bool:
        """Mirror of `inDelta` in the generated file."""
        on_path = path.startswith(self.path) if self.prefix else path == self.path
        return (
            server == self.server
            and (on_path or path == self.redirected)
            and self.lower < size
            and (self.upper is None or size <= self.upper)
        )


def _delta_limits(delta: dict[str, Any]) -> tuple[int | None, int, int | None]:
    """Return `(new_max, lower, upper)`: the new limit and the sizes `(lower, upper]` it affects."""
    old_max = _parse_body_limit(str(delta["old_max_body"]))
    new_max = _parse_body_limit(str(delta["new_max_body"]))
    finite = [limit for limit in (old_max, new_max) if limit is not None]
    if not finite:
        raise ValueError("Intent old_max_body and new_max_body are both 0 (unlimited): nothing changes")
    return new_max, min(finite), max(finite) if len(finite) == 2 else None


def _server_index(raw: Any, count: int, what: str) -> int:
    if isinstance(raw, bool) or not isinstance(raw, int) or not 0 <= raw < count:
        raise ValueError(f"{what}: expected a server index between 0 and {count - 1}, got {raw!r}")
    return raw


def _static_location(server: NginxServer, path: str) -> NginxLocation | None:
    """The location declared for `path`; the exact one wins if there is also a prefix one."""
    found = [loc for loc in server.locations if loc.kind in _STATIC_KINDS and loc.path_prefix == path]
    return next((loc for loc in found if loc.exact), found[0] if found else None)


def _resolve_delta(intent: dict[str, Any], ir1: NginxIR, ir2: NginxIR, v2_name: str) -> _Delta:
    """Validate the `delta` section, with `server` at the top of the intent or inside `delta`."""
    delta = intent["delta"]
    count = min(len(ir1.servers), len(ir2.servers))
    declared = [section["server"] for section in (intent, delta) if section.get("server") is not None]
    if len(declared) == 2 and declared[0] != declared[1]:
        raise ValueError("Intent gives two different `server` indices")
    if not declared and max(len(ir1.servers), len(ir2.servers)) > 1:
        raise ValueError("The configuration has several servers: the intent needs a `server` key (index from 0)")
    server = _server_index(declared[0] if declared else 0, count, "Intent server")
    path = delta["path"]
    target = _static_location(ir2.servers[server], path)
    if target is None:
        raise ValueError(f"Intent delta.path {path!r} is not a location of {v2_name}")
    redirected = None
    if not target.exact and path.endswith("/"):
        redirected = next(
            (loc.path_prefix for loc in ir2.servers[server].implicit if loc.path_prefix + "/" == path), None
        )
    return _Delta(server, path, not target.exact, redirected, *_delta_limits(delta))


def _resolve_invariants(
    intent: dict[str, Any], delta: _Delta, ir2: NginxIR, v2_name: str
) -> list[tuple[int, str, int]]:
    """`(server, path, status)` of each invariant; the server defaults to the one of the delta."""
    result = []
    for inv in intent.get("security_invariants") or []:
        server = _server_index(inv.get("server", delta.server), len(ir2.servers), "Security invariant server")
        if _static_location(ir2.servers[server], inv["path"]) is None:
            raise ValueError(f"Security invariant path {inv['path']!r} is not a location of {v2_name}")
        result.append((server, inv["path"], int(inv["unauthenticated_status"])))
    return result


def _selection_obstacle(server: NginxServer, path: str, refused: bool = False) -> str:
    """
    Why no theorem can be stated on the answers for `path`, or an empty string. `refused` tells
    that it is about requests that are answered before the content of the location.
    """
    loc = server.select_definite(path)
    if loc is None:
        return f"a regular expression location may take over `{path}`, unlike with `=` or `^~`"
    if loc.opaque:
        return f"`{path}` is opaque ({loc.opaque_reason})"
    if loc.direct or (refused and loc.answers_early):
        return ""
    return f"`{path}` may be answered from files or after an internal redirect"


def _addresses(*locations: NginxLocation | None) -> list[int]:
    """Client addresses on both sides of the ranges of the access rules, 0 if there are none."""
    rules = [rule for loc in locations if loc is not None for rule in loc.rules]
    rules += [rule for loc in locations if loc is not None and loc.limit_except for rule in loc.limit_except.rules]
    if not rules:
        return [0]
    # 203.0.113.1 is reserved for documentation. It stands for an address without its own rule.
    bounds = [bound for rule in rules if rule.range for lo, hi in [rule.range] for bound in (lo, hi, lo - 1, hi + 1)]
    candidates = [int(ipaddress.IPv4Address("203.0.113.1")), *bounds]
    return list(dict.fromkeys(address for address in candidates if 0 <= address < 2**32))


def _find_witness(ir1: NginxIR, ir2: NginxIR, delta: _Delta, size: int) -> tuple[Request, Outcome, Outcome]:
    """A request to the path of the delta, preferably one that V1 and V2 answer differently."""
    servers = [ir.servers[delta.server] for ir in (ir1, ir2)]
    locations = [server.select_definite(delta.path) for server in servers]
    results = []
    for address in dict.fromkeys([0, *_addresses(*locations)]):
        request = Request(delta.path, size, True, method="POST", address=address)
        before, after = (server.evaluate(request) for server in servers)
        results.append((request, before, after))
        if before.text != after.text and UNMODELED not in (before.text, after.text):
            return results[-1]
    return results[0]


def _ctx_arg(ctx: int) -> str:
    return f" {ctx}" if ctx else ""


def _invariant_statement(path: str, status: int, limit: int | None, ctx: int = 0, server: int | None = None) -> str:
    """
    Lean statement of "unauthenticated requests on `path` get `status`".

    nginx checks a declared Content-Length before `auth_basic`, so a body over the limit of
    the location may get HTTP 413 instead. Within the limit the outcome is exactly `status`.
    """
    expected = f"v2Eval req = HttpOutcome.status {status}{_ctx_arg(ctx)}"
    if limit is not None:
        expected = (
            f"({expected} ∨ v2Eval req = HttpOutcome.status 413{_ctx_arg(ctx)}) ∧\n"
            f"      (req.bodySize ≤ {limit} → {expected})"
        )
    on_server = f"req.server = {server} → " if server is not None else ""
    return (
        f"∀ req : HttpRequest, {on_server}req.path = {_lean_path(path)} → req.hasAuth = false →\n"
        f"      {expected}"
    )


def generate_lean_proof(
    v1_path: Path,
    v2_path: Path,
    intent_path: Path,
    compositional: bool = True,
) -> tuple[str, list[tuple[str, str, str]]]:
    """
    Generate a complete Lean 4 proof instantiating `DiffProve.DiffContract` and
    certifying `DiffProve.CertifiedEvolution` for Nginx configuration evolution.
    Supports widening (`4g -> 16g`, or `4g -> 0` for unlimited) and narrowing (`16g -> 4g`), and
    both exact (`location =`) and prefix (`location /...`) routes in O(N) via `by decide`.

    An obligation that the model cannot settle is listed as "Not provable" without a theorem, so
    that the verification reports it as failed.
    """
    ir1, ir2 = _load_versions(v1_path, v2_path)
    intent = yaml.safe_load(intent_path.read_text(encoding="utf-8"))
    if isinstance(intent, dict) and "changes" in intent:
        raise ValueError("No proof is generated for an intent with `changes`: the compiled checker verifies it")

    raw_delta = intent["delta"]
    delta = _resolve_delta(intent, ir1, ir2, v2_path.name)
    invariants = _resolve_invariants(intent, delta, ir2, v2_path.name)
    target_path, new_max, lo_b, hi_b = delta.path, delta.new_max, delta.lower, delta.upper
    expected_upstream = raw_delta["expected_upstream"]
    target_lit = _lean_path(target_path)
    upstream_lit = _lean_str(expected_upstream)

    if "witness_body" in raw_delta and raw_delta["witness_body"] is not None:
        witness_body_label = str(raw_delta["witness_body"])
        witness_body = parse_nginx_size(witness_body_label)
    else:
        witness_body = lo_b if lo_b == hi_b else lo_b + 1
        witness_body_label = f"{witness_body:,} B (auto)"

    ids = _IdTable()
    for loc in (loc for ir in (ir1, ir2) for server in ir.servers for loc in server.routes):
        _loc_to_lean(loc, ids)   # number the texts in file order
    same_count = len(ir1.servers) == len(ir2.servers)
    several = max(len(ir1.servers), len(ir2.servers)) > 1
    definitions: list[str] = []
    equal_tactics: list[str] = []

    # Server definitions, and the proof that they agree outside the delta
    if several and same_count:
        equal_tactics += ["unfold v1Servers v2Servers", "apply evalServers_agree_congr"]
    for index in range(max(len(ir1.servers), len(ir2.servers)) if not same_count else 0):
        for version, ir in (("v1", ir1), ("v2", ir2)):
            if index < len(ir.servers):
                definitions.append(_emit_loc_list(f"{version}Locs_{index}", ir.servers[index].routes, ids))
    for index, (s1, s2) in enumerate(zip(ir1.servers, ir2.servers, strict=True) if same_count else ()):
        suffix = f"_{index}" if several else ""
        defs, tactics = _emit_server_pair(
            (f"v1Locs{suffix}", f"v2Locs{suffix}"), suffix, (s1, s2), delta, ids, compositional
        )
        definitions += defs
        if several:
            equal_tactics += ["refine ServersAgree.cons ?_ ?_", "intro hServer"]
        equal_tactics += tactics
    if several:
        equal_tactics.append("exact ServersAgree.nil")
        for version, ir in (("v1", ir1), ("v2", ir2)):
            names = ", ".join(f"{version}Locs_{i}" for i in range(len(ir.servers)))
            definitions.append(f"def {version}Servers : List (List LocationBlock) := [{names}]")
        definitions.append("")

    def locs_name(server: int) -> str:
        return f"v2Locs_{server}" if several else "v2Locs"

    def on_server(server: int) -> str:
        """Reduce the evaluation to the server given by `hServer`, if there are several."""
        if not several:
            return ""
        return (
            f"  rw [evalServers_select v2Servers {locs_name(server)} {server} req hServer rfl\n"
            f"    (by simp only [hPath]; decide)]\n"
        )

    def selection_tactics(server: int, path: str, loc_name: str) -> str:
        """Rewrite `v2Eval req` into `loc_name.handle req`, given `hPath` (and `hServer`)."""
        return (
            f"{on_server(server)}"
            f"  rw [evalNginx_select_target_decide {locs_name(server)} {loc_name} {_lean_path(path)} req hPath\n"
            f"    (by decide) (by decide)]\n"
            f"  simp only [{loc_name}, {_HANDLE_DEFS}] <;> grind\n"
        )

    def early_tactics(server: int, path: str, loc_name: str, status: int, ctx: int) -> str:
        """The same for a location with files or redirects, when the request is refused before."""
        return (
            f"{on_server(server)}"
            f"  have hEarly : {loc_name}.early req = some (if req.hasContentLength &&\n"
            f"      exceedsLimit req.bodySize {loc_name}.maxBodyBytes then HttpOutcome.status 413 {ctx}\n"
            f"      else HttpOutcome.status {status} {ctx}) := by\n"
            f"    simp only [{loc_name}, LocationBlock.early, {_HANDLE_DEFS}] <;> grind\n"
            f"  rw [evalNginx_select_early {locs_name(server)} {loc_name} {_lean_path(path)} req _ hPath\n"
            f"    (by decide) (by decide) hEarly]\n"
            f"  simp only [{loc_name}, exceedsLimit] <;> grind\n"
        )

    def direct_tactics(server: int) -> str:
        """Evaluate the whole configuration on the literal path given by `hPath`."""
        return (
            f"{on_server(server)}"
            f"  rw [evalNginx_direct {locs_name(server)} req (by decide)]\n"
            f"  simp only [evalDirect, hPath]\n"
            f"  simp [{locs_name(server)}, selectLocation, selectRegex, longestPrefix, strStartsWith,\n"
            f"    LocationBlock.matchesExact, LocationBlock.matchesPrefix,\n"
            f"    {_HANDLE_DEFS}] <;> grind\n"
        )

    def answer_tactics(server: int, path: str, loc_name: str) -> str:
        if compositional or not _is_simple(ir2.servers[server]):
            return selection_tactics(server, path, loc_name)
        return direct_tactics(server)

    intro_server = "hServer " if several else ""
    server_premise = f"req.server = {delta.server} → " if several else ""
    target_server = ir2.servers[delta.server]
    target_loc = target_server.select_definite(target_path)
    target_ctx = _ctx_arg(ids.context(target_loc.context)) if target_loc is not None else ""

    path_match_prop = f"strStartsWith req.path {target_lit} = true" if delta.prefix else f"req.path = {target_lit}"
    if delta.redirected is not None:
        path_match_prop = f"({path_match_prop} ∨ req.path = {_lean_path(delta.redirected)})"
    server_prop = f"req.server = {delta.server} ∧ " if several else ""
    upper_bound_prop = f" ∧ req.bodySize ≤ {hi_b}" if hi_b is not None else ""
    proxied = f"out = HttpOutcome.proxyPass {upstream_lit}{target_ctx}"
    if new_max is None:
        spec_prop = proxied
        safety_desc = f"`{target_path}` proxies any body size to `{expected_upstream}`"
    else:
        spec_prop = (
            f"(req.bodySize ≤ {new_max} → {proxied}) ∧ "
            f"(req.bodySize > {new_max} → out = HttpOutcome.status 413{target_ctx})"
        )
        safety_desc = (
            f"`{target_path}` proxies ≤ {raw_delta['new_max_body']} to `{expected_upstream}` "
            f"and rejects > {raw_delta['new_max_body']} with HTTP 413"
        )

    evaluate = "evalServers {}Servers req" if several else "evalNginx {}Locs req"
    contract = [
        f"def v1Eval (req : HttpRequest) : HttpOutcome := {evaluate.format('v1')}",
        f"def v2Eval (req : HttpRequest) : HttpOutcome := {evaluate.format('v2')}",
        "",
        "def inDelta (req : HttpRequest) : Prop :=",
        f"  {server_prop}{path_match_prop} ∧ {lo_b} < req.bodySize{upper_bound_prop}",
        "",
        "def nginxContract : DiffContract HttpRequest HttpOutcome where",
        "  v1         := v1Eval",
        "  v2         := v2Eval",
        "  validInput := fun _ => True",
        "  inDelta    := inDelta",
        f"  specV2     := fun req out => {server_premise}req.path = {target_lit} → {spec_prop}",
        "",
    ]

    obligations: list[tuple[str, str, str]] = []
    theorems: list[str] = []

    def add_obligation(name: str, stage: str, desc: str, obstacle: str, theorem: str) -> bool:
        """Register an obligation, with its theorem unless `obstacle` says why it has none."""
        if obstacle:
            desc = f"Not provable, {obstacle}: {desc}"
        else:
            theorems.append(theorem)
        obligations.append((name, stage, desc))
        return not obstacle

    # Stage 1a: Safety (both ≤ new_max -> proxyPass AND > new_max -> 413, unified as Safety nginxContract)
    thm_safety = "nginx_delta_safety"
    target_def = ""
    if target_loc is not None:
        target_def = f"def targetLoc : LocationBlock := {_loc_to_lean(target_loc, ids)}\n\n"
    proved_core = add_obligation(
        thm_safety,
        "Stage 1a (Safety)",
        safety_desc,
        _selection_obstacle(target_server, target_path),
        f"{target_def}theorem {thm_safety} : Safety nginxContract := by\n"
        f"  intro req _ {intro_server}hPath\n"
        f"  simp only [nginxContract, v2Eval]\n"
        + answer_tactics(delta.server, target_path, "targetLoc"),
    )

    # Optional O(N) security invariants
    invariant_statements: list[tuple[str, str]] = []
    proved_invariants = True
    for idx, (server, inv_path, inv_status) in enumerate(invariants, start=1):
        thm_inv = f"nginx_security_invariant_{idx}"
        obstacle = _selection_obstacle(ir2.servers[server], inv_path, refused=True)
        inv_loc = ir2.servers[server].select_definite(inv_path)
        inv_desc = f"HTTP {inv_status}"
        theorem = ""
        if not obstacle:
            assert inv_loc is not None   # otherwise there is an obstacle
            inv_limit = inv_loc.max_body_bytes
            if inv_limit is None:
                inv_desc += " for any body size"
            else:
                inv_desc += f", or possibly HTTP 413 when the body is over {inv_limit:,} B"
            statement = _invariant_statement(
                inv_path, inv_status, inv_limit, ids.context(inv_loc.context), server if several else None
            )
            invariant_statements.append((thm_inv, statement))
            if inv_loc.direct:
                proof = answer_tactics(server, inv_path, f"invLoc_{idx}")
            else:
                proof = early_tactics(
                    server, inv_path, f"invLoc_{idx}", inv_status, ids.context(inv_loc.context)
                )
            theorem = (
                f"def invLoc_{idx} : LocationBlock := {_loc_to_lean(inv_loc, ids)}\n"
                f"theorem {thm_inv} :\n"
                f"    {statement} := by\n"
                f"  intro req {intro_server}hPath hNoAuth\n"
                f"  simp only [v2Eval]\n"
                f"{proof}"
            )
        proved_invariants &= add_obligation(
            thm_inv,
            "Stage 1a (Safety)",
            f"Unauthenticated requests to `{inv_path}` get {inv_desc}",
            obstacle,
            theorem,
        )

    # Stage 1b: Effectiveness (Witness)
    thm_witness = "nginx_effectiveness"
    witness, before, after = _find_witness(ir1, ir2, delta, witness_body)
    obstacle = ""
    if UNMODELED in (before.text, after.text):
        obstacle = f"`{target_path}` is opaque"
    elif before.text == after.text and before != after:
        # V1 and V2 differ by a context id, which does not show a change of behavior.
        obstacle = f"V1 and V2 both give {after.text} and only differ by directives that are not modeled"
    environment = f"⟨fun _ => false, {delta.server}⟩"
    if witness.address or not all(ir.servers[delta.server].direct for ir in (ir1, ir2)):
        environment = (
            f"{{ regex := fun _ => false, server := {delta.server}, world :=\n              ⟨{witness.address}, "
            f"fun _ => false, fun _ => false, {target_lit}, fun _ _ => false⟩ }}"
        )
    proved_core &= add_obligation(
        thm_witness,
        "Stage 1b (Effectiveness)",
        f"Witness upload ({witness_body_label}) to `{target_path}` actually changed outcome",
        obstacle,
        f"theorem {thm_witness} : Effectiveness nginxContract := by\n"
        f"  refine ⟨{{ path := {target_lit}, method := Method.POST, bodySize := {witness_body}, hasAuth := true,\n"
        f"            hasContentLength := true, env := {environment} }}, ?_⟩\n"
        f"  unfold nginxContract inDelta v1Eval v2Eval\n"
        f"  decide\n",
    )

    # Stage 2: Universal Non-Regression over ALL requests outside delta
    thm_nr = "nginx_non_regression"
    delta_range = f"({lo_b:,}, {hi_b:,}] B" if hi_b is not None else f"sizes above {lo_b:,} B"
    delta_paths = f"`{target_path}`" + (f" and `{delta.redirected}`" if delta.redirected is not None else "")
    if same_count:
        obstacles = (_redirect_obstacle(s1, s2) for s1, s2 in zip(ir1.servers, ir2.servers, strict=True))
        obstacle = next(filter(None, obstacles), "")
    else:
        obstacle = target_server.locations[0].opaque_reason
    proved_core &= add_obligation(
        thm_nr,
        "Stage 2 (Non-Regression)",
        f"All other requests (any other path, or {delta_paths} outside {delta_range}) are unchanged",
        obstacle,
        f"theorem {thm_nr} : NonRegression nginxContract := by\n"
        f"  intro req _ hOut\n"
        f"  simp only [nginxContract, inDelta] at hOut\n"
        f"  simp only [nginxContract, v1Eval, v2Eval]\n"
        + "".join(f"  {tactic}\n" for tactic in equal_tactics),
    )

    # CertifiedEvolution bundle (instantiates DiffProve.Core)
    if proved_core:
        theorems.append(
            "theorem evolution_certified : CertifiedEvolution nginxContract :=\n"
            f"  ⟨{thm_safety}, {thm_witness}, {thm_nr}⟩\n"
        )
        if invariant_statements and proved_invariants:
            conjuncts = "".join(f" ∧\n    ({statement})" for _, statement in invariant_statements)
            proofs = ", ".join(["evolution_certified", *(name for name, _ in invariant_statements)])
            theorems.append(
                "theorem evolution_certified_with_invariants :\n"
                f"    CertifiedEvolution nginxContract{conjuncts} :=\n"
                f"  ⟨{proofs}⟩\n"
            )

    route_counts = [sum(len(server.routes) for server in ir.servers) for ir in (ir1, ir2)]
    header = [
        "import DiffProve.Core",
        "import DiffProve.Http",
        "open DiffProve DiffProve.Http",
        "set_option maxRecDepth 8192",
        "set_option linter.unusedSimpArgs false",
        "",
        "-- Auto-generated by lean-diff-proof (Frontend: nginx)",
        f"-- V1: {_reject_control_chars(v1_path.name)} ({route_counts[0]} routes) | "
        f"V2: {_reject_control_chars(v2_path.name)} ({route_counts[1]} routes)",
        f"-- Mode: {'compositional O(1)/O(N)' if compositional else 'direct'}",
        "-- Context ids (configuration text in effect that the model does not interpret):",
        "--   0: none",
        *(f"--   {number}: {_comment_text(text)}" for number, text in ids.contexts().items()),
    ]
    for interpreted, title in (
        (True, "Interpreted regular expressions:"),
        (False, "Regular expressions, `req.regex i` telling whether number i matches the path:"),
    ):
        if regexes := ids.regexes(interpreted):
            header.append(f"-- {title}")
            header += [f"--   {number}: {_comment_text(text)}" for number, text in regexes.items()]
    return "\n".join([*header, "", *definitions, *contract, *theorems]), obligations


def infer_intent(v1_path: Path, v2_path: Path, max_changes: int = 40) -> dict[str, Any]:
    """The changes of outcomes from V1 to V2, as an intent to review. See `nginx_changes.infer_intent`."""
    from lean_diff_proof import nginx_changes       # it imports this module

    return nginx_changes.infer_intent(v1_path, v2_path, max_changes)


# --- Counterexamples --------------------------------------------------------------------------


def _oracles(*servers: NginxServer) -> list[tuple[RegexKey, ...]]:
    """Sets of uninterpreted patterns that match: all of them, up to a small number of patterns."""
    keys = list(dict.fromkeys(key for server in servers for key in server.oracles()))
    if len(keys) <= 4:
        return [c for size in range(len(keys) + 1) for c in itertools.combinations(keys, size)]
    return [(), *((key,) for key in keys), tuple(keys)]


def _text_change(a: str, b: str) -> str:
    """The part that differs between two texts, shortened."""
    words_a, words_b = a.split(" "), b.split(" ")
    start = len(os.path.commonprefix([words_a, words_b]))
    words_a, words_b = words_a[start:], words_b[start:]
    end = len(os.path.commonprefix([words_a[::-1], words_b[::-1]]))
    changed = (" ".join(words[: len(words) - end]) for words in (words_a, words_b))
    old, new = (_comment_text(text[:80] + "..." if len(text) > 80 else text) for text in changed)
    return f"V1 has `{old}`, V2 has `{new}`"


def describe_request(request: Request, server: int | None = None) -> str:
    mode = "Content-Length" if request.has_content_length else "chunked"
    extra = f", server={server}" if server is not None else ""
    if request.method != "GET":
        extra += f", method={request.method}"
    if request.address:
        extra += f", client={ipaddress.IPv4Address(request.address)}"
    kinds = [("files", request.files), ("directories", request.directories)]
    if existing := [name for name, paths in kinds if paths is None]:
        extra += f", all {' and '.join(existing)} exist"
    for name, paths in kinds:
        if paths:
            extra += f", existing {name}: {', '.join(_comment_text(_from_bytes(path)) for path in sorted(paths))}"
    if request.matching:
        labels = sorted(_comment_text(_regex_label(key)) for key in request.matching)
        extra += f", matching {', '.join(f'`{label}`' for label in labels)}"
    for key, uri in sorted(request.matching_at or ()):
        extra += f", `{_comment_text(_regex_label(key))}` matching {_comment_text(_from_bytes(uri))} after a redirect"
    return (
        f'HttpRequest(path="{_comment_text(request.path)}", body={request.body_size:,} B ({mode}), '
        f"auth={request.has_auth}{extra})"
    )


def find_counterexamples(
    v1_path: Path,
    v2_path: Path,
    intent_path: Path,
    failed_theorems: set[str],
) -> dict[str, str]:
    """Find concrete human-readable HTTP counterexamples for failed Nginx obligations."""
    if not failed_theorems:
        return {}
    ir1, ir2 = _load_versions(v1_path, v2_path)
    intent = yaml.safe_load(intent_path.read_text(encoding="utf-8"))
    delta = _resolve_delta(intent, ir1, ir2, v2_path.name)
    delta_sizes = [delta.lower, delta.lower + 1]
    if delta.upper is not None:
        delta_sizes += [delta.upper, delta.upper + 1]
    several = max(len(ir1.servers), len(ir2.servers)) > 1

    def describe(server: int, request: Request) -> str:
        return describe_request(request, server if several else None)

    def limit_sizes(*locs: NginxLocation | None) -> list[int]:
        """Sizes on both sides of the body limits of `locs`."""
        limits = [loc.max_body_bytes for loc in locs if loc is not None]
        return [size for limit in limits if limit is not None for size in (limit, limit + 1)]

    def environments(*servers: NginxServer) -> list[dict[str, Any]]:
        """Methods, client addresses and files that can make a difference in these servers."""
        locations = [loc for server in servers for loc in server.routes if not loc.opaque]
        methods = ["GET"]
        if any(
            loc.limit_except or loc.root or loc.program or (loc.upstream is None and loc.return_status is None)
            for loc in locations
        ):
            methods += ["POST", "PUT", "DELETE"]
        files: list[dict[str, Any]] = [{}]
        if not all(server.direct for server in servers):
            files += [{"files": None}, {"directories": None}, {"files": None, "directories": None}]
        return [
            {"method": method, "address": address, **existing}
            for address, method, existing in itertools.product(_addresses(*locations)[:40], methods, files)
        ]

    def find_invariant_violation(server: int, path: str, status: int) -> str | None:
        srv = ir2.servers[server]
        for matching, environment in itertools.product(_oracles(srv), environments(srv)):
            loc = srv.select_uri(_to_bytes(path), matching)
            for size, cl in itertools.product([0, *limit_sizes(loc)], (True, False)):
                request = Request(path, size, False, cl, matching=frozenset(matching), **environment)
                outcome = srv.evaluate(request)
                allowed = [f"HTTP {status}"]
                if loc is not None and loc.too_large(size):
                    allowed.append("HTTP 413")
                if outcome.text not in allowed or outcome.via:
                    return f"{describe(server, request)} -> V2={outcome} (expected {' or '.join(allowed)})"
        return None

    def candidate_paths(*servers: NginxServer) -> list[str]:
        paths: dict[str, None] = {}
        for loc in (loc for server in servers for loc in server.routes):
            patterns = [(instr[1], False) for instr in loc.program if instr[0] == "rewrite"]
            if loc.kind in _STATIC_KINDS:
                paths[loc.path_prefix] = None
                if not loc.exact:
                    paths[loc.path_prefix.rstrip("/") + "/unknown"] = None
                    if loc.root is not None:
                        paths[loc.path_prefix.rstrip("/") + "/"] = None
            elif (pattern := loc.pattern) is not None:
                patterns.append((pattern, loc.kind == REGEX_NOCASE))
            for pattern, nocase in patterns:
                paths.update(dict.fromkeys(_from_bytes(path) for path in _matching_paths(pattern, nocase)))
        return list(paths)

    def find_regression() -> str | None:
        context_change = None
        for server in range(max(len(ir1.servers), len(ir2.servers))):
            if server >= min(len(ir1.servers), len(ir2.servers)):
                missing, present = ("V1", "V2") if server >= len(ir1.servers) else ("V2", "V1")
                return f"server {server} exists in {present} and not in {missing}"
            s1, s2 = ir1.servers[server], ir2.servers[server]
            if s1.routes == s2.routes:
                continue
            direct = s1.direct and s2.direct
            found_environments = None if direct else environments(s1, s2)
            for path, matching in itertools.product(candidate_paths(s1, s2), _oracles(s1, s2)):
                uri = _to_bytes(path)
                loc1, loc2 = s1.select_uri(uri, matching), s2.select_uri(uri, matching)
                # A location that redirects nowhere has the same answers if it is the same.
                if loc1 == loc2 and (loc1 is None or loc1.direct):
                    continue
                selected = NginxServer([loc for loc in (loc1, loc2) if loc is not None])
                sizes = dict.fromkeys([0, 1024, *delta_sizes, *limit_sizes(loc1, loc2)])
                for environment, size, auth, cl in itertools.product(
                    found_environments or environments(selected), sizes, (False, True), (True, False)
                ):
                    if delta.contains(server, path, size):
                        continue
                    request = Request(path, size, auth, cl, matching=frozenset(matching), **environment)
                    if direct:
                        # The selection is known, and it is the slow part with many locations.
                        o1 = s1.evaluate(request, lambda _, loc=loc1: loc)
                        o2 = s2.evaluate(request, lambda _, loc=loc2: loc)
                    else:
                        o1, o2 = s1.evaluate(request), s2.evaluate(request)
                    if str(o1) != str(o2):
                        return f"{describe(server, request)} -> V1={o1}, V2={o2}"
                    if o1 != o2 and context_change is None:
                        texts = [" ".join([o.context, *(text for text, _ in o.via)]) for o in (o1, o2)]
                        context_change = (
                            f"{describe(server, request)} -> {o1} in V1 and V2, "
                            f"under different directives: {_text_change(*texts)}"
                        )
        return context_change

    cex: dict[str, str] = {}
    for idx, invariant in enumerate(_resolve_invariants(intent, delta, ir2, v2_path.name), start=1):
        thm = f"nginx_security_invariant_{idx}"
        if thm in failed_theorems and (found := find_invariant_violation(*invariant)):
            cex[thm] = found
    if "nginx_non_regression" in failed_theorems and (found := find_regression()):
        cex["nginx_non_regression"] = found
    return cex

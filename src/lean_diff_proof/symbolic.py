"""
Verified checkers of `lean_core`, run compiled (the program `diffprove-check`) or in the Lean kernel.

`load` parses two versions and their intent as the frontends do, and builds one `Problem`: the two
models, the delta, and the safety obligations as pairs (region, accepted decisions). `check` gives it
to the compiled checker, through the protocol of `docs/diffprove-check.md`, and returns a
`SymbolicReport`. `check_in_kernel` writes a Lean file in which the kernel evaluates the same checker,
whose theorem gives `CertifiedEvolution`; it runs the compiled program only for the untrusted hints of
a certificate that the kernel checks (Nginx, `product_cert.cert_kernel_answer`).

The engines of `lean-diff-proof verify` (`ENGINES`), and what their verdicts rely on:
  - `compiled`: the compiled checker; its theorems, plus the Lean compiler and the decoding of the
    JSON request, which are not proved;
  - `kernel`: generated proofs, or the checker evaluated by the kernel when no proof can be
    generated; the Lean kernel only;
  - `auto` (the default): `compiled`, then `kernel` for what the compiled checker does not support.
The former names `proof`, `symbolic` and `symbolic-kernel` are deprecated aliases (`ALIASES`).

Each example that the compiled checker gives, a counterexample or the witness of the change, is
evaluated again here with the reference evaluators of the frontends. If they disagree with the
checker, `SymbolicEngineError` is raised: there is no verdict.

An input outside the fragment of a checker is `unsupported`: the report fails and gives the reason.
"""

from __future__ import annotations

import atexit
import collections
import contextlib
import copy
import hashlib
import ipaddress
import json
import math
import os
import re
import subprocess
import tempfile
import threading
import time
from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import dataclass, fields
from pathlib import Path
from typing import Any

import yaml

from lean_diff_proof.frontends import firewall, nginx
from lean_diff_proof.runner import (
    LeanStoppedByMemory,
    MemoryCapUnavailable,
    ObligationResult,
    VerificationReport,
    _resolve_timeout,
    _run_lean,
    find_lean_core_dir,
    format_report,
    run_lean_verification,
)

COMPILED, KERNEL, AUTO = "compiled", "kernel", "auto"
ENGINES = (AUTO, COMPILED, KERNEL)
# The former names of the engines, still accepted with a notice
ALIASES = {"proof": AUTO, "symbolic": COMPILED, "symbolic-kernel": KERNEL}
# What decides a verdict of the kernel engine
PROOFS, CHECKER = "proofs", "checker"
BINARY_NAME = "diffprove-check"

SAFETY, EFFECTIVENESS, NON_REGRESSION = "Stage 1a (Safety)", "Stage 1b (Effectiveness)", "Stage 2 (Non-Regression)"

# A region and a decision, as the protocol writes them
Region = list[Any]
Decision = Any
Answer = dict[str, Any]


class SymbolicEngineError(RuntimeError):
    """The checker cannot run, or its answer is not confirmed: nothing can be said about the change."""


@dataclass
class SymbolicReport(VerificationReport):
    engine: str = COMPILED          # the engine that produced the verdict
    decider: str = CHECKER          # with the kernel engine: generated proofs or the checker
    unsupported: str = ""           # why this engine gives no verdict
    note: str = ""                  # for example, why another engine was used


def resolve_engine(name: str) -> tuple[str, str]:
    """The engine of a name given on the command line, and a notice if the name is deprecated."""
    if name in ALIASES:
        engine = ALIASES[name]
        return engine, f"--engine {name} is deprecated: it now means --engine {engine}"
    return name, ""


# --- The compiled checker ---------------------------------------------------------------------


def find_binary() -> Path:
    """The path of `diffprove-check`, which is built if it is missing or older than its sources."""
    lean_core = find_lean_core_dir()
    binary = lean_core / ".lake" / "build" / "bin" / BINARY_NAME
    sources = [lean_core / "lakefile.toml", *(lean_core / "DiffProve").glob("*.lean")]
    if binary.is_file() and binary.stat().st_mtime >= max(path.stat().st_mtime for path in sources):
        return binary
    path = os.pathsep.join([str(Path.home() / ".elan" / "bin"), os.environ.get("PATH", "")])
    proc = subprocess.run(
        ["lake", "build", BINARY_NAME],
        cwd=lean_core,
        env={**os.environ, "PATH": path},
        capture_output=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0 or not binary.is_file():
        lines = [line for line in (proc.stdout + proc.stderr).splitlines() if "error" in line]
        raise SymbolicEngineError(f"cannot build {BINARY_NAME}: {' '.join(lines[:3]) or 'no message'}")
    # Lake does not rewrite a binary whose sources have only changed date, as after a Git checkout
    binary.touch()
    return binary


def _no_answer(reason: str) -> Answer:
    """`unsupported` because the checker gave no answer: out of time, or stopped. `no_answer` tells it
    from a request outside the fragment of the checker."""
    return {"status": "unsupported", "reason": reason, "no_answer": True}


def is_no_answer(answer: Answer) -> bool:
    """The checker gave no answer (`_no_answer`): it says nothing about the fragment."""
    return bool(answer.get("no_answer"))


def _read_answer(text: str, code: int) -> Answer:
    try:
        answer = json.loads(text)
        status = answer["status"]
    except (ValueError, KeyError, TypeError):
        raise SymbolicEngineError("the answer of the checker cannot be read") from None
    if code or status not in ("certified", "counterexample", "unsupported"):
        raise SymbolicEngineError(f"the checker rejects the request: {answer.get('reason', status)}")
    return answer


class JsonText:
    """
    The JSON text of a value, written once. A request may hold one in place of the value: its text is
    sent as it is. The text is a string, so it cannot change after it is written; `value` gives a new
    copy of the value at each call, so that changing that copy changes nothing here.
    """

    __slots__ = ("text", "_digest")

    def __init__(self, text: str) -> None:
        self.text = text
        self._digest: str | None = None

    @classmethod
    def of(cls, value: Any) -> JsonText:
        return cls(json.dumps(value))

    def value(self) -> Any:
        return json.loads(self.text)

    def digest(self) -> str:
        if self._digest is None:
            self._digest = hashlib.sha256(self.text.encode()).hexdigest()
        return self._digest


def _json_text(value: Any) -> str:
    return value.text if isinstance(value, JsonText) else json.dumps(value)


def _object_line(texts: dict[str, str]) -> str:
    """The object of these texts, on one line: `json.dumps` of the request when they are its parts."""
    return "{" + ", ".join(f"{json.dumps(name)}: {text}" for name, text in texts.items()) + "}"


def request_line(request: dict[str, Any]) -> str:
    """The text of a request, `json.dumps(request)`, with the text of each `JsonText` as it is."""
    return _object_line({name: _json_text(value) for name, value in request.items()})


# The requests whose rulesets a live checker may receive once and then by name
_DEFINED_KINDS = ("firewall", "firewall_stateful", "firewall_intent")


class _Server:
    """
    A live `diffprove-check --serve`, which keeps the evaluation of the rulesets of its last requests.
    Each ruleset is sent once, in a request `define`, and later requests give its name: the checker
    keeps the value that it decoded from that text, and answers for it (`CliSpec.runSession_fst`).
    """

    DEFINED = 16    # the rulesets that the checker keeps, as `Cli.definedSize`

    def __init__(self) -> None:
        self.lock = threading.Lock()
        self.proc: subprocess.Popen[str] | None = None
        # The texts of the rulesets defined in the checker, oldest first, each with its name
        self.defined: collections.OrderedDict[str, str] = collections.OrderedDict()
        self.count = 0

    def close(self) -> None:
        proc, self.proc = self.proc, None
        self.defined.clear()
        if proc is None:
            return
        proc.kill()
        proc.wait()
        for pipe in (proc.stdin, proc.stdout):
            if pipe is not None:
                with contextlib.suppress(OSError):
                    pipe.close()

    def _exchange(self, proc: subprocess.Popen[str], texts: dict[str, str]) -> str:
        """The answer of the checker to the request of these texts, with each ruleset given by its name."""
        assert proc.stdin is not None and proc.stdout is not None
        texts = dict(texts)
        if texts.get("kind") in [json.dumps(kind) for kind in _DEFINED_KINDS]:
            for key in ("old", "new"):
                text = texts.get(key)
                if text is None or not text.startswith("{"):
                    continue
                name = self.defined.get(text)
                if name is None:
                    self.count += 1
                    name = f"r{self.count}"
                    line = _object_line({"kind": '"define"', "name": json.dumps(name), "ruleset": text})
                    proc.stdin.write(line + "\n")
                    proc.stdin.flush()
                    answer = proc.stdout.readline()
                    if not answer:
                        return ""
                    with contextlib.suppress(ValueError):
                        answer = json.loads(answer).get("status")
                    if answer != "defined":
                        # The request holds the text, and gets the error of its decoding
                        continue
                    self.defined[text] = name
                    while len(self.defined) > self.DEFINED:
                        self.defined.popitem(last=False)
                texts[key] = json.dumps(name)
        proc.stdin.write(_object_line(texts) + "\n")
        proc.stdin.flush()
        return proc.stdout.readline()

    def ask(self, texts: dict[str, str], timeout_s: float) -> Answer:
        """
        One request, given by the texts of its parts: the checker decodes them, or takes the rulesets
        that it decoded from the same texts before, and reuses an evaluation only for equal decoded
        inputs. A checker that is too slow or that stops is closed.
        """
        if self.proc is None or self.proc.poll() is not None:
            self.close()
            self.proc = subprocess.Popen(
                [str(find_binary()), "--serve"],
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, encoding="utf-8",
            )  # fmt: skip
        proc = self.proc
        late = threading.Event()

        def stop() -> None:
            late.set()
            proc.kill()

        timer = threading.Timer(timeout_s, stop)
        started = time.monotonic()
        timer.start()
        try:
            text = self._exchange(proc, texts)
        except OSError:
            text = ""
        finally:
            timer.cancel()
        # An answer that comes after the time allowed is late too, even if the timer has not run yet
        if late.is_set() or time.monotonic() - started > timeout_s:
            self.close()
            return _no_answer(f"no answer from the checker in {timeout_s:g} s")
        if not text:
            code = proc.wait()
            self.close()
            return _no_answer(f"the checker stopped with the code {code}")
        return _read_answer(text, 0)


class _ServerPool:
    """
    One live checker for each pair of rulesets and each lane, so that the requests about the same
    rulesets pay their evaluation once, and that requests on several lanes run at the same time. The
    least recently used ones are closed, and all of them at exit.
    """

    SIZE = 32
    ANSWERS = 8     # intent requests whose answer is kept

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._servers: dict[tuple[str, ...], _Server] = {}
        # The answers to the last intent requests, by their whole text: an identical request, such as the
        # verification that `infer` prints after the one it makes, gets the same answer without a new run
        self._answers: collections.OrderedDict[str, Answer] = collections.OrderedDict()

    @staticmethod
    def _digest(text: str) -> str:
        """
        A digest of the text of a part of a request, computed at each request. It only chooses which
        live checker answers: the checker itself compares the decoded inputs, so a stale or colliding
        digest costs an evaluation, never a wrong answer.
        """
        return hashlib.sha256(text.encode()).hexdigest()

    def ask(self, request: dict[str, Any], timeout_s: float, lane: int = 0) -> Answer:
        # The text of each part of the request, written once (a `JsonText` is already written): the
        # digests are of the same texts, out of the lock
        texts = {name: _json_text(value) for name, value in request.items()}

        def digest(name: str) -> str:
            value = request.get(name)
            return value.digest() if isinstance(value, JsonText) else self._digest(texts.get(name, "null"))

        key = (str(request.get("kind")), texts.get("main", "null"), digest("old"), digest("new"), str(lane))
        closed: list[_Server] = []
        with self._lock:
            server = self._servers.pop(key, None) or _Server()
            self._servers[key] = server
            while len(self._servers) > self.SIZE:
                closed.append(self._servers.pop(next(iter(self._servers))))
        for other in closed:
            with other.lock:
                other.close()
        kept = str(request.get("kind", "")).endswith("_intent")
        line = _object_line(texts) if kept else ""
        if kept:
            with self._lock:
                if line in self._answers:
                    self._answers.move_to_end(line)
                    return copy.deepcopy(self._answers[line])
        with server.lock:
            answer = server.ask(texts, timeout_s)
        # Only a real answer: `unsupported` may come from a time limit
        if kept and answer.get("status") in ("certified", "counterexample"):
            with self._lock:
                self._answers[line] = copy.deepcopy(answer)
                while len(self._answers) > self.ANSWERS:
                    self._answers.popitem(last=False)
        return answer

    def close(self) -> None:
        with self._lock:
            servers = list(self._servers.values())
            self._servers.clear()
        for server in servers:
            # A request that is still running is not waited for
            server.close()
        with self._lock:
            self._answers.clear()


_POOL = _ServerPool()
atexit.register(_POOL.close)


def close_checkers() -> None:
    """Close the live checkers of `run_checker(..., keep=True)`."""
    _POOL.close()


def run_checker(
    request: dict[str, Any], timeout_s: float | None = None, keep: bool = False, lane: int = 0
) -> Answer:
    """
    The answer of `diffprove-check`. It is `unsupported` too when the checker runs out of time or of
    memory. A request that the checker cannot read raises `SymbolicEngineError`.

    With `keep`, the checker stays alive after the answer, and a later request with `keep` about the
    same rulesets, on the same lane, does not evaluate them again. Each lane has its own checker:
    requests on different lanes can run at the same time.
    """
    timeout_s = _resolve_timeout(timeout_s)
    if keep:
        return _POOL.ask(request, timeout_s, lane)
    try:
        proc = subprocess.run(
            [str(find_binary())], input=request_line(request), capture_output=True, encoding="utf-8", timeout=timeout_s
        )
    except subprocess.TimeoutExpired:
        return _no_answer(f"no answer from the checker in {timeout_s:g} s")
    if proc.returncode not in (0, 2):
        return _no_answer(f"the checker stopped with the code {proc.returncode}")
    return _read_answer(proc.stdout, proc.returncode)


# --- Problems ---------------------------------------------------------------------------------


@dataclass(frozen=True)
class Claim:
    """A safety obligation of the report. Every input of each region gets one of its decisions."""

    name: str
    description: str
    parts: tuple[tuple[Region, list[Decision]], ...]


@dataclass(frozen=True)
class Example:
    """An input given by the checker, evaluated again with the reference evaluators."""

    value: Any                      # the packet or the request
    text: str
    decisions: tuple[Decision, Decision]    # of V1 and V2
    after: str                      # the V2 decision, as text
    change: str                     # both decisions, as text


def _region_holds(region: Region, leaf: Callable[[Region], bool]) -> bool:
    """Membership in a region, independently from the checker."""
    tag, *args = region
    match tag:
        case "all" | "none":
            return tag == "all"
        case "not":
            return not _region_holds(args[0], leaf)
        case "and":
            return all(_region_holds(arg, leaf) for arg in args)
        case "or":
            return any(_region_holds(arg, leaf) for arg in args)
    return leaf(region)


def _region_to_lean(region: Region, leaf: Callable[[Region], str]) -> str:
    """The term that the checker decodes."""
    tag, *args = region
    terms = [_region_to_lean(arg, leaf) for arg in args] if tag in ("not", "and", "or") else []
    match tag:
        case "all" | "none":
            return "SymSet.univ" if tag == "all" else "SymSet.empty"
        case "not":
            return f"(SymSet.compl {terms[0]})"
        case "and" | "or":
            operation, start = ("inter", "univ") if tag == "and" else ("union", "empty")
            return f"([{', '.join(terms)}].foldl SymSet.{operation} SymSet.{start})"
    return f"({leaf(region)})"


class Problem(ABC):
    """An evolution in the terms of the checker."""

    domain: str
    unsupported: str = ""           # why no checker is asked
    kinds: tuple[str, ...]          # the kinds of requests to try, until one is supported
    models: dict[str, Any]          # the part of the request that describes V1 and V2
    delta: Region
    witness_region: Region          # where the change has to have an effect
    claims: list[Claim]
    prefix: str                     # of the names of the obligations
    effect: str                     # description of the effectiveness
    unchanged: str                  # description of the non-regression

    def request(self, kind: str) -> dict[str, Any]:
        safety = [{"region": region, "allowed": allowed} for claim in self.claims for region, allowed in claim.parts]
        return {
            "kind": kind, "mode": "evolution", **self.models,
            "delta": self.delta, "witness_region": self.witness_region, "safety": safety,
        }  # fmt: skip

    @abstractmethod
    def replay(self, entry: Answer) -> Example:
        """Evaluate an example of the checker with the reference evaluators."""

    @abstractmethod
    def in_region(self, region: Region, value: Any) -> bool: ...

    def is_allowed(self, decision: Decision, allowed: list[Decision]) -> bool:
        return decision in allowed

    def is_visible(self, example: Example) -> bool:
        """Whether the change of decision shows a change of behavior."""
        return True

    @abstractmethod
    def decision_text(self, decision: Decision) -> str: ...

    def origin(self, example: Example) -> str:
        """What takes the V2 decision, for the text of a counterexample."""
        return ""

    def without_effect(self) -> str:
        """An input of the delta whose decision does not change, if one is known."""
        return ""

    def state_change(self, entry: Answer) -> str:
        """
        For a counterexample of the stateful firewall checker whose persistent state changes where the
        intent keeps it: the input and the cells that change, evaluated again. Raises if the evaluator
        does not confirm it.
        """
        raise SymbolicEngineError("internal error: a change of the persistent state outside the stateful checker")

    def kernel_obstacle(self) -> str:
        """Why the kernel cannot evaluate the checker on this evolution, if it cannot."""
        return ""

    def ask(self, timeout_s: float | None = None) -> tuple[Answer, str, list[ObligationResult]]:
        """
        The answer of the checker, of the first kind that supports the problem, that kind, and the
        obligations of the report that are not in the answer: they come first in the report.
        """
        for kind in self.kinds:
            answer = run_checker(self.request(kind), timeout_s)
            # Another checker may cover what is outside the fragment of this one
            if answer["status"] != "unsupported":
                break
        return answer, kind, []

    @abstractmethod
    def lean_source(self, kind: str) -> str:
        """A Lean file that evaluates the checker of this kind in the kernel."""

    def lean_theorems(self) -> str:
        """The obligations of the report, from `evolution_certified`."""
        stages = [(claim.name, "Safety", "safety") for claim in self.claims]
        stages += [
            (f"{self.prefix}_effectiveness", "Effectiveness", "effectiveness"),
            (f"{self.prefix}_non_regression", "NonRegression", "nonRegression"),
        ]
        return "\n".join(
            f"theorem {name} : {statement} evolution := evolution_certified.{proof}" for name, statement, proof in stages
        )


# --- Firewall ---------------------------------------------------------------------------------

# The cells of the state that outlast a packet (`Network.Persistent`)
PERSISTENT_CELLS = ("tokens", "recent", "connmark", "set")


def _leaf_condition(region: Region) -> firewall.Condition:
    return firewall.Condition(region[0], tuple(region[1:]))


def is_packet_in_region(region: Region, packet: firewall.Packet) -> bool:
    return _region_holds(region, lambda leaf: _leaf_condition(leaf).holds(packet))


def decode_packet(raw: Answer, ids: dict[firewall.MatchKey, int]) -> firewall.Packet:
    """A packet of the checker. `ids` numbers the parts of the environment, as in the request."""
    keys = {number: key for key, number in ids.items()}
    values = dict(raw)
    attributes, tokens, recent = (values.pop(name) for name in ("attributes", "tokens", "recent"))
    # The element of the packet in each ip set, and whether the set holds it
    ip_sets = frozenset((keys[number], tuple(element)) for number, element, member in values.pop("sets", ()) if member)
    # The kinds of the dimensions of each set, when the witness needs other than one address
    set_ports = tuple(sorted((keys[number], tuple(kinds)) for number, kinds in values.pop("set_ports", ())))
    # The uninterpreted tests that read no version; their history is empty
    true_opaque = frozenset((keys[number], ()) for number, result in values.pop("opaque", ()) if result)
    packet = firewall.Packet(
        **values, attributes=tuple(sorted((name, value) for name, value in attributes)), true_opaque=true_opaque,
        ip_sets=ip_sets, set_ports=set_ports,
    )
    for bucket, count in tokens:
        if count:
            packet = packet.with_tokens(keys[bucket], count)
    for entry in recent:
        # The hits counted in each window, as the age of each one: at the end of the first window that
        # counts it, or after the last window
        ages: list[int] = []
        latest = 0
        for window, count in sorted((math.inf if window is None else window, count) for window, count in entry["hits"]):
            latest = latest + 1 if window == math.inf else int(window)
            ages += [latest] * (count - len(ages))
        packet = packet.with_recent(keys[entry["list"]], entry["address"], ages, entry["same_ttl"])
    return packet


def invariant_json(invariant: dict[str, Any]) -> dict[str, Any]:
    """A security invariant of the intent, with its values resolved, for the request `firewall_intent`."""
    out = {
        "dst_port": int(invariant["dst_port"]), "proto": firewall.PROTO_NUMBERS[invariant["proto"]],
        "must_be": invariant["must_be"],
    }  # fmt: skip
    if excluded := invariant.get("except_source_cidr"):
        out["except_source_cidr"] = list(firewall.cidr_to_range(excluded))
    return out


def state_changes_key(intent: dict[str, Any]) -> str | None:
    """The key `state_changes` of a firewall intent: `allowed` or `kept`, or None when it is absent."""
    value = intent.get("state_changes")
    if value is None:
        return None
    if value not in ("allowed", "kept"):
        raise ValueError(f"Intent field `state_changes` is `allowed` or `kept`, not `{value}`")
    return str(value)


def fold_state(obligations: list[Answer]) -> list[Answer]:
    """
    The obligations of a `firewall_intent` answer, with the obligation `state` of the stateful checker
    (a packet whose persistent state changes where the intent keeps it) folded into the last one, the
    absence of regression: a change of the persistent state is reported as a regression.
    """
    if not obligations or obligations[-1]["name"] != "state":
        return obligations
    *rest, regression, state = obligations
    if not regression["holds"]:
        return [*rest, regression]
    return [*rest, {**state, "name": "non_regression", "state_only": True}]


def describe_state_change(evo: Any, ids: dict[Any, int], entry: Answer) -> str:
    """
    A packet whose persistent state differs between V1 and V2, as the checker gives it (`state_differs`),
    and how, evaluated again with `evaluate_full` on `evo.ir1` and `evo.ir2`. Raises if the evaluator does
    not confirm it.
    """
    packet = decode_packet(entry["packet"], ids)
    (before, state1), (after, state2) = (ir.evaluate_full(packet) for ir in (evo.ir1, evo.ir2))
    if (
        not packet.is_valid() or state1 == state2 or not entry.get("state_differs")
        or (before, after) != (entry["old"], entry["new"])
    ):
        raise SymbolicEngineError(
            f"internal error: the reference evaluator does not confirm a change of the persistent state on "
            f"{packet.describe()}: V1={before} {state1}, V2={after} {state2}"
        )
    initial = firewall.persistent_state(firewall.TraversalState.initial(packet))
    keys = {number: key for key, number in ids.items()}

    def cell(state: firewall.Persistent, kind: str, key: Any) -> Any:
        if kind == "connmark":
            return state[0]
        if kind == "tokens":
            return [count for k, count in state[1] if k == key]
        if kind == "set":
            return [element for k, element in state[3] if k == key]
        return [value for k, value in state[2] if k[0] == key]

    texts = []
    for name in entry["state_differs"]:
        kind, _, number = name.partition(" ")
        key = keys[int(number)] if number else None
        if kind == "connmark":
            label = "the connection mark"
        else:
            what = {"tokens": "token bucket", "set": "ip set"}.get(kind, "`recent` list")
            label = f"{what} `{firewall._key_label(key)[len('ip set '):] if kind == 'set' else firewall._key_label(key)}`"
        changed1, changed2 = (cell(state, kind, key) != cell(initial, kind, key) for state in (state1, state2))
        verb = (
            "no longer updates" if changed1 and not changed2
            else "now updates" if changed2 and not changed1 else "updates differently"
        )  # fmt: skip
        texts.append(f"{verb} {label}")
    decisions = f"V1={before.upper()}, V2={after.upper()}" if before != after else f"{after.upper()} in V1 and V2"
    return f"Packet({evo.describe(packet)}) -> {decisions}, and it {' and '.join(texts)}"


class FirewallProblem(Problem):
    domain = prefix = "firewall"
    kinds = ("firewall", "firewall_stateful")

    def __init__(self, v1: Path, v2: Path, intent: Path, allow_skip: bool = False) -> None:
        evo = self.evo = firewall._load_evolution(v1, v2, intent, allow_skip=allow_skip)
        self.ids = firewall.environment_table(evo.ir1, evo.ir2)
        self.models = {
            "main": evo.chain,
            "old": firewall.ruleset_to_json(evo.ir1, evo.depth, self.ids),
            "new": firewall.ruleset_to_json(evo.ir2, evo.depth, self.ids),
        }
        delta = evo.intent["delta"]
        self.delta = evo.region.to_json()
        self.witness_region = ["and", *self._possible_interfaces()]
        if witness_ip := delta.get("witness_ip"):
            address = int(ipaddress.IPv4Address(str(witness_ip)))
            self.witness_region.append(["src", address, address])

        traffic = f"All {delta['proto'].upper()} traffic from {delta['source_cidr']} to port {delta['dst_port']}"
        self.claims = [
            Claim("firewall_delta_safety", f"{traffic} gets {evo.expected.upper()}", ((self.delta, [evo.expected]),))
        ]
        for idx, inv in enumerate(evo.intent["security_invariants"], start=1):
            scope = f"outside {inv['except_source_cidr']}" if inv.get("except_source_cidr") else "for all addresses"
            self.claims.append(Claim(
                f"firewall_invariant_{idx}",
                f"Port {inv['dst_port']}/{inv['proto']} always gets {inv['must_be'].upper()} {scope}",
                ((firewall._invariant_region(inv).to_json(), [inv["must_be"]]),),
            ))  # fmt: skip
        self.effect = "The decision changes for a packet of the delta (the rule is not shadowed)"
        self.unchanged = (
            "Every other packet keeps its decision, for all addresses, ports, protocols, interfaces and states"
        )
        # Only the stateful checker compares the state, and the rules of the other one change none
        if evo.intent.get("state_changes") == "allowed":
            self.unchanged += ", and no packet outside the delta changes the persistent state"
        else:
            self.unchanged += ", and no packet changes the persistent state (`limit`, `recent`, `CONNMARK`)"
        # The intent, as the request `firewall_intent` holds it: the values are resolved to numbers.
        # With `preserve_earlier_rules` or `delta.limit`, the claim about the delta is checked by the
        # checker as the agreement of V2 with a reference version, in the delta (`Intent.lean`).
        low, high = firewall.cidr_to_range(delta["source_cidr"])
        resolved: dict[str, Any] = {
            "source_cidr": [low, high], "dst_port": int(delta["dst_port"]),
            "proto": firewall.PROTO_NUMBERS[delta["proto"]], "expected_action": evo.expected,
        }  # fmt: skip
        if witness_ip:
            resolved["witness_ip"] = int(ipaddress.IPv4Address(str(witness_ip)))
        if delta.get("preserve_earlier_rules"):
            resolved["preserve_earlier_rules"] = True
        if evo.bucket is not None:
            resolved["limit"], resolved["over_limit_action"] = self.ids[evo.bucket], evo.over_limit
        self.intent = {
            "chain": evo.chain, "delta": resolved,
            "security_invariants": [invariant_json(inv) for inv in evo.intent["security_invariants"]],
        }  # fmt: skip
        if (state_changes := state_changes_key(evo.intent)) is not None:
            self.intent["state_changes"] = state_changes
        self.has_reference = bool(evo.preserved_chain or evo.bucket is not None)
        if self.has_reference:
            delta_claim = self.claims.pop(0)
            if evo.preserved_chain:
                text = (
                    f"{traffic} that reaches the change in {evo.preserved_chain} gets {evo.expected.upper()}; "
                    "the rest keeps its V1 decision"
                )
            else:
                assert evo.bucket is not None
                text = (
                    f"{traffic} gets {evo.expected.upper()} while `{firewall._key_label(evo.bucket)}` has a token, "
                    f"else {evo.over_limit.upper()}"
                )
            self.agreement = Claim(delta_claim.name, text, ())

    def _reference_decision(self, packet: firewall.Packet) -> str:
        """The decision of the reference version, evaluated here."""
        evo = self.evo
        if evo.preserved_chain:
            return evo._probes[evo.expected].evaluate(packet)[0]
        return evo.expected_for(packet)

    def ask(self, timeout_s: float | None = None) -> tuple[Answer, str, list[ObligationResult]]:
        """
        The request `firewall_intent`, stateless then stateful. Its obligations are the claim about the
        delta, the invariants, the effect and the absence of regression; the answer is returned in the
        form of an evolution, with the claim about the delta apart when it is an agreement.
        """
        for stateful in (False, True):
            request = {
                "kind": "firewall_intent", "stateful": stateful, "main": self.evo.chain,
                "old": self.models["old"], "new": self.models["new"], "intent": self.intent,
            }  # fmt: skip
            answer = run_checker(request, timeout_s)
            if answer["status"] != "unsupported":
                break
        kind = "firewall_stateful" if stateful else "firewall"
        if answer["status"] == "unsupported":
            return answer, kind, []
        expected, *invariants, effect, regression = fold_state(answer["obligations"])
        safety = invariants if self.has_reference else [expected, *invariants]
        others = [self._agreement(expected)] if self.has_reference else []
        holds = all(entry["holds"] for entry in (*safety, effect, regression))
        shaped = {"safety": safety, "effectiveness": effect, "non_regression": regression}
        return {"status": "certified" if holds else "counterexample", "obligations": shaped}, kind, others

    def _agreement(self, entry: Answer) -> ObligationResult:
        """The claim about the delta, from the search for a packet where V2 and the reference differ."""
        evo, claim = self.evo, self.agreement
        if entry["holds"]:
            return ObligationResult(claim.name, SAFETY, claim.description, True)
        packet = decode_packet(entry["packet"], self.ids)
        after = evo.ir2.evaluate(packet)[0] if packet.is_valid() else ""
        if (
            not packet.is_valid()
            or not is_packet_in_region(self.delta, packet)
            or (entry["old"], entry["new"]) != (self._reference_decision(packet), after)
            or not evo.breaks_safety(packet)
        ):
            raise SymbolicEngineError(
                f"internal error: the reference evaluator does not confirm the checker on {packet.describe()}: the "
                f"checker has reference={entry['old']}, V2={entry['new']}"
            )
        text = (
            f"Packet({evo.describe(packet)}) -> V2={after.upper()} (expected {evo.expected_for(packet).upper()})"
            f", by {evo.decider(packet)}"
        )
        return ObligationResult(claim.name, SAFETY, claim.description, False, "violated", text)

    def kernel_obstacle(self) -> str:
        if self.has_reference:
            return (
                "the checker is not evaluated by the kernel for `preserve_earlier_rules` or `delta.limit`"
            )
        return ""

    def _possible_interfaces(self) -> list[Region]:
        """The interfaces that the hook of the analysed chain sees. Same as `_Evolution.is_possible`."""
        no_input, no_output = ["in_iface", "", False], ["out_iface", "", False]
        return [
            no_input if self.evo.chain == "OUTPUT" else ["not", no_input],
            no_output if self.evo.chain == "INPUT" else ["not", no_output],
        ]

    def replay(self, entry: Answer) -> Example:
        packet = decode_packet(entry["packet"], self.ids)
        if not packet.is_valid():
            raise SymbolicEngineError(f"internal error: the checker gives an impossible packet, {packet.describe()}")
        before, after = self.evo.decisions(packet)
        text = f"Packet({self.evo.describe(packet)})"
        return Example(packet, text, (before, after), after.upper(), f"V1={before.upper()}, V2={after.upper()}")

    def in_region(self, region: Region, value: firewall.Packet) -> bool:
        return is_packet_in_region(region, value)

    def state_change(self, entry: Answer) -> str:
        return describe_state_change(self.evo, self.ids, entry)

    def decision_text(self, decision: Decision) -> str:
        return decision.upper()

    def origin(self, example: Example) -> str:
        return f", by {self.evo.decider(example.value)}"

    def without_effect(self) -> str:
        packet = firewall._delta_search(self.evo)[1]
        before, after = self.evo.decisions(packet)
        if before != after:
            return ""
        return (
            f"Packet({self.evo.describe(packet)}) -> V1={before.upper()}, V2={after.upper()} "
            "(unchanged: the rule is shadowed)"
        )

    def _recent_keys(self, name: str) -> str:
        """As `recentKeys` of `DiffProve.Cli`: the key of the first match, a SET target after the conditions."""
        keys: dict[int, tuple[bool, int]] = {}
        set_flags: dict[int, tuple[bool, ...]] = {}
        for rule in (*self.evo.ir1.modeled_rules, *self.evo.ir2.modeled_rules):
            for cond in rule.conditions:
                if cond.kind == "recent":
                    keys.setdefault(self.ids[cond.args[1]], cond.args[2:4])
                elif cond.kind == "in_set":
                    set_flags.setdefault(self.ids[cond.args[0]], cond.args[1])
            if rule.effect[:1] == ("set_member",):
                set_flags.setdefault(self.ids[rule.effect[1]], rule.effect[2])
        items = ", ".join(f"({number}, ({str(dst).lower()}, {mask}))" for number, (dst, mask) in keys.items())
        sets = ", ".join(f"({number}, {firewall._lean_bools(flags)})" for number, flags in set_flags.items())
        return f"def {name} : RecentKeyMap := {{ lists := [{items}], sets := [{sets}] }}"

    def changes_state(self) -> bool:
        """Whether a rule of V1 or V2 can change the persistent state, which decisions alone do not show."""
        rules = (*self.evo.ir1.modeled_rules, *self.evo.ir2.modeled_rules)
        return any(cell[0] in PERSISTENT_CELLS for rule in rules for cell in rule.writes)

    def state_claim(self) -> tuple[str, list[tuple[str, str, str]]]:
        """
        For the generated proofs, which compare decisions: a Lean file that proves, with the stateful
        checker evaluated by the kernel, the claim of the non-regression on the persistent state (as
        `lean_source` with the kind `firewall_stateful`), and its obligations: the two fragment
        theorems, then the claim. It is a file of its own: its imports would change the meaning of
        names in the file of the proofs.
        """
        evo, ids = self.evo, self.ids
        allowed = str(self.intent.get("state_changes") == "allowed").lower()
        lines = [
            "import DiffProve.FirewallStatefulSym",
            "open DiffProve DiffProve.Network DiffProve.FirewallSym DiffProve.FirewallStatefulSym",
            "set_option maxRecDepth 100000",
            "",
            "-- Auto-generated by lean-diff-proof (Engine: kernel, the persistent state of the generated proofs)",
            "-- The persistent state, decided by the stateful checker evaluated by the kernel",
            "namespace StateClaim",
            "",
        ]
        for version, ir in (("v1", evo.ir1), ("v2", evo.ir2)):
            names = []
            for index, (name, rules) in enumerate(ir.modeled_chains.items(), start=1):
                names.append(f'("{name}", {version}Chain{index})')
                lines.append(firewall._emit_rule_list(f"{version}Chain{index}", rules, ids))
            lines.append(f"noncomputable def {version}Chains : Chains := [{', '.join(names)}]\n")
        region = _region_to_lean(self.delta, lambda leaf: f"compileCond {_leaf_condition(leaf).to_lean({})}")
        versions = [
            f"StateClaim.{version}Chains {evo.depth} Action.{ir.default_policy}"
            for version, ir in (("v1", evo.ir1), ("v2", evo.ir2))
        ]
        full = [
            f"(evalRulesetFull StateClaim.{version}Chains {evo.depth} \"{evo.chain}\" Action.{ir.default_policy})"
            for version, ir in (("v1", evo.ir1), ("v2", evo.ir2))
        ]
        arguments = f'{versions[0]} {versions[1]} "{evo.chain}" SymSet.univ StateClaim.delta [] {allowed}'
        kept = f"({allowed} = false → StateKept {' '.join(full)} SymSet.univ StateClaim.delta)"
        lines += [
            self._recent_keys("recentKeys"),
            f"def delta : PacketSet := {region}",
            "",
            "theorem state_v1_in_fragment : isStatefulChains StateClaim.recentKeys StateClaim.v1Chains = true := by",
            "  decide +kernel",
            "theorem state_v2_in_fragment : isStatefulChains StateClaim.recentKeys StateClaim.v2Chains = true := by",
            "  decide +kernel",
            "",
            "theorem state_checker_accepts :",
            f"    (checkStatefulRulesetFullEvolution {arguments}).isNone = true := by",
            "  decide +kernel",
            "",
            "noncomputable def fullEvolution : DiffContract Packet (Action × Persistent) :=",
            f"  mkFullContract {' '.join(full)} SymSet.univ StateClaim.delta []",
            "",
            "-- Outside the delta, and in it unless the intent allows the changes, the persistent state is kept",
            f"theorem firewall_state_kept : NonRegression StateClaim.fullEvolution ∧ {kept} :=",
            f"  let h := (checkStatefulRulesetFullEvolution_none_iff StateClaim.recentKeys {arguments}",
            "    StateClaim.state_v1_in_fragment StateClaim.state_v2_in_fragment).1",
            "    (Option.isNone_iff_eq_none.1 StateClaim.state_checker_accepts)",
            "  ⟨h.1.nonRegression, h.2⟩",
            "",
            "end StateClaim",
            "",
        ]
        obligations = [
            ("state_v1_in_fragment", "Fragment", "V1 is in the fragment of the stateful checker"),
            ("state_v2_in_fragment", "Fragment", "V2 is in the fragment of the stateful checker"),
            ("firewall_state_kept", NON_REGRESSION, "The persistent state is kept"),
        ]
        return "\n".join(lines), obligations

    def lean_source(self, kind: str) -> str:
        evo, stateful = self.evo, kind == "firewall_stateful"
        checker = "checkStatefulRulesetEvolution" if stateful else "checkRulesetEvolution"
        fragment = "isStatefulChains recentKeys" if stateful else "isStatelessChains"

        def region(r: Region) -> str:
            return _region_to_lean(r, lambda leaf: f"compileCond {_leaf_condition(leaf).to_lean({})}")

        lines = [
            "import DiffProve.FirewallStatefulSym",
            "open DiffProve DiffProve.Network DiffProve.FirewallSym DiffProve.FirewallStatefulSym",
            "set_option maxRecDepth 100000",
            "",
            f"-- Auto-generated by lean-diff-proof (Engine: {KERNEL}, checker: {checker})",
            "-- Protocol numbers: 1 icmp, 6 tcp, 17 udp",
            *(f"-- Token bucket or `recent` list {number}: {firewall._key_label(key)}" for key, number in self.ids.items()),
        ]
        for version, ir in (("v1", evo.ir1), ("v2", evo.ir2)):
            names = []
            for index, (name, rules) in enumerate(ir.modeled_chains.items(), start=1):
                names.append(f'("{name}", {version}Chain{index})')
                lines.append(firewall._emit_rule_list(f"{version}Chain{index}", rules, self.ids))
            lines.append(f"noncomputable def {version}Chains : Chains := [{', '.join(names)}]\n")
        if stateful:
            lines.append(self._recent_keys("recentKeys"))
        spec = [
            f"({region(r)}, fun a => [{', '.join(f'Action.{action}' for action in allowed)}].contains a)"
            for claim in self.claims
            for r, allowed in claim.parts
        ]
        versions = [
            f"{version}Chains {evo.depth} Action.{ir.default_policy}" for version, ir in (("v1", evo.ir1), ("v2", evo.ir2))
        ]
        evaluators = [
            f"(evalRuleset {version}Chains {evo.depth} \"{evo.chain}\" Action.{ir.default_policy})"
            for version, ir in (("v1", evo.ir1), ("v2", evo.ir2))
        ]
        arguments = f'{versions[0]} {versions[1]} "{evo.chain}" SymSet.univ delta safetySpec'
        lines += [
            f"def delta : PacketSet := {region(self.delta)}",
            "",
            "def safetySpec : SafetySpec := [",
            "  " + ",\n  ".join(spec),
            "]",
            "",
            "-- Every called chain exists, and the calls are not nested deeper than the fuel",
            "theorem chain_calls_checked :",
            f'    (callsOk v1Chains {evo.depth} (v1Chains.rules "{evo.chain}") &&',
            f'      callsOk v2Chains {evo.depth} (v2Chains.rules "{evo.chain}")) = true := by decide +kernel',
            "",
            f"theorem v1_in_fragment : {fragment} v1Chains = true := by decide +kernel",
            f"theorem v2_in_fragment : {fragment} v2Chains = true := by decide +kernel",
            "",
            f"theorem checker_accepts : ({checker} {arguments}).isNone = true := by",
            "  decide +kernel",
            "",
            "noncomputable def evolution : DiffContract Packet Action :=",
            f"  mkContract {' '.join(evaluators)} SymSet.univ delta safetySpec",
            "",
            "theorem evolution_certified : CertifiedEvolution evolution :=",
            f"  ({checker}_none_iff {'recentKeys ' if stateful else ''}{arguments}",
            "    v1_in_fragment v2_in_fragment).1 (Option.isNone_iff_eq_none.1 checker_accepts)",
            "",
        ]
        theorems = self.lean_theorems()
        if stateful:
            # The persistent state: the same outside the delta, and also in it unless the intent allows
            # its changes (`Intent.StateKept`, `FirewallStatefulSym.StateKept`)
            allowed = str(self.intent.get("state_changes") == "allowed").lower()
            full = [evaluator.replace("(evalRuleset ", "(evalRulesetFull ") for evaluator in evaluators]
            state_arguments = f'{versions[0]} {versions[1]} "{evo.chain}" SymSet.univ delta [] {allowed}'
            kept = f"({allowed} = false → StateKept {' '.join(full)} SymSet.univ delta)"
            lines += [
                "theorem state_checker_accepts :",
                f"    (checkStatefulRulesetFullEvolution {state_arguments}).isNone = true := by",
                "  decide +kernel",
                "",
                "noncomputable def fullEvolution : DiffContract Packet (Action × Persistent) :=",
                f"  mkFullContract {' '.join(full)} SymSet.univ delta []",
                "",
                f"theorem state_certified : CertifiedEvolution fullEvolution ∧ {kept} :=",
                f"  (checkStatefulRulesetFullEvolution_none_iff recentKeys {state_arguments}",
                "    v1_in_fragment v2_in_fragment).1 (Option.isNone_iff_eq_none.1 state_checker_accepts)",
                "",
            ]
            name = f"{self.prefix}_non_regression"
            plain = f"theorem {name} : NonRegression evolution := evolution_certified.nonRegression"
            assert plain in theorems
            theorems = theorems.replace(plain, "\n".join([
                f"theorem {name} :",
                f"    NonRegression evolution ∧ NonRegression fullEvolution ∧ {kept} :=",
                "  ⟨evolution_certified.nonRegression, state_certified.1.nonRegression, state_certified.2⟩",
            ]))  # fmt: skip
        lines += [theorems, ""]
        return "\n".join(lines)


# --- Nginx ------------------------------------------------------------------------------------

def decode_request(raw: Answer, ids: nginx._IdTable) -> nginx.Request:
    """
    A request of the checker, with its world. The files, the directories and the URIs hold one character
    per byte, as in `nginx.Request`. Its path is the readable one: `evaluate_request` uses that of `raw`.
    """
    return nginx.Request(
        nginx._from_bytes(raw["path"]), raw["body_size"], raw["has_auth"], raw["has_content_length"],
        raw["method"], raw["client_address"], frozenset(raw["files"]), frozenset(raw["directories"]),
        matching=frozenset(ids.regex_key(number) for number in raw["matching"]),
        matching_at=frozenset((ids.regex_key(number), uri) for number, uri in raw["matching_at"]),
    )  # fmt: skip


def evaluate_request(ir: nginx.NginxIR, raw: Answer, ids: nginx._IdTable) -> nginx.Outcome:
    """The outcome of a request of the checker, for the server that it selects (`Http.evalServers`)."""
    if nginx.has_null_byte(raw["path"]):
        return nginx.Outcome(nginx.BAD_REQUEST)
    if raw["server"] >= len(ir.servers):
        return nginx.Outcome(nginx.NO_SERVER)
    return ir.servers[raw["server"]].evaluate(decode_request(raw, ids), uri=raw["path"])


def outcome_to_json(outcome: nginx.Outcome, ids: nginx._IdTable) -> Answer:
    """An outcome of the reference evaluator, as the checker writes it."""
    kind, value = "unmodeled", None
    if outcome.path is not None:
        kind, value = "file", outcome.path
    elif outcome.text.startswith("HTTP "):
        kind, value = "status", int(outcome.text[5:])
    elif outcome.text.startswith("proxy_pass("):
        kind, value = "proxy_pass", outcome.text[11:-1]
    via = [[ids.context(text), cause] for text, cause in outcome.via]
    return {"kind": kind, "value": value, "ctx": ids.context(outcome.context), "via": via}


def is_in_request_region(region: Region, raw: Answer) -> bool:
    """Whether a request, as the checker writes it, is in a region."""

    def leaf(test: Region) -> bool:
        match test:
            case ["path", path]:
                return raw["path"] == path
            case ["path_prefix", path]:
                return raw["path"].startswith(path)
            case ["method", methods]:
                return raw["method"] in methods
            case ["body_size", lo, hi]:
                return lo <= raw["body_size"] and (hi is None or raw["body_size"] <= hi)
            case ["client_address", lo, hi]:
                return lo <= raw["client_address"] <= hi
            case ["server", index]:
                return raw["server"] == index
            case ["has_auth" | "has_content_length" as name, wanted]:
                return raw[name] == wanted
        raise ValueError(f"unknown region {test!r}")

    return _region_holds(region, leaf)


# The time and the memory of an evaluation of the nginx checker in the kernel grow fast with the number
# of characters in the paths of the locations: 25 s for 6 characters, and Lean fills the memory for 12.
# A directive that asks about files, methods or other URIs counts like a few characters.
MAX_KERNEL_SIZE = 9
DIRECTIVE_SIZE = 4


class NginxProblem(Problem):
    domain = prefix = "nginx"
    kinds = ("nginx",)

    def __init__(self, v1: Path, v2: Path, intent_path: Path) -> None:
        self.ir1, self.ir2 = nginx._load_versions(v1, v2)
        intent = yaml.safe_load(intent_path.read_text(encoding="utf-8"))
        raw = intent["delta"]
        delta = nginx._resolve_delta(intent, self.ir1, self.ir2, v2.name)
        invariants = nginx._resolve_invariants(intent, delta, self.ir2, v2.name)
        upstream = raw["expected_upstream"]
        nginx._lean_str(upstream)               # raises if this is not a printable string
        size = delta.lower if delta.lower == delta.upper else delta.lower + 1
        if raw.get("witness_body") is not None:
            size = nginx.parse_nginx_size(str(raw["witness_body"]))

        self.ids = nginx._IdTable()
        for loc in (loc for ir in (self.ir1, self.ir2) for server in ir.servers for loc in server.routes):
            nginx._loc_to_lean(loc, self.ids)   # number the texts as the proof engine does
        self.several = max(len(ir.servers) for ir in (self.ir1, self.ir2)) > 1
        self.models = {
            name: [[nginx.location_to_json(loc, self.ids) for loc in server.routes] for server in ir.servers]
            for name, ir in (("old", self.ir1), ("new", self.ir2))
        }
        path = nginx._to_bytes(delta.path)
        paths = [["path_prefix" if delta.prefix else "path", path]]
        if delta.redirected is not None:
            paths.append(["path", nginx._to_bytes(delta.redirected)])
        # An index out of range selects no server, so each region names its server even if there is one
        on_server = ["server", delta.server]
        self.delta = ["and", on_server, ["or", *paths], ["body_size", delta.lower + 1, delta.upper]]
        self.witness_region = [
            "and", on_server, ["path", path], ["method", ["POST"]], ["has_auth", True],
            ["has_content_length", True], ["body_size", size, size],
        ]  # fmt: skip

        def declared(server: int, requested: str) -> nginx.NginxLocation | None:
            """The location of V2 that the intent is about, even if an uninterpreted pattern can win."""
            after = self.ir2.servers[server]
            return after.select_definite(requested) or nginx._static_location(after, requested)

        def context(server: int, requested: str) -> int:
            loc = declared(server, requested)
            return self.ids.context(loc.context) if loc is not None else 0

        proxied, limit = ["proxy_pass", upstream, context(delta.server, delta.path)], delta.new_max
        target = ["and", on_server, ["path", path]]
        self.claims = []
        if limit is None:
            parts: tuple[Any, ...] = ((target, [proxied]),)
            description = f"`{delta.path}` proxies any body size to `{upstream}`"
        else:
            parts = (
                ([*target, ["body_size", 0, limit]], [proxied]),
                ([*target, ["body_size", limit + 1, None]], [["status", 413, proxied[2]]]),
            )
            description = (
                f"`{delta.path}` proxies ≤ {raw['new_max_body']} to `{upstream}` "
                f"and rejects > {raw['new_max_body']} with HTTP 413"
            )
        self.claims.append(Claim("nginx_delta_safety", description, parts))
        for idx, (server, inv_path, status) in enumerate(invariants, start=1):
            loc = declared(server, inv_path)
            limit = loc.max_body_bytes if loc is not None else None
            refused, too_large = (["status", code, context(server, inv_path)] for code in (status, 413))
            region = ["and", ["server", server], ["path", nginx._to_bytes(inv_path)], ["has_auth", False]]
            description = f"Unauthenticated requests to `{inv_path}` get HTTP {status}"
            if limit is None:
                parts, description = ((region, [refused]),), f"{description} for any body size"
            else:
                parts = (
                    ([*region, ["body_size", 0, limit]], [refused]),
                    ([*region, ["body_size", limit + 1, None]], [refused, too_large]),
                )
                description += f", or possibly HTTP 413 when the body is over {limit:,} B"
            self.claims.append(Claim(f"nginx_security_invariant_{idx}", description, parts))
        # The intent, as the request `nginx_intent` holds it: the location of the delta and of each invariant
        # is resolved to its context id and body limit; the claims are stated and translated in Lean
        self.intent = {
            "delta": {
                "server": delta.server, "path": path, "prefix": delta.prefix,
                "redirected": nginx._to_bytes(delta.redirected) if delta.redirected is not None else None,
                "old_max_body": nginx._parse_body_limit(str(raw["old_max_body"])),
                "new_max_body": nginx._parse_body_limit(str(raw["new_max_body"])),
                "expected_upstream": upstream, "context": proxied[2], "witness_body": size,
            },
            "security_invariants": [
                {"server": server, "path": nginx._to_bytes(inv_path), "unauthenticated_status": status,
                 "max_body_bytes": loc.max_body_bytes if (loc := declared(server, inv_path)) is not None else None,
                 "context": context(server, inv_path)}
                for server, inv_path, status in invariants
            ],
        }  # fmt: skip
        self.effect = f"An upload of {size:,} B to `{delta.path}` actually changes outcome"
        sizes = f"sizes above {delta.lower:,} B" if delta.upper is None else f"({delta.lower:,}, {delta.upper:,}] B"
        targets = f"`{delta.path}`" + (f" and `{delta.redirected}`" if delta.redirected is not None else "")
        self.unchanged = f"All other requests (any other path, or {targets} outside {sizes}) are unchanged"

    def cert_request(self) -> dict[str, Any]:
        """The request `nginx_intent` of the intent."""
        return {"kind": "nginx_intent", "old": self.models["old"], "new": self.models["new"], "intent": self.intent}

    def ask(self, timeout_s: float | None = None) -> tuple[Answer, str, list[ObligationResult]]:
        """
        The request `nginx_intent`. Its obligations are the parts of the claim about the delta, then those of
        each invariant, the effect and the absence of regression: the answer is returned in the form of an
        evolution, whose kind `nginx` gives the Lean file of the kernel engine.
        """
        request = {"kind": "nginx_intent", "old": self.models["old"], "new": self.models["new"], "intent": self.intent}
        answer = run_checker(request, timeout_s)
        if answer["status"] == "unsupported":
            return answer, "nginx", []
        *safety, effect, regression = answer["obligations"]
        shaped = {"safety": safety, "effectiveness": effect, "non_regression": regression}
        return {"status": answer["status"], "obligations": shaped}, "nginx", []

    def replay(self, entry: Answer) -> Example:
        raw = entry["request"]
        before, after = (evaluate_request(ir, raw, self.ids) for ir in (self.ir1, self.ir2))
        change = f"V1={before}, V2={after}"
        if str(before) == str(after):
            texts = [" ".join([o.context, *(text for text, _ in o.via)]) for o in (before, after)]
            change = f"{after} in V1 and V2, under different directives: {nginx._text_change(*texts)}"
        decisions = (outcome_to_json(before, self.ids), outcome_to_json(after, self.ids))
        text = nginx.describe_request(decode_request(raw, self.ids), raw["server"] if self.several else None)
        return Example(raw, text, decisions, str(after), change)

    def in_region(self, region: Region, value: Answer) -> bool:
        return is_in_request_region(region, value)

    def is_allowed(self, decision: Decision, allowed: list[Decision]) -> bool:
        return not decision["via"] and [decision["kind"], decision["value"], decision["ctx"]] in allowed

    def is_visible(self, example: Example) -> bool:
        before, after = example.decisions
        return "unmodeled" not in (before["kind"], after["kind"]) and (
            (before["kind"], before["value"]) != (after["kind"], after["value"])
        )

    def decision_text(self, decision: Decision) -> str:
        kind, value, _ = decision
        return f"HTTP {value}" if kind == "status" else f"proxy_pass({value})"

    def kernel_obstacle(self) -> str:
        routes = [loc for ir in (self.ir1, self.ir2) for server in ir.servers for loc in server.routes]
        size = sum(map(len, {nginx._to_bytes(loc.path_prefix) for loc in routes}))
        size += DIRECTIVE_SIZE * len({
            (loc.path_prefix, what)
            for loc in routes
            for what in ("root", "try_files", "program", "limit_except", "error_pages")
            if getattr(loc, what)
        })  # fmt: skip
        if size <= MAX_KERNEL_SIZE:
            return ""
        return (
            f"the configuration is too large for an evaluation in the kernel (size {size}, limit {MAX_KERNEL_SIZE}); "
            "the compiled checker accepts it, see the engine `compiled`"
        )

    def lean_source(self, kind: str) -> str:
        def leaf(test: Region) -> str:
            match test:
                case ["path", path]:
                    return f"HttpReqSet.ofPath (DFA.exactPath {nginx._lean_bytes(path)})"
                case ["path_prefix", path]:
                    return f"HttpReqSet.ofPath (DFA.prefixPath {nginx._lean_bytes(path)})"
                case ["body_size", lo, None]:
                    return f"HttpReqSet.ofBodySize (NatSet.atLeast {lo})"
                case ["body_size", lo, hi]:
                    return f"HttpReqSet.ofBodySize (NatSet.range {lo} {hi})"
                case ["server", index]:
                    return f"HttpReqSet.ofServer (NatSet.singleton {index})"
                case ["has_auth", wanted]:
                    return f"HttpReqSet.ofHasAuth (EnumSet.ofList [{nginx._lean_bool(wanted)}])"
            raise ValueError(f"unknown region {test!r}")

        def accepted(decision: Decision) -> str:
            what, value, ctx = decision
            return f".status {value} {ctx}" if what == "status" else f".proxyPass {nginx._lean_str(value)} {ctx}"

        spec = [
            f"({_region_to_lean(r, leaf)},\n    [{', '.join(map(accepted, allowed))}])"
            for claim in self.claims
            for r, allowed in claim.parts
        ]
        locations: list[str] = []
        for version, ir in (("v1", self.ir1), ("v2", self.ir2)):
            names = [f"{version}Locs{index}" for index in range(len(ir.servers))]
            for name, server in zip(names, ir.servers, strict=True):
                locations.append(nginx._emit_loc_list(name, server.routes, self.ids))
            locations.append(f"def {version}Servers : List (List LocationBlock) := [{', '.join(names)}]\n")
        patterns = self.ids.regexes(interpreted=False)
        return "\n".join([
            "import DiffProve.Cli",
            "open DiffProve DiffProve.Http DiffProve.NginxSym DiffProve.Cli",
            "set_option maxRecDepth 100000",
            "",
            f"-- Auto-generated by lean-diff-proof (Engine: {KERNEL}, checker: checkRegions)",
            "-- Context ids (configuration text in effect that the model does not interpret):",
            *(f"--   {number}: {nginx._comment_text(text)}" for number, text in self.ids.contexts().items()),
            *(f"-- Uninterpreted pattern {number}: {nginx._comment_text(text)}" for number, text in patterns.items()),
            "",
            *locations,
            f"def delta : HttpReqSet := {_region_to_lean(self.delta, leaf)}",
            "",
            "def safetySpec : OutcomeSpec := [",
            "  " + ",\n  ".join(spec),
            "]",
            "",
            "theorem checker_accepts : certifiesNginx v1Servers v2Servers delta safetySpec = true := by",
            "  decide +kernel",
            "",
            "def evolution : DiffContract HttpRequest HttpOutcome :=",
            "  regionContract v1Servers v2Servers delta safetySpec",
            "",
            "theorem evolution_certified : CertifiedEvolution evolution := certifiesNginx_sound checker_accepts",
            "",
            self.lean_theorems(),
            "",
        ])  # fmt: skip


class UnsupportedProblem(Problem):
    """A domain without symbolic checker."""

    def __init__(self, domain: str) -> None:
        self.domain = self.prefix = domain
        self.claims = []
        self.unsupported = f"there is no symbolic checker for the domain {domain}"

    def replay(self, entry: Answer) -> Example:
        raise NotImplementedError

    def in_region(self, region: Region, value: Any) -> bool:
        raise NotImplementedError

    def decision_text(self, decision: Decision) -> str:
        raise NotImplementedError

    def lean_source(self, kind: str) -> str:
        raise NotImplementedError


# --- Verdicts ---------------------------------------------------------------------------------


def load(domain: str, v1: Path, v2: Path, intent: Path, allow_skip: bool = False, **_: Any) -> Problem:
    """
    Parse the files. Raises what the frontends raise for an invalid input. The other options of the
    proof engine choose a proof strategy, and change nothing here.
    """
    if domain == "firewall":
        from lean_diff_proof import firewall_changes        # it imports this module

        if firewall_changes.has_changes(intent):
            return firewall_changes.ChangesProblem(v1, v2, intent, allow_skip)
        return FirewallProblem(v1, v2, intent, allow_skip)
    if domain == "nginx":
        from lean_diff_proof import firewall_changes, nginx_changes     # they import this module

        if firewall_changes.has_changes(intent):
            return nginx_changes.ChangesProblem(v1, v2, intent)
        return NginxProblem(v1, v2, intent)
    if domain == "python_api":
        from lean_diff_proof.frontends import python_check   # it imports this module

        return python_check.PythonProblem(v1, v2, intent)  # type: ignore[return-value]
    return UnsupportedProblem(domain)


def _unsupported_report(problem: Problem, engine: str, reason: str, elapsed_ms: float = 0.0) -> SymbolicReport:
    obligation = ObligationResult(
        "symbolic_check", "Symbolic engine", "Unsupported, so nothing is verified", passed=False, error_detail=reason
    )
    return SymbolicReport(problem.domain, False, elapsed_ms, [obligation], engine=engine, unsupported=reason)


def _confirm(problem: Problem, entry: Answer, holds: Callable[[Example], bool]) -> Example:
    """Evaluate an example of the checker again. Raises if it does not show what the checker says."""
    example = problem.replay(entry)
    if example.decisions != (entry["old"], entry["new"]) or not holds(example):
        raise SymbolicEngineError(
            f"internal error: the reference evaluator does not confirm the checker on {example.text}: the checker has "
            f"V1={json.dumps(entry['old'])}, V2={json.dumps(entry['new'])}, and the evaluator {example.change}"
        )
    return example


def _report(problem: Problem, answer: Answer) -> SymbolicReport:
    """The obligations of an answer that is not `unsupported`."""
    found = answer["obligations"]
    results: list[ObligationResult] = []

    def add(name: str, stage: str, description: str, passed: bool, counterexample: str = "", detail: str = "") -> None:
        results.append(ObligationResult(name, stage, description, passed, "" if passed else detail, counterexample))

    entries = iter(found["safety"])
    for claim in problem.claims:
        violations = []
        for region, allowed in claim.parts:
            entry = next(entries)
            if entry["holds"]:
                continue
            example = _confirm(problem, entry, lambda e, region=region, allowed=allowed: (
                problem.in_region(region, e.value) and not problem.is_allowed(e.decisions[1], allowed)
            ))  # fmt: skip
            expected = " or ".join(map(problem.decision_text, allowed))
            violations.append(f"{example.text} -> V2={example.after} (expected {expected}){problem.origin(example)}")
        add(claim.name, SAFETY, claim.description, not violations, next(iter(violations), ""), "violated")

    name, effect = f"{problem.prefix}_effectiveness", found["effectiveness"]
    if effect["holds"]:
        example = _confirm(problem, effect, lambda e: (
            problem.in_region(problem.delta, e.value) and problem.in_region(problem.witness_region, e.value)
            and e.decisions[0] != e.decisions[1] and problem.is_visible(e)
        ))  # fmt: skip
        add(name, EFFECTIVENESS, f"{problem.effect}: {example.text} -> {example.change}", True)
    else:
        detail = "no request or packet that the intent is about changes its decision"
        add(name, EFFECTIVENESS, problem.effect, False, problem.without_effect(), detail)

    name, regression = f"{problem.prefix}_non_regression", found["non_regression"]
    text = ""
    if not regression["holds"] and regression.get("state_only"):
        text = f"{problem.state_change(regression)} (unintended change of the persistent state)"
    elif not regression["holds"]:
        example = _confirm(problem, regression, lambda e: (
            not problem.in_region(problem.delta, e.value) and e.decisions[0] != e.decisions[1]
        ))  # fmt: skip
        text = f"{example.text} -> {example.change} (unintended change)"
    add(name, NON_REGRESSION, problem.unchanged, regression["holds"], text, "violated")

    passed = answer["status"] == "certified"
    if passed != all(result.passed for result in results):
        raise SymbolicEngineError("internal error: the verdict of the checker does not match its obligations")
    return SymbolicReport(problem.domain, passed, 0.0, results)


def check(problem: Problem, timeout_s: float | None = None) -> SymbolicReport:
    """The verdict of the compiled checker."""
    engine = COMPILED
    if hasattr(problem, "verify"):          # a problem that needs several requests
        return problem.verify(engine, timeout_s)
    if problem.unsupported:
        return _unsupported_report(problem, engine, problem.unsupported)
    started = time.perf_counter()
    answer, _, others = problem.ask(timeout_s)
    elapsed_ms = (time.perf_counter() - started) * 1000.0
    if answer["status"] == "unsupported":
        return _unsupported_report(problem, engine, answer["reason"], elapsed_ms)
    report = _report(problem, answer)
    report.obligations[:0] = others
    report.passed = report.passed and all(result.passed for result in others)
    report.engine, report.elapsed_ms = engine, elapsed_ms
    return report


# Theorems of the file of `lean_source` that say whether the evolution is in the fragment of the checker
_FRAGMENT_THEOREMS = ("v1_in_fragment", "v2_in_fragment")


def check_in_kernel(
    problem: Problem, keep_lean: Path | None = None, timeout_s: float | None = None
) -> SymbolicReport:
    """
    The verdict of the checker evaluated by the Lean kernel; the compiled checker only gives the hints
    of a certificate (`product_cert.cert_kernel_answer`), which the kernel checks. Each kind of
    checker is tried in turn, until the kernel proves that both versions are in its fragment. The
    kernel gives no counterexample: a rejection rejects every obligation.
    """
    if hasattr(problem, "verify"):
        if getattr(problem, "writes_lean", False):      # the intents with `changes`
            return problem.verify(KERNEL, timeout_s, keep_lean)
        return problem.verify(KERNEL, timeout_s)
    if problem.unsupported:
        return _unsupported_report(problem, KERNEL, problem.unsupported)
    cert_reason = ""
    if hasattr(problem, "cert_request"):            # an Nginx intent with a `delta`
        report, cert_reason = _cert_in_kernel(problem, keep_lean, timeout_s)
        if report is not None:
            return report
    if obstacle := problem.kernel_obstacle():
        return _unsupported_report(problem, KERNEL, f"{cert_reason}; {obstacle}" if cert_reason else obstacle)
    stages = [(claim.name, SAFETY, claim.description) for claim in problem.claims]
    stages += [
        (f"{problem.prefix}_effectiveness", EFFECTIVENESS, problem.effect),
        (f"{problem.prefix}_non_regression", NON_REGRESSION, problem.unchanged),
    ]
    elapsed_ms, reasons = 0.0, []
    for kind in problem.kinds:
        source = problem.lean_source(kind)
        fragment = [(name, "Fragment", name) for name in _FRAGMENT_THEOREMS if f"theorem {name} " in source]
        proved = run_lean_verification(problem.domain, source, [*fragment, *stages], keep_lean, timeout_s)
        elapsed_ms += proved.elapsed_ms
        outside = [o for o in proved.obligations[: len(fragment)] if not o.passed]
        if outside:
            reasons.append(f"{kind}: {outside[0].error_detail.splitlines()[0] if outside[0].error_detail else ''}")
            continue
        proved.obligations = proved.obligations[len(fragment):]
        proved.elapsed_ms = elapsed_ms
        report = _with_engine(proved, KERNEL, "")
        if not report.passed:
            report.note = "the kernel evaluates the checker on the whole evolution, so a rejection gives no counterexample"
        return report
    reason = "the kernel does not prove that both versions are in the fragment of a checker (" + "; ".join(reasons) + ")"
    return _unsupported_report(problem, KERNEL, reason, elapsed_ms)


def _cert_in_kernel(
    problem: Problem, keep_lean: Path | None, timeout_s: float | None
) -> tuple[SymbolicReport | None, str]:
    """
    The verdict of an Nginx intent with a `delta` from the certificate checker evaluated by the kernel
    (`product_cert.cert_kernel_answer`), or `(None, reason)` when the intent is outside its fragment.
    """
    from lean_diff_proof import nginx_changes, product_cert

    started = time.perf_counter()
    names: dict[str, str] = {}

    def counterexamples(hint: Answer) -> list[tuple[str, str, str]]:
        # `KernelRun.NgDeltaCounterexample` for the request of the first rejected part of each safety claim
        # (the one that the report shows), and for the request of the regression
        *safety, _, regression = hint.get("obligations", [])
        found: list[tuple[str, str, Answer]] = []
        index = 0
        for claim in problem.claims:
            failed = [(index + k, entry) for k, entry in enumerate(safety[index : index + len(claim.parts)])
                      if not entry.get("holds", True) and "request" in entry]  # fmt: skip
            if failed:
                found.append((claim.name, f"(.part {failed[0][0]})", failed[0][1]))
            index += len(claim.parts)
        if not regression.get("holds", True) and "request" in regression:
            found.append((f"{problem.prefix}_non_regression", ".regression", regression))
        theorems = []
        for obligation, claim_term, entry in found:
            name = f"{obligation}_counterexample"
            names[name] = obligation
            source = "\n".join([
                f"def {name}_request : NginxSym.SymHttpRequest :=",
                f"  {nginx_changes._request_to_lean(entry['request'])}",
                "",
                f"theorem {name} : NgDeltaCounterexample req {claim_term} {name}_request :=",
                "  ngDeltaCounterexample_of (by decide +kernel)",
            ])  # fmt: skip
            theorems.append((name, source, f"The request of {obligation}, checked by the kernel"))
        return theorems

    try:
        run, reason = product_cert.cert_kernel_answer(
            problem.cert_request(), nginx_changes._request_to_lean, timeout_s, keep_lean,  # type: ignore[attr-defined]
            counterexamples,
        )
    except KernelTimeout as exc:
        return _unsupported_report(problem, KERNEL, str(exc), (time.perf_counter() - started) * 1000.0), ""
    if run is None:
        return None, reason
    answer = run.answer
    if answer["status"] == "unsupported":
        return _unsupported_report(problem, KERNEL, answer["reason"], run.elapsed_ms), ""
    *safety, effect, regression = answer["obligations"]
    report = _report(problem, {"status": answer["status"],
                               "obligations": {"safety": safety, "effectiveness": effect, "non_regression": regression}})
    report.elapsed_ms = run.elapsed_ms
    with_kernel_run(report, run, names)
    # The hint comes from the compiled checker here, not from the interpreter
    report.note = report.note.replace("checker run by the interpreter of Lean", "compiled checker")
    return report, ""


# --- A request answered by the kernel ---------------------------------------------------------


def lean_string(text: str) -> str:
    """A Lean string literal of `text`."""
    out = []
    for char in text:
        if char in '"\\':
            out.append("\\" + char)
        elif char == "\n":
            out.append("\\n")
        elif char == "\t":
            out.append("\\t")
        elif ord(char) < 0x20 or ord(char) == 0x7F:
            out.append(f"\\x{ord(char):02x}")
        else:
            out.append(char)
    return '"' + "".join(out) + '"'


def lean_json(value: Any) -> str:
    """A `Lean.Json` term of a JSON value: the value that `Json.parse` gives of its text."""
    if value is None:
        return "Json.null"
    if isinstance(value, bool):
        return f"Json.bool {str(value).lower()}"
    if isinstance(value, int):
        return f"Json.num ⟨{value}, 0⟩" if value >= 0 else f"Json.num ⟨({value}), 0⟩"
    if isinstance(value, str):
        return f"Json.str {lean_string(value)}"
    if isinstance(value, list):
        return f"Json.arr #[{', '.join(map(lean_json, value))}]"
    if isinstance(value, dict):
        return "Json.mkObj [" + ", ".join(f"({lean_string(k)}, {lean_json(v)})" for k, v in value.items()) + "]"
    raise SymbolicEngineError(f"internal error: no Lean term for the JSON value {value!r}")


# The fields of an obligation whose booleans the kernel proves, as `KernelRun.obligationVerdicts`
_VERDICT_FIELDS = (("holds",), ("empty",), ("replacement",), ("baseline", "holds"), ("safety", "holds"))


def _verdicts(answer: Answer) -> list[list[bool | None]]:
    """The booleans of each obligation of an answer, as `KernelRun.verdicts` reads them."""
    out = []
    for entry in answer.get("obligations", []):
        row: list[bool | None] = []
        for path in _VERDICT_FIELDS:
            value: Any = entry
            for key in path:
                value = value.get(key) if isinstance(value, dict) else None
            row.append(value if isinstance(value, bool) else None)
        out.append(row)
    return out


def _lean_verdicts(verdicts: list[list[bool | None]]) -> str:
    def item(value: bool | None) -> str:
        return "none" if value is None else f"some {str(value).lower()}"

    return "[" + ", ".join("[" + ", ".join(map(item, row)) + "]" for row in verdicts) + "]"


class KernelTimeout(Exception):
    """Lean did not finish in the time or in the memory given."""


# The memory that Lean may use to evaluate a checker in the kernel, in MB: a hard limit
# (`runner.capped_lean_command`); past it Lean is stopped, and the answer is `unsupported`
KERNEL_MEMORY_MB = 8192


def interpreted_answer(request: dict[str, Any], timeout_s: float | None = None) -> Answer:
    """
    The answer of the checker run by the interpreter of the Lean elaborator (`#eval` of `Cli.run`), not
    by the compiled program: an untrusted hint, whose verdicts the kernel then checks (`kernel_answer`).
    Raises `KernelTimeout` if Lean does not answer in time.
    """
    timeout_s = _resolve_timeout(timeout_s)
    with tempfile.TemporaryDirectory(prefix="diffprove_") as name:
        request_file, lean_file = Path(name) / "request.json", Path(name) / "hint.lean"
        request_file.write_text(request_line(request), encoding="utf-8")
        lean_file.write_text("\n".join([
            "import DiffProve.Cli",
            "open Lean DiffProve.Cli",
            "#eval show IO Unit from do",
            f"  let text ← IO.FS.readFile {lean_string(str(request_file))}",
            "  match Json.parse text with",
            "  | .error e => IO.println s!\"ANSWER-ERROR {e}\"",
            "  | .ok j => match run j with",
            "    | .ok entries => IO.println s!\"ANSWER {(Json.mkObj entries).compress}\"",
            "    | .error e => IO.println s!\"ANSWER-ERROR {e}\"",
            "",
        ]), encoding="utf-8")  # fmt: skip
        try:
            code, output = _run_lean(lean_file, find_lean_core_dir(), timeout_s, KERNEL_MEMORY_MB)
        except (LeanStoppedByMemory, MemoryCapUnavailable) as exc:
            raise KernelTimeout(f"the interpreter of Lean gave no answer: {exc}") from exc
    if code is None:
        raise KernelTimeout(f"the interpreter of Lean gave no answer in {timeout_s:g} s")
    for line in output.splitlines():
        try:
            text = str(json.loads(line).get("data", ""))
        except (ValueError, AttributeError):
            text = line
        for row in text.splitlines():
            if row.startswith("ANSWER "):
                return json.loads(row[len("ANSWER "):])
            if row.startswith("ANSWER-ERROR "):
                raise SymbolicEngineError(f"the checker cannot read the request: {row[len('ANSWER-ERROR '):]}")
    raise SymbolicEngineError(f"the interpreter of Lean gave no answer: {' '.join(output.split())[:300]}")


@dataclass
class KernelAnswer:
    """An answer of the checker whose status and verdicts the kernel proved (`kernel_answer`)."""

    answer: Answer
    elapsed_ms: float
    axioms: dict[str, list[str]]
    lean_file: Path | None
    checked: dict[str, bool]        # each extra theorem: whether the kernel proved it


def kernel_answer(
    domain: str,
    request: dict[str, Any],
    timeout_s: float | None = None,
    keep_lean: Path | None = None,
    extra: Callable[[Answer], list[tuple[str, str, str]]] | None = None,
) -> KernelAnswer:
    """
    The answer of the checker to `request`, decided by the Lean kernel: the interpreter of Lean gives
    an untrusted hint (`interpreted_answer`), and a generated file states its status and the
    verdicts of its obligations (`KernelRun.kernelAnswer`), proved by `decide +kernel`, then the
    meaning of the status (`run_sound_of`, `run_refutes_of`). The compiled checker is never run. An
    `unsupported` hint is returned as it is: it is no verdict. `extra` gives, for the hint, more
    theorems of the file (name, Lean text, description), each reported in `checked`.
    Raises `KernelTimeout`, and `SymbolicEngineError` if the kernel does not confirm the hint.
    """
    started = time.perf_counter()
    hint = interpreted_answer(request, timeout_s)
    if hint.get("status") == "unsupported":
        return KernelAnswer(hint, (time.perf_counter() - started) * 1000.0, {}, None, {})
    status, verdicts = hint["status"], _verdicts(hint)
    meaning = (
        ("request_certified", "Holds req", "run_sound_of checker_answer")
        if status == "certified"
        else ("request_refuted", "¬ Holds req", "run_refutes_of checker_answer")
    )
    theorems = extra(hint) if extra else []
    lines = [
        "import DiffProve.KernelRun",
        "open Lean DiffProve DiffProve.Network DiffProve.Http DiffProve.Cli",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        "",
        f"-- Auto-generated by lean-diff-proof (Engine: {KERNEL}, checker: `Cli.run` evaluated by the kernel)",
        "-- The request, as `diffprove-check` reads it",
        f"noncomputable def req : Json := {lean_json(json.loads(request_line(request)))}",
        "",
        "-- The status of the answer and the verdicts of its obligations (`KernelRun.kernelAnswer`)",
        "theorem checker_answer :",
        f"    kernelAnswer req = some (some {lean_string(status)}, {_lean_verdicts(verdicts)}) := by",
        "  decide +kernel",
        "",
        "-- What the status means for the decoded request (`CliSpec.run_sound`, `CliSpec.run_refutes`)",
        f"theorem {meaning[0]} : {meaning[1]} := {meaning[2]}",
        "",
    ]
    for _, source, _ in theorems:
        lines += [source, ""]
    obligations = [
        ("checker_answer", "Kernel", "The status and the verdicts of the answer"),
        (meaning[0], "Kernel", "The meaning of the status"),
        *((name, "Counterexample", description) for name, _, description in theorems),
    ]
    proved = run_lean_verification(
        domain, "\n".join(lines), obligations, keep_lean, timeout_s, memory_mb=KERNEL_MEMORY_MB
    )
    elapsed_ms = (time.perf_counter() - started) * 1000.0
    answer_ok, meaning_ok, *others = proved.obligations
    if not (answer_ok.passed and meaning_ok.passed):
        detail = answer_ok.error_detail or meaning_ok.error_detail
        # `decide` evaluated the claim to `false`: the interpreter and the kernel disagree
        if re.search(r"proved that the proposition.*is false", detail, re.DOTALL):
            raise SymbolicEngineError(
                "internal error: the kernel does not confirm the answer of the checker run by the interpreter: "
                + " ".join(detail.split())[:300]
            )
        # Stopped by the hard memory limit, or no such limit here: no verdict, with the reason
        if detail.startswith(("memory: ", "no hard limit")):
            raise KernelTimeout(f"the kernel did not evaluate the checker: {detail}")
        # Out of time, or out of memory: `decide` then says that the evaluation got stuck
        if detail == "timeout" or re.search(r"failed to reduce|memory|deep recursion|maximum recursion", detail):
            raise KernelTimeout(
                f"the kernel did not evaluate the checker within {_resolve_timeout(timeout_s):g} s and "
                f"{KERNEL_MEMORY_MB} MB"
            )
        raise SymbolicEngineError(f"internal error: the generated Lean file is rejected: {' '.join(detail.split())[:300]}")
    checked = {result.name: result.passed for result in others}
    return KernelAnswer(hint, elapsed_ms, proved.axioms, proved.lean_file, checked)


KERNEL_CHECKED = "checked by the Lean kernel"


def with_kernel_run(report: SymbolicReport, run: KernelAnswer, names: dict[str, str]) -> SymbolicReport:
    """
    A report built from an answer of `kernel_answer`: its axioms and Lean file, and for each
    counterexample, whether the kernel checked it (`names` maps each theorem to its obligation).
    """
    report.engine, report.decider = KERNEL, CHECKER
    report.axioms, report.lean_file = run.axioms, run.lean_file
    by_name = {result.name: result for result in report.obligations}
    for theorem, proved in run.checked.items():
        result = by_name.get(names.get(theorem, ""))
        if result is not None and result.counterexample and proved:
            result.counterexample += f" ({KERNEL_CHECKED}: {theorem})"
    unchecked = [
        result.name for result in report.obligations
        if result.counterexample and not result.passed and KERNEL_CHECKED not in result.counterexample
    ]  # fmt: skip
    if unchecked:
        report.note = (
            "the kernel decided the verdict; the counterexamples of " + ", ".join(unchecked) + " come from the "
            "checker run by the interpreter of Lean, evaluated again by the reference evaluator, and the kernel "
            "did not check them"
        )
    return report


def _with_engine(report: VerificationReport, engine: str, note: str, decider: str = CHECKER) -> SymbolicReport:
    values = {f.name: getattr(report, f.name) for f in fields(VerificationReport)}
    return SymbolicReport(**values, engine=engine, decider=decider, note=note)


def from_proofs(report: VerificationReport) -> SymbolicReport:
    """The report of generated proofs, as a verdict of the kernel engine."""
    return _with_engine(report, KERNEL, "", PROOFS)


def firewall_proofs_with_state(
    problem: FirewallProblem,
    lean_source: str,
    obligations: list[tuple[str, str, str]],
    keep_lean: Path | None = None,
    timeout_s: float | None = None,
) -> SymbolicReport:
    """
    The generated proofs of a firewall evolution, which compare decisions. When a rule can change the
    persistent state, the claim of the non-regression on that state is proved in a second file by the
    stateful checker evaluated by the kernel (kept next to `keep_lean`, with the suffix `.state.lean`),
    and joins the obligation `firewall_non_regression`, as in the compiled checker: no certificate is
    given on the decisions alone. Outside the fragment of the stateful checker the report is `unsupported`.
    """
    proved = run_lean_verification(problem.domain, lean_source, obligations, keep_lean, timeout_s)
    if not problem.changes_state():
        return from_proofs(proved)
    claim, extra = problem.state_claim()
    kept_file = keep_lean.with_suffix(".state.lean") if keep_lean else None
    state = run_lean_verification(problem.domain, claim, extra, kept_file, timeout_s)
    proved.elapsed_ms += state.elapsed_ms
    for theorem, axioms in state.axioms.items():
        proved.axioms[f"StateClaim.{theorem}"] = axioms
    v1_fragment, v2_fragment, kept = state.obligations
    outside = [o.error_detail for o in (v1_fragment, v2_fragment) if not o.passed]
    if outside:
        reason = (
            "a rule changes the persistent state, and the kernel does not prove that V1 and V2 are in the fragment "
            "of the stateful checker (isStatefulChains), which decides the claim on that state; the decisions "
            "alone give no certificate"
        )
        return _unsupported_report(problem, KERNEL, reason, proved.elapsed_ms)
    report = from_proofs(proved)
    if kept_file:
        report.note = f"the claim on the persistent state is proved in {kept_file}"
    regression = next(o for o in report.obligations if o.name == f"{problem.prefix}_non_regression")
    regression.description = problem.unchanged
    if not kept.passed:
        regression.passed, report.passed = False, False
        regression.error_detail = regression.error_detail or (
            "the stateful checker, evaluated by the kernel, finds a packet that changes the persistent state where "
            "the intent keeps it; the kernel gives no example"
        )
    report.passed = report.passed and kept.passed
    return report


def after_fallback(report: SymbolicReport, reason: str) -> SymbolicReport:
    """A report of the kernel engine, used because the compiled checker gives no verdict."""
    report.note = "; ".join(filter(None, [f"the compiled checker gives no verdict ({reason}), so the kernel engine was used", report.note]))
    return report


def engine_text(report: SymbolicReport) -> str:
    """One line on what decided a verdict and on what the verdict relies on."""
    if report.engine == COMPILED:
        text = (
            "compiled (decided by the verified checker, compiled; relies on its theorems, on the Lean compiler "
            "and on the decoding of the request)"
        )
    elif report.decider == PROOFS:
        text = "kernel (decided by generated proofs, checked by the Lean kernel; relies on the Lean kernel)"
    else:
        text = "kernel (decided by the verified checker, evaluated by the Lean kernel; relies on the Lean kernel)"
    return text + (f"; {report.note}" if report.note else "")


def format_symbolic_report(report: SymbolicReport) -> str:
    """`format_report`, without its mentions of the kernel and of axioms when no kernel was involved."""
    first, *lines = format_report(report).split("\n")
    if report.unsupported:
        first = first.replace("FAILED (verification rejected)", f"NOT VERIFIED (unsupported by the {report.engine} engine)")
    elif report.engine == COMPILED:
        first = first.replace("PROVED (Lean 4 kernel certified)", "CERTIFIED (verified checker, compiled)")
        lines = [line for line in lines if not line.startswith("  Axioms used: ")]
    return "\n".join([first, *lines, f"  Engine: {engine_text(report)}"])

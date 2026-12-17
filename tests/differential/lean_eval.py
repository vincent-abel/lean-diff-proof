"""Evaluation of nginx requests by the Python mirror and, in batch, by the Lean model."""

from __future__ import annotations

import ipaddress
import tempfile
from collections.abc import Iterable, Sequence
from pathlib import Path

from lean_diff_proof import runner
from lean_diff_proof.frontends import nginx
from lean_diff_proof.frontends.nginx import Outcome, Request

from .nginx_gen import GeneratedRequest

CLIENT = int(ipaddress.IPv4Address("127.0.0.1"))
_METHODS = ("GET", "POST", "PUT", "DELETE", "HEAD", "OPTIONS", "PATCH")

_SHOW = """
def showCause : Cause → String
  | .rewrite => "rewrite"
  | .tryFiles => "try_files"
  | .index => "index"
  | .error code => toString code

def showRest (ctx : Nat) (via : List Hop) : String :=
  s!" | {ctx} | " ++ ", ".intercalate (via.map fun hop => s!"{hop.ctx}:{showCause hop.cause}")

def showOutcome : HttpOutcome → String
  | .proxyPass upstream ctx via => s!"proxy_pass({upstream})" ++ showRest ctx via
  | .status code ctx via => s!"HTTP {code}" ++ showRest ctx via
  | .file path ctx via => s!"file({path})" ++ showRest ctx via
  | .unmodeled ctx via => "unmodeled" ++ showRest ctx via

/-- Repeated slashes count as one in the file system, as in `PathSet`. -/
def collapse (path : String) : String :=
  String.ofList (path.toList.foldr (fun c rest => if c == '/' && rest.head? == some '/' then rest else c :: rest) [])
"""


def model_request(
    request: GeneratedRequest, files: frozenset[str], directories: frozenset[str]
) -> Request:
    """The request and its environment, as the model sees them."""
    return Request(
        request.path, request.size, request.credentials == "valid", request.content_length, request.method,
        CLIENT, files, directories, request.target,
    )


def show_outcome(outcome: Outcome, ids: nginx._IdTable) -> str:
    """The complete outcome, in the format of `showOutcome`."""
    via = ", ".join(f"{ids.context(context)}:{cause}" for context, cause in outcome.via)
    return f"{outcome.text} | {ids.context(outcome.context)} | {via}".rstrip()


def new_ids(ir: nginx.NginxIR) -> nginx._IdTable:
    """An id table with the texts of the configuration, numbered in file order."""
    ids = nginx._IdTable()
    for server in ir.servers:
        nginx._emit_loc_list("locs", server.routes, ids)
    return ids


def lean_source(ir: nginx.NginxIR, requests: Sequence[tuple[Request, int]]) -> str:
    """A file that prints one line per request. Each request comes with the number of its server."""

    def strings(values: Iterable[str]) -> str:
        return f"([{', '.join(map(nginx._lean_bytes, sorted(values)))}] : List String)"

    ids = new_ids(ir)
    names = [f"locs{number}" for number in range(len(ir.servers))]
    first = requests[0][0]
    if any((request.files, request.directories) != (first.files, first.directories) for request, _ in requests):
        raise ValueError("All the requests of a batch share the same files")
    rows = []
    for request, server in requests:
        method = f".{request.method}" if request.method in _METHODS else f"(.other {nginx._lean_str(request.method)})"
        flags = " ".join(str(flag).lower() for flag in (request.has_auth, request.has_content_length))
        # As bytes: a decoded path may contain control characters.
        path = nginx._lean_bytes(nginx._to_bytes(request.path))
        uri = nginx._lean_bytes(nginx._to_bytes(request.path if request.request_uri is None else request.request_uri))
        rows.append(
            f"@HttpRequest.mk {path} {method} {request.body_size} {flags}\n"
            f"    (@RequestEnv.mk (fun _ => false) {server} (world {request.address} {uri}))"
        )
    return "\n".join([
        "import DiffProve.Http",
        "open DiffProve DiffProve.Http",
        _SHOW,
        f"def files := {strings(first.files or ())}",
        f"def directories := {strings(first.directories or ())}",
        "def world (address : Nat) (uri : String) : World :=",
        "  ⟨address, fun p => files.contains (collapse p), fun p => directories.contains (collapse p), uri, fun _ _ => false⟩",
        *(nginx._emit_loc_list(name, server.routes, ids) for name, server in zip(names, ir.servers, strict=True)),
        f"def servers : List (List LocationBlock) := [{', '.join(names)}]",
        "def requests : List HttpRequest := [\n  " + ",\n  ".join(rows) + "]",
        '#eval IO.println ("\\n".intercalate (requests.map fun req => showOutcome (evalServers servers req)))',
        "",
    ])


def evaluate_in_lean(ir: nginx.NginxIR, requests: Sequence[tuple[Request, int]]) -> list[str]:
    """Outcomes of the requests in the Lean model, in the format of `show_outcome`."""
    with tempfile.TemporaryDirectory(prefix="diffprove-lean-") as directory:
        path = Path(directory) / "Outcomes.lean"
        path.write_text(lean_source(ir, requests), encoding="utf-8")
        code, output = runner._run_lean(path, runner.find_lean_core_dir(), runner._resolve_timeout(None))
    messages, rendered = runner._parse_messages(output)
    lines = [line.rstrip() for message in messages if message.severity == "information" for line in message.text.split("\n")]
    if code != 0 or len(lines) != len(requests):
        raise RuntimeError(f"Lean gave no outcome (exit code {code}):\n{rendered}")
    return lines

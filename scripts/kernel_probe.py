#!/usr/bin/env python3
"""
What the Lean kernel would pay for a certificate checker of Nginx intents: the measurements that decide
whether the redesign of the certificate (task G3) can decide the targets of the kernel engine within
60 s and 4 GB.

    python3 scripts/kernel_probe.py                      # the static shares and the product sizes
    python3 scripts/kernel_probe.py --kernel             # also the kernel probes (minutes)
    python3 scripts/kernel_probe.py --history 30 --json

The targets are those of `scripts/kernel_budget.py`: `examples/nginx`, every Nginx intent with `changes`
of `tests/test_infer_nginx.py`, and pairs of class (c) of the real histories when their snapshots are in
the cache. For each target the script reports:

  - whether every location of V1 and V2 is direct (`Http.LocationBlock.isDirect`: no `root`,
    `try_files`, `error_page` or rewrite program, or opaque), and which directives make the others
    not direct;
  - whether every pattern location compiles (`DFA.ofRegex`, run by the interpreter of Lean), and the
    uninterpreted patterns (`.regex i`, an oracle the certificate cannot read);
  - the reachable product of the raw matchers of the locations (`DFA.exactPath`, `DFA.prefixPath`,
    the automaton of each pattern, `Cli.normalizedPath` and the prefix `/`), one component per distinct
    matcher of V1 and V2, over the merged partition: its states, its classes, and the work of a check
    (entries of the table times components).

With `--kernel`, the kernel itself is measured (`decide +kernel`, each run bounded by `--timeout` and
`--memory`; the bound is a hard one, `runner.capped_lean_command`, since `lean -M` alone does not stop
the kernel in every case):

  - `decode j` on the smallest and the largest target: whether the request decodes to an intent
    (`shallow`), and every location forced (`deep`, a decidable equality of the decoded lists);
  - `DFA.ofRegex` on every distinct pattern of the largest target, its tables forced;
  - the check of the product of the largest fixture and of the smallest and largest history targets,
    with its rows packed in one `Nat` each (nested list literals of thousands of rows cannot even be
    elaborated): successors looked up in the list of states (`list`) or in a binary tree (`tree`).

Every number is untrusted: nothing here is a proof. `docs/diffprove-check.md` gives the measurements.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "tests"))
sys.path.insert(0, str(ROOT / "scripts"))

from lean_diff_proof import product_cert as pc  # noqa: E402

DEFAULT_TIMEOUT_S = 120.0
DEFAULT_MEMORY_MB = 4096
NOT_DIRECT = ("program", "try_files", "root", "error_pages")


# --- The targets and their requests ---------------------------------------------------------------


def request_of(v1: Path, v2: Path, intent: Path) -> dict[str, Any]:
    """The request `nginx_intent` of a target, as the kernel engine gives it to the checker."""
    from lean_diff_proof import nginx_changes, symbolic

    problem = symbolic.load("nginx", v1, v2, intent)
    if isinstance(problem, nginx_changes.ChangesProblem):
        return problem.request()
    return {"kind": "nginx_intent", "old": problem.models["old"], "new": problem.models["new"],  # type: ignore[attr-defined]
            "intent": problem.intent}  # type: ignore[attr-defined]


def is_direct(loc: dict[str, Any]) -> bool:
    """`Http.LocationBlock.isDirect` on a location of the request."""
    return bool(loc.get("opaque")) or not any(loc.get(key) for key in NOT_DIRECT)


def static_row(name: str, request: dict[str, Any]) -> dict[str, Any]:
    """What the request tells without Lean: the locations that are not direct, the patterns."""
    locs = [loc for version in ("old", "new") for server in request[version] for loc in server]
    why: dict[str, int] = {}
    for loc in locs:
        if not is_direct(loc):
            for key in NOT_DIRECT:
                if loc.get(key):
                    why[key] = why.get(key, 0) + 1
    return {
        "name": name,
        "intent": "delta" if "delta" in request["intent"] else "changes",
        "bytes": len(json.dumps(request)),
        "locations": len(locs),
        "all_direct": not why,
        "not_direct": why,
        "oracles": sum(1 for loc in locs if loc["kind"][0] == "regex"),
    }


def group_of(name: str) -> str:
    return "examples" if name.startswith("examples") else "history" if name.startswith("history") else "fixtures"


# --- Lean runs ------------------------------------------------------------------------------------


def lean_core() -> Path:
    from lean_diff_proof.runner import find_lean_core_dir

    return find_lean_core_dir()


def run_lean(path: Path, timeout_s: float, memory_mb: int | None) -> dict[str, Any]:
    """Lean on one file, with its time and peak memory (`/usr/bin/time`), bounded in time and, by a
    hard limit (`runner.capped_lean_command`), in memory."""
    from lean_diff_proof.runner import capped_lean_command, lean_env, stopped_by_cap

    env = lean_env()
    command = capped_lean_command([str(path)], memory_mb)
    if shutil.which("/usr/bin/time"):
        command = ["/usr/bin/time", "-f", "PROBE %e %M", *command]
    started = time.perf_counter()
    # `lake` starts `lean` as a child: a timeout kills the whole group, as `runner._run_lean` does
    proc = subprocess.Popen(command, cwd=str(lean_core()), env=env, stdout=subprocess.PIPE,  # noqa: S603
                            stderr=subprocess.PIPE, text=True, start_new_session=True)
    try:
        stdout, stderr = proc.communicate(timeout=timeout_s)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        proc.communicate()
        return {"ok": False, "seconds": round(time.perf_counter() - started, 1), "why": f"over {timeout_s:g} s"}
    seconds, peak = round(time.perf_counter() - started, 1), None
    for line in stderr.splitlines():
        if line.startswith("PROBE "):
            seconds, peak = float(line.split()[1]), round(int(line.split()[2]) / 1024)
    output = stdout + stderr
    ok = proc.returncode == 0 and "error" not in stdout
    why = "" if ok else ("memory" if "memory" in output or peak is None or stopped_by_cap(proc.returncode, output)
                         else " ".join(output.split())[-200:])
    return {"ok": ok, "seconds": seconds, "peak_mb": peak, "why": why, "stdout": stdout}


EXTRACT = """\
import DiffProve.Cli
open Lean DiffProve DiffProve.Http DiffProve.Cli

def probeMatcher (l : LocationBlock) : Option (String × Option DFA) :=
  match l.kind with
  | .exact => some (s!"exact {l.pathPrefix}", some (DFA.exactPath l.pathPrefix))
  | .plain | .noRegex => some (s!"prefix {l.pathPrefix}", some (DFA.prefixPath l.pathPrefix))
  | .pattern r nocase => some (s!"pattern {nocase} {repr r}", DFA.ofRegex nocase r)
  | _ => none

def probeDump (file label : String) (d : DFA) : IO Unit := do
  let label := (label.replace "|" "_").replace "\\n" " "
  IO.println s!"EXTRACT|{file}|0|{label}|{d.partition.bounds.map Char.toNat}|{d.numStates}|{d.start}|\\
{d.accept.toList.map (fun b => if b then 1 else 0)}|{d.trans.toList.map (·.toList)}"

#eval show IO Unit from do
  for file in (← IO.FS.lines {listing}) do
    match Json.parse (← IO.FS.readFile file) with
    | .error e => IO.println s!"FAILED|{file}|{e}"
    | .ok j =>
      match decode j with
      | .ok (.nginxIntent old new _) =>
        let mut seen : List String := []
        for l in (old ++ new).flatten do
          match probeMatcher l with
          | some (label, some d) =>
            if !seen.contains label then
              seen := label :: seen
              probeDump file label d
          | some (label, none) => IO.println s!"NOTCOMPILED|{file}|{label}"
          | none => pure ()
        probeDump file "normalizedPath" normalizedPath
        probeDump file "prefix /" (DFA.prefixPath "/")
      | _ => IO.println s!"FAILED|{file}|not an Nginx intent"
"""


def extract(files: list[Path], work: Path) -> dict[str, dict[str, Any]]:
    """The raw matchers of every request, by the interpreter of Lean (untrusted)."""
    listing = work / "requests.txt"
    listing.write_text("".join(f"{path}\n" for path in files), encoding="utf-8")
    script = work / "extract.lean"
    script.write_text(EXTRACT.replace("{listing}", json.dumps(str(listing))), encoding="utf-8")
    done = run_lean(script, 3600.0, None)
    found: dict[str, dict[str, Any]] = {str(path): {"matchers": [], "not_compiled": [], "failed": ""} for path in files}
    for line in done.get("stdout", "").splitlines():
        kind, _, rest = line.partition("|")
        file = rest.split("|", 1)[0]
        if kind == "EXTRACT":
            found[file]["matchers"] += pc.parse_extraction(line)
        elif kind == "NOTCOMPILED":
            found[file]["not_compiled"].append(rest.split("|", 1)[1])
        elif kind == "FAILED":
            found[file]["failed"] = rest.split("|", 1)[1]
    return found


def product(matchers: list[tuple[str, pc.DfaTables]]) -> tuple[list[pc.DfaTables], list[list[int]], list[list[int]]]:
    """The components over the merged partition, and their reachable product."""
    ds = [tables for _, tables in matchers]
    merged = pc.merge_bounds([d.bounds for d in ds])
    components = [pc.retabulate(d, merged) for d in ds]
    states, trans = pc.product_bfs(components)
    return components, states, trans


# --- Kernel probes ------------------------------------------------------------------------------


def decode_files(request: dict[str, Any], stem: Path) -> dict[str, Path]:
    from lean_diff_proof import symbolic

    head = "\n".join([
        "import DiffProve.KernelRun",
        "open Lean DiffProve DiffProve.Http DiffProve.Cli",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        f"noncomputable def req : Json := {symbolic.lean_json(request)}",
        "",
    ])  # fmt: skip
    bodies = {
        "base": "",
        "shallow": "theorem shallow : (match decode req with | .ok (.nginxIntent _ _ _) => true | _ => false) = true := by\n"
                   "  decide +kernel\n",
        "deep": "noncomputable def probeLocs : List (List LocationBlock) :=\n"
                "  match decode req with\n"
                "  | .ok (.nginxIntent o n _) => o ++ n\n"
                "  | _ => []\n"
                "theorem deep : decide (probeLocs = probeLocs) = true := by\n  decide +kernel\n",
    }
    out = {}
    for key, body in bodies.items():
        out[key] = stem.with_name(f"{stem.name}_decode_{key}.lean")
        out[key].write_text(head + body, encoding="utf-8")
    return out


def regex_term(j: list[Any]) -> str:
    """A `Regex` term of the JSON form of a pattern (`Cli.regex`)."""
    from lean_diff_proof.symbolic import lean_string

    tag, *args = j
    if tag in ("empty", "bol", "eol"):
        return f"Regex.{tag}"
    if tag == "lit":
        return f"(Regex.lit {lean_string(args[0])})"
    if tag == "cls":
        return f"(Regex.cls {str(args[0]).lower()} [{', '.join(f'({a}, {b})' for a, b in args[1])}])"
    if tag in ("seq", "alt"):
        return f"(Regex.{tag} {regex_term(args[0])} {regex_term(args[1])})"
    if tag == "rep":
        bound = "none" if args[2] is None else f"(some {args[2]})"
        return f"(Regex.rep {regex_term(args[0])} {args[1]} {bound} {str(args[3]).lower()})"
    if tag == "group":
        return f"(Regex.group {args[0]} {regex_term(args[1])})"
    raise ValueError(f"unknown pattern node {tag}")


REGEX_HEAD = """\
import DiffProve.RegexDFA
open DiffProve
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- Every table of the automaton, forced: the kernel cannot stop at the states a word visits. -/
def probeForce (o : Option DFA) : Nat := match o with
  | none => 0
  | some d => d.numStates + d.partition.bounds.length + (d.accept.toList.filter id).length +
      (d.trans.toList.map (fun row => row.toList.foldl (· + ·) 0)).foldl (· + ·) 0
"""


def regex_probes(request: dict[str, Any], stem: Path, timeout_s: float, memory_mb: int) -> list[dict[str, Any]]:
    """`DFA.ofRegex` on each distinct pattern, in the kernel; the expected value from the interpreter."""
    patterns: list[list[Any]] = []
    for version in ("old", "new"):
        for server in request[version]:
            for loc in server:
                if loc["kind"][0] == "pattern" and loc["kind"] not in patterns:
                    patterns.append(loc["kind"])
    rows = []
    for index, (_, pattern, nocase) in enumerate(patterns):
        term = f"(DFA.ofRegex {str(nocase).lower()} {regex_term(pattern)})"
        hint = stem.with_name(f"{stem.name}_regex{index}_hint.lean")
        hint.write_text(REGEX_HEAD + f"#eval IO.println s!\"VALUE {{probeForce {term}}}\"\n", encoding="utf-8")
        value = next((line.split()[1] for line in run_lean(hint, 600.0, None).get("stdout", "").splitlines()
                      if line.startswith("VALUE ")), None)
        if value is None:
            rows.append({"pattern": index, "ok": False, "why": "no value from the interpreter"})
            continue
        probe = stem.with_name(f"{stem.name}_regex{index}.lean")
        probe.write_text(REGEX_HEAD + f"theorem probe : probeForce {term} = {value} := by\n  decide +kernel\n",
                         encoding="utf-8")
        result = run_lean(probe, timeout_s, memory_mb)
        result.pop("stdout", None)
        rows.append({"pattern": index, "tables": int(value), **result})
    return rows


PACKED_CHECK = """\
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Probe
inductive NTree where
  | leaf
  | node (x : Nat) (l r : NTree)
def evens {α : Type} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t
def odds {α : Type} : List α → List α
  | [] => []
  | _ :: t => evens t
def NTree.ofListF : Nat → List Nat → NTree
  | 0, _ => .leaf
  | _, [] => .leaf
  | f + 1, x :: xs => .node x (ofListF f (evens xs)) (ofListF f (odds xs))
def NTree.get : NTree → Nat → Nat
  | .leaf, _ => 0
  | .node x l r, i => if i == 0 then x else if i % 2 == 1 then l.get ((i - 1) / 2) else r.get ((i - 2) / 2)
/-- The row of every component at its state in the packed tuple `t`. -/
def rowsOf (ws : Nat) : List (List Nat) → Nat → List Nat
  | [], _ => []
  | rows :: cs, t => rows.getD (t % 2 ^ ws) 0 :: rowsOf ws cs (t >>> ws)
/-- The packed tuple of the lowest entries of the rows. -/
def succTuple (ws : Nat) (rows : List Nat) : Nat := rows.foldr (fun r acc => (acc <<< ws) + r % 2 ^ ws) 0
def rowOk (ws wt : Nat) (get : Nat → Nat) : Nat → List Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, rows, r => get (r % 2 ^ wt) == succTuple ws rows && rowOk ws wt get n (rows.map (· >>> ws)) (r >>> wt)
def transOk (ws wt k : Nat) (comps : List (List Nat)) (get : Nat → Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | t :: ts, r :: rs => rowOk ws wt get k (rowsOf ws comps t) r && transOk ws wt k comps get ts rs
  | _, _ => false
end Probe
"""


def pack(values: list[int], width: int) -> int:
    """The values as the digits of one `Nat`, `width` bits each, the first one lowest."""
    out = 0
    for index, value in enumerate(values):
        if value >> width:
            raise ValueError("a value does not fit its width")
        out |= value << (width * index)
    return out


def product_probes(components: list[pc.DfaTables], states: list[list[int]], trans: list[list[int]],
                   stem: Path, timeout_s: float, memory_mb: int) -> dict[str, Any]:
    """The check of the product in the kernel, rows packed in one `Nat` each."""
    classes = len(trans[0])
    ws = max(max(d.num_states for d in components) - 1, 1).bit_length()
    wt = max(len(states) - 1, 1).bit_length()
    lines = [PACKED_CHECK]
    for index, d in enumerate(components):
        lines.append(f"def comp{index} : List Nat := [{', '.join(str(pack(list(row), ws)) for row in d.trans)}]")
    lines.append(f"def comps : List (List Nat) := [{', '.join(f'comp{i}' for i in range(len(components)))}]")
    lines.append(f"def sts : List Nat := [{', '.join(str(pack(t, ws)) for t in states)}]")
    lines.append(f"def trs : List Nat := [{', '.join(str(pack(r, wt)) for r in trans)}]")
    base = "\n".join(lines) + "\n"
    lookups = {"list": "(fun j => sts.getD j 0)", "tree": f"(Probe.NTree.ofListF {len(states)} sts).get"}
    out: dict[str, Any] = {}
    for key, get in [("base", None), *lookups.items()]:
        path = stem.with_name(f"{stem.name}_product_{key}.lean")
        body = base if get is None else base + (
            f"theorem probe : Probe.transOk {ws} {wt} {classes} comps {get} sts trs = true := by\n  decide +kernel\n")
        path.write_text(body, encoding="utf-8")
        result = run_lean(path, timeout_s, memory_mb)
        result.pop("stdout", None)
        out[key] = result
    return out


# --- The run ------------------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    import kernel_budget

    parser = argparse.ArgumentParser(description=__doc__.splitlines()[1])
    parser.add_argument("--history", type=int, default=30, metavar="N", help="pairs of class (c) of the real histories")
    parser.add_argument("--kernel", action="store_true", help="also run the kernel probes")
    parser.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT_S, help="seconds per kernel probe")
    parser.add_argument("--memory", type=int, default=DEFAULT_MEMORY_MB, help="MB per kernel probe")
    parser.add_argument("--json", action="store_true", help="one JSON object per target")
    args = parser.parse_args(argv)

    with tempfile.TemporaryDirectory(prefix="kernel_probe_") as tmp:
        work = Path(tmp)
        targets = (kernel_budget.example_targets() + kernel_budget.fixture_targets(work)
                   + kernel_budget.history_targets(args.history, work))
        rows, requests, files = [], [], []
        for index, (name, v1, v2, intent) in enumerate(targets):
            request = json.loads(json.dumps(request_of(v1, v2, intent)))     # tuples as lists
            path = work / f"request{index}.json"
            path.write_text(json.dumps(request), encoding="utf-8")
            rows.append(static_row(name, request))
            requests.append(request)
            files.append(path)
        found = extract(files, work)
        for row, path in zip(rows, files):
            entry = found[str(path)]
            row["not_compiled"] = len(entry["not_compiled"])
            if entry["failed"] or not entry["matchers"]:
                row["product"] = None
                continue
            components, states, trans = product(entry["matchers"])
            row["product"] = {"components": len(components), "states": len(states), "classes": len(trans[0]),
                              "work": len(states) * len(trans[0]) * len(components)}
        if args.json:
            for row in rows:
                print(json.dumps(row))
        for group in ("examples", "fixtures", "history"):
            mine = [row for row in rows if group_of(row["name"]) == group]
            if not mine:
                continue
            compiled = [row for row in mine if not row["not_compiled"] and not row["oracles"]]
            both = [row for row in compiled if row["all_direct"]]
            why: dict[str, int] = {}
            for row in mine:
                for key in row["not_direct"]:
                    why[key] = why.get(key, 0) + 1
            products = [row["product"] for row in mine if row["product"]]
            print(f"{group}: {len(mine)} targets; all direct {sum(r['all_direct'] for r in mine)}; every pattern "
                  f"compiled {len(compiled)}; both {len(both)}; not direct because of (targets) {why}")
            if products:
                states = sorted(p["states"] for p in products)
                work_ = sorted(p["work"] for p in products)
                print(f"  product: states median {statistics.median(states):g}, at most {states[-1]}; work "
                      f"(entries x components) median {statistics.median(work_):g}, at most {work_[-1]}")
        if not args.kernel:
            return 0

        def chosen(group: str) -> list[int]:
            return [i for i, row in enumerate(rows) if group_of(row["name"]) == group and row["product"]]

        by_work = lambda indices: sorted(indices, key=lambda i: rows[i]["product"]["work"])  # noqa: E731
        by_size = sorted(range(len(rows)), key=lambda i: rows[i]["bytes"])
        for label, index in (("smallest", by_size[0]), ("largest", by_size[-1])):
            for key, path in decode_files(requests[index], work / f"t{index}").items():
                result = run_lean(path, args.timeout, args.memory)
                print(f"decode {key} on the {label} target ({rows[index]['name']}, {rows[index]['bytes']} bytes): "
                      f"{result['seconds']} s, {result.get('peak_mb')} MB {result['why']}")
        largest = by_size[-1]
        for result in regex_probes(requests[largest], work / f"t{largest}", args.timeout, args.memory):
            print(f"ofRegex pattern {result['pattern']} of {rows[largest]['name']} (tables {result.get('tables')}): "
                  f"{result.get('seconds')} s, {result.get('peak_mb')} MB {result.get('why', '')}")
        picks = [*by_work(chosen("fixtures"))[-1:], *by_work(chosen("history"))[:1], *by_work(chosen("history"))[-1:]]
        for index in dict.fromkeys(picks):
            components, states, trans = product(found[str(files[index])]["matchers"])
            results = product_probes(components, states, trans, work / f"t{index}", args.timeout, args.memory)
            print(f"product check of {rows[index]['name']} {rows[index]['product']}: " + "; ".join(
                f"{key} {r['seconds']} s {r.get('peak_mb')} MB {r['why']}" for key, r in results.items()))
    return 0


if __name__ == "__main__":
    sys.exit(main())

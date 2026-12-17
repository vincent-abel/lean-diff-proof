"""
Tests for `DiffProve.NginxCert` (the second brick of the certificate of the `kernel` engine):
the winner of the Nginx location selection read from a checked product of the location automata.

- small handmade automata sharing one character partition (as in `test_product_cert.py`): the
  winner of `SymSet.firstMatch` is what `ProductCert.firstLabelGo` reads from the product state
  where the run of the certificate ends — evaluated by the Lean kernel (`decide +kernel`), with
  `firstMatch_read` applied as a term and the retabulation of an automaton over its own partition
  (`retab_accepts`) keeping its language, its table hypotheses decided by the kernel;
- a handcrafted configuration with one exact location: `NginxCert.selectLocation_read` — the
  per-path lemma — is instantiated with the guard of the location as its own component (the
  certificate is checked by the kernel), and the winner it reads agrees with the value of
  `selectLocation` the kernel decides on concrete paths;
- the same, through the generated file of `product_cert.generated_select_file` on two
  configurations: the handcrafted one, and `examples/nginx` (`nginx_v1.conf`), whose five guards
  include the two prefix guards `prefixWinDFA` builds with a `DFA.diff`: the kernel checks the
  certificate, the bridges of the retabulated components to the guards and the lemma, and decides
  the concrete winners;
- `NginxCert.evalNginx_read`: the outcome of a configuration of direct locations read from the
  product — the winner handled by `LocationBlock.handle`, or `404` — applied as a term on the
  handcrafted exact location, and the outcomes it reads on two concrete requests decided against
  the outcomes the evaluation gives;
- `NginxCert.evalServers_read`: the outcomes of several servers read from one shared product —
  the components of every server, concatenated in order, the guards of a server its slice from its
  offset — on two servers with the same guard automaton (the diagonal certificate), applied as a
  term and the outcomes it reads decided against the evaluation on both servers and on a server
  outside the list;
- `NginxCert.cellOutcome_read`: the outcome read per product state and per dimensions —
  `cellOutcome` reads the winner of the request's server from the product state where its path
  ends and handles it with the dimensions of the request other than the path
  (`handle_dims_congr`: `LocationBlock.handle` reads nothing else of the request) — on a
  two-server configuration whose locations read the client address, the credentials, the method,
  the body size and the server: applied as a term, and the outcomes it reads decided against the
  outcomes the evaluation gives;
- the null-byte building blocks of `DiffProve.Cli`: `normalizedPath` does not accept a word with a
  null byte (decided on concrete words), so a path a client can send has none
  (`Sendable_no_null`);
- `NginxCert.ngDecides_read`: an obligation `Intent.NgDecides` is checked per cell (product state ×
  dimensions) — instantiated on the one-server configuration with a set no request of which a
  client can send is in, the cell check vacuous;
- the enumeration of the dimensions of a request other than the path into cells
  (`NginxCert.DimCell`, the cross product of the classes of each dimension): the checks of the
  emitted classes decided by the kernel, a wrong list rejected, and every `rest` in one cell
  (`crossProduct_cover` applied as a term, the membership of a concrete request decided);
- the outcome reading is constant on a cell (`NginxCert.cellOutcome_congr`): the checks of the
  enumeration (`cellConstPs`) decided on the emitted cell, a cell straddling a body limit or two
  server indices rejected, and the two dimension tuples of the cell giving the same outcome;
- the region of a change read per field (`Intent.NgHeader.regionIn`, `regionIn_eq`,
  `NgChange.regionIn_eq`): the per-field test decided on a handcrafted header — a request of it,
  and one refused by each field — the two membership equalities applied as terms, and a request
  in an exception of its own header out of the region of the change;
- the obligation assembled from the verdicts per cell (`NginxCert.ngDecides_cells`): the cover
  of the enumeration and, per cell, the disjunction of the coverage and of the unreachability
  give `Intent.NgDecides` — instantiated on the one-server configuration and a set no request is
  in, every cell taking its second disjunct;
- the rest side of the membership analysis: the per-field checks (`methodLeafEmpty`,
  `serverLeafEmpty`, `authLeafEmpty`, `bodyLeafEmpty`, `clientsLeafEmpty`, `atomSetEmpty`, the
  side patterns) decided on handcrafted headers, exceptions and cells; the region and cell facts
  (`regionIn_facts`, `cellMem_facts`) and the path bridges (`pathIn_prefix`, `pathIn_exact`)
  applied as terms; and the rest refutation `ngDecides_restEmpty` — a cell no request of the
  region can be in, instantiated on the one-server configuration;
- the path side of the membership analysis: the joint leaf product of the location certificate
  with the path automata of a leaf (`NginxCert.pathLeaf`: the certificate run, the normalisation,
  the prefix `/`, the header's paths and the exception's negated paths read at the joint state),
  the leaf-emptiness check under the closed marking (`NginxCert.pathLeafEmpty`) decided by the
  kernel on a handcrafted change — empty at the state the region's only path does not reach, not
  empty at the state it reaches — the bridges of the components, and the refutation
  `NginxCert.ngDecides_cellEmpty` instantiated: no sendable request is in the region, in the
  cell, with its path run ending at the state `0`;
- the axiom audit of the new theorems.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

from lean_diff_proof.runner import capped_lean_command
from lean_diff_proof import product_cert
from lean_diff_proof.frontends import nginx
from lean_diff_proof.runner import run_lean_verification

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_CORE = REPO_ROOT / "lean_core"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

HEADER = "import DiffProve.NginxCert\nopen DiffProve\nopen DiffProve.Http (LocationBlock selectLocation)\n"

SOURCE = HEADER + r"""
/- The automata and the certificate of `test_product_cert.py`, over the partition `['b']`. -/
def ncPartition : CharPartition := CharPartition.ofList ['b']

/-- Accepts the words whose first character is in class 1 (`≥ 'b'`). -/
def ncD1 : DFA :=
  DFA.ofTable ncPartition 2 (by decide) (fun i => i == 1)
    (fun i k => if i == 0 then (if k == 1 then 1 else 0) else 1)

/-- Accepts the words whose first character is in class 0 (`< 'b'`). -/
def ncD2 : DFA :=
  DFA.ofTable ncPartition 2 (by decide) (fun i => i == 1)
    (fun i k => if i == 0 then (if k == 0 then 1 else 0) else 0)

/-- The reachable product of `ncD1` and `ncD2`, numbered in discovery order. -/
def ncStates : List (List Nat) := [[0, 0], [0, 1], [1, 0], [1, 1]]

def ncTrans : List (List Nat) := [[1, 2], [0, 2], [3, 2], [2, 2]]

def ncGood : ProductCert := ⟨ncPartition, ncStates, ncTrans⟩

theorem nc_good_cert : ProductCert.check [ncD1, ncD2] ncGood = true := by decide +kernel

def ncLabels : List (DFA × Option String) := [(ncD1, some "L1"), (ncD2, some "L2")]

/-- The same check, over the components of the label list. -/
theorem nc_labels_cert : ProductCert.check (ncLabels.map Prod.fst) ncGood = true := nc_good_cert

/-- The run on `['a']` ends at the product state whose tuple is the runs of the components, and
    the winner is the label of the first component that accepts: `ncD2`. -/
theorem nc_winner_a :
    ProductCert.runFrom ncGood 0 ['a'] = 1 ∧ SymSet.firstMatch ncLabels none ['a'] = some "L2" :=
  by decide +kernel

/-- On `['b']`, `ncD1` accepts first. -/
theorem nc_winner_b :
    ProductCert.runFrom ncGood 0 ['b'] = 2 ∧ SymSet.firstMatch ncLabels none ['b'] = some "L1" :=
  by decide +kernel

/-- The winner read from the product state, decided by the kernel. -/
theorem nc_first_match_a :
    SymSet.firstMatch ncLabels none ['a'] =
      ProductCert.firstLabelGo ncGood (ProductCert.runFrom ncGood 0 ['a']) 0 ncLabels none :=
  by decide +kernel

theorem nc_first_match_b :
    SymSet.firstMatch ncLabels none ['b'] =
      ProductCert.firstLabelGo ncGood (ProductCert.runFrom ncGood 0 ['b']) 0 ncLabels none :=
  by decide +kernel

/-- `firstMatch_read`, applied as a term to the checked certificate. -/
example : SymSet.firstMatch ncLabels none ['b'] =
    ProductCert.firstLabelGo ncGood (ProductCert.runFrom ncGood 0 ['b']) 0 ncLabels none :=
  ProductCert.firstMatch_read nc_labels_cert ['b'] none

/-- The retabulation of `ncD1` over its own partition keeps its language: its tables as the
    producer emits them, the hypotheses decided by the kernel. -/
theorem nc_retab_accepts (w : List Char) :
    (ProductCert.retab ncPartition 2 (by decide) [false, true] [[0, 1], [1, 1]]).accepts w =
      ncD1.accepts w :=
  ProductCert.retab_accepts ncD1 ncPartition (by decide) 2 (by decide) rfl rfl
    [false, true] [[0, 1], [1, 1]]
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    w

/-! A handcrafted configuration with one exact location: the guard of the location, `exactPath
"/a"`, is its own component of the certificate (the partition is the one of the automaton), and
the product of the reachable states is `[[0], [3], [1], [2]]` (state 0 starts, the class of `'/'`
goes to state 1 of the automaton, the class of `'a'` to state 2, state 3 is the dead state). -/
def ncLocA : LocationBlock := { pathPrefix := "/a", kind := .exact }

def ncLocs : List LocationBlock := [ncLocA]

def ncPs : List (DFA × Option LocationBlock) := [(DFA.exactPath "/a", some ncLocA)]

def ncCert : ProductCert :=
  ⟨(DFA.exactPath "/a").partition, [[0], [3], [1], [2]],
    [[1, 2, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 3, 1], [1, 1, 1, 1, 1]]⟩

theorem nc_cert_checked : ProductCert.check (ncPs.map Prod.fst) ncCert = true := by
  decide +kernel

theorem nc_hguards : NginxSym.dfaGuards (NginxSym.locationGuards ncLocs) = some ncPs := by
  rfl

/-- **The per-path lemma instantiated.** The winner of `selectLocation` on any path is read from
    the product state of the path: the proof is the lemma, the kernel only checks the certificate
    (`nc_cert_checked`) — it never evaluates `selectLocation` here. -/
theorem nc_select_read (path : String) (rx : Nat → Bool) :
    selectLocation ncLocs path rx =
      ProductCert.firstLabelGo ncCert (ProductCert.runFrom ncCert 0 path.toList) 0 ncPs none :=
  NginxCert.selectLocation_read nc_cert_checked nc_hguards rfl
    (fun _j _hj _x => ⟨rfl, rfl⟩) path rx

/-- The values the lemma reads, decided by the kernel on concrete paths: `/a` selects the
    location, `/b` none. -/
theorem nc_select_a : selectLocation ncLocs "/a" (fun _ => false) = some ncLocA := by
  decide +kernel

theorem nc_select_b : selectLocation ncLocs "/b" (fun _ => false) = none := by
  decide +kernel

theorem nc_read_a :
    ProductCert.firstLabelGo ncCert (ProductCert.runFrom ncCert 0 "/a".toList) 0 ncPs none =
      some ncLocA := by decide +kernel

theorem nc_read_b :
    ProductCert.firstLabelGo ncCert (ProductCert.runFrom ncCert 0 "/b".toList) 0 ncPs none =
      none := by decide +kernel
"""

THEOREMS = [
    "nc_good_cert",
    "nc_labels_cert",
    "nc_winner_a",
    "nc_winner_b",
    "nc_first_match_a",
    "nc_first_match_b",
    "nc_retab_accepts",
    "nc_cert_checked",
    "nc_hguards",
    "nc_select_read",
    "nc_select_a",
    "nc_select_b",
    "nc_read_a",
    "nc_read_b",
]

AUDITED_THEOREMS = [
    "DiffProve.NginxCert.contains_eq_true",
    "DiffProve.NginxCert.contains_eq_false",
    "DiffProve.NginxCert.otherMethodNames_spec",
    "DiffProve.NginxCert.methodLeafEmpty_spec",
    "DiffProve.NginxCert.serverLeafEmpty_spec",
    "DiffProve.NginxCert.authLeafEmpty_spec",
    "DiffProve.NginxCert.belowAtom_contains",
    "DiffProve.NginxCert.aboveAtom_contains",
    "DiffProve.NginxCert.atomSetEmpty_spec",
    "DiffProve.NginxCert.bodyAtomsHeader_contains",
    "DiffProve.NginxCert.bodyLeafEmpty_spec",
    "DiffProve.NginxCert.sidePatterns_mem",
    "DiffProve.NginxCert.sides_exist",
    "DiffProve.NginxCert.sideAtoms_contains",
    "DiffProve.NginxCert.clientsLeafEmpty_spec",
    "DiffProve.NginxCert.pathIn_prefix",
    "DiffProve.NginxCert.pathIn_exact",
    "DiffProve.NginxCert.startsWithSlash_accepts",
    "DiffProve.NginxCert.regionIn_facts",
    "DiffProve.NginxCert.cellMem_facts",
    "DiffProve.NginxCert.ngDecides_restEmpty",
    "DiffProve.NginxCert.accsPosAny_some",
    "DiffProve.NginxCert.accsPosAll_of",
    "DiffProve.NginxCert.ngDecides_cellEmpty",
    "DiffProve.ProductCert.firstLabelGo_spec",
    "DiffProve.ProductCert.firstMatch_read",
    "DiffProve.ProductCert.firstMatch_congr",
    "DiffProve.ProductCert.retab_accepts",
    "DiffProve.NginxCert.selectLocation_read",
    "DiffProve.NginxCert.evalNginx_read",
    "DiffProve.NginxCert.selectLocation_slice_read",
    "DiffProve.NginxCert.evalNginx_slice_read",
    "DiffProve.NginxCert.evalServers_read",
    "DiffProve.NginxCert.handle_dims_congr",
    "DiffProve.NginxCert.cellOutcome_read",
    "DiffProve.NginxCert.ngDecides_read",
    "DiffProve.Cli.normalizedPath_no_null_byte",
    "DiffProve.Cli.Sendable_no_null",
]


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


def _run_lean_stdin(source: str, timeout: int = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        capped_lean_command(["--stdin"]),
        cwd=LEAN_CORE,
        env=_lean_env(),
        input=source,
        text=True,
        capture_output=True,
        timeout=timeout,
    )


def _run_measured(cmd: list[str], cwd: Path, timeout_s: float,
                  ) -> tuple[float, float, int, str]:
    """
    Runs `cmd` in a child Python process that reports its own wall time and the peak memory of
    the process it waits for (`getrusage(RUSAGE_CHILDREN)` there counts only that child).
    Returns `(elapsed_s, peak_mb, returncode, output)`.
    """
    wrapper = "\n".join([
        "import resource, subprocess, sys, time",
        f"cmd = {cmd!r}",
        f"cwd = {str(cwd)!r}",
        f"timeout = {timeout_s!r}",
        "t0 = time.perf_counter()",
        "try:",
        "    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True,"
        " timeout=timeout)",
        "    code = proc.returncode",
        "    out = proc.stdout + proc.stderr",
        "except subprocess.TimeoutExpired:",
        "    code = -1",
        "    out = 'timeout'",
        "el = time.perf_counter() - t0",
        "mem = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0",
        "sys.stderr.write('MEASURED %.2f %.0f %d\\n' % (el, mem, code))",
        "sys.stdout.write(out)",
    ])
    proc = subprocess.run([sys.executable, "-c", wrapper], capture_output=True, text=True,
                          timeout=timeout_s + 120, env=_lean_env())
    elapsed, peak, code, out = 0.0, 0.0, proc.returncode, proc.stdout
    for line in proc.stderr.splitlines():
        if line.startswith("MEASURED "):
            _, e_s, p_s, c_s = line.split()
            elapsed, peak, code = float(e_s), float(p_s), int(c_s)
    return elapsed, peak, code, out


def _run_lean_file(source: str, name: str, timeout_s: float, memory_mb: int,
                   ) -> tuple[float, float, str]:
    """Runs a generated Lean file in the kernel, measured, and requires that it typechecks."""
    with tempfile.TemporaryDirectory(prefix="diffprove_") as tmp:
        lean_file = Path(tmp) / f"{name}.lean"
        lean_file.write_text(source, encoding="utf-8")
        cmd = capped_lean_command([str(lean_file)], memory_mb)
        elapsed, peak, code, out = _run_measured(cmd, LEAN_CORE, timeout_s)
    if code != 0 or "error" in out or "sorry" in out:
        raise AssertionError(f"{name}: return {code}\n{out}")
    return elapsed, peak, out


class TestNginxCert(unittest.TestCase):
    def test_winner_readings(self) -> None:
        """The winner of the location selection is read from the product state: the runs, the
        winners and the retabulation, all evaluated by the Lean kernel."""
        report = run_lean_verification(
            "nginx_cert", SOURCE, [(n, "ProductCert", n) for n in THEOREMS]
        )
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)

    def test_axiom_audit(self) -> None:
        """The new theorems depend on no axiom outside propext, Classical.choice, Quot.sound."""
        cmds = "import DiffProve.NginxCert\nimport DiffProve.Cli\n"
        cmds += "".join(f"#print axioms {t}\n" for t in AUDITED_THEOREMS)
        proc = _run_lean_stdin(cmds)
        self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
        found: dict[str, set[str]] = {}
        for line in proc.stdout.splitlines():
            m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
            if m:
                found[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
        for thm in AUDITED_THEOREMS:
            self.assertIn(thm, found, f"Missing axiom line for {thm} in:\n{proc.stdout}")
            extra = found[thm] - ALLOWED_AXIOMS
            self.assertEqual(extra, set(), f"{thm} uses disallowed axioms: {extra}")


class TestSelectCertificate(unittest.TestCase):
    """
    The generated-file test of the per-path lemma on a handcrafted configuration (`= /a` and
    `/b`): the untrusted producer extracts the tables of the two selection guards, merges their
    partitions, retabulates them over the merge, builds the reachable product, and renders the
    Lean file that checks the certificate, bridges the components to the guards
    (`ProductCert.retab_accepts`), applies `NginxCert.selectLocation_read`, and decides the
    concrete winners the lemma reads against `selectLocation` directly.
    """

    EXTRACT_TIMEOUT_S = 120.0
    FILE_TIMEOUT_S = 300.0
    FILE_MEMORY_MB = 4096

    LOCS = "\n".join([
        'def ncLocA : LocationBlock := { pathPrefix := "/a", kind := .exact }',
        'def ncLocB : LocationBlock := { pathPrefix := "/b", kind := .plain }',
        'def ncLocs : List LocationBlock := [ncLocA, ncLocB]',
    ])

    def build(self) -> tuple[str, float, int]:
        """The generated file, the time of the extraction and of the BFS, and the product size."""
        script = product_cert.extraction_script([self.LOCS], "[ncLocs]")
        t0 = time.perf_counter()
        proc = _run_lean_stdin(script, timeout=int(self.EXTRACT_TIMEOUT_S))
        extract_s = time.perf_counter() - t0
        self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
        extracted = product_cert.parse_extraction(proc.stdout)
        self.assertEqual(len(extracted), 2, "one automaton per location")
        tables = [d for _, d in extracted]
        merged = product_cert.merge_bounds([d.bounds for d in tables])
        rebuilt = [product_cert.retabulate(d, merged) for d in tables]
        states, trans = product_cert.product_bfs(rebuilt)
        python_s = time.perf_counter() - t0
        source = product_cert.generated_select_file(
            self.LOCS, rebuilt, states, trans,
            labels=["some ncLocA", "some ncLocB"],
            checks=[
                ("nc_select_a", 'selectLocation ncLocs "/a" (fun _ => false) = some ncLocA'),
                ("nc_select_b", 'selectLocation ncLocs "/b" (fun _ => false) = some ncLocB'),
                ("nc_read_a", 'ProductCert.firstLabelGo pcCert (ProductCert.runFrom pcCert 0 '
                              '"/a".toList) 0 pcPs none = some ncLocA'),
                ("nc_read_b", 'ProductCert.firstLabelGo pcCert (ProductCert.runFrom pcCert 0 '
                              '"/b".toList) 0 pcPs none = some ncLocB'),
            ],
        )
        return source, extract_s + python_s, len(states)

    def test_select_certificate(self) -> None:
        """
        The kernel checks the certificate of the two guards over the merged partition, the bridges
        of the retabulated components to the guards, and the per-path lemma; the winners the lemma
        reads on `/a` and `/b` are the ones `selectLocation` gives, decided directly.
        """
        source, prep_s, n_states = self.build()
        elapsed, peak, _ = _run_lean_file(source, "select_cert", self.FILE_TIMEOUT_S,
                                          self.FILE_MEMORY_MB)
        print(f"\n  handcrafted config (= /a, /b): 2 guard automata, {n_states} product states "
              f"over the merged partition; extraction + BFS: {prep_s:.1f} s")
        print(f"  the kernel checks the certificate, the bridges and the lemma in "
              f"{elapsed:.1f} s and {peak:.0f} MB")


# The reading of the outcomes of a configuration of direct locations from the product
# (`NginxCert.evalNginx_read`): the handmade certificate of the exact path `/a` above, and a
# location that returns 201 under the context 3.
HEADER_READ = (
    "import DiffProve.NginxCert\nopen DiffProve\n"
    "open DiffProve.Http (LocationBlock selectLocation evalNginx HttpRequest HttpOutcome)\n"
    "open DiffProve.NginxSym\n"
)

SOURCE_READ = HEADER_READ + r"""
/-- A direct exact location: a `return 201` under the context 3. -/
def ncrLoc : LocationBlock :=
  { pathPrefix := "/a", kind := .exact, returnStatus := some 201, ctx := 3 }

def ncrLocs : List LocationBlock := [ncrLoc]

/-- The same certificate as `ncCert`: the reachable product of the exact path `/a`. Its single
    component guards `ncrLoc`. -/
def ncrCert : ProductCert :=
  ⟨(DFA.exactPath "/a").partition, [[0], [3], [1], [2]],
    [[1, 2, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 3, 1], [1, 1, 1, 1, 1]]⟩

def ncrPs : List (DFA × Option LocationBlock) := [(DFA.exactPath "/a", some ncrLoc)]

theorem ncr_check : ProductCert.check (ncrPs.map Prod.fst) ncrCert = true := by
  decide +kernel

theorem ncr_hguards : NginxSym.dfaGuards (NginxSym.locationGuards ncrLocs) = some ncrPs := by
  rfl

theorem ncr_hdirect : ncrLocs.all LocationBlock.isDirect = true := by
  decide

/-- **`evalNginx_read` applied as a term.** The kernel only checks the certificate. -/
theorem ncr_read (r : HttpRequest) :
    evalNginx ncrLocs r =
      match ProductCert.firstLabelGo ncrCert (ProductCert.runFrom ncrCert 0 r.path.toList)
          0 ncrPs none with
      | none => HttpOutcome.status 404
      | some loc => loc.handle r :=
  NginxCert.evalNginx_read ncr_check ncr_hguards rfl (fun _j _hj _x => ⟨rfl, rfl⟩)
    ncr_hdirect r

/-- A GET request to `/a`, and one to `/b`, as a client sends them. -/
def ncrReqA : HttpRequest :=
  { path := "/a", method := .GET, bodySize := 0, hasAuth := false, hasContentLength := false }

def ncrReqB : HttpRequest :=
  { path := "/b", method := .GET, bodySize := 0, hasAuth := false, hasContentLength := false }

/-- The outcome the evaluation gives, decided by the kernel directly. -/
theorem ncr_eval_a : evalNginx ncrLocs ncrReqA = HttpOutcome.status 201 3 := by
  decide +kernel

theorem ncr_eval_b : evalNginx ncrLocs ncrReqB = HttpOutcome.status 404 := by
  decide +kernel

/-- The outcome the lemma reads on `/a`: the location names the `return`. -/
theorem ncr_read_a :
    (match ProductCert.firstLabelGo ncrCert (ProductCert.runFrom ncrCert 0 ncrReqA.path.toList)
        0 ncrPs none with
     | none => HttpOutcome.status 404
     | some loc => loc.handle ncrReqA) = HttpOutcome.status 201 3 := by
  decide +kernel

/-- The outcome the lemma reads on `/b`: no location accepts, the status 404. -/
theorem ncr_read_b :
    (match ProductCert.firstLabelGo ncrCert (ProductCert.runFrom ncrCert 0 ncrReqB.path.toList)
        0 ncrPs none with
     | none => HttpOutcome.status 404
     | some loc => loc.handle ncrReqB) = HttpOutcome.status 404 := by
  decide +kernel

/-- The lemma and the evaluation agree on the concrete requests. -/
example : evalNginx ncrLocs ncrReqA = HttpOutcome.status 201 3 := by
  rw [ncr_read ncrReqA, ncr_read_a]
"""

READ_THEOREMS = [
    "ncr_check",
    "ncr_hguards",
    "ncr_hdirect",
    "ncr_read",
    "ncr_eval_a",
    "ncr_eval_b",
    "ncr_read_a",
    "ncr_read_b",
]

# The null-byte building blocks of `DiffProve.Cli`: a word with a null byte is not accepted by
# `normalizedPath`, so a path that a client can send has no null byte and the 400 refusal of
# `Http.evalServers` never fires for them.
HEADER_NULL = (
    "import DiffProve.Cli\nopen DiffProve\n"
    "open DiffProve.Http (hasNullByte HttpRequest)\n"
)

SOURCE_NULL = HEADER_NULL + r"""
/-- A word with a null byte: `normalizedPath` does not accept it, decided by the kernel; an
    ordinary word it accepts. -/
theorem nb_not_accepts :
    DFA.accepts DiffProve.Cli.normalizedPath ['a', '\x00', 'b'] = false := by
  decide +kernel

theorem nb_accepts_root :
    DFA.accepts DiffProve.Cli.normalizedPath ['/', 'a'] = true := by
  decide +kernel

/-- **An accepted path has no null byte**, the lemma applied as a term. -/
theorem nb_no_null (w : List Char) (h : DFA.accepts DiffProve.Cli.normalizedPath w = true) :
    hasNullByte (String.ofList w) = false :=
  DiffProve.Cli.normalizedPath_no_null_byte w h

/-- A concrete path without a null byte, decided by the kernel. -/
example : hasNullByte "/a" = false := by decide +kernel

/-- **A request that a client can send has no null byte in its path**
    (`Cli.Sendable_no_null`), applied as a term. -/
theorem nb_sendable {r : HttpRequest} (h : DiffProve.Cli.Sendable r) : hasNullByte r.path = false :=
  DiffProve.Cli.Sendable_no_null h
"""

NULL_THEOREMS = ["nb_not_accepts", "nb_accepts_root", "nb_no_null", "nb_sendable"]


class TestNullByteSendable(unittest.TestCase):
    """
    The null-byte building blocks of the certificate decision procedure: `normalizedPath` does not
    accept a word with a null byte (decided by the kernel on concrete words), so an accepted path
    has none, and a request that a client can send has no null byte in its path — the 400 refusal
    of `Http.evalServers` never fires for the requests the obligations quantify over.
    """

    def test_null_byte_sendable(self) -> None:
        report = run_lean_verification(
            "nginx_null_byte", SOURCE_NULL, [(n, "ProductCert", n) for n in NULL_THEOREMS]
        )
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)


class TestEvalRead(unittest.TestCase):
    """
    `NginxCert.evalNginx_read` on the handcrafted direct configuration: the kernel checks the
    certificate of the exact path `/a`, the lemma applied as a term to the location that returns
    201 under the context 3, and the outcomes the lemma reads on `/a` and `/b` — decided against
    the outcomes the evaluation gives directly.
    """

    def test_eval_read(self) -> None:
        report = run_lean_verification(
            "nginx_cert_read", SOURCE_READ, [(n, "ProductCert", n) for n in READ_THEOREMS]
        )
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)


# The reading of the outcomes of several servers from one shared product
# (`NginxCert.evalServers_read`): two servers, each with a direct exact location that returns, on
# the same guard automaton (`exactPath "/a"`), so the guards are their own components (the bridge
# `hlang` is `rfl`) and the product is the diagonal product of the two copies.
HEADER_SLICE = (
    "import DiffProve.NginxCert\nopen DiffProve\n"
    "open DiffProve.Http (LocationBlock selectLocation evalNginx evalServers hasNullByte"
    " HttpRequest HttpOutcome)\n"
    "open DiffProve.NginxSym\n"
)

SOURCE_SLICE = HEADER_SLICE + r"""
/-- Two servers, each with one direct exact location that returns. -/
def ncsLoc0 : LocationBlock :=
  { pathPrefix := "/a", kind := .exact, returnStatus := some 201, ctx := 3 }

def ncsLoc1 : LocationBlock :=
  { pathPrefix := "/a", kind := .exact, returnStatus := some 202, ctx := 4 }

def ncsServers : List (List LocationBlock) := [[ncsLoc0], [ncsLoc1]]

/-- The per-server guard lists. The guards are their own components of the certificate. -/
def ncsGs : List (List (DFA × Option LocationBlock)) :=
  [[(DFA.exactPath "/a", some ncsLoc0)], [(DFA.exactPath "/a", some ncsLoc1)]]

theorem ncs_hguards : ∀ (s : Nat), s < ncsServers.length →
    NginxSym.dfaGuards (NginxSym.locationGuards (ncsServers.getD s [])) = some (ncsGs.getD s []) := by
  intro s hs
  have hlen2 : ncsServers.length = 2 := by rfl
  have hcase : s = 0 ∨ s = 1 := by omega
  rcases hcase with rfl | rfl <;> rfl

/-- The reachable product of the two copies of `exactPath "/a"`: the diagonal pairs, numbered in
    discovery order. -/
def ncsCert : ProductCert :=
  ⟨(DFA.exactPath "/a").partition, [[0, 0], [3, 3], [1, 1], [2, 2]],
    [[1, 2, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 3, 1], [1, 1, 1, 1, 1]]⟩

theorem ncs_check : ProductCert.check ((ProductCert.concat ncsGs).map Prod.fst) ncsCert = true := by
  decide +kernel

theorem ncs_hpslen : ncsGs.length = ncsServers.length := by rfl

theorem ncs_hlen : ∀ (s : Nat), s < ncsServers.length →
    (ncsGs.getD s []).length = (ProductCert.serverSlice ncsGs s).length :=
  fun _ _ => rfl

theorem ncs_hlang : ∀ (s : Nat) (hs : s < ncsServers.length) (j : Nat)
    (hj : j < (ncsGs.getD s []).length) (x : List Char),
    (ncsGs.getD s [])[j].1.accepts x =
      ((ProductCert.serverSlice ncsGs s)[j]'(by rw [← ncs_hlen s hs]; exact hj)).1.accepts x ∧
    (ncsGs.getD s [])[j].2 =
      ((ProductCert.serverSlice ncsGs s)[j]'(by rw [← ncs_hlen s hs]; exact hj)).2 :=
  fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem ncs_hdirect : ∀ (s : Nat), s < ncsServers.length →
    (ncsServers.getD s []).all LocationBlock.isDirect = true := by
  intro s hs
  have hlen2 : ncsServers.length = 2 := by rfl
  have hcase : s = 0 ∨ s = 1 := by omega
  rcases hcase with rfl | rfl <;> decide

/-- **The outcomes of the two servers read from the shared product**
    (`NginxCert.evalServers_read`), applied as a term. -/
theorem ncs_read (r : HttpRequest) :
    evalServers ncsServers r =
      if hasNullByte r.path then HttpOutcome.status 400
      else match ncsServers[r.server]? with
        | none => HttpOutcome.unmodeled 0
        | some _locs =>
          match ProductCert.firstLabelGo ncsCert
              (ProductCert.runFrom ncsCert 0 r.path.toList)
              (ProductCert.serverOffset ncsGs r.server) (ProductCert.serverSlice ncsGs r.server)
              none with
          | none => HttpOutcome.status 404
          | some loc => loc.handle r :=
  NginxCert.evalServers_read ncs_check ncs_hguards ncs_hpslen ncs_hlen ncs_hlang ncs_hdirect r

/-- A GET to `/a`: on server 0 (the default environment), and on server 1 and on a server outside
    the list, as symbolic requests. -/
def ncsReq0 : HttpRequest :=
  { path := "/a", method := .GET, bodySize := 0, hasAuth := false, hasContentLength := false }

def ncsReq1S : NginxSym.SymHttpRequest :=
  { path := ['/', 'a'], method := .GET, bodySize := 0, hasContentLength := false, hasAuth := false,
    clientAddr := 0, server := 1 }

def ncsReq2S : NginxSym.SymHttpRequest :=
  { path := ['/', 'a'], method := .GET, bodySize := 0, hasContentLength := false, hasAuth := false,
    clientAddr := 0, server := 3 }

/-- The outcomes the evaluation gives, decided by the kernel directly. -/
theorem ncs_eval_0 : evalServers ncsServers ncsReq0 = HttpOutcome.status 201 3 := by
  decide +kernel

theorem ncs_eval_1 :
    evalServers ncsServers ncsReq1S.toHttpRequest = HttpOutcome.status 202 4 := by
  decide +kernel

theorem ncs_eval_2 :
    evalServers ncsServers ncsReq2S.toHttpRequest = HttpOutcome.unmodeled 0 := by
  decide +kernel

/-- The outcomes the lemma reads, decided by the kernel on the product tables. -/
theorem ncs_read_0 :
    (if hasNullByte ncsReq0.path then HttpOutcome.status 400
     else match ncsServers[ncsReq0.server]? with
       | none => HttpOutcome.unmodeled 0
       | some _locs =>
         match ProductCert.firstLabelGo ncsCert
             (ProductCert.runFrom ncsCert 0 ncsReq0.path.toList)
             (ProductCert.serverOffset ncsGs ncsReq0.server)
             (ProductCert.serverSlice ncsGs ncsReq0.server) none with
         | none => HttpOutcome.status 404
         | some loc => loc.handle ncsReq0) = HttpOutcome.status 201 3 := by
  decide +kernel

theorem ncs_read_1 :
    (if hasNullByte ncsReq1S.toHttpRequest.path then HttpOutcome.status 400
     else match ncsServers[ncsReq1S.toHttpRequest.server]? with
       | none => HttpOutcome.unmodeled 0
       | some _locs =>
         match ProductCert.firstLabelGo ncsCert
             (ProductCert.runFrom ncsCert 0 ncsReq1S.toHttpRequest.path.toList)
             (ProductCert.serverOffset ncsGs ncsReq1S.toHttpRequest.server)
             (ProductCert.serverSlice ncsGs ncsReq1S.toHttpRequest.server) none with
         | none => HttpOutcome.status 404
         | some loc => loc.handle ncsReq1S.toHttpRequest) = HttpOutcome.status 202 4 := by
  decide +kernel

/-- The lemma and the evaluation agree on the concrete requests. -/
example : evalServers ncsServers ncsReq0 = HttpOutcome.status 201 3 :=
  (ncs_read ncsReq0).trans ncs_read_0

example : evalServers ncsServers ncsReq1S.toHttpRequest = HttpOutcome.status 202 4 :=
  (ncs_read ncsReq1S.toHttpRequest).trans ncs_read_1
"""

SLICE_THEOREMS = [
    "ncs_hguards",
    "ncs_check",
    "ncs_hpslen",
    "ncs_hlen",
    "ncs_hlang",
    "ncs_hdirect",
    "ncs_read",
    "ncs_eval_0",
    "ncs_eval_1",
    "ncs_eval_2",
    "ncs_read_0",
    "ncs_read_1",
]


class TestServersSliceRead(unittest.TestCase):
    """
    `NginxCert.evalServers_read` on two servers sharing one checked product: the kernel checks the
    diagonal certificate of the two copies of `exactPath "/a"`, the lemma applied as a term to the
    two-server configuration, and the outcomes it reads on `/a` (server 0, server 1) and on a
    server outside the list — decided against the outcomes the evaluation gives directly.
    """

    def test_servers_slice_read(self) -> None:
        report = run_lean_verification(
            "nginx_cert_slice", SOURCE_SLICE, [(n, "ProductCert", n) for n in SLICE_THEOREMS]
        )
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)


# The reading of the outcomes per product state and per dimensions
# (`NginxCert.cellOutcome_read`): the two servers of the slice test, whose locations read the
# client address, the credentials, the method, the body size and the server — server 0 denies the
# address 0 and asks for credentials, server 1 proxies with a body limit — on the same guard
# automaton, so the diagonal certificate of the slice test serves them again.
HEADER_CELL = (
    "import DiffProve.NginxCert\nopen DiffProve\n"
    "open DiffProve.Http (LocationBlock selectLocation evalNginx evalServers hasNullByte"
    " HttpRequest HttpOutcome)\n"
    "open DiffProve.NginxSym\n"
)

SOURCE_CELL = HEADER_CELL + r"""
/-- Server 0: the exact location `/a` denies the address 0 and asks for credentials; the outcome
    is then 404 for a method the static module reads and 405 otherwise. -/
def nccLoc0 : LocationBlock :=
  { pathPrefix := "/a", kind := .exact, ctx := 7, requireAuth := true,
    rules := [{ allow := false, range := some (0, 0) }] }

/-- Server 1: the exact location `/a` proxies to `u1`, over a body limit of 100 bytes. -/
def nccLoc1 : LocationBlock :=
  { pathPrefix := "/a", kind := .exact, upstream := some "u1",
    maxBodyBytes := some 100, ctx := 5 }

def nccServers : List (List LocationBlock) := [[nccLoc0], [nccLoc1]]

/-- The per-server guard lists, as in the slice test: the guards are their own components. -/
def nccGs : List (List (DFA × Option LocationBlock)) :=
  [[(DFA.exactPath "/a", some nccLoc0)], [(DFA.exactPath "/a", some nccLoc1)]]

theorem ncc_hguards : ∀ (s : Nat), s < nccServers.length →
    NginxSym.dfaGuards (NginxSym.locationGuards (nccServers.getD s [])) = some (nccGs.getD s []) := by
  intro s hs
  have hlen2 : nccServers.length = 2 := by rfl
  have hcase : s = 0 ∨ s = 1 := by omega
  rcases hcase with rfl | rfl <;> rfl

/-- The diagonal product of the two copies of `exactPath "/a"`, as `ncsCert`. -/
def nccCert : ProductCert :=
  ⟨(DFA.exactPath "/a").partition, [[0, 0], [3, 3], [1, 1], [2, 2]],
    [[1, 2, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 3, 1], [1, 1, 1, 1, 1]]⟩

theorem ncc_check : ProductCert.check ((ProductCert.concat nccGs).map Prod.fst) nccCert = true := by
  decide +kernel

theorem ncc_hpslen : nccGs.length = nccServers.length := by rfl

theorem ncc_hlen : ∀ (s : Nat), s < nccServers.length →
    (nccGs.getD s []).length = (ProductCert.serverSlice nccGs s).length :=
  fun _ _ => rfl

theorem ncc_hlang : ∀ (s : Nat) (hs : s < nccServers.length) (j : Nat)
    (hj : j < (nccGs.getD s []).length) (x : List Char),
    (nccGs.getD s [])[j].1.accepts x =
      ((ProductCert.serverSlice nccGs s)[j]'(by rw [← ncc_hlen s hs]; exact hj)).1.accepts x ∧
    (nccGs.getD s [])[j].2 =
      ((ProductCert.serverSlice nccGs s)[j]'(by rw [← ncc_hlen s hs]; exact hj)).2 :=
  fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem ncc_hdirect : ∀ (s : Nat), s < nccServers.length →
    (nccServers.getD s []).all LocationBlock.isDirect = true := by
  intro s hs
  have hlen2 : nccServers.length = 2 := by rfl
  have hcase : s = 0 ∨ s = 1 := by omega
  rcases hcase with rfl | rfl <;> decide

/-- **`cellOutcome_read` applied as a term.** For every request without a null byte in its path,
    the outcome of the evaluation is what `cellOutcome` reads from the product state where its
    path ends and from its dimensions. The kernel only checks the certificate. -/
theorem ncc_cell_read (r : HttpRequest) (hnb : hasNullByte r.path = false) (i : Nat)
    (hi : ProductCert.runFrom nccCert 0 r.path.toList = i) :
    evalServers nccServers r =
      NginxCert.cellOutcome nccGs nccCert i (RequestCore.rest (RequestCore.of r)) :=
  NginxCert.cellOutcome_read ncc_check ncc_hguards ncc_hpslen ncc_hlen ncc_hlang ncc_hdirect
    r hnb i hi

/-- Requests of `/a` on the two servers: from address 0 (denied), from address 1 without
    credentials, with credentials, and a PUT with credentials. -/
def nccReq00 : SymHttpRequest :=
  { path := ['/', 'a'], method := .GET, bodySize := 0, hasContentLength := false, hasAuth := false,
    clientAddr := 0, server := 0 }

def nccReq01 : SymHttpRequest :=
  { path := ['/', 'a'], method := .GET, bodySize := 0, hasContentLength := false, hasAuth := false,
    clientAddr := 1, server := 0 }

def nccReq0a : SymHttpRequest :=
  { path := ['/', 'a'], method := .GET, bodySize := 0, hasContentLength := false, hasAuth := true,
    clientAddr := 1, server := 0 }

def nccReq0p : SymHttpRequest :=
  { path := ['/', 'a'], method := .PUT, bodySize := 0, hasContentLength := false, hasAuth := true,
    clientAddr := 1, server := 0 }

/-- Requests of `/a` on server 1, over the body limit of 100 bytes: under it, over it with a
    content length, and over it chunked; and exactly at it. -/
def nccReq10 : SymHttpRequest :=
  { path := ['/', 'a'], method := .GET, bodySize := 0, hasContentLength := false, hasAuth := false,
    clientAddr := 0, server := 1 }

def nccReq1b : SymHttpRequest :=
  { path := ['/', 'a'], method := .GET, bodySize := 101, hasContentLength := true, hasAuth := false,
    clientAddr := 0, server := 1 }

def nccReq1c : SymHttpRequest :=
  { path := ['/', 'a'], method := .GET, bodySize := 101, hasContentLength := false, hasAuth := false,
    clientAddr := 0, server := 1 }

def nccReq1d : SymHttpRequest :=
  { path := ['/', 'a'], method := .GET, bodySize := 100, hasContentLength := true, hasAuth := false,
    clientAddr := 0, server := 1 }

/-- A request of a server outside the list. -/
def nccReq3 : SymHttpRequest :=
  { path := ['/', 'a'], method := .GET, bodySize := 0, hasContentLength := false, hasAuth := false,
    clientAddr := 0, server := 3 }

/-- The outcomes the evaluation gives, decided by the kernel directly. -/
theorem ncc_eval_00 : evalServers nccServers nccReq00.toHttpRequest = HttpOutcome.status 403 7 := by
  decide +kernel

theorem ncc_eval_01 : evalServers nccServers nccReq01.toHttpRequest = HttpOutcome.status 401 7 := by
  decide +kernel

theorem ncc_eval_0a : evalServers nccServers nccReq0a.toHttpRequest = HttpOutcome.status 404 7 := by
  decide +kernel

theorem ncc_eval_0p : evalServers nccServers nccReq0p.toHttpRequest = HttpOutcome.status 405 7 := by
  decide +kernel

theorem ncc_eval_10 :
    evalServers nccServers nccReq10.toHttpRequest = HttpOutcome.proxyPass "u1" 5 := by
  decide +kernel

theorem ncc_eval_1b : evalServers nccServers nccReq1b.toHttpRequest = HttpOutcome.status 413 5 := by
  decide +kernel

theorem ncc_eval_1c : evalServers nccServers nccReq1c.toHttpRequest = HttpOutcome.status 413 5 := by
  decide +kernel

theorem ncc_eval_1d :
    evalServers nccServers nccReq1d.toHttpRequest = HttpOutcome.proxyPass "u1" 5 := by
  decide +kernel

theorem ncc_eval_3 :
    evalServers nccServers nccReq3.toHttpRequest = HttpOutcome.unmodeled 0 := by
  decide +kernel

/-- The outcomes the reading gives on the same requests, decided by the kernel on the certificate
    tables and the dimensions. -/
theorem ncc_cell_00 :
    NginxCert.cellOutcome nccGs nccCert 3
      (RequestCore.rest (RequestCore.of nccReq00.toHttpRequest)) = HttpOutcome.status 403 7 := by
  decide +kernel

theorem ncc_cell_01 :
    NginxCert.cellOutcome nccGs nccCert 3
      (RequestCore.rest (RequestCore.of nccReq01.toHttpRequest)) = HttpOutcome.status 401 7 := by
  decide +kernel

theorem ncc_cell_0a :
    NginxCert.cellOutcome nccGs nccCert 3
      (RequestCore.rest (RequestCore.of nccReq0a.toHttpRequest)) = HttpOutcome.status 404 7 := by
  decide +kernel

theorem ncc_cell_0p :
    NginxCert.cellOutcome nccGs nccCert 3
      (RequestCore.rest (RequestCore.of nccReq0p.toHttpRequest)) = HttpOutcome.status 405 7 := by
  decide +kernel

theorem ncc_cell_10 :
    NginxCert.cellOutcome nccGs nccCert 3
      (RequestCore.rest (RequestCore.of nccReq10.toHttpRequest)) = HttpOutcome.proxyPass "u1" 5 := by
  decide +kernel

theorem ncc_cell_1b :
    NginxCert.cellOutcome nccGs nccCert 3
      (RequestCore.rest (RequestCore.of nccReq1b.toHttpRequest)) = HttpOutcome.status 413 5 := by
  decide +kernel

theorem ncc_cell_1c :
    NginxCert.cellOutcome nccGs nccCert 3
      (RequestCore.rest (RequestCore.of nccReq1c.toHttpRequest)) = HttpOutcome.status 413 5 := by
  decide +kernel

theorem ncc_cell_1d :
    NginxCert.cellOutcome nccGs nccCert 3
      (RequestCore.rest (RequestCore.of nccReq1d.toHttpRequest)) = HttpOutcome.proxyPass "u1" 5 := by
  decide +kernel

theorem ncc_cell_3 :
    NginxCert.cellOutcome nccGs nccCert 3
      (RequestCore.rest (RequestCore.of nccReq3.toHttpRequest)) = HttpOutcome.unmodeled 0 := by
  decide +kernel

/-- The lemma and the reading agree on the concrete requests: the outcome of the evaluation is the
    outcome the reading gives. -/
example : evalServers nccServers nccReq00.toHttpRequest = HttpOutcome.status 403 7 := by
  rw [ncc_cell_read nccReq00.toHttpRequest (by decide +kernel) 3 (by decide +kernel), ncc_cell_00]

example : evalServers nccServers nccReq01.toHttpRequest = HttpOutcome.status 401 7 := by
  rw [ncc_cell_read nccReq01.toHttpRequest (by decide +kernel) 3 (by decide +kernel), ncc_cell_01]

example : evalServers nccServers nccReq0a.toHttpRequest = HttpOutcome.status 404 7 := by
  rw [ncc_cell_read nccReq0a.toHttpRequest (by decide +kernel) 3 (by decide +kernel), ncc_cell_0a]

example : evalServers nccServers nccReq0p.toHttpRequest = HttpOutcome.status 405 7 := by
  rw [ncc_cell_read nccReq0p.toHttpRequest (by decide +kernel) 3 (by decide +kernel), ncc_cell_0p]

example : evalServers nccServers nccReq10.toHttpRequest = HttpOutcome.proxyPass "u1" 5 := by
  rw [ncc_cell_read nccReq10.toHttpRequest (by decide +kernel) 3 (by decide +kernel), ncc_cell_10]

example : evalServers nccServers nccReq1b.toHttpRequest = HttpOutcome.status 413 5 := by
  rw [ncc_cell_read nccReq1b.toHttpRequest (by decide +kernel) 3 (by decide +kernel), ncc_cell_1b]

example : evalServers nccServers nccReq1c.toHttpRequest = HttpOutcome.status 413 5 := by
  rw [ncc_cell_read nccReq1c.toHttpRequest (by decide +kernel) 3 (by decide +kernel), ncc_cell_1c]

example : evalServers nccServers nccReq1d.toHttpRequest = HttpOutcome.proxyPass "u1" 5 := by
  rw [ncc_cell_read nccReq1d.toHttpRequest (by decide +kernel) 3 (by decide +kernel), ncc_cell_1d]

example : evalServers nccServers nccReq3.toHttpRequest = HttpOutcome.unmodeled 0 := by
  rw [ncc_cell_read nccReq3.toHttpRequest (by decide +kernel) 3 (by decide +kernel), ncc_cell_3]
"""

CELL_THEOREMS = [
    "ncc_hguards",
    "ncc_check",
    "ncc_hpslen",
    "ncc_hlen",
    "ncc_hlang",
    "ncc_hdirect",
    "ncc_cell_read",
    "ncc_eval_00", "ncc_eval_01", "ncc_eval_0a", "ncc_eval_0p",
    "ncc_eval_10", "ncc_eval_1b", "ncc_eval_1c", "ncc_eval_1d", "ncc_eval_3",
    "ncc_cell_00", "ncc_cell_01", "ncc_cell_0a", "ncc_cell_0p",
    "ncc_cell_10", "ncc_cell_1b", "ncc_cell_1c", "ncc_cell_1d", "ncc_cell_3",
]


class TestCellOutcome(unittest.TestCase):
    """
    `NginxCert.cellOutcome_read` on the two-server configuration whose locations read the client
    address, the credentials, the method, the body size and the server: the lemma applied as a
    term, and the outcomes the reading gives per product state and per dimensions — decided by the
    kernel on the certificate tables — against the outcomes the evaluation gives directly.
    """

    def test_cell_outcome_read(self) -> None:
        report = run_lean_verification(
            "nginx_cert_cell", SOURCE_CELL, [(n, "ProductCert", n) for n in CELL_THEOREMS]
        )
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)


# The obligation read per cell (`NginxCert.ngDecides_read`): an obligation
# `Intent.NgDecides` — every valid request of a set gets an outcome of `allowed` — is checked per
# cell (product state × dimensions), the outcome of every request being read from its cell
# (`cellOutcome_read`) and a run staying in the states of a checked certificate
# (`ProductCert.runFrom_lt`).
HEADER_RED = (
    "import DiffProve.NginxCert\nimport DiffProve.Cli\nopen DiffProve\n"
    "open DiffProve.Http (LocationBlock evalServers HttpRequest)\n"
    "open DiffProve.NginxSym\n"
)

SOURCE_RED = HEADER_RED + r"""
/-- The configuration of the outcome reading, as a list with one server: one exact location that
    returns 201 under the context 3. -/
def ncdLoc : LocationBlock :=
  { pathPrefix := "/a", kind := .exact, returnStatus := some 201, ctx := 3 }

def ncdServers : List (List LocationBlock) := [[ncdLoc]]

/-- The certificate of the outcome reading, the components of the one server. -/
def ncdCert : ProductCert :=
  ⟨(DFA.exactPath "/a").partition, [[0], [3], [1], [2]],
    [[1, 2, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 3, 1], [1, 1, 1, 1, 1]]⟩

def ncdPs : List (List (DFA × Option LocationBlock)) :=
  [[(DFA.exactPath "/a", some ncdLoc)]]

theorem ncd_check : ProductCert.check ((ProductCert.concat ncdPs).map Prod.fst) ncdCert = true := by
  decide +kernel

theorem ncd_hguards : ∀ (s : Nat), s < ncdServers.length →
    NginxSym.dfaGuards (NginxSym.locationGuards (ncdServers.getD s [])) = some (ncdPs.getD s []) := by
  intro s hs
  have hlen1 : ncdServers.length = 1 := by rfl
  have hcase : s = 0 := by omega
  subst hcase
  rfl

theorem ncd_hpslen : ncdPs.length = ncdServers.length := by rfl

theorem ncd_hlen : ∀ (s : Nat), s < ncdServers.length →
    (ncdPs.getD s []).length = (ProductCert.serverSlice ncdPs s).length :=
  fun _ _ => rfl

theorem ncd_hlang : ∀ (s : Nat) (hs : s < ncdServers.length) (j : Nat)
    (hj : j < (ncdPs.getD s []).length) (x : List Char),
    (ncdPs.getD s [])[j].1.accepts x =
      ((ProductCert.serverSlice ncdPs s)[j]'(by rw [← ncd_hlen s hs]; exact hj)).1.accepts x ∧
    (ncdPs.getD s [])[j].2 =
      ((ProductCert.serverSlice ncdPs s)[j]'(by rw [← ncd_hlen s hs]; exact hj)).2 :=
  fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem ncd_hdirect : ∀ (s : Nat), s < ncdServers.length →
    (ncdServers.getD s []).all LocationBlock.isDirect = true := by
  intro s hs
  have hlen1 : ncdServers.length = 1 := by rfl
  have hcase : s = 0 := by omega
  subst hcase
  decide

/-- **The obligation read per cell, instantiated.** An obligation about a set no request that a
    client can send is in is checked per cell vacuously: no cell has such a request in it. The
    reduction lemma applied as a term, the null-byte side condition by `Cli.Sendable_no_null`, the
    certificate checked by the kernel. -/
theorem ncd_reduction :
    Intent.NgDecides DiffProve.Cli.Sendable (evalServers ncdServers) SymSet.empty [] :=
  NginxCert.ngDecides_read ncd_check ncd_hguards ncd_hpslen ncd_hlen ncd_hlang ncd_hdirect
    (fun _ h => DiffProve.Cli.Sendable_no_null h) SymSet.empty []
    (fun (_ : Nat) (_ : NginxSym.RestTuple) (_ : _) (_ : HttpRequest) (_ : _) (_ : _) (_ : _)
      hmem => absurd hmem (SymSet.mem_empty _))
"""

RED_THEOREMS = [
    "ncd_check",
    "ncd_hguards",
    "ncd_hpslen",
    "ncd_hlen",
    "ncd_hlang",
    "ncd_hdirect",
    "ncd_reduction",
]


class TestObligationReduction(unittest.TestCase):
    """
    `NginxCert.ngDecides_read` instantiated on the one-server configuration of the outcome
    reading: an obligation about a set no sendable request is in is checked per cell vacuously —
    the kernel checks the certificate, and the file typechecks the reduction with the
    null-byte side condition of `Cli.Sendable_no_null`.
    """

    def test_obligation_reduction(self) -> None:
        report = run_lean_verification(
            "nginx_cert_reduction", SOURCE_RED, [(n, "ProductCert", n) for n in RED_THEOREMS]
        )
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)


class TestSliceCertificateProducer(unittest.TestCase):
    """
    The generated-file test of the outcome reading on a two-server configuration through the
    untrusted producer: the three guards extracted, their partitions merged, the automata
    retabulated and their reachable product built; the file checks the certificate, bridges each
    component to its guard (`ProductCert.retab_accepts`, its table hypotheses decided by the
    kernel on the guard), applies `NginxCert.evalServers_read`, and decides the outcomes the
    lemma reads on `/a` and `/b` (server 0) and `/c` (server 1) together with the outcomes the
    evaluation gives.
    """

    EXTRACT_TIMEOUT_S = 300.0
    FILE_TIMEOUT_S = 600.0
    FILE_MEMORY_MB = 4096

    LOCS = "\n".join([
        'def ncsLocA : LocationBlock := '
        '{ pathPrefix := "/a", kind := .exact, returnStatus := some 201, ctx := 1 }',
        'def ncsLocB : LocationBlock := '
        '{ pathPrefix := "/b", kind := .exact, returnStatus := some 202, ctx := 2 }',
        'def ncsLocC : LocationBlock := '
        '{ pathPrefix := "/c", kind := .exact, returnStatus := some 203, ctx := 3 }',
        'def ncsServers : List (List LocationBlock) := [[ncsLocA, ncsLocB], [ncsLocC]]',
        "def ncsReqA : NginxSym.SymHttpRequest :=\n"
        "  { path := ['/', 'a'], method := .GET, bodySize := 0, hasContentLength := false,\n"
        "    hasAuth := false, clientAddr := 0, server := 0 }",
        "def ncsReqB : NginxSym.SymHttpRequest :=\n"
        "  { path := ['/', 'b'], method := .GET, bodySize := 0, hasContentLength := false,\n"
        "    hasAuth := false, clientAddr := 0, server := 0 }",
        "def ncsReqC : NginxSym.SymHttpRequest :=\n"
        "  { path := ['/', 'c'], method := .GET, bodySize := 0, hasContentLength := false,\n"
        "    hasAuth := false, clientAddr := 0, server := 1 }",
    ])

    READFORM = "\n".join([
        "(if hasNullByte {req}.path then HttpOutcome.status 400",
        " else match ncsServers[{req}.server]? with",
        "   | none => HttpOutcome.unmodeled 0",
        "   | some _locs =>",
        "     match ProductCert.firstLabelGo pcCert",
        "         (ProductCert.runFrom pcCert 0 {req}.path.toList)",
        "         (ProductCert.serverOffset pcPs {req}.server)",
        "         (ProductCert.serverSlice pcPs {req}.server) none with",
        "     | none => HttpOutcome.status 404",
        "     | some loc => loc.handle {req})",
    ])

    def build(self) -> tuple[str, float, int]:
        """The generated file, the time of the extraction and of the BFS, and the product size."""
        script = product_cert.extraction_script([self.LOCS], "ncsServers")
        t0 = time.perf_counter()
        proc = _run_lean_stdin(script, timeout=int(self.EXTRACT_TIMEOUT_S))
        extract_s = time.perf_counter() - t0
        self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
        extracted = product_cert.parse_extraction(proc.stdout)
        self.assertEqual(len(extracted), 3, "one automaton per location")
        # the guards come out in the order of the servers and of the selection guards
        kinds = [(label.partition(" ")[0], label.partition(" ")[2]) for label, _ in extracted]
        self.assertEqual(kinds, [
            ("DiffProve.Http.MatchKind.exact", "/a"),
            ("DiffProve.Http.MatchKind.exact", "/b"),
            ("DiffProve.Http.MatchKind.exact", "/c"),
        ])
        tables = [d for _, d in extracted]
        merged = product_cert.merge_bounds([d.bounds for d in tables])
        rebuilt = [product_cert.retabulate(d, merged) for d in tables]
        states, trans = product_cert.product_bfs(rebuilt)
        python_s = time.perf_counter() - t0
        labels = ["some ncsLocA", "some ncsLocB", "some ncsLocC"]
        outcomes = [("a", "ncsReqA", 201, 1), ("b", "ncsReqB", 202, 2), ("c", "ncsReqC", 203, 3)]
        checks: list[tuple[str, str]] = []
        examples: list[str] = []
        for path, req, code, ctx in outcomes:
            checks.append((f"ncs_out_{path}",
                           f"evalServers ncsServers {req}.toHttpRequest "
                           f"= HttpOutcome.status {code} {ctx}"))
            checks.append((f"ncs_read_{path}",
                           self.READFORM.format(req=f"{req}.toHttpRequest")
                           + f" = HttpOutcome.status {code} {ctx}"))
            examples.append(f"(ncs_read {req}.toHttpRequest).trans ncs_read_{path}")
        source = product_cert.generated_slice_file(
            self.LOCS, rebuilt, states, trans, servers="ncsServers",
            per_server=[[0, 1], [2]], labels=labels, checks=checks, examples=examples,
        )
        return source, extract_s + python_s, len(states)

    def test_slice_certificate(self) -> None:
        """
        The kernel checks the certificate of the three guards over the merged partition, the three
        bridges and the outcome reading of the two servers; the outcomes the reading gives on the
        three requests are the ones the evaluation gives.
        """
        source, prep_s, n_states = self.build()
        elapsed, peak, _ = _run_lean_file(source, "slice_cert", self.FILE_TIMEOUT_S,
                                          self.FILE_MEMORY_MB)
        print(f"\n  two-server configuration: 3 guard automata, {n_states} product states over "
              f"the merged partition; extraction + BFS: {prep_s:.1f} s")
        print(f"  the kernel checks the certificate, the bridges and the outcome reading in "
              f"{elapsed:.1f} s and {peak:.0f} MB")


# The Lean `repr` of the match kinds of the selection guards, as the extraction labels them.
_KIND_OF = {
    "DiffProve.Http.MatchKind.exact": nginx.EXACT,
    "DiffProve.Http.MatchKind.plain": nginx.PREFIX,
    "DiffProve.Http.MatchKind.noRegex": nginx.NO_REGEX,
}


class TestSelectCertificateNginx(unittest.TestCase):
    """
    The generated-file test of the per-path lemma on `examples/nginx` (`nginx_v1.conf`): the five
    selection guards of the configuration — the three exact locations, the empty `^~` prefix and
    the `/` prefix, the last two built by `prefixWinDFA` with a `DFA.diff` — retabulated over the
    merged partition (19 boundaries, 20 classes) and their reachable product (24 states). The
    kernel checks the certificate, the bridges of the five components to the guards (the table
    hypotheses decided on the guards themselves), applies `NginxCert.selectLocation_read`, and
    decides the winners the lemma reads on three concrete paths against `selectLocation`.
    """

    EXAMPLE = REPO_ROOT / "examples" / "nginx" / "nginx_v1.conf"
    EXTRACT_TIMEOUT_S = 300.0
    FILE_TIMEOUT_S = 600.0
    FILE_MEMORY_MB = 4096

    def build(self) -> tuple[str, float, int]:
        """The generated file, the time of the extraction and of the BFS, and the product size."""
        ir = nginx.parse_nginx_conf(self.EXAMPLE)
        self.assertEqual(len(ir.servers), 1, "the experiment is on the first server")
        routes = ir.servers[0].routes
        ids = nginx._IdTable()
        for loc in routes:
            nginx._loc_to_lean(loc, ids)   # number the texts in file order
        loc_defs = nginx._emit_loc_list("ncLocs", routes, ids)
        script = product_cert.extraction_script([loc_defs], "[ncLocs]")
        t0 = time.perf_counter()
        proc = _run_lean_stdin(script, timeout=int(self.EXTRACT_TIMEOUT_S))
        extract_s = time.perf_counter() - t0
        self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
        extracted = product_cert.parse_extraction(proc.stdout)
        self.assertEqual(len(extracted), len(routes), "one automaton per location")
        tables = [d for _, d in extracted]
        merged = product_cert.merge_bounds([d.bounds for d in tables])
        rebuilt = [product_cert.retabulate(d, merged) for d in tables]
        states, trans = product_cert.product_bfs(rebuilt)
        python_s = time.perf_counter() - t0
        # the label of each guard names the kind and the path prefix of the location it guards
        labels = []
        for label, _ in extracted:
            kind_s, _, path_s = label.partition(" ")
            kind = _KIND_OF[kind_s]
            matching = [i for i, loc in enumerate(routes)
                        if loc.kind == kind and nginx._to_bytes(loc.path_prefix) == path_s]
            self.assertEqual(len(matching), 1, f"the guard {label} names no unique location")
            labels.append(f"some ncLocs[{matching[0]}]")
        source = product_cert.generated_select_file(
            loc_defs, rebuilt, states, trans, labels=labels,
            checks=[
                ("nc_read_health", 'ProductCert.firstLabelGo pcCert (ProductCert.runFrom pcCert 0 '
                                   '"/api/health".toList) 0 pcPs none = some ncLocs[0]'),
                ("nc_read_admin", 'ProductCert.firstLabelGo pcCert (ProductCert.runFrom pcCert 0 '
                                  '"/admin".toList) 0 pcPs none = some ncLocs[2]'),
                ("nc_read_root", 'ProductCert.firstLabelGo pcCert (ProductCert.runFrom pcCert 0 '
                                 '"/".toList) 0 pcPs none = some ncLocs[3]'),
                ("nc_select_health", 'selectLocation ncLocs "/api/health" (fun _ => false) '
                                     '= some ncLocs[0]'),
            ],
        )
        return source, extract_s + python_s, len(states)

    def test_select_certificate_nginx(self) -> None:
        """
        On the real configuration of the examples: the kernel checks the certificate of the five
        guards over the merged partition, the bridges of the retabulated components to the guards
        (one of them a `DFA.diff`), and the per-path lemma; the winners it reads on `/api/health`,
        `/admin` and `/` are the ones `selectLocation` gives.
        """
        source, prep_s, n_states = self.build()
        elapsed, peak, _ = _run_lean_file(source, "select_cert_nginx", self.FILE_TIMEOUT_S,
                                          self.FILE_MEMORY_MB)
        print(f"\n  examples/nginx: 5 guard automata, {n_states} product states over the merged "
              f"partition (19 boundaries); extraction + BFS: {prep_s:.1f} s")
        print(f"  the kernel checks the certificate, the bridges and the lemma in "
              f"{elapsed:.1f} s and {peak:.0f} MB")


# The dimension cells (the enumeration of the dimensions of a request other than the path):
# `NginxCert.DimCell` is a class of the method, of the body size, of the content length, of the
# credentials, of the client address and of the server; the producer enumerates them as a cross
# product of the classes of each dimension, and `NginxCert.crossProduct_cover` states that every
# request is in one cell of the enumeration when the classes of each dimension cover it. The
# checks of the enumeration (`methodCellsCover`, `intervalsCover`, `boolsCover`) are decided by
# the kernel on the emitted lists.
HEADER_DIM = (
    "import DiffProve.NginxCert\nopen DiffProve\nopen DiffProve.NginxSym\n"
)

SOURCE_DIM = HEADER_DIM + r"""
/-- The classes of the methods of the enumeration: the seven known methods and the `other` of no
    name (`M = []`), as singletons, and the cofinite cell of the `other` names. -/
def ncdcFms : List (FinCofin Http.Method) :=
  [FinCofin.fin [.GET], FinCofin.fin [.POST], FinCofin.fin [.PUT], FinCofin.fin [.DELETE],
   FinCofin.fin [.HEAD], FinCofin.fin [.OPTIONS], FinCofin.fin [.PATCH],
   FinCofin.cofin NginxCert.allMethods]

/-- The classes of the body size: up to 99, and from 100 on. -/
def ncdcBodys : List Interval := [⟨0, some 99⟩, ⟨100, none⟩]

def ncdcHcls : List Bool := [true, false]

def ncdcHauths : List Bool := [false, true]

/-- The classes of the client address: up to 100, and from 101 on. -/
def ncdcAddrs : List Interval := [⟨0, some 100⟩, ⟨101, none⟩]

/-- The classes of the server: the index 0, and the indices from 1 on. -/
def ncdcSvrs : List Interval := [⟨0, some 0⟩, ⟨1, none⟩]

theorem ncdc_fms_ok : NginxCert.methodCellsCover ncdcFms [] = true := by decide +kernel

theorem ncdc_bodys_ok : NginxCert.intervalsCover ncdcBodys = true := by decide +kernel

theorem ncdc_bools_ok : NginxCert.boolsCover ncdcHcls = true := by decide +kernel

theorem ncdc_bools2_ok : NginxCert.boolsCover ncdcHauths = true := by decide +kernel

theorem ncdc_addrs_ok : NginxCert.intervalsCover ncdcAddrs = true := by decide +kernel

theorem ncdc_svrs_ok : NginxCert.intervalsCover ncdcSvrs = true := by decide +kernel

/-- A list that misses a method cell does not cover: the kernel rejects it. -/
theorem ncdc_fms_bad : NginxCert.methodCellsCover [FinCofin.fin [.GET]] [] = false := by
  decide

theorem ncdc_bodys_bad : NginxCert.intervalsCover [⟨1, none⟩] = false := by decide

/-- The classes of each dimension of the enumeration cover it. -/
theorem ncdc_cover_m (m : Http.Method) : ∃ fm ∈ ncdcFms, fm.mem m :=
  NginxCert.methodCellsCover_spec ncdcFms [] ncdc_fms_ok m

theorem ncdc_cover_b (n : Nat) : ∃ b ∈ ncdcBodys, b.contains n = true :=
  NginxCert.intervalsCover_spec ncdcBodys ncdc_bodys_ok n

theorem ncdc_cover_c (x : Bool) : ∃ h ∈ ncdcHcls, h = x :=
  NginxCert.boolsCover_spec ncdcHcls ncdc_bools_ok x

theorem ncdc_cover_a (x : Bool) : ∃ h ∈ ncdcHauths, h = x :=
  NginxCert.boolsCover_spec ncdcHauths ncdc_bools2_ok x

theorem ncdc_cover_d (n : Nat) : ∃ b ∈ ncdcAddrs, b.contains n = true :=
  NginxCert.intervalsCover_spec ncdcAddrs ncdc_addrs_ok n

theorem ncdc_cover_s (n : Nat) : ∃ b ∈ ncdcSvrs, b.contains n = true :=
  NginxCert.intervalsCover_spec ncdcSvrs ncdc_svrs_ok n

/-- **The enumeration covers every request.** Every dimensions tuple of a request is in one cell
    of the cross product of the classes. -/
theorem ncdc_cover (rest : RestTuple) :
    ∃ cell ∈ NginxCert.crossProduct ncdcFms ncdcBodys ncdcHcls ncdcHauths ncdcAddrs ncdcSvrs,
      cell.mem rest :=
  NginxCert.crossProduct_cover ncdc_cover_m ncdc_cover_b ncdc_cover_c ncdc_cover_a
    ncdc_cover_d ncdc_cover_s rest

/-- A concrete cell of the enumeration — the method GET, a body of 100 bytes on, a content
    length, no credentials, an address up to 100, the server 0 — and the dimensions of a request
    in it. -/
def ncdcCell : NginxCert.DimCell :=
  NginxCert.DimCell.ofParts (FinCofin.fin [.GET]) ⟨100, none⟩ true false ⟨0, some 100⟩
    ⟨0, some 0⟩

def ncdcRest : RestTuple := (.GET, 150, true, false, 42, 0)

theorem ncdc_cell_contains :
    NginxCert.DimCell.contains ncdcCell ncdcRest = true := by decide +kernel

theorem ncdc_cell_mem : NginxCert.DimCell.mem ncdcCell ncdcRest :=
  NginxCert.DimCell.contains_iff ncdcCell ncdcRest |>.mp ncdc_cell_contains

theorem ncdc_cell_in : ncdcCell ∈
    NginxCert.crossProduct ncdcFms ncdcBodys ncdcHcls ncdcHauths ncdcAddrs ncdcSvrs :=
  NginxCert.mem_crossProduct (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
"""

DIM_THEOREMS = [
    "ncdc_fms_ok",
    "ncdc_bodys_ok",
    "ncdc_bools_ok",
    "ncdc_bools2_ok",
    "ncdc_addrs_ok",
    "ncdc_svrs_ok",
    "ncdc_fms_bad",
    "ncdc_bodys_bad",
    "ncdc_cover_m",
    "ncdc_cover_b",
    "ncdc_cover_c",
    "ncdc_cover_a",
    "ncdc_cover_d",
    "ncdc_cover_s",
    "ncdc_cover",
    "ncdc_cell_contains",
    "ncdc_cell_mem",
    "ncdc_cell_in",
]


class TestDimCells(unittest.TestCase):
    """
    The enumeration of the dimensions of a request other than the path into cells: the checks of
    the emitted classes (the method cells over `allMethods`, the interval lists tiling `[0, ∞)`,
    the boolean lists holding both values) decided by the kernel, a wrong list rejected, and the
    coverage of every `rest` by the cross product of the classes — `crossProduct_cover` applied
    as a term, and the membership of a concrete request in a concrete cell decided.
    """

    def test_dim_cells(self) -> None:
        report = run_lean_verification(
            "nginx_cert_dimcells", SOURCE_DIM, [(n, "DimCells", n) for n in DIM_THEOREMS]
        )
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)



# The constancy of the outcome reading on a dimension cell (`NginxCert.cellOutcome_congr`): the
# checks of the enumeration (`cellConstPs`) are decidable on the emitted cell and the components,
# a cell that straddles a body limit or two server indices fails them, and two tuples of
# dimensions of a cell give the same outcome of `cellOutcome` — the configuration is the
# two-server one of the cell-outcome reading, whose locations read the credentials, the body
# limit and the server.
HEADER_CONST = (
    "import DiffProve.NginxCert\nopen DiffProve\n"
    "open DiffProve.Http (LocationBlock selectLocation evalNginx evalServers hasNullByte"
    " HttpRequest HttpOutcome)\n"
    "open DiffProve.NginxSym\n"
)

SOURCE_CONST = HEADER_CONST + r"""
/-- Server 0: the exact location `/a` asks for credentials; the outcome is then 404 for a method
    the static module reads and 405 otherwise. Server 1: the exact location `/a` proxies to `u1`,
    over a body limit of 100 bytes. -/
def ncoLoc0 : LocationBlock :=
  { pathPrefix := "/a", kind := .exact, ctx := 7, requireAuth := true,
    rules := [{ allow := false, range := some (0, 0) }] }

def ncoLoc1 : LocationBlock :=
  { pathPrefix := "/a", kind := .exact, upstream := some "u1",
    maxBodyBytes := some 100, ctx := 5 }

def ncoServers : List (List LocationBlock) := [[ncoLoc0], [ncoLoc1]]

/-- The per-server guard lists, as in the cell-outcome reading: the guards are their own
    components, and the diagonal certificate of the slice test serves them again. -/
def ncoGs : List (List (DFA × Option LocationBlock)) :=
  [[(DFA.exactPath "/a", some ncoLoc0)], [(DFA.exactPath "/a", some ncoLoc1)]]

theorem nco_hguards : ∀ (s : Nat), s < ncoServers.length →
    NginxSym.dfaGuards (NginxSym.locationGuards (ncoServers.getD s [])) = some (ncoGs.getD s []) := by
  intro s hs
  have hlen2 : ncoServers.length = 2 := by rfl
  have hcase : s = 0 ∨ s = 1 := by omega
  rcases hcase with rfl | rfl <;> rfl

def ncoCert : ProductCert :=
  ⟨(DFA.exactPath "/a").partition, [[0, 0], [3, 3], [1, 1], [2, 2]],
    [[1, 2, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 3, 1], [1, 1, 1, 1, 1]]⟩

theorem nco_check : ProductCert.check ((ProductCert.concat ncoGs).map Prod.fst) ncoCert = true := by
  decide +kernel

theorem nco_hpslen : ncoGs.length = ncoServers.length := by rfl

theorem nco_hlen : ∀ (s : Nat), s < ncoServers.length →
    (ncoGs.getD s []).length = (ProductCert.serverSlice ncoGs s).length :=
  fun _ _ => rfl

theorem nco_hlang : ∀ (s : Nat) (hs : s < ncoServers.length) (j : Nat)
    (hj : j < (ncoGs.getD s []).length) (x : List Char),
    (ncoGs.getD s [])[j].1.accepts x =
      ((ProductCert.serverSlice ncoGs s)[j]'(by rw [← nco_hlen s hs]; exact hj)).1.accepts x ∧
    (ncoGs.getD s [])[j].2 =
      ((ProductCert.serverSlice ncoGs s)[j]'(by rw [← nco_hlen s hs]; exact hj)).2 :=
  fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem nco_hdirect : ∀ (s : Nat), s < ncoServers.length →
    (ncoServers.getD s []).all LocationBlock.isDirect = true := by
  intro s hs
  have hlen2 : ncoServers.length = 2 := by rfl
  have hcase : s = 0 ∨ s = 1 := by omega
  rcases hcase with rfl | rfl <;> decide

/-- **A cell of the enumeration**: the method GET, a body up to 99, no content length, no
    credentials, the address 1 (outside the rule range (0, 0)), the server 0 or 1. -/
def ncoCell0 : NginxCert.DimCell :=
  NginxCert.DimCell.ofParts (FinCofin.fin [.GET]) ⟨0, some 99⟩ false false ⟨1, some 1⟩ ⟨0, some 0⟩

def ncoCell1 : NginxCert.DimCell :=
  NginxCert.DimCell.ofParts (FinCofin.fin [.GET]) ⟨0, some 99⟩ false false ⟨1, some 1⟩ ⟨1, some 1⟩

/-- The checks of the enumeration hold on the cell: the method class is a singleton, the body
    interval does not straddle the limit of 100, the address interval does not straddle the rule
    range (0, 0), and the server interval is one index. -/
theorem nco_const0 : NginxCert.cellConstPs ncoGs ncoCell0 = true := by decide +kernel

theorem nco_const1 : NginxCert.cellConstPs ncoGs ncoCell1 = true := by decide +kernel

/-- A cell whose body interval straddles the limit of the location does not pass the check. -/
def ncoCellBad : NginxCert.DimCell :=
  NginxCert.DimCell.ofParts (FinCofin.fin [.GET]) ⟨0, some 150⟩ false false ⟨1, some 1⟩ ⟨0, some 0⟩

theorem nco_const_bad : NginxCert.cellConstPs ncoGs ncoCellBad = false := by decide

/-- A cell holding two server indices does not pass the check. -/
def ncoCellSrv : NginxCert.DimCell :=
  NginxCert.DimCell.ofParts (FinCofin.fin [.GET]) ⟨0, some 99⟩ false false ⟨1, some 1⟩ ⟨0, some 1⟩

theorem nco_const_srv : NginxCert.cellConstPs ncoGs ncoCellSrv = false := by decide

/-- Two tuples of dimensions of the cell for the server 1: bodies of 50 and of 99, both under
    the limit. -/
def ncoRestA : NginxSym.RestTuple := (.GET, 50, false, false, 1, 1)

def ncoRestB : NginxSym.RestTuple := (.GET, 99, false, false, 1, 1)

theorem nco_memA : ncoCell1.mem ncoRestA :=
  (NginxCert.DimCell.contains_iff ncoCell1 ncoRestA).mp (by decide +kernel)

theorem nco_memB : ncoCell1.mem ncoRestB :=
  (NginxCert.DimCell.contains_iff ncoCell1 ncoRestB).mp (by decide +kernel)

/-- **The outcome reading is constant on the cell**: the two tuples give the same outcome. -/
theorem nco_congr : NginxCert.cellOutcome ncoGs ncoCert 3 ncoRestA =
    NginxCert.cellOutcome ncoGs ncoCert 3 ncoRestB :=
  NginxCert.cellOutcome_congr 3 ncoCell1 ncoRestA ncoRestB nco_const1 nco_memA nco_memB

/-- The outcome of the cell for the server 1: the location proxies to `u1`, the bodies are under
    the limit: the proxy, and 401 for the server 0 without credentials. -/
theorem nco_outcomeA : NginxCert.cellOutcome ncoGs ncoCert 3 ncoRestA =
    HttpOutcome.proxyPass "u1" 5 := by decide +kernel

theorem nco_outcome_congr : NginxCert.cellOutcome ncoGs ncoCert 3 ncoRestB =
    HttpOutcome.proxyPass "u1" 5 := by
  rw [← nco_congr, nco_outcomeA]

/-- The reading of the evaluation on a request of the cell agrees with the constant outcome. -/
def ncoReqA : NginxSym.SymHttpRequest :=
  { path := ['/', 'a'], method := .GET, bodySize := 50, hasContentLength := false,
    hasAuth := false, clientAddr := 1, server := 1 }

def ncoReqB : NginxSym.SymHttpRequest :=
  { path := ['/', 'a'], method := .GET, bodySize := 99, hasContentLength := false,
    hasAuth := false, clientAddr := 1, server := 1 }

theorem nco_eval_read (r : HttpRequest) (hnb : hasNullByte r.path = false) (i : Nat)
    (hi : ProductCert.runFrom ncoCert 0 r.path.toList = i) :
    evalServers ncoServers r =
      NginxCert.cellOutcome ncoGs ncoCert i
        (RequestCore.rest (RequestCore.of r)) :=
  NginxCert.cellOutcome_read nco_check nco_hguards nco_hpslen nco_hlen nco_hlang nco_hdirect
    r hnb i hi

example : evalServers ncoServers ncoReqA.toHttpRequest = HttpOutcome.proxyPass "u1" 5 := by
  rw [nco_eval_read ncoReqA.toHttpRequest (by decide +kernel) 3 (by decide +kernel)]
  have hr : RequestCore.rest (RequestCore.of ncoReqA.toHttpRequest) = ncoRestA := by rfl
  rw [hr, nco_outcomeA]

example : evalServers ncoServers ncoReqB.toHttpRequest = HttpOutcome.proxyPass "u1" 5 := by
  rw [nco_eval_read ncoReqB.toHttpRequest (by decide +kernel) 3 (by decide +kernel)]
  have hr : RequestCore.rest (RequestCore.of ncoReqB.toHttpRequest) = ncoRestB := by rfl
  rw [hr, nco_outcome_congr]
"""

CONST_THEOREMS = [
    "nco_hguards",
    "nco_check",
    "nco_hpslen",
    "nco_hlen",
    "nco_hlang",
    "nco_hdirect",
    "nco_const0",
    "nco_const1",
    "nco_const_bad",
    "nco_const_srv",
    "nco_memA",
    "nco_memB",
    "nco_congr",
    "nco_outcomeA",
    "nco_outcome_congr",
    "nco_eval_read",
]


class TestCellConst(unittest.TestCase):
    """
    The constancy of the outcome reading on a dimension cell: the checks of the enumeration
    (`NginxCert.cellConstPs`) decided by the kernel on the emitted cell and the components of the
    two-server configuration, a cell straddling the body limit or two server indices rejected,
    and `NginxCert.cellOutcome_congr` applied as a term — the two dimension tuples of the cell
    give the same outcome — decided against the outcomes the evaluation gives.
    """

    def test_cell_const(self) -> None:
        report = run_lean_verification(
            "nginx_cert_cellconst", SOURCE_CONST, [(n, "DimConst", n) for n in CONST_THEOREMS]
        )
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)



# The region of a change or of an exception, read per field (`Intent.NgHeader.regionIn`,
# `Intent.NgHeader.regionIn_eq`, `Intent.NgChange.regionIn_eq`): membership in the region of a
# header is exactly the per-field test of the emitted request, without the kernel ever building
# the set, and the region of a change is the header minus the exceptions. The tests decide the
# per-field test on a handcrafted header — a request of it, and one refused by each field — and
# apply the two equalities as terms, the change membership proved through them, one request
# excluded by an exception of its own header.
HEADER_REGION = (
    "import DiffProve.NginxCert\nopen DiffProve\nopen DiffProve.Intent\n"
    "open DiffProve.Http (HttpRequest)\nopen DiffProve.NginxSym\n"
)

SOURCE_REGION = HEADER_REGION + r"""
/-- A small change header: the exact path `/a` on server 0, the method GET, without credentials,
    a body over 10 and up to 99 bytes, any client address. -/
def nriHeader : NgHeader :=
  { servers := some [0], paths := [(false, "/a")], methods := some ["GET"],
    authenticated := some false, largerThan := some 10, upTo := some 99, clients := none }

/-- A request of the header: a GET to `/a`, a body of 50 bytes, no credentials, address 1,
    server 0. -/
def nriReqOk : NginxSym.SymHttpRequest :=
  { path := ['/', 'a'], method := .GET, bodySize := 50, hasContentLength := false,
    hasAuth := false, clientAddr := 1, server := 0 }

/-- One request per field of the header, each refused by it. -/
def nriReqBad : NginxSym.SymHttpRequest :=
  { nriReqOk with path := ['/', 'b'] }

def nriReqBig : NginxSym.SymHttpRequest :=
  { nriReqOk with bodySize := 150 }

def nriReqAuth : NginxSym.SymHttpRequest :=
  { nriReqOk with hasAuth := true }

def nriReqSrv : NginxSym.SymHttpRequest :=
  { nriReqOk with server := 1 }

def nriReqFar : NginxSym.SymHttpRequest :=
  { nriReqOk with clientAddr := 4294967296 }

/-- The per-field test of the header, decided on the requests above. -/
theorem nri_in : nriHeader.regionIn 1 nriReqOk.toHttpRequest = true := by decide +kernel

theorem nri_path : nriHeader.regionIn 1 nriReqBad.toHttpRequest = false := by decide

theorem nri_body : nriHeader.regionIn 1 nriReqBig.toHttpRequest = false := by decide

theorem nri_auth : nriHeader.regionIn 1 nriReqAuth.toHttpRequest = false := by decide

theorem nri_srv : nriHeader.regionIn 1 nriReqSrv.toHttpRequest = false := by decide

theorem nri_addr : nriHeader.regionIn 1 nriReqFar.toHttpRequest = false := by decide

/-- **Membership read per field**, applied as a term: the kernel never builds the region. -/
theorem nri_eq (r : HttpRequest) :
    ReqMem (nriHeader.region 1) r ↔ nriHeader.regionIn 1 r = true :=
  NgHeader.regionIn_eq 1 nriHeader r

theorem nri_mem : ReqMem (nriHeader.region 1) nriReqOk.toHttpRequest :=
  (nri_eq nriReqOk.toHttpRequest).mpr (by decide +kernel)

/-- A change over the header, its exception the prefix `/admin`: the request of the header is in
    the region of the change. -/
def nriExcept : NgHeader := { paths := [(true, "/admin")] }

def nriChange : NgChange :=
  { header := nriHeader, excepts := [nriExcept], claim := .outcomes [] [], isPartial := false }

theorem nri_change_mem : ReqMem (nriChange.region 1) nriReqOk.toHttpRequest :=
  (NgChange.regionIn_eq 1 nriChange nriReqOk.toHttpRequest).mpr
    ⟨by decide +kernel, fun e he => by
      simp only [nriChange] at he
      rcases List.mem_cons.1 he with rfl | he
      · decide +kernel
      · cases he⟩

/-- A change whose header is the prefix `/a` and whose exception is the exact `/a`: the request of
    the header is in the region of the header and in the exception, so it is not in the region of
    the change. -/
def nriChange2 : NgChange :=
  { header := { servers := some [0], paths := [(true, "/a")] },
    excepts := [{ paths := [(false, "/a")] }], claim := .outcomes [] [], isPartial := false }

theorem nri_change2_not : ¬ReqMem (nriChange2.region 1) nriReqOk.toHttpRequest := by
  intro hmem
  have hc := (NgChange.regionIn_eq 1 nriChange2 nriReqOk.toHttpRequest).mp hmem
  have hf := hc.2 ({ paths := [(false, "/a")] } : NgHeader) (by simp [nriChange2])
  have ht : ({ paths := [(false, "/a")] } : NgHeader).regionIn 1 nriReqOk.toHttpRequest = true :=
    by decide +kernel
  rw [hf] at ht
  cases ht
"""

REGION_THEOREMS = [
    "nri_in",
    "nri_path",
    "nri_body",
    "nri_auth",
    "nri_srv",
    "nri_addr",
    "nri_eq",
    "nri_mem",
    "nri_change_mem",
    "nri_change2_not",
]


class TestRegionIn(unittest.TestCase):
    """
    The region of a change read per field: the per-field test (`Intent.NgHeader.regionIn`) decided
    on a handcrafted header — a request of it, and one refused by the path, the body, the
    credentials, the server or the address — the membership equality
    (`Intent.NgHeader.regionIn_eq`) applied as a term, and the change equality
    (`Intent.NgChange.regionIn_eq`) through which a request in an exception of its own header is
    out of the region of the change.
    """

    def test_region_in(self) -> None:
        report = run_lean_verification(
            "nginx_cert_regionin", SOURCE_REGION, [(n, "RegionIn", n) for n in REGION_THEOREMS]
        )
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)



# The obligation assembled from the verdicts per cell (`NginxCert.ngDecides_cells`): an
# enumeration of cells that covers every dimensions tuple, and per cell per product state the
# disjunction — the outcome of the cell covers `allowed`, or no valid request of the set is in the
# cell at that state — gives the obligation `Intent.NgDecides`. The test instantiates it on the
# one-server configuration with the full enumeration of the cells and a set no request is in:
# every cell takes its second disjunct.
HEADER_ASM = (
    "import DiffProve.NginxCert\nimport DiffProve.Cli\nopen DiffProve\n"
    "open DiffProve.Http (LocationBlock evalServers HttpRequest)\n"
    "open DiffProve.NginxSym\n"
)

SOURCE_ASM = HEADER_ASM + r"""
/-- The configuration of the outcome reading, as a list with one server: one exact location that
    returns 201 under the context 3. -/
def nraLoc : LocationBlock :=
  { pathPrefix := "/a", kind := .exact, returnStatus := some 201, ctx := 3 }

def nraServers : List (List LocationBlock) := [[nraLoc]]

def nraCert : ProductCert :=
  ⟨(DFA.exactPath "/a").partition, [[0], [3], [1], [2]],
    [[1, 2, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 3, 1], [1, 1, 1, 1, 1]]⟩

def nraPs : List (List (DFA × Option LocationBlock)) :=
  [[(DFA.exactPath "/a", some nraLoc)]]

theorem nra_check : ProductCert.check ((ProductCert.concat nraPs).map Prod.fst) nraCert = true := by
  decide +kernel

theorem nra_hguards : ∀ (s : Nat), s < nraServers.length →
    NginxSym.dfaGuards (NginxSym.locationGuards (nraServers.getD s [])) = some (nraPs.getD s []) := by
  intro s hs
  have hlen1 : nraServers.length = 1 := by rfl
  have hcase : s = 0 := by omega
  subst hcase
  rfl

theorem nra_hpslen : nraPs.length = nraServers.length := by rfl

theorem nra_hlen : ∀ (s : Nat), s < nraServers.length →
    (nraPs.getD s []).length = (ProductCert.serverSlice nraPs s).length :=
  fun _ _ => rfl

theorem nra_hlang : ∀ (s : Nat) (hs : s < nraServers.length) (j : Nat)
    (hj : j < (nraPs.getD s []).length) (x : List Char),
    (nraPs.getD s [])[j].1.accepts x =
      ((ProductCert.serverSlice nraPs s)[j]'(by rw [← nra_hlen s hs]; exact hj)).1.accepts x ∧
    (nraPs.getD s [])[j].2 =
      ((ProductCert.serverSlice nraPs s)[j]'(by rw [← nra_hlen s hs]; exact hj)).2 :=
  fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem nra_hdirect : ∀ (s : Nat), s < nraServers.length →
    (nraServers.getD s []).all LocationBlock.isDirect = true := by
  intro s hs
  have hlen1 : nraServers.length = 1 := by rfl
  have hcase : s = 0 := by omega
  subst hcase
  decide

/-- The classes of the methods of the enumeration: the seven known methods and the `other` of no
    name as singletons, the cofinite cell of the `other` names; the body size and the client
    address up to 100 and from 101 on; both content lengths; both credential values; the server 0
    and the indices from 1 on. -/
def nraFms : List (FinCofin Http.Method) :=
  [FinCofin.fin [.GET], FinCofin.fin [.POST], FinCofin.fin [.PUT], FinCofin.fin [.DELETE],
   FinCofin.fin [.HEAD], FinCofin.fin [.OPTIONS], FinCofin.fin [.PATCH],
   FinCofin.cofin NginxCert.allMethods]

def nraBodys : List Interval := [⟨0, some 99⟩, ⟨100, none⟩]

def nraHcls : List Bool := [true, false]

def nraHauths : List Bool := [false, true]

def nraAddrs : List Interval := [⟨0, some 100⟩, ⟨101, none⟩]

def nraSvrs : List Interval := [⟨0, some 0⟩, ⟨1, none⟩]

theorem nra_fms_ok : NginxCert.methodCellsCover nraFms [] = true := by decide +kernel

theorem nra_bodys_ok : NginxCert.intervalsCover nraBodys = true := by decide +kernel

theorem nra_bools_ok : NginxCert.boolsCover nraHcls = true := by decide +kernel

theorem nra_bools2_ok : NginxCert.boolsCover nraHauths = true := by decide +kernel

theorem nra_addrs_ok : NginxCert.intervalsCover nraAddrs = true := by decide +kernel

theorem nra_svrs_ok : NginxCert.intervalsCover nraSvrs = true := by decide +kernel

theorem nra_cover_m (m : Http.Method) : ∃ fm ∈ nraFms, fm.mem m :=
  NginxCert.methodCellsCover_spec nraFms [] nra_fms_ok m

theorem nra_cover_b (n : Nat) : ∃ b ∈ nraBodys, b.contains n = true :=
  NginxCert.intervalsCover_spec nraBodys nra_bodys_ok n

theorem nra_cover_c (x : Bool) : ∃ h ∈ nraHcls, h = x :=
  NginxCert.boolsCover_spec nraHcls nra_bools_ok x

theorem nra_cover_a (x : Bool) : ∃ h ∈ nraHauths, h = x :=
  NginxCert.boolsCover_spec nraHauths nra_bools2_ok x

theorem nra_cover_d (n : Nat) : ∃ b ∈ nraAddrs, b.contains n = true :=
  NginxCert.intervalsCover_spec nraAddrs nra_addrs_ok n

theorem nra_cover_s (n : Nat) : ∃ b ∈ nraSvrs, b.contains n = true :=
  NginxCert.intervalsCover_spec nraSvrs nra_svrs_ok n

theorem nra_cover (rest : RestTuple) :
    ∃ cell ∈ NginxCert.crossProduct nraFms nraBodys nraHcls nraHauths nraAddrs nraSvrs,
      cell.mem rest :=
  NginxCert.crossProduct_cover nra_cover_m nra_cover_b nra_cover_c nra_cover_a
    nra_cover_d nra_cover_s rest

/-- **The obligation from the verdicts per cell, instantiated.** An obligation about a set no
    request is in: every cell of the enumeration takes its second disjunct, no valid request of
    the set being in any of them. The assembly theorem applied as a term, the enumeration cover
    from the decided checks, the null-byte side condition by `Cli.Sendable_no_null`. -/
theorem nra_decides :
    Intent.NgDecides DiffProve.Cli.Sendable (evalServers nraServers) SymSet.empty [] :=
  NginxCert.ngDecides_cells nra_check nra_hguards nra_hpslen nra_hlen nra_hlang nra_hdirect
    (fun _ h => DiffProve.Cli.Sendable_no_null h) SymSet.empty []
    (NginxCert.crossProduct nraFms nraBodys nraHcls nraHauths nraAddrs nraSvrs)
    nra_cover
    (fun _ _ _ _ _ _ =>
      Or.inr (fun ⟨_r, _hv, hmem, _hc, _hr⟩ => absurd hmem (SymSet.mem_empty _)))
"""

ASM_THEOREMS = [
    "nra_check",
    "nra_hguards",
    "nra_hpslen",
    "nra_hlen",
    "nra_hlang",
    "nra_hdirect",
    "nra_fms_ok",
    "nra_bodys_ok",
    "nra_bools_ok",
    "nra_bools2_ok",
    "nra_addrs_ok",
    "nra_svrs_ok",
    "nra_cover_m",
    "nra_cover_b",
    "nra_cover_c",
    "nra_cover_a",
    "nra_cover_d",
    "nra_cover_s",
    "nra_cover",
    "nra_decides",
]


class TestCellsAssembly(unittest.TestCase):
    """
    The obligation assembled from the verdicts per cell (`NginxCert.ngDecides_cells`) on the
    one-server configuration: the full enumeration of the dimension cells covers every dimensions
    tuple (`crossProduct_cover` from the decided checks), and with a set no request is in every
    cell takes its second disjunct — no valid request of the set in it — giving the obligation.
    """

    def test_cells_assembly(self) -> None:
        report = run_lean_verification(
            "nginx_cert_assembly", SOURCE_ASM, [(n, "CellsAssembly", n) for n in ASM_THEOREMS]
        )
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)


# The rest side of the membership analysis: the per-field checks decided on handcrafted data,
# the region and cell facts and the path bridges applied as terms, and the rest refutation
# `NginxCert.ngDecides_restEmpty` on the one-server configuration.
HEADER_REST = (
    "import DiffProve.NginxCert\nimport DiffProve.Cli\nopen DiffProve\n"
    "open DiffProve.Http (LocationBlock HttpRequest)\n"
    "open DiffProve.NginxSym\n"
)

SOURCE_REST = HEADER_REST + r"""
/-- A finite cell: GET, body size up to 9, no content length, no credentials, address up to 9,
    server 0. -/
def nrxCellFin : NginxCert.DimCell :=
  NginxCert.DimCell.ofParts (FinCofin.fin [.GET]) ⟨0, some 9⟩ true false ⟨0, some 9⟩ ⟨0, some 0⟩

/-- A cell whose server interval misses server 0. -/
def nrxCellNoSrv : NginxCert.DimCell :=
  NginxCert.DimCell.ofParts (FinCofin.fin [.GET]) ⟨0, some 9⟩ true false ⟨0, some 9⟩ ⟨1, none⟩

/-- A cell whose body interval misses the header's upper end. -/
def nrxCellBody : NginxCert.DimCell :=
  NginxCert.DimCell.ofParts (FinCofin.fin [.GET]) ⟨10, some 20⟩ true false ⟨0, some 9⟩ ⟨0, some 0⟩

/-- The header: server 0, method GET. -/
def nrxHdr : Intent.NgHeader := { servers := some [0], methods := some ["GET"] }

/-- The header with a body upper end. -/
def nrxHdrBody : Intent.NgHeader := { upTo := some 9 }

/-- The exception: method POST. -/
def nrxExcMethods : Intent.NgHeader := { methods := some ["POST"] }

/-- The exception: server 1. -/
def nrxExcSrv : Intent.NgHeader := { servers := some [1] }

/-- The exception: credentials true. -/
def nrxExcAuth : Intent.NgHeader := { authenticated := some true }

/-- The exception: body over 5. -/
def nrxExcBody : Intent.NgHeader := { largerThan := some 5 }

/-- The exception: clients over 4. -/
def nrxExcClients : Intent.NgHeader := { clients := some [{ lo := 5, hi := 50 }] }

/-- A request on server 0, method GET, address 2, body size 3. -/
def nrxReq : HttpRequest := {
  path := "/a/x", method := .GET, bodySize := 3, hasAuth := false, hasContentLength := true,
  env := {
    regex := fun _ => false
    server := 0
    world := {
      clientAddr := 2
      fileExists := fun _ => false
      dirExists := fun _ => false
      requestUri := "/"
      regexAt := fun _ _ => false
    }
  }
}

/-! #### The per-field checks, decided by the kernel -/

/-- Server 0 in the cell and in the header, out of no exception: the check is empty. -/
theorem nrx_srv_empty : NginxCert.serverLeafEmpty 1 nrxCellFin (some [0]) (some [0]) = true :=
  by decide +kernel

/-- Server 0 out of the exception's list: a witness, the check is not empty. -/
theorem nrx_srv_not_empty :
    NginxCert.serverLeafEmpty 1 nrxCellFin (some [0]) (some [1]) = false := by decide +kernel

/-- The cell's server interval misses every index below 1: empty. -/
theorem nrx_srv_nosrv :
    NginxCert.serverLeafEmpty 1 nrxCellNoSrv (some [0]) none = true := by decide +kernel

/-- The cell's credentials value is the header's and differs from the exception's: empty. -/
theorem nrx_auth_empty :
    NginxCert.authLeafEmpty nrxCellFin (some false) (some false) = true ∧
    NginxCert.authLeafEmpty nrxCellFin (some false) (some true) = false ∧
    NginxCert.authLeafEmpty nrxCellFin none (some true) = false ∧
    NginxCert.authLeafEmpty nrxCellFin (some true) (some false) = true := by
  decide +kernel

/-- The candidates of the finite method cell: GET passes the header and the exception refuses
    it, so the check is empty; with the exception refusing POST, GET passes, so it is not. -/
theorem nrx_meth_empty :
    NginxCert.methodLeafEmpty nrxCellFin (some ["GET"]) (some ["GET"]) [] = true ∧
    NginxCert.methodLeafEmpty nrxCellFin (some ["GET"]) (some ["POST"]) [] = false ∧
    NginxCert.methodLeafEmpty nrxCellFin none (some ["POST"]) [] = false := by
  decide +kernel

/-- The body atoms: the header's upper end 9 and the cell's interval `[0, 9]` are consistent,
    but the cell `[10, 20]` against the header's `≤ 9` is empty; the exception's `> 5` against
    the cell `[10, 20]` is empty too. -/
theorem nrx_body_empty :
    NginxCert.bodyLeafEmpty none none none none nrxCellFin = false ∧
    NginxCert.bodyLeafEmpty none (some 9) none none nrxCellBody = true ∧
    NginxCert.bodyLeafEmpty none none (some 5) none nrxCellBody = true ∧
    NginxCert.bodyLeafEmpty none none (some 5) none nrxCellFin = false := by decide +kernel

/-- The client atoms: the exception's clients over 4 against the header's `[10, 20]` and the
    cell's `[0, 4]` on both sides are empty; the exception's clients over 5 against the cell
    `[0, 4]` alone is not. -/
theorem nrx_clients_empty :
    NginxCert.clientsLeafEmpty (some [{ lo := 10, hi := 20 }]) (some [{ lo := 0, hi := 4 }])
      nrxCellFin = true ∧
    NginxCert.clientsLeafEmpty none (some [{ lo := 5, hi := 50 }]) nrxCellFin = false ∧
    NginxCert.clientsLeafEmpty none none nrxCellFin = false := by decide +kernel

/-- The checks of a leaf with the exception: all five fields empty. -/
theorem nrx_cons_check :
    NginxCert.restLeafEmptyCons 1 nrxCellNoSrv nrxHdr nrxExcSrv [] = true :=
  by decide +kernel

/-- One field not empty makes the leaf's checks not empty. -/
theorem nrx_cons_not_empty :
    NginxCert.restLeafEmptyCons 1 nrxCellFin nrxHdr nrxExcMethods [] = false :=
  by decide +kernel

/-! #### The region and cell facts, and the path bridges -/

theorem nrx_region_facts :
    (Http.strStartsWith nrxReq.path "/" = true ∧
      decide (nrxReq.world.clientAddr ≤ Intent.maxIp) = true ∧
      decide (nrxReq.server < 1) = true ∧
      Intent.serversIn (some [0]) nrxReq = true ∧
      (if ([] : List (Bool × String)).isEmpty then true
        else [].any (fun p => Intent.pathIn p nrxReq)) = true ∧
      Intent.methodsIn (some ["GET"]) nrxReq = true ∧
      Intent.authIn none nrxReq = true ∧
      Intent.bodyIn none none nrxReq = true ∧
      Intent.clientsIn none nrxReq = true) :=
  NginxCert.regionIn_facts 1 nrxHdr nrxReq (by decide +kernel)

theorem nrx_cell_facts :
    nrxCellFin.method.mem nrxReq.method ∧
    nrxCellFin.bodyInterval.contains nrxReq.bodySize = true ∧
    nrxCellFin.hasCL = nrxReq.hasContentLength ∧
    nrxCellFin.hasAuth = nrxReq.hasAuth ∧
    nrxCellFin.addrInterval.contains nrxReq.world.clientAddr = true ∧
    nrxCellFin.serverInterval.contains nrxReq.server = true :=
  NginxCert.cellMem_facts nrxCellFin nrxReq
    ((NginxCert.DimCell.contains_iff nrxCellFin
        (NginxSym.RequestCore.rest (NginxSym.RequestCore.of nrxReq))).1
      (by decide +kernel))

example : Intent.pathIn (true, "/a") nrxReq = (DFA.prefixPath "/a").accepts nrxReq.path.toList :=
  NginxCert.pathIn_prefix "/a" nrxReq

example : Intent.pathIn (false, "/a/x") nrxReq = (DFA.exactPath "/a/x").accepts nrxReq.path.toList :=
  NginxCert.pathIn_exact "/a/x" nrxReq

example : Http.strStartsWith nrxReq.path "/" =
    (DFA.prefixPath "/").accepts nrxReq.path.toList :=
  NginxCert.startsWithSlash_accepts nrxReq

theorem nrx_path_bridges_decide :
    Intent.pathIn (true, "/a") nrxReq = true ∧
    Intent.pathIn (false, "/a/x") nrxReq = true ∧
    Intent.pathIn (true, "/b") nrxReq = false := by decide +kernel

theorem nrx_leaf_paths_decide :
    NginxCert.leafPaths (DFA.exactPath "/a/x") (DFA.prefixPath "/") [] []
      nrxReq.path.toList = true := by decide +kernel

/-! #### The rest refutation -/

/-- The change: the header of `nrxHdr`, no exceptions. -/
def nrxChange : Intent.NgChange :=
  { header := nrxHdr, excepts := [], claim := .outcomes [] [], isPartial := false }

/-- **The rest refutation, instantiated.** The cell whose server interval misses server 0 has no
    valid request of the region of the change in it: the server field of the header's region and
    of the cell are unsatisfiable, and `ngDecides_restEmpty` gives the refutation. -/
theorem nrx_rest_empty :
    ¬ ∃ r, DiffProve.Cli.Sendable r ∧
        Intent.ReqMem (Intent.NgChange.region 1 nrxChange) r ∧
        nrxCellNoSrv.mem (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) :=
  NginxCert.ngDecides_restEmpty 1 nrxChange nrxCellNoSrv []
    (fun _ _ => List.not_mem_nil)
    (by decide +kernel)

/-- The body field refutes too: the cell `[10, 20]` against the header's `≤ 9`. -/
theorem nrx_rest_empty_body :
    NginxCert.restLeafEmptyNoExn 1 nrxCellBody nrxHdrBody [] = true := by decide +kernel
"""

REST_THEOREMS = [
    "nrx_srv_empty",
    "nrx_srv_not_empty",
    "nrx_srv_nosrv",
    "nrx_auth_empty",
    "nrx_meth_empty",
    "nrx_body_empty",
    "nrx_clients_empty",
    "nrx_cons_check",
    "nrx_cons_not_empty",
    "nrx_region_facts",
    "nrx_cell_facts",
    "nrx_path_bridges_decide",
    "nrx_leaf_paths_decide",
    "nrx_rest_empty",
    "nrx_rest_empty_body",
]


class TestRestMembership(unittest.TestCase):
    """
    The rest side of the membership analysis: the per-field checks decided on handcrafted
    headers, exceptions and cells, the region and cell facts and the path bridges applied as
    terms, and the rest refutation `NginxCert.ngDecides_restEmpty` on the one-server
    configuration with a cell no request of the region is in.
    """

    def test_rest_membership(self) -> None:
        report = run_lean_verification(
            "nginx_cert_rest", SOURCE_REST, [(n, "RestMembership", n) for n in REST_THEOREMS]
        )
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)


PATH_EXTRACT = """\
import DiffProve.NginxCert
open DiffProve
#eval show IO Unit from do
  let ds : List (Nat × String × DFA) :=
    [(0, "guard", DFA.exactPath "/x"), (1, "hdr", DFA.exactPath "/a"), (2, "neg", DFA.prefixPath "/zz")]
  for (gi, name, d) in ds do
    let bounds := d.partition.bounds.map Char.toNat
    let accepts := d.accept.toList.map (fun b => if b then 1 else 0)
    let rows := d.trans.toList.map (·.toList)
    IO.println s!"EXTRACT|0|{gi}|{name}|{bounds}|{d.numStates}|{d.start}|{accepts}|{rows}"
"""

# The static part of the generated file: the change, the cell, the leaf-emptiness decisions, the
# bridges of the components and the refutation. The build method prepends the header and the
# generated tables (partition, components, certificates, markings).
SOURCE_PATH = r"""
/-! #### The change and the cell

The change: the path of the header is exactly `/a`; its only exception refuses the prefix `/zz`.
The cell: GET, body size up to 9, content length, no credentials, address up to 9, server 0. -/

def nrxChangeP : Intent.NgChange :=
  { header := { paths := [(false, "/a")] },
    excepts := [{ paths := [(true, "/zz")] }],
    claim := .outcomes [] [],
    isPartial := false }

def nrxCellP : NginxCert.DimCell :=
  NginxCert.DimCell.ofParts (FinCofin.fin [.GET]) ⟨0, some 9⟩ true false ⟨0, some 9⟩ ⟨0, some 0⟩

/-- The path fields of the first exception of the change. -/
theorem nrx_exn_paths : NginxCert.ngExnPaths nrxChangeP = [(true, "/zz")] := rfl

/-- The rest check of the leaf of the change: the exception has no rest field, so every check of
    the case analysis is `true`. -/
theorem nrx_rest_for : NginxCert.restLeafEmptyFor 1 nrxCellP nrxChangeP [] = true :=
  by decide +kernel

/-! #### The leaf-emptiness of the joint product -/

theorem nrx_leaf0 :
    NginxCert.pathLeafEmpty pcJs0 1 1 pcCJ0 pc_closed0 = true := by decide +kernel

/-- The negative control: the run of `/a` ends at the state `1` of the certificate (the states of
    the product are numbered in discovery order), the header's path accepts it and the exception's
    refuses it, so the joint state of `/a` is a leaf at `1`. -/
theorem nrx_leaf1 :
    NginxCert.pathLeafEmpty pcJs1 1 1 pcCJ1 pc_closed1 = false := by decide +kernel

/-! #### The bridges of the components of the joint product -/

/-- The certificate component accepts exactly the words whose run of the certificate ends at the
    marked state. -/
theorem nrx_hcert0 (w : List Char) (hw : ProductCert.runFrom pcC 0 w = 0) :
    (pcJs0[0]'(by decide)).accepts w = true := by
  have h1 : (pcJs0[0]'(by decide)) =
      ProductCert.certDFA pcC 0 (ProductCert.check_nonempty pc_check) := rfl
  rw [h1, ProductCert.certDFA_accepts pc_check 0 w]
  simp [hw]

/-- The retabulation of the automaton that accepts every word accepts every word. -/
theorem nrx_const_true (w : List Char) :
    (ProductCert.retab pcP 1 (by decide) pcTrueAcc pcTrueTr).accepts w = true := by
  have hbridge : (ProductCert.retab pcP 1 (by decide) pcTrueAcc pcTrueTr).accepts w =
      DFA.univ.accepts w :=
    ProductCert.retab_accepts DFA.univ pcP (by decide +kernel) 1 (by decide)
      (by rfl) (by rfl) pcTrueAcc pcTrueTr
      (by decide +kernel) (by decide +kernel) (by decide +kernel) w
  rw [hbridge]
  exact DFA.accepts_const true w

theorem nrx_hnorm (r : HttpRequest) (_ : Cli.Sendable r) :
    (pcJs0[1]'(by decide)).accepts r.path.toList = true :=
  nrx_const_true r.path.toList

theorem nrx_hslash (r : HttpRequest) (_ : Http.strStartsWith r.path "/" = true) :
    (pcJs0[2]'(by decide)).accepts r.path.toList = true :=
  nrx_const_true r.path.toList

/-- The bridge of the header's path component to the exact path `/a`. -/
theorem nrx_hdr_bridge (x : List Char) :
    pcHdrD.accepts x = (DFA.exactPath "/a").accepts x :=
  ProductCert.retab_accepts (DFA.exactPath "/a") pcP (by decide +kernel) 4 (by decide)
    (by rfl) (by rfl) pcHdrDAcc pcHdrDTr
    (by decide +kernel) (by decide +kernel) (by decide +kernel) x

theorem nrx_hhdr (r : HttpRequest)
    (hp : (if nrxChangeP.header.paths.isEmpty then true
          else nrxChangeP.header.paths.any (fun p => Intent.pathIn p r)) = true) :
    ∃ (q : Nat) (hq : q < 1), (pcJs0[3 + q]'(by have h5 : pcJs0.length = 5 := rfl; omega)).accepts r.path.toList = true := by
  have hred : (if nrxChangeP.header.paths.isEmpty then true
      else nrxChangeP.header.paths.any (fun p => Intent.pathIn p r))
      = Intent.pathIn (false, "/a") r := by simp [nrxChangeP]
  have hpin : Intent.pathIn (false, "/a") r = true := by rwa [hred] at hp
  have heq : r.path.toList = "/a".toList := by
    have hpi : Intent.pathIn (false, "/a") r = decide (r.path.toList = "/a".toList) := rfl
    rw [hpi] at hpin
    rwa [decide_eq_true_eq] at hpin
  refine ⟨0, by decide, ?_⟩
  show pcHdrD.accepts r.path.toList = true
  rw [nrx_hdr_bridge]
  exact (DFA.accepts_exactPath "/a" r.path.toList).2 heq

/-- The bridge of the exception's path component to the prefix `/zz`. -/
theorem nrx_neg_bridge (x : List Char) :
    pcNegD.accepts x = (DFA.prefixPath "/zz").accepts x :=
  ProductCert.retab_accepts (DFA.prefixPath "/zz") pcP (by decide +kernel) 5 (by decide)
    (by rfl) (by rfl) pcNegDAcc pcNegDTr
    (by decide +kernel) (by decide +kernel) (by decide +kernel) x

theorem nrx_hneg (r : HttpRequest)
    (hall : ∀ p ∈ NginxCert.ngExnPaths nrxChangeP, Intent.pathIn p r = false) :
    ∀ (q : Nat) (hq : q < 1), (pcJs0[3 + 1 + q]'(by have h5 : pcJs0.length = 5 := rfl; omega)).accepts r.path.toList = false := by
  have hpin : Intent.pathIn (true, "/zz") r = false := by
    have hmem : (true, "/zz") ∈ NginxCert.ngExnPaths nrxChangeP := by
      rw [nrx_exn_paths]
      simp
    exact hall (true, "/zz") hmem
  have href : (DFA.prefixPath "/zz").accepts r.path.toList = false := by
    rw [← NginxCert.pathIn_prefix "/zz" r]
    exact hpin
  intro q hq
  have hq0 : q = 0 := by omega
  subst hq0
  show pcNegD.accepts r.path.toList = false
  rw [nrx_neg_bridge]
  exact href

/-! #### The refutation -/

/-- **The path-side refutation, instantiated.** No request that a client can send is in the region
    of the change (its path is exactly `/a`), in the cell, with the run of the location certificate
    ending at the state `0`: the only path of the region is `/a`, and its run ends at the state
    `1`; the joint leaf product has no leaf under the closed marking at the state `0`, the rest
    checks of the leaf are empty. -/
theorem nrx_path_refutes :
    ¬ ∃ r, Cli.Sendable r ∧ Intent.ReqMem (Intent.NgChange.region 1 nrxChangeP) r ∧
        nrxCellP.mem (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) ∧
        ProductCert.runFrom pcC 0 r.path.toList = 0 :=
  NginxCert.ngDecides_cellEmpty 1 nrxChangeP nrxCellP [] pcC 0
    (fun _ _ => List.not_mem_nil)
    nrx_rest_for
    pcJs0 1 1 pcCJ0 pc_closed0
    pc_jcheck0 pc_jclosed0 nrx_leaf0
    (by rfl)
    nrx_hcert0
    nrx_hnorm
    nrx_hslash
    nrx_hhdr
    nrx_hneg
"""

PATH_THEOREMS = [
    "nrx_exn_paths",
    "nrx_rest_for",
    "nrx_leaf0",
    "nrx_leaf1",
    "nrx_hcert0",
    "nrx_const_true",
    "nrx_hnorm",
    "nrx_hslash",
    "nrx_hdr_bridge",
    "nrx_hhdr",
    "nrx_neg_bridge",
    "nrx_hneg",
    "nrx_path_refutes",
]


class TestPathMembership(unittest.TestCase):
    """
    The path side of the membership analysis: the joint leaf product of the location certificate
    with the path automata of a leaf, the leaf-emptiness check under the closed marking decided by
    the kernel (empty at the state `0`, not empty at the state `3` — the negative control), the
    bridges of the components, and the refutation `NginxCert.ngDecides_cellEmpty` instantiated on
    a change whose region's only path runs to the state `3`.
    """

    EXTRACT_TIMEOUT_S = 120.0
    FILE_TIMEOUT_S = 300.0
    FILE_MEMORY_MB = 4096

    def build(self) -> tuple[str, int]:
        proc = _run_lean_stdin(PATH_EXTRACT, timeout=int(self.EXTRACT_TIMEOUT_S))
        self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
        extracted = product_cert.parse_extraction(proc.stdout)
        self.assertEqual(len(extracted), 3, "one automaton per path field")
        tables = {label: d for label, d in extracted}
        merged = product_cert.merge_bounds(
            [tables[k].bounds for k in ("guard", "hdr", "neg")])
        guard = product_cert.retabulate(tables["guard"], merged)
        hdr = product_cert.retabulate(tables["hdr"], merged)
        neg = product_cert.retabulate(tables["neg"], merged)
        # The location certificate: the product of the one guard.
        cstates, ctrans = product_cert.product_bfs([guard])
        ns = len(cstates)

        def cert_tables(target: int) -> product_cert.DfaTables:
            return product_cert.DfaTables(
                merged, ns, 0,
                tuple(i == target for i in range(ns)),
                tuple(tuple(row) for row in ctrans))

        cert0 = cert_tables(0)
        cert1 = cert_tables(1)
        # one state, every class goes to it, it accepts: the automaton of every word
        constT = product_cert.DfaTables(merged, 1, 0, (True,),
                                      (tuple(0 for _ in range(len(merged) + 1)),))
        jstates0, jtrans0 = product_cert.product_bfs([cert0, constT, constT, hdr, neg])
        jstates1, jtrans1 = product_cert.product_bfs([cert1, constT, constT, hdr, neg])

        chars = "[" + ", ".join(product_cert._lean_char(b) for b in merged) + "]"
        lines = [HEADER_REST.rstrip("\n"), "", f"def pcP : CharPartition := CharPartition.ofList {chars}", ""]
        lines.append(product_cert.emit_dfa("pcP", "pcGuard", guard))
        lines += [
            "",
            f"def pcCStates : List (List Nat) := {product_cert._rows(cstates)}",
            f"def pcCTrans : List (List Nat) := {product_cert._rows(ctrans)}",
            "def pcC : ProductCert := ⟨pcP, pcCStates, pcCTrans⟩",
            "",
            "theorem pc_check : ProductCert.check [pcGuard] pcC = true := by",
            "  decide +kernel",
            "",
            "def pcCertD0 : DFA := ProductCert.certDFA pcC 0 (ProductCert.check_nonempty pc_check)",
            "def pcCertD1 : DFA := ProductCert.certDFA pcC 1 (ProductCert.check_nonempty pc_check)",
            "",
            "def pcTrueAcc : List Bool := [true]",
            "def pcTrueTr : List (List Nat) := [[0]]",
            "def pcNormD : DFA := ProductCert.retab pcP 1 (by decide) pcTrueAcc pcTrueTr",
            "def pcSlashD : DFA := ProductCert.retab pcP 1 (by decide) pcTrueAcc pcTrueTr",
            "",
        ]
        lines.append(product_cert.emit_dfa("pcP", "pcHdrD", hdr))
        lines.append("")
        lines.append(product_cert.emit_dfa("pcP", "pcNegD", neg))
        lines += [
            "",
            f"def pcJStates0 : List (List Nat) := {product_cert._rows(jstates0)}",
            f"def pcJTrans0 : List (List Nat) := {product_cert._rows(jtrans0)}",
            "def pcCJ0 : ProductCert := ⟨pcP, pcJStates0, pcJTrans0⟩",
            "",
            f"def pcJStates1 : List (List Nat) := {product_cert._rows(jstates1)}",
            f"def pcJTrans1 : List (List Nat) := {product_cert._rows(jtrans1)}",
            "def pcCJ1 : ProductCert := ⟨pcP, pcJStates1, pcJTrans1⟩",
            "",
            "def pcJs0 : List DFA := [pcCertD0, pcNormD, pcSlashD, pcHdrD, pcNegD]",
            "def pcJs1 : List DFA := [pcCertD1, pcNormD, pcSlashD, pcHdrD, pcNegD]",
            "",
            "def pc_closed0 : List Bool := List.replicate pcCJ0.states.length true",
            "def pc_closed1 : List Bool := List.replicate pcCJ1.states.length true",
            "",
            "theorem pc_jcheck0 : ProductCert.check pcJs0 pcCJ0 = true := by",
            "  decide +kernel",
            "",
            "theorem pc_jcheck1 : ProductCert.check pcJs1 pcCJ1 = true := by",
            "  decide +kernel",
            "",
            "theorem pc_jclosed0 : ProductCert.closedOk pcCJ0 pc_closed0 = true := by",
            "  decide +kernel",
            "",
            "theorem pc_jclosed1 : ProductCert.closedOk pcCJ1 pc_closed1 = true := by",
            "  decide +kernel",
            "",
            SOURCE_PATH.strip("\n"),
        ]
        return "\n".join(lines) + "\n", len(jstates0)

    def test_path_membership(self) -> None:
        source, nstates = self.build()
        self.assertGreater(nstates, 0, "the joint product is empty")
        report = run_lean_verification(
            "nginx_cert_path", source,
            [(n, "PathMembership", n) for n in PATH_THEOREMS],
            timeout_s=self.FILE_TIMEOUT_S, memory_mb=self.FILE_MEMORY_MB)
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)


if __name__ == "__main__":
    unittest.main()
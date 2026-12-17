"""
Tests for `DiffProve.ProductCert` (the first brick of the certificate of the `kernel` engine):

- small handmade automata sharing one character partition: a good product certificate is accepted
  by `ProductCert.check`, a wrong successor and a wrong start are rejected, and the runs of the
  certificate agree with the acceptances of the components on concrete words — all evaluated by
  the Lean kernel (`decide +kernel`), plus the axiom audit of the new theorems;
- the marking of the product states (`ProductCert.closedOk`): a closed marking — state `0` and
  the successors of the marked states — keeps every run of the certificate inside
  (`runFrom_in_closed`), a marking with a hole is rejected, and the certificate enters a joint
  product as a DFA component (`ProductCert.certDFA`) whose run is the run of the certificate
  (`certDFA_runFrom`) and whose acceptance marks the state `i`: it accepts exactly the words whose
  run ends at `i` (`certDFA_accepts`, applied in the path-side test of `test_nginx_cert.py`);
- the generated-file test on the location automata of `examples/nginx` (slow, capped): the
  untrusted producer (`lean_diff_proof.product_cert`) extracts the tables of the automata that
  the selection machinery of `DiffProve.NginxSym` builds for the locations, merges their
  partitions, retabulates them over the merge, builds the reachable product by BFS, and renders
  a generated Lean file whose theorem states that `ProductCert.check` accepts the certificate,
  proved by `decide +kernel`. The test also measures one `DFA.combine` on the first two
  automata of the certificate, in the kernel, for the comparison the documentation reports.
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

HEADER = "import DiffProve.ProductCert\nopen DiffProve\n"

SOURCE = HEADER + r"""
def pcPartition : CharPartition := CharPartition.ofList ['b']

/-- `d1` accepts the words whose first character is in class 1 (`≥ 'b'`). -/
def pcD1 : DFA :=
  DFA.ofTable pcPartition 2 (by decide) (fun i => i == 1)
    (fun i k => if i == 0 then (if k == 1 then 1 else 0) else 1)

/-- `d2` accepts the words whose first character is in class 0 (`< 'b'`). -/
def pcD2 : DFA :=
  DFA.ofTable pcPartition 2 (by decide) (fun i => i == 1)
    (fun i k => if i == 0 then (if k == 0 then 1 else 0) else 0)

/-- The reachable product of `pcD1` and `pcD2`, numbered in discovery order. -/
def pcStates : List (List Nat) := [[0, 0], [0, 1], [1, 0], [1, 1]]

def pcTrans : List (List Nat) := [[1, 2], [0, 2], [3, 2], [2, 2]]

def pcGood : ProductCert := ⟨pcPartition, pcStates, pcTrans⟩

/-- A wrong successor: the class-1 successor of the state `(0, 1)` is `(1, 0) = 2`, not `3`. -/
def pcBadSucc : ProductCert := ⟨pcPartition, pcStates, [[1, 2], [0, 3], [3, 2], [2, 2]]⟩

/-- A wrong start: the first tuple is not the tuple of the start states `(0, 0)`. -/
def pcBadStart : ProductCert := ⟨pcPartition, [[1, 0], [0, 1], [1, 0], [1, 1]], pcTrans⟩

theorem pc_good_cert : ProductCert.check [pcD1, pcD2] pcGood = true := by decide +kernel

theorem pc_bad_succ : ProductCert.check [pcD1, pcD2] pcBadSucc = false := by decide +kernel

theorem pc_bad_start : ProductCert.check [pcD1, pcD2] pcBadStart = false := by decide +kernel

theorem pc_run_a : ProductCert.runFrom pcGood 0 ['a'] = 1 ∧ pcD1.accepts ['a'] = false ∧
    pcD2.accepts ['a'] = true := by decide +kernel

theorem pc_run_bb : ProductCert.runFrom pcGood 0 ['b', 'b'] = 2 ∧ pcD1.accepts ['b', 'b'] = true ∧
    pcD2.accepts ['b', 'b'] = false := by decide +kernel

/-- `ProductCert.check_sound` on the good certificate and the word `['a']`. -/
example : ∃ i < pcGood.states.length, ProductCert.runFrom pcGood 0 ['a'] = i ∧
    pcGood.states.getD i [] = [pcD1, pcD2].map (fun d => (d.runFrom d.start d.start_lt ['a']).1) :=
  ProductCert.check_sound pc_good_cert ['a']

/-- The marking of every state of the small certificate: closed under successors. -/
def pcClosedAll : List Bool := [true, true, true, true]

theorem pc_closed_all_ok : ProductCert.closedOk pcGood pcClosedAll = true := by decide +kernel

/-- A marking with a hole: state `1` is unmarked but is the class-0 successor of state `0`. -/
theorem pc_closed_hole : ProductCert.closedOk pcGood [true, false, true, true] = false := by
  decide +kernel

/-- The certificate as a DFA component of a joint product, marking the state `2`. -/
def pcCertDFA : DFA := ProductCert.certDFA pcGood 2 (by decide)

/-- The acceptance of the component marks the run: `['a', 'b']` ends at state `2`, `['a']` at
    state `1`. -/
theorem pc_certdfa_accepts : pcCertDFA.accepts ['a', 'b'] = true ∧
    pcCertDFA.accepts ['a'] = false := by decide +kernel

/-- The run of the certificate component is the run of the certificate, decided. -/
theorem pc_certdfa_run : ProductCert.runTotal pcCertDFA 0 ['b', 'a'] = 3 ∧
    ProductCert.runFrom pcGood 0 ['b', 'a'] = 3 := by decide +kernel

/-- `ProductCert.runFrom_in_closed` applied as a term. -/
example : pcClosedAll.getD (ProductCert.runFrom pcGood 0 ['b', 'a']) false = true :=
  ProductCert.runFrom_in_closed pc_good_cert pc_closed_all_ok ['b', 'a']

/-- `ProductCert.certDFA_runFrom` applied as a term. -/
example : ProductCert.runTotal pcCertDFA 1 ['b'] = ProductCert.runFrom pcGood 1 ['b'] :=
  ProductCert.certDFA_runFrom pc_good_cert 2 ['b'] 1 (by decide)
"""

THEOREMS = [
    "pc_good_cert",
    "pc_bad_succ",
    "pc_bad_start",
    "pc_run_a",
    "pc_run_bb",
    "pc_closed_all_ok",
    "pc_closed_hole",
    "pc_certdfa_accepts",
    "pc_certdfa_run",
]

AUDITED_THEOREMS = [
    "DiffProve.ProductCert.check_sound",
    "DiffProve.ProductCert.runFrom_spec",
    "DiffProve.ProductCert.accepts_read",
    "DiffProve.ProductCert.combine_is_function",
    "DiffProve.ProductCert.inter_read",
    "DiffProve.ProductCert.diff_read",
    "DiffProve.ProductCert.runsOf_nextTuple",
    "DiffProve.ProductCert.runsOf_map_start",
    "DiffProve.ProductCert.transOk_spec",
    "DiffProve.ProductCert.rowOk_spec",
    "DiffProve.ProductCert.step_next_of_shared",
    "DiffProve.ProductCert.acc_eq_getElem",
    "DiffProve.ProductCert.check_nonempty",
    "DiffProve.ProductCert.check_shared",
    "DiffProve.ProductCert.check_tuple",
    "DiffProve.ProductCert.check_head",
    "DiffProve.ProductCert.runFrom_lt",
    "DiffProve.ProductCert.stateOk_spec",
    "DiffProve.ProductCert.check_trans",
    "DiffProve.ProductCert.runTotal_nil",
    "DiffProve.ProductCert.runTotal_cons",
    "DiffProve.ProductCert.closedOk_zero",
    "DiffProve.ProductCert.closedOk_spec",
    "DiffProve.ProductCert.runFrom_in_closed",
    "DiffProve.ProductCert.certDFA_next",
    "DiffProve.ProductCert.certDFA_runFrom",
    "DiffProve.ProductCert.certDFA_accepts",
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


class TestProductCert(unittest.TestCase):
    def test_small_certificates(self) -> None:
        """The good certificate passes the check, a wrong successor and a wrong start fail it, the
        runs of the certificate agree with the acceptances of the components, the closed markings
        keep the runs inside and the certificate component runs as the certificate, all decided by
        the Lean kernel."""
        report = run_lean_verification(
            "product_cert", SOURCE, [(n, "ProductCert", n) for n in THEOREMS]
        )
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)

    def test_axiom_audit(self) -> None:
        """The new theorems depend on no axiom outside propext, Classical.choice, Quot.sound."""
        cmds = "import DiffProve.ProductCert\n"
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


class TestNginxLocationsCertificate(unittest.TestCase):
    """
    The generated-file test on the location automata of `examples/nginx` (slow, capped): the
    kernel checks the product certificate of the automata the selection machinery builds for the
    locations, and one `DFA.combine` on the first two of them is measured against it.
    """

    EXAMPLE = REPO_ROOT / "examples" / "nginx" / "nginx_v1.conf"
    EXTRACT_TIMEOUT_S = 300.0
    CERT_TIMEOUT_S = 600.0
    CERT_MEMORY_MB = 8192
    COMBINE_TIMEOUT_S = 600.0
    COMBINE_MEMORY_MB = 8192
    THEOREM = "nginx_locations_product_certified"
    COMBINE_THEOREM = "nginx_locations_combine_cost"

    def build(self) -> tuple[str, str, list[str], float, float]:
        """
        The two generated Lean files (the certificate, and one `DFA.combine` on its first two
        components), the paths of the locations, and the time and peak memory of the BFS and of
        the retabulation, in Python.
        """
        ir = nginx.parse_nginx_conf(self.EXAMPLE)
        paths = [loc.path_prefix for server in ir.servers for loc in server.routes]
        ids = nginx._IdTable()
        for loc in (loc for server in ir.servers for loc in server.routes):
            nginx._loc_to_lean(loc, ids)   # number the texts in file order
        loc_defs = [nginx._emit_loc_list(f"locs{i}", server.routes, ids)
                    for i, server in enumerate(ir.servers)]
        servers = "[" + ", ".join(f"locs{i}" for i in range(len(ir.servers))) + "]"
        script = product_cert.extraction_script(loc_defs, servers)
        t0 = time.perf_counter()
        proc = _run_lean_stdin(script, timeout=int(self.EXTRACT_TIMEOUT_S))
        extract_s = time.perf_counter() - t0
        self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
        extracted = product_cert.parse_extraction(proc.stdout)
        self.assertEqual(len(extracted), len(paths), "one automaton per location")
        tables = [d for _, d in extracted]
        t0 = time.perf_counter()
        merged = product_cert.merge_bounds([d.bounds for d in tables])
        rebuilt = [product_cert.retabulate(d, merged) for d in tables]
        states, trans = product_cert.product_bfs(rebuilt)
        python_s = time.perf_counter() - t0
        cert_source = product_cert.generated_file(rebuilt, states, trans, self.THEOREM)
        # One `DFA.combine` on the first two components, in the kernel: the acceptance of a word
        # forces the tables the combination builds. The value comes from the Python simulation
        # of the two automata (an untrusted hint: a wrong value fails the proof, never passes).
        word = paths[0]
        expected = self._accepts(rebuilt[0], word) or self._accepts(rebuilt[1], word)
        combine_source = product_cert.generated_combine_file(
            rebuilt, word, self.COMBINE_THEOREM, expected
        )
        return cert_source, combine_source, paths, extract_s + python_s, len(states)

    @staticmethod
    def _accepts(d: product_cert.DfaTables, w: str) -> bool:
        """The acceptance of `w` by the automaton, by the Python mirror of its tables."""
        s = d.start
        for ch in w:
            s = d.trans[s][product_cert.classify(d.bounds, ord(ch))]
        return d.accept[s]

    def _run_source(self, source: str, name: str, timeout_s: float, memory_mb: int,
                    ) -> tuple[float, float, str]:
        with tempfile.TemporaryDirectory(prefix="diffprove_") as tmp:
            lean_file = Path(tmp) / f"{name}.lean"
            lean_file.write_text(source, encoding="utf-8")
            cmd = capped_lean_command([str(lean_file)], memory_mb)
            elapsed, peak, code, out = _run_measured(cmd, LEAN_CORE, timeout_s)
        self.assertEqual(code, 0, f"{name}: return {code}\n{out}")
        self.assertNotIn("error", out, f"{name}:\n{out}")
        self.assertNotIn("sorry", out, f"{name}:\n{out}")
        return elapsed, peak, out

    def test_certificate_and_combine(self) -> None:
        """
        The kernel checks the certificate of the product of the location automata of
        `examples/nginx` within the caps, and the test reports the time and the peak memory of
        that check against one `DFA.combine` on the first two automata of the certificate.
        """
        cert_source, combine_source, paths, prep_s, n_states = self.build()
        cert_s, cert_mem, _ = self._run_source(
            cert_source, "product_cert_nginx", self.CERT_TIMEOUT_S, self.CERT_MEMORY_MB
        )
        comb_s, comb_mem, _ = self._run_source(
            combine_source, "product_cert_combine", self.COMBINE_TIMEOUT_S, self.COMBINE_MEMORY_MB
        )
        print(f"\n  examples/nginx: {len(paths)} location automata, {n_states} product states "
              f"over the merged partition; extraction + BFS: {prep_s:.1f} s")
        print(f"  the kernel checks the certificate in {cert_s:.1f} s and {cert_mem:.0f} MB; "
              f"one DFA.combine on its first two automata: {comb_s:.1f} s and {comb_mem:.0f} MB")


if __name__ == "__main__":
    unittest.main()
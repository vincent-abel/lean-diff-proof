"""Tests for DiffProve.RegexDFA: build, axiom audit, SymSet laws, boolean ops, witnesses, and Regex agreement."""

from __future__ import annotations

import os
from pathlib import Path
import re
import subprocess
import unittest

from lean_diff_proof.runner import capped_lean_command
from lean_diff_proof.runner import VerificationReport, run_lean_verification

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_CORE = REPO_ROOT / "lean_core"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

HEADER = "import DiffProve.RegexDFA\nopen DiffProve\n"

SYMS_LAWS = {
    "contains_iff": ("(s : DFA) (a : List Char)", "DFA.contains s a = true ↔ DFA.mem s a", "s a"),
    "mem_empty": ("(a : List Char)", "¬ DFA.mem DFA.empty a", "a"),
    "mem_univ": ("(a : List Char)", "DFA.mem DFA.univ a", "a"),
    "mem_inter": ("(s t : DFA) (a : List Char)", "DFA.mem (DFA.inter s t) a ↔ DFA.mem s a ∧ DFA.mem t a", "s t a"),
    "mem_union": ("(s t : DFA) (a : List Char)", "DFA.mem (DFA.union s t) a ↔ DFA.mem s a ∨ DFA.mem t a", "s t a"),
    "mem_compl": ("(s : DFA) (a : List Char)", "DFA.mem (DFA.compl s) a ↔ ¬ DFA.mem s a", "s a"),
    "mem_diff": ("(s t : DFA) (a : List Char)", "DFA.mem (DFA.diff s t) a ↔ DFA.mem s a ∧ ¬ DFA.mem t a", "s t a"),
    "isEmpty_iff": ("(s : DFA)", "DFA.isEmpty s = true ↔ ∀ a : List Char, ¬ DFA.mem s a", "s"),
    "choose_mem": ("(s : DFA) (a : List Char) (h : DFA.choose s = some a)", "DFA.mem s a", "s a h"),
    "choose_none_iff": ("(s : DFA)", "DFA.choose s = none ↔ DFA.isEmpty s = true", "s"),
}

AUDITED_THEOREMS = [
    "DiffProve.DFA.contains_iff",
    "DiffProve.DFA.mem_empty",
    "DiffProve.DFA.mem_univ",
    "DiffProve.DFA.mem_inter",
    "DiffProve.DFA.mem_union",
    "DiffProve.DFA.mem_compl",
    "DiffProve.DFA.mem_diff",
    "DiffProve.DFA.isEmpty_iff",
    "DiffProve.DFA.choose_mem",
    "DiffProve.DFA.choose_none_iff",
    "DiffProve.DFA.accepts_exactPath",
    "DiffProve.DFA.accepts_prefixPath",
    "DiffProve.NFA.toDFA_accepts",
    "DiffProve.DFA.ofRegex_sound",
    "DiffProve.CharPartition.mergeGo_cons",
    "DiffProve.CharPartition.sorted_mergeGo",
    "DiffProve.CharPartition.mem_of_mem_coarsen",
    "DiffProve.CharPartition.classMap_getD",
    "DiffProve.DFA.normPair_spec",
    "DiffProve.DFA.accepts_of_checkCombine",
    "DiffProve.DFA.accepts_combine",
    "DiffProve.DFA.accepts_prune",
    "DiffProve.DFA.accepts_inter",
    "DiffProve.DFA.accepts_union",
    "DiffProve.DFA.accepts_diff",
    "DiffProve.DFA.cutPreimage_accepts",
    "DiffProve.DFA.sameValues_accepts",
    "DiffProve.Captures.captureShape_search",
]


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


def _run_lean_stdin(source: str, timeout: int = 60) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        capped_lean_command(["--stdin"]),
        cwd=LEAN_CORE,
        env=_lean_env(),
        input=source,
        text=True,
        capture_output=True,
        timeout=timeout,
    )


class RegexDFATestCase(unittest.TestCase):
    def verify(self, source: str, names: list[str]) -> VerificationReport:
        return run_lean_verification("regex_dfa", source, [(n, "Library", n) for n in names])

    def assert_proved(self, source: str, names: list[str]) -> None:
        report = self.verify(source, names)
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)

    def assert_eval_ok(self, body: str) -> None:
        """Run a Lean snippet with `#eval` assertions (fails if any assertion throws)."""
        proc = _run_lean_stdin(HEADER + body)
        self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")


class TestBuildAndAxioms(RegexDFATestCase):
    def test_lake_build(self) -> None:
        proc = subprocess.run(
            ["lake", "build", "DiffProve.RegexDFA"],
            cwd=LEAN_CORE,
            env=_lean_env(),
            text=True,
            capture_output=True,
            timeout=120,
        )
        self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")

    def test_axiom_audit(self) -> None:
        cmds = HEADER + "".join(f"#print axioms {thm}\n" for thm in AUDITED_THEOREMS)
        proc = _run_lean_stdin(cmds)
        self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")

        found: dict[str, set[str]] = {}
        for line in proc.stdout.splitlines():
            m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
            if m:
                name = m.group(1)
                axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
                found[name] = axioms
            m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
            if m_none:
                found[m_none.group(1)] = set()

        for thm in AUDITED_THEOREMS:
            self.assertIn(thm, found, f"Missing axiom line for {thm} in:\n{proc.stdout}")
            extra = found[thm] - ALLOWED_AXIOMS
            self.assertEqual(extra, set(), f"{thm} uses disallowed axioms: {extra}")

    def test_symset_laws(self) -> None:
        source, names = HEADER, []
        for law, (args, statement, values) in SYMS_LAWS.items():
            names.append(f"dfa_{law}")
            source += f"theorem {names[-1]} {args} : {statement} := by exact DFA.{law} {values}\n"
        # Also verify the SymSet typeclass instance resolves and named constructor theorems exist.
        names.extend(["dfa_symset_subset", "dfa_exact_spec", "dfa_prefix_spec", "dfa_ofRegex_spec"])
        source += (
            "theorem dfa_symset_subset (s t : DFA) :"
            " SymSet.subset s t = true ↔ ∀ a : List Char, DFA.mem s a → DFA.mem t a :="
            " by exact SymSet.subset_iff s t\n"
            "theorem dfa_exact_spec (s : String) (w : List Char) :"
            " (DFA.exactPath s).accepts w = true ↔ w = s.toList :="
            " by exact DFA.accepts_exactPath s w\n"
            "theorem dfa_prefix_spec (p : String) (w : List Char) :"
            " (DFA.prefixPath p).accepts w = true ↔ List.isPrefixOf p.toList w = true :="
            " by exact DFA.accepts_prefixPath p w\n"
            "theorem dfa_ofRegex_spec (nocase : Bool) (r : Regex) (m : Nat) (d : DFA)"
            " (h : DFA.ofRegex nocase r m = some d) (s : String) :"
            " d.accepts s.toList = r.test nocase s :="
            " by exact DFA.ofRegex_sound nocase r m d h s\n"
        )
        self.assert_proved(source, names)


class TestBooleanOpsAndWitnesses(RegexDFATestCase):
    def test_boolean_operations_and_emptiness(self) -> None:
        self.assert_eval_ok(r'''
def assertEq [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"{label}: expected {repr expected}, got {repr actual}"

#eval do
  -- empty and univ
  assertEq "empty_isEmpty" DFA.empty.isEmpty true
  assertEq "empty_choose" DFA.empty.choose none
  assertEq "univ_isEmpty" DFA.univ.isEmpty false
  assertEq "univ_choose" DFA.univ.choose (some [])
  assertEq "compl_empty_isEmpty" DFA.empty.compl.isEmpty false
  assertEq "compl_univ_isEmpty" DFA.univ.compl.isEmpty true

  -- exactPath and prefixPath
  let eApi := DFA.exactPath "/api"
  let pApi := DFA.prefixPath "/api"
  let pRoot := DFA.prefixPath "/"
  let pAdmin := DFA.prefixPath "/admin"

  assertEq "exact_accepts" (eApi.acceptsString "/api") true
  assertEq "exact_rejects_longer" (eApi.acceptsString "/api/v1") false
  assertEq "exact_choose" eApi.chooseString (some "/api")

  assertEq "prefix_accepts_eq" (pApi.acceptsString "/api") true
  assertEq "prefix_accepts_ext" (pApi.acceptsString "/api/v1") true
  assertEq "prefix_rejects" (pApi.acceptsString "/other") false
  assertEq "prefix_choose_shortest" pApi.chooseString (some "/api")

  -- subset and diff
  assertEq "exact_sub_prefix" (SymSet.subset eApi pApi) true
  assertEq "prefix_not_sub_exact" (SymSet.subset pApi eApi) false
  assertEq "prefix_sub_root" (SymSet.subset pApi pRoot) true
  assertEq "root_not_sub_prefix" (SymSet.subset pRoot pApi) false
  assertEq "disjoint_inter" (pApi.inter pAdmin).isEmpty true
  assertEq "disjoint_choose" (pApi.inter pAdmin).choose none

  -- diff witness is in LHS and not in RHS
  let dDiff := pApi.diff eApi
  assertEq "diff_nonempty" dDiff.isEmpty false
  match dDiff.choose with
  | none => throw <| IO.userError "diff should have witness"
  | some w =>
    assertEq "diff_witness_in_pApi" (pApi.accepts w) true
    assertEq "diff_witness_not_in_eApi" (eApi.accepts w) false
    assertEq "diff_witness_len" w.length 5

  -- union, compl, De Morgan
  let u := pApi.union pAdmin
  assertEq "union_api" (u.acceptsString "/api/x") true
  assertEq "union_admin" (u.acceptsString "/admin/x") true
  assertEq "union_other" (u.acceptsString "/public") false
  let dm1 := u.compl
  let dm2 := pApi.compl.inter pAdmin.compl
  assertEq "demorgan_1" (SymSet.subset dm1 dm2) true
  assertEq "demorgan_2" (SymSet.subset dm2 dm1) true
  assertEq "compl_self_inter_empty" (pApi.inter pApi.compl).isEmpty true
  assertEq "compl_self_union_univ" (SymSet.subset DFA.univ (pApi.union pApi.compl)) true
''')

    def test_nginx_path_intersections(self) -> None:
        self.assert_eval_ok(r'''
def assertEq [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"{label}: expected {repr expected}, got {repr actual}"

-- ^/api/.*\.php$
def phpRegex : Regex :=
  .seq .bol
    (.seq (.lit "/api/")
      (.seq (.rep (.cls true [(10, 10)]) 0 none true)
        (.seq (.lit ".php") .eol)))

-- ^/(api|admin)/.*\.php$
def apiOrAdminPhp : Regex :=
  .alt
    (.seq .bol (.seq (.lit "/api/") (.seq (.rep (.cls true [(10, 10)]) 0 none true) (.seq (.lit ".php") .eol))))
    (.seq .bol (.seq (.lit "/admin/") (.seq (.rep (.cls true [(10, 10)]) 0 none true) (.seq (.lit ".php") .eol))))

#eval do
  let some dPhp := DFA.ofRegex false phpRegex | throw <| IO.userError "phpRegex failed"
  let some dBoth := DFA.ofRegex false apiOrAdminPhp | throw <| IO.userError "apiOrAdminPhp failed"

  -- ^/api/.*\.php$ ∩ exact("/api/upload") = empty
  let interExact := dPhp.inter (DFA.exactPath "/api/upload")
  assertEq "php_inter_exact_upload_empty" interExact.isEmpty true
  assertEq "php_inter_exact_upload_choose" interExact.chooseString none

  -- ^/api/.*\.php$ ∩ prefix("/api/upload") = non-empty, shortest witness "/api/upload.php"
  let interPrefix := dPhp.inter (DFA.prefixPath "/api/upload")
  assertEq "php_inter_prefix_upload_nonempty" interPrefix.isEmpty false
  assertEq "php_inter_prefix_upload_witness" interPrefix.chooseString (some "/api/upload.php")

  -- ^/api/.*\.php$ ∩ prefix("/admin/") = empty
  let interAdmin := dPhp.inter (DFA.prefixPath "/admin/")
  assertEq "php_inter_admin_empty" interAdmin.isEmpty true

  -- ^/api/.*\.php$ ⊆ ^/(api|admin)/.*\.php$
  assertEq "php_sub_both" (SymSet.subset dPhp dBoth) true
  assertEq "both_not_sub_php" (SymSet.subset dBoth dPhp) false
  match (dBoth.diff dPhp).chooseString with
  | none => throw <| IO.userError "expected witness in admin php"
  | some w =>
    assertEq "admin_witness_in_both" (dBoth.acceptsString w) true
    assertEq "admin_witness_not_in_php" (dPhp.acceptsString w) false
    assertEq "admin_witness_exact" w "/admin/.php"

  -- SymSet.partition over DFA guards (first-match routing)
  let guards : List (DFA × String) :=
    [(DFA.exactPath "/api/health", "health"),
     (dPhp, "php-fpm"),
     (DFA.prefixPath "/api/", "api-proxy")]
  let pieces := SymSet.partition guards "default"
  assertEq "partition_count" pieces.length 4
  assertEq "route_health" (SymSet.firstMatch guards "default" "/api/health".toList) "health"
  assertEq "route_php" (SymSet.firstMatch guards "default" "/api/index.php".toList) "php-fpm"
  assertEq "route_api" (SymSet.firstMatch guards "default" "/api/users".toList) "api-proxy"
  assertEq "route_default" (SymSet.firstMatch guards "default" "/static/a.js".toList) "default"
''')


class TestCombination(RegexDFATestCase):
    """The reachable-pair construction behind `inter`, `union`, `diff` and `prune`."""

    def test_operations_agree_with_enumeration(self) -> None:
        self.assert_eval_ok(r'''
def wordsUpTo (alphabet : List Char) : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => [] :: (wordsUpTo alphabet n).flatMap fun w => alphabet.map (· :: w)

#eval show IO Unit from do
  let some suffix := DFA.ofRegex false (.seq (.lit ".a") .eol) | throw <| IO.userError "suffix"
  let some nocase := DFA.ofRegex true (.seq .bol (.lit "/A")) | throw <| IO.userError "nocase"
  let some letters := DFA.ofRegex false (.seq .bol (.seq (.rep (.cls false [(97, 98)]) 1 none true) .eol))
    | throw <| IO.userError "letters"
  let automata : List (String × DFA) := [
    ("empty", .empty), ("univ", .univ), ("exact_empty", .exactPath ""), ("exact", .exactPath "/a"),
    ("exact_long", .exactPath "/a.a"), ("prefix", .prefixPath "/a"), ("prefix_root", .prefixPath "/"),
    ("suffix", suffix), ("nocase", nocase), ("letters", letters), ("compl", suffix.compl)]
  let words := wordsUpTo ['/', 'a', 'A', 'b', '.', Char.ofNat 0, Char.ofNat 0x10ffff] 4
  for (n1, d1) in automata do
    for w in words do
      if d1.prune.accepts w != d1.accepts w then
        throw <| IO.userError s!"prune {n1} on {repr w}"
    for (n2, d2) in automata do
      let i := d1.inter d2
      let u := d1.union d2
      let d := d1.diff d2
      for w in words do
        let a := d1.accepts w
        let b := d2.accepts w
        if i.accepts w != (a && b) then throw <| IO.userError s!"inter {n1} {n2} on {repr w}"
        if u.accepts w != (a || b) then throw <| IO.userError s!"union {n1} {n2} on {repr w}"
        if d.accepts w != (a && !b) then throw <| IO.userError s!"diff {n1} {n2} on {repr w}"
''')

    def test_number_of_states_stays_small(self) -> None:
        # The minimal automata for these languages have 14 states: the common text "/api/route",
        # two digits, the accepting state and the sink. The classes are the 11 distinct characters
        # and the intervals around them.
        self.assert_eval_ok(r'''
def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw <| IO.userError label

#eval show IO Unit from do
  let paths := (List.range 90).map fun i => s!"/api/route{i + 10}"
  let all := paths.foldl (fun acc p => acc.union (DFA.exactPath p)) DFA.empty
  let rest := paths.foldl (fun acc p => acc.diff (DFA.exactPath p)) (DFA.prefixPath "/")
  check s!"union: {all.numStates} states" (all.numStates ≤ 14)
  check s!"union: {all.partition.numClasses} classes" (all.partition.numClasses ≤ 20)
  check s!"diff: {rest.numStates} states" (rest.numStates ≤ 15)
  check s!"diff: {rest.partition.numClasses} classes" (rest.partition.numClasses ≤ 20)
  for p in paths do
    check s!"union accepts {p}" (all.acceptsString p)
    check s!"diff rejects {p}" (!rest.acceptsString p)
  check "union is exact" (!all.acceptsString "/api/route1" && !all.acceptsString "/api/route100")
  check "diff is exact" (rest.acceptsString "/api/route1" && rest.acceptsString "/api/route100")

  -- Paths without common suffixes: at most one state for each character, and the sink.
  let names := (List.range 60).map fun i => s!"/{i}/{i * 7 % 60}x{i}"
  let union := names.foldl (fun acc p => acc.union (DFA.exactPath p)) DFA.empty
  let chars := (names.map String.length).foldl (· + ·) 0
  check s!"names: {union.numStates} states for {chars} characters" (union.numStates ≤ chars + 2)

  -- Languages that are equal or constant collapse.
  let p := DFA.prefixPath "/api/"
  check "same union" ((p.union p).numStates == p.numStates)
  check "self difference" ((p.diff p).numStates == 1 && (p.diff p).partition.numClasses == 1)
  check "covered difference" (((DFA.exactPath "/api/x").diff p).numStates == 1)
  let smaller := (all.diff (DFA.exactPath "/zzz")).partition.numClasses
  check "a disjoint operand leaves no boundary" (smaller == all.partition.numClasses)
''')

    def test_certificate_rejects_wrong_candidates(self) -> None:
        self.assert_eval_ok(r'''
def certify (cand d1 d2 : DFA) (f : DFA.Found) : Bool :=
  let p := d1.partition.merge d2.partition
  let op := fun a b : Bool => a && b
  DFA.checkCombine op d1 d2 cand p (p.classMap d1.partition) (p.classMap d2.partition)
    (d1.deciding op) (d2.deciding fun x y => op y x) f

#eval show IO Unit from do
  let loop : DFA.Found := ⟨#[(0, 0)], #[#[0]], #[0]⟩
  unless certify .univ .univ .univ loop do throw <| IO.userError "valid certificate rejected"
  if certify .empty .univ .univ loop then throw <| IO.userError "wrong answer accepted"
  if certify .univ .univ .univ ⟨#[], #[], #[]⟩ then throw <| IO.userError "no pair accepted"
  if certify .univ .univ .univ ⟨#[(0, 0)], #[#[1]], #[0]⟩ then
    throw <| IO.userError "unknown successor accepted"
  if certify .empty (.exactPath "a") .univ loop then throw <| IO.userError "missing pairs accepted"
''')

    def test_merge_of_boundaries_in_the_kernel(self) -> None:
        self.assert_proved(
            HEADER
            + "theorem merge_reduces : CharPartition.mergeGo ['a', 'c', 'e'] ['b', 'c', 'f'] ="
            " ['a', 'b', 'c', 'e', 'f'] := by decide\n",
            ["merge_reduces"],
        )


class TestAgreementWithRegex(RegexDFATestCase):
    def test_agreement_across_regex_features(self) -> None:
        self.assert_eval_ok(r'''
def dot : Regex := .cls true [(10, 10)]

def testPatterns : List (String × Bool × Regex) := [
  ("empty", false, .empty),
  ("lit_unanchored", false, .lit "/api"),
  ("lit_nocase", true, .lit "/Admin/Login"),
  ("bol_only", false, .bol),
  ("eol_only", false, .eol),
  ("bol_eol_empty", false, .seq .bol .eol),
  ("anchored_exact", false, .seq .bol (.seq (.lit "/v1/status") .eol)),
  ("anchored_prefix", false, .seq .bol (.lit "/static/")),
  ("anchored_suffix", false, .seq (.lit ".php") .eol),
  ("anchored_suffix_nocase", true, .seq (.lit ".PHP") .eol),
  ("cls_digits", false, .seq .bol (.seq (.lit "/users/") (.seq (.rep (.cls false [(48, 57)]) 1 none true) .eol))),
  ("cls_alpha_nocase", true, .seq .bol (.seq (.lit "/") (.seq (.rep (.cls false [(97, 122)]) 2 (some 4) false) .eol))),
  ("cls_negated", false, .seq .bol (.seq (.lit "/") (.seq (.rep (.cls true [(47, 47), (10, 10)]) 1 none true) .eol))),
  ("alt_mixed_anchors", false, .alt (.seq .bol (.seq (.lit "/health") .eol)) (.seq (.lit ".js") .eol)),
  ("group_nested", false, .group 1 (.seq .bol (.seq (.group 2 (.lit "/api/")) (.rep dot 0 none true)))),
  ("rep_nullable_body", false, .seq .bol (.seq (.rep (.alt .empty (.lit "a")) 0 (some 3) true) .eol)),
  ("rep_min_gt_max", false, .seq .bol (.seq (.rep (.lit "ab") 2 (some 1) true) .eol)),
  ("left_nested_seq", false, .seq (.seq (.seq .bol (.lit "/a")) (.lit "/b")) .eol),
  ("eol_inside_alt", false, .seq (.lit ".php") (.alt .eol (.lit "/"))),
  ("eol_inside_alt_nocase", true, .seq (.lit ".PHP") (.group 1 (.alt .eol (.lit "/")))),
  ("bol_and_eol_inside_alts", false,
    .seq .bol (.seq (.lit "/") (.seq (.alt (.lit "a") (.lit "users")) (.alt .eol (.lit "/"))))),
  ("bol_inside_alt", false, .seq (.alt .bol (.lit "/")) (.lit "api")),
  ("anchors_in_nested_alts", false,
    .alt (.lit "zz") (.seq (.alt (.seq .bol (.lit "/a")) (.lit "/b")) (.alt (.lit "/") (.alt .eol (.lit "\n/")))))
]

def subjects : List String := [
  "",
  "\n",
  "/",
  "/api",
  "/api/",
  "/api/v1",
  "/x/api/y",
  "/admin/login",
  "/ADMIN/LOGIN",
  "/x/Admin/login/y",
  "/v1/status",
  "/v1/status\n",
  "/v1/status\n\n",
  "/v1/status/extra",
  "/static/app.js",
  "/other/static/app.js",
  "/index.php",
  "/index.PHP",
  "/index.php\n",
  "/index.php/foo",
  "/users/0",
  "/users/12345",
  "/users/",
  "/users/12a",
  "/ab",
  "/AbCd",
  "/a",
  "/abcde",
  "/health",
  "/healthz",
  "/app.js",
  "/a/b",
  "/a/b\n",
  "/a/b/c",
  "a",
  "aaa",
  "aaaa",
  "ab",
  "abab",
  "ababab",
  "/a/",
  "/users/x",
  "/usersx",
  "/x/a",
  "/x/b",
  "/x/b\n",
  "/x/b\n/",
  "api",
  "xapi",
  "/index.php/",
  "/index.phpx"
]

#eval show IO Unit from do
  for (name, nocase, r) in testPatterns do
    let some d := DFA.ofRegex nocase r
      | throw <| IO.userError s!"ofRegex returned none for {name}"
    for s in subjects do
      let got := d.acceptsString s
      let exp := r.test nocase s
      if got != exp then
        throw <| IO.userError s!"mismatch on pattern={name} nocase={nocase} subject={repr s}: DFA={got} Regex={exp}"
  -- Also verify unsupported interior anchor returns none cleanly
  let interiorBol : Regex := .seq (.lit "a") (.seq .bol (.lit "b"))
  if (DFA.ofRegex false interiorBol).isSome then
    throw <| IO.userError "expected none for interior bol"
  -- Unsatisfiable interior eol (`a$b`, like Discourse's `$/`) compiles to the empty DFA
  let interiorEolUnsat : Regex := .seq (.lit "a") (.seq .eol (.lit "b"))
  match DFA.ofRegex false interiorEolUnsat with
  | some d =>
    if !d.isEmpty then
      throw <| IO.userError "expected empty DFA for unsatisfiable interior eol"
  | none =>
    throw <| IO.userError "expected empty DFA (some) for unsatisfiable interior eol"
  -- Satisfiable interior eol (`a$\n`) still returns none cleanly
  let interiorEolNl : Regex := .seq (.lit "a") (.seq .eol (.lit "\n"))
  if (DFA.ofRegex false interiorEolNl).isSome then
    throw <| IO.userError "expected none for interior eol before newline"
  let repeatedEol : Regex := .rep (.seq (.lit "a") (.alt .eol (.lit "b"))) 1 none true
  if (DFA.ofRegex false repeatedEol).isSome then
    throw <| IO.userError "expected none for an anchor inside a repetition"
''')


class TestCaptures(RegexDFATestCase):
    """Captures as a part of the subject, and texts without their end."""

    WORDS = r'''
def wordsUpTo (alphabet : List Char) : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => [] :: (wordsUpTo alphabet n).flatMap fun w => alphabet.map (· :: w)
'''

    def test_recognised_patterns(self) -> None:
        self.assert_eval_ok(self.WORDS + r'''
open DiffProve.Captures

def any (greedy : Bool := true) : Regex := .rep (.cls true [(10, 10)]) 0 none greedy
def segment : Regex := .rep (.cls true [(47, 47)]) 1 none true
def letters : Regex := .rep (.cls false [(97, 122)]) 1 none true
def start (text : String) (r : Regex) : Regex := .seq .bol (.seq (.lit text) r)

def patterns : List (String × Option (Nat × Cut) × Regex) := [
  ("^/a(.*)$", some (2, .chop), start "/a" (.seq (.group 1 any) .eol)),
  ("^/a(.*)", some (2, .line), start "/a" (.group 1 any)),
  ("^(/a.*)$", some (0, .chop), .seq .bol (.seq (.group 1 (.seq (.lit "/a") any)) .eol)),
  ("^(.*)$", some (0, .chop), .seq .bol (.seq (.group 1 any) .eol)),
  ("^/(.*?)$", some (1, .chop), start "/" (.seq (.group 1 (any false)) .eol)),
  ("^/([^/]+)$", some (1, .all), start "/" (.seq (.group 1 segment) .eol)),
  ("^/([a-z]+)$", some (1, .chop), start "/" (.seq (.group 1 letters) .eol)),
  ("^/([^/]+)/(.*)$", some (1, .chop), start "/" (.seq (.group 1 segment) (.seq (.lit "/") (.seq (.group 2 any) .eol)))),
  ("^/(.*)/(.*)", some (1, .line), start "/" (.seq (.group 1 any) (.seq (.lit "/") (.group 2 any)))),
  ("^/(.*)a$", some (1, .chop), start "/" (.seq (.group 1 any) (.seq (.lit "a") .eol))),
  ("(.*)", none, .group 1 any),
  ("^/([^/]+)", none, start "/" (.group 1 segment)),
  ("^/([^/]+)/(.*)", none, start "/" (.seq (.group 1 segment) (.seq (.lit "/") (.group 2 any)))),
  ("^/(.*?)", none, start "/" (.group 1 (any false))),
  ("^(/a)", none, .seq .bol (.group 1 (.lit "/a"))),
  ("^/a?(.*)$", none, start "/" (.seq (.rep (.lit "a") 0 (some 1) true) (.seq (.group 1 any) .eol))),
  ("^/((a).*)$", none, start "/" (.seq (.group 1 (.seq (.group 2 (.lit "a")) any)) .eol)),
  ("the same index twice", none, start "/" (.seq (.group 1 (.lit "a")) (.seq (.group 1 any) .eol)))
]

#eval show IO Unit from do
  for (name, expected, r) in patterns do
    let shape := captureShape r
    if shape.map (fun s => (s.skip, s.cut)) != expected then
      throw <| IO.userError s!"{name}: {repr shape}"
    if let some s := shape then
      let mut matched := 0
      for w in wordsUpTo ['/', 'a', '?', '\n'] 5 do
        if let some captures := r.search false (String.ofList w) then
          matched := matched + 1
          if piecesText captures s.parts != s.cut.apply (w.drop s.skip) then
            throw <| IO.userError s!"{name} on {repr w}: {repr captures}"
      if matched < 3 then throw <| IO.userError s!"{name}: {matched} matches"
''')

    def test_comparison_of_cut_texts(self) -> None:
        self.assert_eval_ok(self.WORDS + r'''
#eval show IO Unit from do
  let exprs : List UriExpr := [Cut.all, .chop, .line].flatMap fun cut =>
    [⟨[], some 0, [], cut⟩, ⟨[], some 1, [], cut⟩, ⟨['a'], some 1, [], cut⟩, ⟨[], some 0, ['/'], cut⟩]
  let mut guarded := 0
  for a in exprs ++ [.const ['a'], .const ['/', 'a']] do
    for b in exprs do
      let some d := DFA.sameValues DFA.sameText a b | throw <| IO.userError s!"{repr a} {repr b}"
      let n := DFA.newlineGuard a b
      if n > 0 then guarded := guarded + 1
      for w in wordsUpTo ['/', 'a', '\n'] 5 do
        if !(w.take n).contains '\n' && d.accepts w != (a.eval w == b.eval w) then
          throw <| IO.userError s!"{repr a} {repr b} on {repr w}"
  if guarded = 0 then throw <| IO.userError "no guarded comparison"
  -- A constant text with a newline can hide the part that was cut.
  if (DFA.sameValues DFA.sameText ⟨[], some 0, ['\n'], .chop⟩ .path).isSome then
    throw <| IO.userError "a newline in a constant text"
''')


if __name__ == "__main__":
    unittest.main()

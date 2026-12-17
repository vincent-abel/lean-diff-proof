"""Tests for DiffProve.NginxSym: build, axiom audit, location selection, phases,
bounded internal redirects, agreement with Http.evalNginx, and equiv/evolution checking over every
environment (files, directories, uninterpreted patterns, selected server, method names)."""

from __future__ import annotations

import os
from pathlib import Path
import re
import subprocess
import unittest

from lean_diff_proof.runner import capped_lean_command
from lean_diff_proof.runner import run_lean_verification

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_CORE = REPO_ROOT / "lean_core"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

HEADER = (
    "import DiffProve.NginxSym\n"
    "open DiffProve\n"
    "open DiffProve.Http\n"
    "open DiffProve.NginxSym\n"
)

AUDITED_THEOREMS = [
    "DiffProve.NginxSym.symSelectLocation_correct",
    "DiffProve.NginxSym.symEvalDirect_correct",
    "DiffProve.NginxSym.symEvalNginx_correct",
    "DiffProve.NginxSym.checkNginxEquiv_certified_iff",
    "DiffProve.NginxSym.checkNginxEquiv_counterexample",
    "DiffProve.NginxSym.checkNginxEvolution_certified",
    "DiffProve.NginxSym.checkNginxEvolution_certified_iff",
    "DiffProve.NginxSym.checkNginxEvolution_safetyViolation",
    "DiffProve.NginxSym.checkNginxEvolution_ineffective",
    "DiffProve.NginxSym.checkNginxEvolution_regression",
    "DiffProve.NginxSym.checkServersEquiv_certified_iff",
    "DiffProve.NginxSym.checkServersEquiv_counterexample",
    "DiffProve.NginxSym.checkServersEvolution_certified_iff",
    "DiffProve.NginxSym.checkServersEvolution_safetyViolation",
    "DiffProve.NginxSym.checkServersEvolution_regression",
    "DiffProve.NginxSym.replace_holds",
    "DiffProve.NginxSym.cutValue_holds",
    "DiffProve.NginxSym.clashes_spec",
    "DiffProve.NginxSym.sameDFA_eq",
    "DiffProve.NginxSym.Atom.same_holds",
    "DiffProve.NginxSym.Tree.run_zip",
    "DiffProve.NginxSym.diffTree_holds",
    "DiffProve.NginxSym.startsWith_of_beats",
    "DiffProve.NginxSym.mem_prefixWinDFA",
]

# The top-level theorems restated, so that the runner checks their statements too.
RESTATED_THEOREMS = {
    "equiv_over_every_request": (
        "(l1 l2 : List LocationBlock) (h : equivSupported l1 l2 = true) :"
        " checkNginxEquiv l1 l2 = .certified ↔"
        " ∀ req : HttpRequest, evalNginx l1 req = evalNginx l2 req",
        "checkNginxEquiv_certified_iff l1 l2 h",
    ),
    "counterexample_is_a_request": (
        "(l1 l2 : List LocationBlock) (c : SymHttpRequest)"
        " (h : checkNginxEquiv l1 l2 = .counterexample c) :"
        " evalNginx l1 c.toHttpRequest ≠ evalNginx l2 c.toHttpRequest",
        "checkNginxEquiv_counterexample l1 l2 c h",
    ),
    "evolution_over_every_request": (
        "(l1 l2 : List LocationBlock) (d : HttpReqSet) (safe : HttpOutcome → Bool)"
        " (files : Option (FileSafety safe)) (h : evolutionSupported l1 l2 d safe files = true) :"
        " checkNginxEvolution l1 l2 d safe files = .certified ↔ CertifiedEvolution"
        " { v1 := evalNginx l1, v2 := evalNginx l2, validInput := fun _ => True,"
        " inDelta := fun req : HttpRequest => SymSet.mem d (RequestCore.of req),"
        " specV2 := fun _ out => safe out = true }",
        "checkNginxEvolution_certified_iff l1 l2 d safe files h",
    ),
    "servers_over_every_index": (
        "(s1 s2 : List (List LocationBlock)) (h : serversEquivSupported s1 s2 = true) :"
        " checkServersEquiv s1 s2 = .certified ↔"
        " ∀ req : HttpRequest, evalServers s1 req = evalServers s2 req",
        "checkServersEquiv_certified_iff s1 s2 h",
    ),
    "pieces_cover_every_request": (
        "(l : List LocationBlock) (ps : List (Box × SymOutcome)) (h : symEvalNginx l = some ps)"
        " (req : HttpRequest) : ∃ p ∈ ps, p.1.mem req ∧ p.2.denote req = evalNginx l req",
        "(let ⟨p, hp, hm⟩ := (symEvalNginx_correct l ps h).1 req;"
        " ⟨p, hp, hm, (symEvalNginx_correct l ps h).2 p hp req hm⟩)",
    ),
}

ASSERT_HELPERS = r'''
def assertEq [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"{label}: expected {repr expected}, got {repr actual}"

def lookupPartition (parts : List (Box × SymOutcome)) (r : SymHttpRequest) : Option HttpOutcome :=
  (parts.find? fun p => p.1.contains r.toHttpRequest).map fun p => p.2.denote r.toHttpRequest

def lookupLocPartition (parts : List (DFA × Option LocationBlock)) (path : String) : Option (Option LocationBlock) :=
  (parts.find? fun p => p.1.acceptsString path).map Prod.snd

def mkReq (path : String) (method : Method := .GET) (bodySize : Nat := 0)
    (hasCL : Bool := false) (hasAuth : Bool := false) (addr : Nat := 0x0a000001) : SymHttpRequest :=
  { path := path.toList
    method := method
    bodySize := bodySize
    hasContentLength := hasCL
    hasAuth := hasAuth
    clientAddr := addr }

/-- The counterexample of `checkNginxEquiv`, after checking that the two evaluations differ. -/
def equivCex (label : String) (l1 l2 : List LocationBlock) : IO SymHttpRequest :=
  match checkNginxEquiv l1 l2 with
  | .counterexample cex => do
    let o1 := evalNginx l1 cex.toHttpRequest
    if o1 == evalNginx l2 cex.toHttpRequest then
      throw <| IO.userError s!"{label}: not a counterexample: {repr cex} gives {repr o1}"
    pure cex
  | other => throw <| IO.userError s!"{label}: expected a counterexample, got {repr other}"

def expectCertified (label : String) (l1 l2 : List LocationBlock) : IO Unit := do
  match checkNginxEquiv l1 l2 with
  | .certified => pure ()
  | other => throw <| IO.userError s!"{label}: expected certified, got {repr other}"
  assertEq s!"{label}: supported" (equivSupported l1 l2) true

/-- Helper regex: `^<lit>` -/
def rxPrefix (s : String) : Regex := .seq .bol (.lit s)

/-- Helper regex: `<lit>$` -/
def rxSuffix (s : String) : Regex := .seq (.lit s) .eol
'''


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


def _run_lean_stdin(source: str, timeout: int = 90) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        capped_lean_command(["--stdin"]),
        cwd=LEAN_CORE,
        env=_lean_env(),
        input=source,
        text=True,
        capture_output=True,
        timeout=timeout,
    )


class NginxSymTestCase(unittest.TestCase):
    def assert_eval_ok(self, body: str) -> None:
        proc = _run_lean_stdin(HEADER + ASSERT_HELPERS + body)
        self.assertEqual(proc.returncode, 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")


class TestBuildAndAxioms(NginxSymTestCase):
    def test_lake_build(self) -> None:
        proc = subprocess.run(
            ["lake", "build", "DiffProve.NginxSym"],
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

    def test_top_level_statements_through_runner(self) -> None:
        source = HEADER + "".join(
            f"theorem {name} {statement} := by exact {proof}\n"
            for name, (statement, proof) in RESTATED_THEOREMS.items()
        )
        report = run_lean_verification(
            "nginx_sym", source, [(name, "Library", name) for name in RESTATED_THEOREMS]
        )
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)
        for name in RESTATED_THEOREMS:
            self.assertIn(name, report.axioms)
            self.assertEqual(set(report.axioms[name]) - ALLOWED_AXIOMS, set(), name)


class TestLocationSelection(NginxSymTestCase):
    def test_location_selection_precedence(self) -> None:
        self.assert_eval_ok(r'''
def locExact : LocationBlock :=
  { pathPrefix := "/api", kind := .exact, ctx := 1, upstream := some "exact_up" }

def locNoRegex : LocationBlock :=
  { pathPrefix := "/static/", kind := .noRegex, ctx := 2, upstream := some "static_up" }

def locPlainShort : LocationBlock :=
  { pathPrefix := "/api", kind := .plain, ctx := 3, upstream := some "api_short_up" }

def locPlainLong : LocationBlock :=
  { pathPrefix := "/api/v1", kind := .plain, ctx := 4, upstream := some "api_long_up" }

def locRegexPhp : LocationBlock :=
  { pathPrefix := "", kind := .pattern (rxSuffix ".php") false, ctx := 5, upstream := some "php_up" }

def locRegexImgCi : LocationBlock :=
  { pathPrefix := "", kind := .pattern (rxSuffix ".png") true, ctx := 6, upstream := some "img_up" }

def locRoot : LocationBlock :=
  { pathPrefix := "/", kind := .plain, ctx := 7, upstream := some "root_up" }

def locs : List LocationBlock :=
  [locRoot, locPlainShort, locPlainLong, locNoRegex, locExact, locRegexPhp, locRegexImgCi]

#eval do
  let some sel := symSelectLocation locs | throw <| IO.userError "symSelectLocation returned none"
  let paths := [
    "/api",
    "/api/index.php",
    "/api/v1/users",
    "/api/v1/shell.php",
    "/static/shell.php",
    "/static/logo.PNG",
    "/images/logo.PNG",
    "/images/logo.png",
    "/other",
    "no-leading-slash"
  ]
  for p in paths do
    let expected := selectLocation locs p (fun _ => false)
    let symGot := lookupLocPartition sel p
    assertEq s!"select({p})" (symGot.map (Option.map LocationBlock.ctx)) (some (expected.map LocationBlock.ctx))

  -- Verify specific precedence rules:
  -- 1. `=` beats everything for `/api`
  assertEq "exact_wins" (lookupLocPartition sel "/api" |>.bind id |>.map LocationBlock.ctx) (some 1)
  -- 2. `^~ /static/` beats `~ \.php$` and `~* \.png$`
  assertEq "noregex_beats_php" (lookupLocPartition sel "/static/shell.php" |>.bind id |>.map LocationBlock.ctx) (some 2)
  assertEq "noregex_beats_img" (lookupLocPartition sel "/static/logo.PNG" |>.bind id |>.map LocationBlock.ctx) (some 2)
  -- 3. `~ \.php$` beats longer plain prefix `/api/v1`
  assertEq "regex_beats_plain" (lookupLocPartition sel "/api/v1/shell.php" |>.bind id |>.map LocationBlock.ctx) (some 5)
  -- 4. `~* \.png$` matches uppercase `.PNG`
  assertEq "ci_regex_matches" (lookupLocPartition sel "/images/logo.PNG" |>.bind id |>.map LocationBlock.ctx) (some 6)
  -- 5. Longest plain prefix `/api/v1` beats `/api` and `/`
  assertEq "longest_plain" (lookupLocPartition sel "/api/v1/users" |>.bind id |>.map LocationBlock.ctx) (some 4)
  -- 6. No match gives `none`
  assertEq "no_match" (lookupLocPartition sel "no-leading-slash") (some none)
''')


class TestSharedDiff(NginxSymTestCase):
    """`diffTree` asks a question once when both servers ask it at the same point: it agrees with
    `evalNginx` on enumerated requests, for every kind of location, and two servers with the same
    structure give no more boxes than one."""

    def test_shared_diff_agrees_with_the_evaluation(self) -> None:
        self.assert_eval_ok(r'''
def base : List LocationBlock := [
  { pathPrefix := "/", ctx := 1, upstream := some "root_up" },
  { pathPrefix := "/api", ctx := 2, upstream := some "api_up" },
  { pathPrefix := "/api/v1", ctx := 3, upstream := some "v1_up", maxBodyBytes := some 100 },
  { pathPrefix := "/api/upload", kind := .exact, ctx := 4, upstream := some "up_up", maxBodyBytes := some 10 },
  { pathPrefix := "/static/", kind := .noRegex, ctx := 5, upstream := some "static_up" },
  { pathPrefix := "", kind := .pattern (rxSuffix ".php") false, ctx := 6, upstream := some "php_up" },
  { pathPrefix := "", kind := .pattern (rxPrefix "/img") true, ctx := 7, upstream := some "img_up" },
  { pathPrefix := "/admin", ctx := 8, requireAuth := true, upstream := some "admin_up" }]

-- The same servers, a changed limit, a location inserted in the middle (the questions are no longer
-- the same at the same point), reordered patterns, and an uninterpreted pattern.
def variants : List (String × List LocationBlock) := [
  ("same", base),
  ("limit", base.map fun l => if l.ctx = 4 then { l with maxBodyBytes := some 20 } else l),
  ("inserted", base.take 3 ++ [{ pathPrefix := "/api/v1/x", kind := .exact, ctx := 9, upstream := some "x_up" }] ++
    base.drop 3),
  ("reordered", (base.filter (·.ctx != 6)) ++ base.filter (·.ctx == 6)),
  ("uninterpreted", base ++ [{ pathPrefix := "", kind := .regex 0, ctx := 10, upstream := some "rx_up" }]),
  ("auth", base.map fun l => if l.ctx = 8 then { l with requireAuth := false } else l)]

def paths : List String := ["/", "/x", "/api", "/api/", "/api/v1", "/api/v1/x", "/api/v1/x/y", "/api/upload",
  "/api/upload/", "/static/a.php", "/a.php", "/api/v1/a.php", "/img/a", "/IMG/a", "/admin", "/admin/a.php", "x"]

def requests : List HttpRequest := Id.run do
  let mut out := []
  for p in paths do
    for size in [0, 15, 150] do
      for auth in [false, true] do
        for rx in [false, true] do
          let r := mkReq p (bodySize := size) (hasCL := true) (hasAuth := auth)
          out := { r.toHttpRequest with env := { regex := fun _ => rx, server := 0 } } :: out
  return out

#eval do
  for (name, v) in variants do
    let t1 := nginxTree base
    let t2 := nginxTree v
    for r in requests do
      let expected := evalNginx base r != evalNginx v r
      assertEq s!"{name}: diff({r.path})" ((diffTree t1 t2).run r) (some expected)
      let pair := (Tree.zip t1 t2).run r |>.map fun (p : SymOutcome × SymOutcome) => (p.1.denote r, p.2.denote r)
      assertEq s!"{name}: zip({r.path})" pair (some (evalNginx base r, evalNginx v r))
  -- Two servers with the same structure: as many boxes as for one
  let one := ((nginxTree base).explore Box.univ).map List.length
  let two := ((diffTree (nginxTree base) (nginxTree base)).explore Box.univ).map List.length
  assertEq "shared boxes" two one
  match checkNginxEquiv base base with
  | .certified => pure ()
  | other => throw <| IO.userError s!"same: expected certified, got {repr other}"
  for (name, v) in variants.drop 1 do
    let _ ← equivCex name base v
''')


class TestPhasesAndDirectEval(NginxSymTestCase):
    def test_phases_and_direct_eval(self) -> None:
        self.assert_eval_ok(r'''
-- 10.0.0.0/8 = [0x0a000000, 0x0affffff]
def lanRule : AccessRule := { allow := true, range := some (0x0a000000, 0x0affffff) }
def denyAll : AccessRule := { allow := false, range := none }

-- Location with return (runs before access/auth/limit_except, after declared-CL body size)
def locReturn : LocationBlock :=
  { pathPrefix := "/health", kind := .exact, ctx := 10, returnStatus := some 200,
    maxBodyBytes := some 100,
    requireAuth := true, rules := [denyAll] }

-- Location with satisfy all: allow 10/8, deny all, auth_basic on, maxBodyBytes = 1000
def locAdmin : LocationBlock :=
  { pathPrefix := "/admin", kind := .plain, ctx := 20,
    rules := [lanRule, denyAll],
    requireAuth := true,
    satisfyAny := false,
    maxBodyBytes := some 1000,
    upstream := some "admin_up" }

-- Location with satisfy any: either LAN IP OR auth_basic suffices
def locInternalAny : LocationBlock :=
  { pathPrefix := "/internal", kind := .plain, ctx := 30,
    rules := [lanRule, denyAll],
    requireAuth := true,
    satisfyAny := true,
    upstream := some "internal_up" }

-- Location with limit_except GET HEAD { deny all; }
def locReadOnly : LocationBlock :=
  { pathPrefix := "/readonly", kind := .plain, ctx := 40,
    limitExcept := some { methods := ["GET", "HEAD"], rules := [denyAll], requireAuth := false },
    upstream := some "ro_up" }

-- Static location (no upstream, no root -> 405 on DELETE, 404 on GET/HEAD/POST)
def locStatic : LocationBlock :=
  { pathPrefix := "/static", kind := .plain, ctx := 50 }

def directLocs : List LocationBlock := [locReturn, locAdmin, locInternalAny, locReadOnly, locStatic]

#eval do
  let some dParts := symEvalDirect directLocs | throw <| IO.userError "symEvalDirect returned none"
  let some nParts := symEvalNginx directLocs | throw <| IO.userError "symEvalNginx returned none"

  let reqs : List SymHttpRequest := [
    -- /health: return 200 bypasses auth/deny, but declared CL > 100 triggers 413
    mkReq "/health" .GET 0 false false 0x01020304,
    mkReq "/health" .POST 200 true false 0x01020304,
    mkReq "/health" .POST 200 false false 0x01020304,
    -- /admin (satisfy all):
    mkReq "/admin/dash" .GET 0 false false 0x01020304,  -- external, no auth -> 403
    mkReq "/admin/dash" .GET 0 false true  0x01020304,  -- external, auth -> 403
    mkReq "/admin/dash" .GET 0 false false 0x0a000005,  -- LAN, no auth -> 401
    mkReq "/admin/dash" .GET 0 false true  0x0a000005,  -- LAN, auth -> proxy admin_up
    mkReq "/admin/dash" .POST 2000 true true 0x0a000005, -- declared CL > 1000 -> 413
    mkReq "/admin/dash" .POST 2000 false true 0x0a000005, -- chunked > 1000 -> 413 at proxy_pass
    -- /internal (satisfy any):
    mkReq "/internal/x" .GET 0 false false 0x0a000005,  -- LAN, no auth -> proxy internal_up
    mkReq "/internal/x" .GET 0 false true  0x01020304,  -- external, auth -> proxy internal_up
    mkReq "/internal/x" .GET 0 false false 0x01020304,  -- external, no auth -> 401
    -- /readonly (limit_except GET HEAD):
    mkReq "/readonly/doc" .GET 0 false false 0x01020304,
    mkReq "/readonly/doc" .HEAD 0 false false 0x01020304,
    mkReq "/readonly/doc" .POST 0 false false 0x01020304,
    mkReq "/readonly/doc" .DELETE 0 false false 0x01020304,
    -- /static (no upstream):
    mkReq "/static/a" .GET,
    mkReq "/static/a" .HEAD,
    mkReq "/static/a" .POST,
    mkReq "/static/a" .DELETE,
    -- unmatched:
    mkReq "/missing" .GET
  ]

  for r in reqs do
    let concDirect := evalDirect directLocs (SymHttpRequest.toHttpRequest r)
    let concNginx := evalNginx directLocs (SymHttpRequest.toHttpRequest r)
    assertEq s!"direct({String.ofList r.path},{repr r.method})" (lookupPartition dParts r) (some concDirect)
    assertEq s!"nginx({String.ofList r.path},{repr r.method})" (lookupPartition nParts r) (some concNginx)

  -- Spot-check key outcomes
  assertEq "health_ok" (lookupPartition nParts (mkReq "/health" .GET 0 false false 0x01020304)) (some (.status 200 10 []))
  assertEq "health_cl_413" (lookupPartition nParts (mkReq "/health" .POST 200 true false 0x01020304)) (some (.status 413 10 []))
  assertEq "admin_403" (lookupPartition nParts (mkReq "/admin/dash" .GET 0 false true 0x01020304)) (some (.status 403 20 []))
  assertEq "admin_401" (lookupPartition nParts (mkReq "/admin/dash" .GET 0 false false 0x0a000005)) (some (.status 401 20 []))
  assertEq "admin_proxy" (lookupPartition nParts (mkReq "/admin/dash" .GET 0 false true 0x0a000005)) (some (.proxyPass "admin_up" 20 []))
  assertEq "internal_any_lan" (lookupPartition nParts (mkReq "/internal/x" .GET 0 false false 0x0a000005)) (some (.proxyPass "internal_up" 30 []))
  assertEq "internal_any_auth" (lookupPartition nParts (mkReq "/internal/x" .GET 0 false true 0x01020304)) (some (.proxyPass "internal_up" 30 []))
  assertEq "ro_post_403" (lookupPartition nParts (mkReq "/readonly/doc" .POST 0 false false 0x01020304)) (some (.status 403 40 []))
  assertEq "ro_get_ok" (lookupPartition nParts (mkReq "/readonly/doc" .GET 0 false false 0x01020304)) (some (.proxyPass "ro_up" 40 []))
  assertEq "static_delete_405" (lookupPartition nParts (mkReq "/static/a" .DELETE)) (some (.status 405 50 []))
  assertEq "static_get_404" (lookupPartition nParts (mkReq "/static/a" .GET)) (some (.status 404 50 []))
''')


class TestBoundedInternalRedirects(NginxSymTestCase):
    def test_error_page_rewrite_try_files_and_loop(self) -> None:
        self.assert_eval_ok(r'''
def denyAll : AccessRule := { allow := false, range := none }

-- 1. error_page 403 -> /err_handler (URI), which is internal-only and has limit_except GET
--    POST -> converted to GET; HEAD -> kept as HEAD
def locProtected : LocationBlock :=
  { pathPrefix := "/secret", kind := .plain, ctx := 1, hopCtx := 1,
    rules := [denyAll],
    errorPages := [{ codes := [403], target := .uri "/err_handler" }],
    upstream := some "secret_up" }

def locErrHandler : LocationBlock :=
  { pathPrefix := "/err_handler", kind := .exact, ctx := 2, hopCtx := 2,
    isInternal := true,
    limitExcept := some { methods := ["GET"], rules := [denyAll], requireAuth := false },
    upstream := some "err_up" }

-- 2. error_page 401 -> @fallback named location (preserves method)
def locNamedErr : LocationBlock :=
  { pathPrefix := "/named_err", kind := .plain, ctx := 3, hopCtx := 3,
    requireAuth := true,
    errorPages := [{ codes := [401], target := .named "fallback" }],
    upstream := some "main_up" }

def locFallback : LocationBlock :=
  { pathPrefix := "fallback", kind := .named, ctx := 4, hopCtx := 4,
    upstream := some "fallback_up" }

-- 3. rewrite ^/rw/old -> /target last; rewrite ^/rw/redir -> 301; rewrite ^/rw/brk -> /target break
def locRewrite : LocationBlock :=
  { pathPrefix := "/rw", kind := .plain, ctx := 5, hopCtx := 5,
    program := [
      .rewrite (rxPrefix "/rw/old") [.lit "/target"] .last,
      .rewrite (rxPrefix "/rw/redir") [.lit "/elsewhere"] (.redirect 301 5),
      .rewrite (rxPrefix "/rw/brk") [.lit "/target"] .stop
    ],
    upstream := some "rw_up" }

def locTarget : LocationBlock :=
  { pathPrefix := "/target", kind := .exact, ctx := 6, hopCtx := 6,
    upstream := some "target_up" }

-- 4. try_files fallback to @fallback
def locTry : LocationBlock :=
  { pathPrefix := "/try", kind := .plain, ctx := 7, hopCtx := 7,
    tryFiles := some { candidates := [([.lit "/missing"], false)], fallback := .named "fallback" } }

-- 5. Infinite internal redirect loop -> 500 after 10 hops
def locLoopA : LocationBlock :=
  { pathPrefix := "/loopA", kind := .exact, ctx := 8, hopCtx := 8,
    program := [.rewrite (rxPrefix "/loopA") [.lit "/loopB"] .last] }

def locLoopB : LocationBlock :=
  { pathPrefix := "/loopB", kind := .exact, ctx := 9, hopCtx := 9,
    program := [.rewrite (rxPrefix "/loopB") [.lit "/loopA"] .last] }

def redirectLocs : List LocationBlock :=
  [locProtected, locErrHandler, locNamedErr, locFallback, locRewrite, locTarget, locTry, locLoopA, locLoopB]

#eval do
  let some parts := symEvalNginx redirectLocs | throw <| IO.userError "symEvalNginx returned none"

  let reqs : List SymHttpRequest := [
    -- Direct external access to internal location -> 404
    mkReq "/err_handler" .GET,
    -- /secret triggers 403 -> /err_handler: POST becomes GET (exempt) -> err_up
    mkReq "/secret/x" .POST,
    -- /secret triggers 403 -> /err_handler: HEAD stays HEAD (not exempt in limit_except GET) -> 403
    mkReq "/secret/x" .HEAD,
    -- /named_err without auth -> 401 -> @fallback -> fallback_up
    mkReq "/named_err/a" .POST 0 false false,
    -- /named_err with auth -> main_up
    mkReq "/named_err/a" .POST 0 false true,
    -- rewrite last -> jumps to /target -> target_up
    mkReq "/rw/old/1" .GET,
    -- rewrite redirect -> 301
    mkReq "/rw/redir/1" .GET,
    -- rewrite break -> stays in locRewrite -> rw_up
    mkReq "/rw/brk/1" .GET,
    -- rewrite miss -> stays in locRewrite -> rw_up
    mkReq "/rw/other" .GET,
    -- try_files -> @fallback -> fallback_up
    mkReq "/try/page" .GET,
    -- redirect loop -> 500
    mkReq "/loopA" .GET
  ]

  for r in reqs do
    let conc := evalNginx redirectLocs (SymHttpRequest.toHttpRequest r)
    assertEq s!"redirect({String.ofList r.path},{repr r.method})" (lookupPartition parts r) (some conc)

  -- Verify concrete expected outcomes
  assertEq "internal_direct_404" (evalNginx redirectLocs (mkReq "/err_handler" .GET).toHttpRequest) (.status 404 2 [])
  assertEq "err_post_to_get" (evalNginx redirectLocs (mkReq "/secret/x" .POST).toHttpRequest)
    (.proxyPass "err_up" 2 [{ ctx := 1, cause := .error 403 }])
  assertEq "err_head_403" (evalNginx redirectLocs (mkReq "/secret/x" .HEAD).toHttpRequest)
    (.status 403 2 [{ ctx := 1, cause := .error 403 }])
  assertEq "named_fallback" (evalNginx redirectLocs (mkReq "/named_err/a" .POST 0 false false).toHttpRequest)
    (.proxyPass "fallback_up" 4 [{ ctx := 3, cause := .error 401 }])
  assertEq "rw_last_target" (evalNginx redirectLocs (mkReq "/rw/old/1" .GET).toHttpRequest)
    (.proxyPass "target_up" 6 [{ ctx := 5, cause := .rewrite }])
  assertEq "rw_redir_301" (evalNginx redirectLocs (mkReq "/rw/redir/1" .GET).toHttpRequest)
    (.status 301 5 [])
  assertEq "rw_break_stays" (evalNginx redirectLocs (mkReq "/rw/brk/1" .GET).toHttpRequest)
    (.proxyPass "rw_up" 5 [{ ctx := 5, cause := .rewrite }])
  assertEq "try_fallback" (evalNginx redirectLocs (mkReq "/try/page" .GET).toHttpRequest)
    (.proxyPass "fallback_up" 4 [{ ctx := 7, cause := .tryFiles }])
  match evalNginx redirectLocs (mkReq "/loopA" .GET).toHttpRequest with
  | .status 500 0 _ => pure ()
  | other => throw <| IO.userError s!"expected 500 loop termination, got {repr other}"
''')


class TestEquivAndEvolution(NginxSymTestCase):
    def test_check_equiv_and_evolution(self) -> None:
        self.assert_eval_ok(r'''
-- Safety: on any request, outcome must NOT be proxyPass to admin_up without auth?
-- Here `safeOut` checks that no request reaches `admin_up`? Wait: authenticated /admin SHOULD reach admin_up!
-- So let's test safety where oldLocs proxies `/admin` to `legacy_admin_up` (unsafe), and newLocs
-- changes `/admin` (unauthenticated) to 401 and authenticated `/admin` to `secure_admin_up` (safe)!
def legacyLocs : List LocationBlock := [
  { pathPrefix := "/admin", kind := .plain, ctx := 1, upstream := some "legacy_admin_up" },
  { pathPrefix := "/api",   kind := .plain, ctx := 2, upstream := some "api_up" }
]

def equivLegacyLocs : List LocationBlock := [
  { pathPrefix := "/api",   kind := .plain, ctx := 2, upstream := some "api_up" },
  { pathPrefix := "/admin", kind := .plain, ctx := 1, upstream := some "legacy_admin_up" }
]

def goodNewLocs : List LocationBlock := [
  { pathPrefix := "/admin", kind := .plain, ctx := 1, requireAuth := true, upstream := some "secure_admin_up" },
  { pathPrefix := "/api",   kind := .plain, ctx := 2, upstream := some "api_up" }
]

def regressedNewLocs : List LocationBlock := [
  { pathPrefix := "/admin", kind := .plain, ctx := 1, requireAuth := true, upstream := some "secure_admin_up" },
  { pathPrefix := "/api",   kind := .plain, ctx := 2, requireAuth := true, upstream := some "api_up" }
]

def adminDelta : HttpReqSet :=
  HttpReqSet.ofPath (DFA.prefixPath "/admin")

-- Safety: new config must never proxy to `legacy_admin_up`
def isSafeOutcome (o : HttpOutcome) : Bool :=
  match o with
  | .proxyPass "legacy_admin_up" _ _ => false
  | _ => true

-- CertifiedEvolution theorem type-check via checkNginxEvolution_certified
theorem evolution_theorem_typecheck
    (h : checkNginxEvolution legacyLocs goodNewLocs adminDelta isSafeOutcome = .certified) :
    CertifiedEvolution (nginxContract legacyLocs goodNewLocs adminDelta isSafeOutcome) :=
  checkNginxEvolution_certified legacyLocs goodNewLocs adminDelta isSafeOutcome none h

#eval do
  -- 1. checkNginxEquiv: certified on reordered equivalent configs
  match checkNginxEquiv legacyLocs equivLegacyLocs with
  | .certified => pure ()
  | other => throw <| IO.userError s!"expected certified equiv, got {repr other}"

  -- 2. checkNginxEquiv: counterexample on non-equivalent configs, validated against Http.evalNginx
  match checkNginxEquiv legacyLocs goodNewLocs with
  | .counterexample cex =>
    let o1 := evalNginx legacyLocs cex.toHttpRequest
    let o2 := evalNginx goodNewLocs cex.toHttpRequest
    if o1 == o2 then
      throw <| IO.userError s!"invalid counterexample: both gave {repr o1}"
    assertEq "cex_in_admin_delta" (SymSet.contains adminDelta cex.toRequestCore) true
  | other => throw <| IO.userError s!"expected counterexample, got {repr other}"

  -- 3. checkNginxEvolution: certified on goodNewLocs
  match checkNginxEvolution legacyLocs goodNewLocs adminDelta isSafeOutcome with
  | .certified => pure ()
  | other => throw <| IO.userError s!"expected certified evolution, got {repr other}"

  -- 4. checkNginxEvolution: safetyViolation on legacyLocs (still proxies to legacy_admin_up)
  match checkNginxEvolution legacyLocs legacyLocs adminDelta isSafeOutcome with
  | .safetyViolation cex =>
    assertEq "sv_outcome_unsafe" (isSafeOutcome (evalNginx legacyLocs cex.toHttpRequest)) false
  | other => throw <| IO.userError s!"expected safetyViolation, got {repr other}"

  -- 5. checkNginxEvolution: regression on regressedNewLocs (/api changed outside adminDelta)
  match checkNginxEvolution legacyLocs regressedNewLocs adminDelta isSafeOutcome with
  | .regression cex =>
    assertEq "reg_outside_delta" (SymSet.contains adminDelta cex.toRequestCore) false
    let o1 := evalNginx legacyLocs cex.toHttpRequest
    let o2 := evalNginx regressedNewLocs cex.toHttpRequest
    if o1 == o2 then
      throw <| IO.userError s!"invalid regression counterexample: both gave {repr o1}"
  | other => throw <| IO.userError s!"expected regression, got {repr other}"

  -- 6. checkNginxEvolution: ineffective when safety holds (trivially safe) but old == new on delta
  let alwaysSafe : HttpOutcome → Bool := fun _ => true
  match checkNginxEvolution legacyLocs equivLegacyLocs adminDelta alwaysSafe with
  | .ineffective => pure ()
  | other => throw <| IO.userError s!"expected ineffective, got {repr other}"
''')


FILE_LOCATIONS = r'''
def siteRoot : Root := { dir := "/srv/www" }

def handlerA : LocationBlock := { pathPrefix := "a", kind := .named, ctx := 1, upstream := some "up_a" }
def handlerB : LocationBlock := { pathPrefix := "b", kind := .named, ctx := 2, upstream := some "up_b" }

/-- `location / { root /srv/www; try_files <candidates> <fallback>; }` -/
def trySite (candidates : List (Template × Bool)) (fallback : Fallback) : List LocationBlock :=
  [ { pathPrefix := "/", ctx := 3, hopCtx := 3, root := some siteRoot,
      tryFiles := some { candidates, fallback } },
    handlerA, handlerB ]

/-- `location / { root /srv/www; index <names>; }` -/
def indexSite (names : List String) : List LocationBlock :=
  [ { pathPrefix := "/", ctx := 4, hopCtx := 4, root := some siteRoot, index := names } ]

/-- The same request on an empty disk. -/
def onEmptyDisk (s : SymHttpRequest) : HttpRequest := { s with files := [], dirs := [] }.toHttpRequest
'''


CAPTURES = r'''
def any : Regex := .rep (.cls true [(10, 10)]) 0 none true        -- `.*`
def segment : Regex := .rep (.cls true [(47, 47)]) 1 none true    -- `[^/]+`

/-- `location / { root /srv; rewrite <pattern> <replacement> break; }` -/
def breakSite (rx : Regex) (replacement : Template) : List LocationBlock :=
  [{ pathPrefix := "/", ctx := 1, hopCtx := 1, root := some ⟨"/srv", 0⟩, index := [],
     program := [.rewrite rx replacement .stop] }]
'''


class TestEveryWorld(NginxSymTestCase):
    """Configurations that the empty disk does not tell apart."""

    def test_try_files(self) -> None:
        self.assert_eval_ok(FILE_LOCATIONS + r'''
#eval do
  -- They differ only when a file exists.
  let l1 := trySite [([.uri], false)] (.named "a")
  let l2 := trySite [([.uri, .lit ".html"], false)] (.named "a")
  let cex ← equivCex "try_files" l1 l2
  let name := "/srv/www" ++ String.ofList cex.path
  assertEq "try_files: the file is in the world" (cex.files.any fun f => f == name || f == name ++ ".html") true
  assertEq "try_files: same outcome without it" (evalNginx l1 (onEmptyDisk cex)) (evalNginx l2 (onEmptyDisk cex))

  -- The fallbacks differ: no file is needed, and the one that is asked for must be missing.
  let cex ← equivCex "fallback" l1 (trySite [([.uri], false)] (.named "b"))
  assertEq "fallback: missing file" (cex.files.contains ("/srv/www" ++ String.ofList cex.path)) false
  assertEq "fallback: V1" (evalNginx l1 { cex with bodySize := 0 }.toHttpRequest)
    (.proxyPass "up_a" 1 [⟨3, .tryFiles⟩])

  -- A directory, with and without its slash.
  let cex ← equivCex "directory" l1 (trySite [([.uri], false), ([.uri, .lit "/"], true)] (.named "a"))
  assertEq "directory: in the world" cex.dirs.isEmpty false

  -- The environment is the same for V1 and V2: asking twice changes nothing.
  expectCertified "twice" l1 (trySite [([.uri], false), ([.uri], false)] (.named "a"))
  expectCertified "directory slash" (trySite [([.uri], true)] (.code 404))
    (trySite [([.uri], true), ([.uri, .lit "/"], true)] (.code 404))
''')

    def test_two_expressions_for_one_file(self) -> None:
        self.assert_eval_ok(FILE_LOCATIONS + r'''
def exactTry (path : String) (candidate : Template) : List LocationBlock :=
  [ { pathPrefix := path, kind := .exact, ctx := 3, hopCtx := 3, root := some siteRoot,
      tryFiles := some { candidates := [(candidate, false)], fallback := .named "a" } }, handlerA ]

#eval do
  -- `$uri` and `/page.html` are the same file for the only path of the location.
  expectCertified "same file" (exactTry "/page.html" [.uri]) (exactTry "/page.html" [.lit "/page.html"])
  let _ ← equivCex "other file" (exactTry "/page" [.uri]) (exactTry "/page" [.lit "/page.html"])

  -- Opposite answers exclude the paths for which the two names are the same.
  let fixed := lit "/srv/www/x"
  let some yes := Box.univ.add (.oracle .file (lit "/srv/www/x")) true | throw <| IO.userError "add"
  let some both := yes.add (.oracle .file ⟨"/srv/www".toList, some 0, [], .all⟩) false | throw <| IO.userError "add"
  assertEq "constant name" fixed.hole none
  assertEq "clash is excluded" (decide (Allowed both.path both.avoid "/x".toList)) false
  assertEq "other paths remain" (decide (Allowed both.path both.avoid "/y".toList)) true
  let some cex := both.choose | throw <| IO.userError "the box has requests"
  assertEq "chosen request is in the box" (both.contains cex.toHttpRequest) true
  assertEq "chosen world" cex.files ["/srv/www/x"]
''')

    def test_index_and_alias(self) -> None:
        self.assert_eval_ok(FILE_LOCATIONS + r'''
#eval do
  let l1 := indexSite ["index.html"]
  let l2 := indexSite ["index.htm"]
  let cex ← equivCex "index" l1 l2
  assertEq "index: the world is not empty" (cex.files.isEmpty && cex.dirs.isEmpty) false
  assertEq "index: same outcome without it" (evalNginx l1 (onEmptyDisk cex)) (evalNginx l2 (onEmptyDisk cex))
  expectCertified "index twice" l1 (indexSite ["index.html", "index.html"])

  -- The order matters only when both files exist.
  let l1 := indexSite ["a.html", "b.html"]
  let cex ← equivCex "index order" l1 (indexSite ["b.html", "a.html"])
  assertEq "index order: both names" (decide (cex.files.length + cex.dirs.length ≥ 2)) true

  -- `location /img/ { alias /data/; }` against `root /data`
  let img (root : Root) : List LocationBlock := [{ pathPrefix := "/img/", ctx := 5, root := some root }]
  let cex ← equivCex "alias" (img ⟨"/data/", 5⟩) (img ⟨"/data", 0⟩)
  assertEq "alias: the world is not empty" (cex.files.isEmpty && cex.dirs.isEmpty) false
  expectCertified "alias" (img ⟨"/data/", 5⟩) (img ⟨"/data", 4⟩)
''')

    def test_evaluation_agrees_in_several_worlds(self) -> None:
        self.assert_eval_ok(FILE_LOCATIONS + r'''
#eval do
  let sites : List (List LocationBlock) := [
    trySite [([.uri], false), ([.uri, .lit "/"], true)] (.uri [.lit "/index.php?q=1"]),
    indexSite ["index.html", "/fallback.html"],
    indexSite ["index.php", "index.html"]
  ]
  let worlds : List (List String × List String) := [
    ([], []),
    (["/srv/www/index.html", "/srv/www/fallback.html"], ["/srv/www"]),
    (["/srv/www/a", "/srv/www/index.php"], ["/srv/www", "/srv/www/b"]),
    (["/srv/www/b/index.html"], ["/srv/www", "/srv/www/a", "/srv/www/b"])
  ]
  for (site, i) in sites.zipIdx do
    let some parts := symEvalNginx site | throw <| IO.userError s!"site {i} is not supported"
    for (files, dirs) in worlds do
      for path in ["/", "/a", "/a/", "/b", "/b/", "/index.html", "", "x"] do
        for method in ([.GET, .POST, .DELETE, .other "PURGE"] : List Method) do
          let r := { mkReq path method with files, dirs }
          assertEq s!"site {i}, {repr r}" (lookupPartition parts r) (some (evalNginx site r.toHttpRequest))
''')

    def test_uninterpreted_patterns(self) -> None:
        self.assert_eval_ok(r'''
def oracleSite (up1 up2 : String) : List LocationBlock := [
  { pathPrefix := "", kind := .regex 7, ctx := 1, upstream := some up1 },
  { pathPrefix := "", kind := .regex 8, ctx := 2, upstream := some up2 },
  { pathPrefix := "/", ctx := 3, upstream := some "root_up" } ]

/-- The pattern is applied to the URI of `error_page`. -/
def errorSite (up : String) : List LocationBlock := [
  { pathPrefix := "", kind := .regex 7, ctx := 1, upstream := some up },
  { pathPrefix := "/", ctx := 3, hopCtx := 3, program := [.ret 403 3 true],
    errorPages := [{ codes := [403], target := .uri "/denied" }] } ]

#eval do
  expectCertified "same patterns" (oracleSite "x" "y") (oracleSite "x" "y")
  let cex ← equivCex "first pattern" (oracleSite "x" "y") (oracleSite "z" "y")
  assertEq "first pattern matches" (cex.regexes.contains 7) true
  let cex ← equivCex "second pattern" (oracleSite "x" "y") (oracleSite "x" "z")
  assertEq "only the second one matches" (cex.regexes.contains 8, cex.regexes.contains 7) (true, false)
  let cex ← equivCex "redirected" (errorSite "x") (errorSite "y")
  if !cex.regexes.contains 7 then
    assertEq "redirected URI matches" (cex.regexAts.contains (7, "/denied")) true
''')

    def test_servers(self) -> None:
        self.assert_eval_ok(r'''
def proxySite (up : String) : List LocationBlock := [{ pathPrefix := "/", ctx := 1, upstream := some up }]

def serversCex (label : String) (s1 s2 : List (List LocationBlock)) : IO SymHttpRequest :=
  match checkServersEquiv s1 s2 with
  | .counterexample cex => do
    if evalServers s1 cex.toHttpRequest == evalServers s2 cex.toHttpRequest then
      throw <| IO.userError s!"{label}: not a counterexample: {repr cex}"
    pure cex
  | other => throw <| IO.userError s!"{label}: expected a counterexample, got {repr other}"

#eval do
  let s1 := [proxySite "a", proxySite "b"]
  match checkServersEquiv s1 s1 with
  | .certified => pure ()
  | other => throw <| IO.userError s!"expected certified, got {repr other}"
  assertEq "supported" (serversEquivSupported s1 s1) true
  let cex ← serversCex "second server" s1 [proxySite "a", proxySite "c"]
  assertEq "second server" cex.server 1
  -- Out of range: `unmodeled 0`, so a server that is added is a difference at its index.
  let cex ← serversCex "added server" s1 (s1 ++ [proxySite "c"])
  assertEq "added server" cex.server 2
  assertEq "out of range" (evalServers s1 { mkReq "/" with server := 9 }.toHttpRequest) (.unmodeled 0)

  let delta := HttpReqSet.ofServer (NatSet.singleton 1)
  match checkServersEvolution s1 [proxySite "a", proxySite "c"] delta (fun _ => true) with
  | .certified => pure ()
  | other => throw <| IO.userError s!"expected certified, got {repr other}"
  match checkServersEvolution s1 [proxySite "d", proxySite "c"] delta (fun _ => true) with
  | .regression cex => assertEq "regression in the other server" cex.server 0
  | other => throw <| IO.userError s!"expected a regression, got {repr other}"
''')

    def test_method_names_and_conditions(self) -> None:
        self.assert_eval_ok(r'''
def limited (methods : List String) : List LocationBlock :=
  [{ pathPrefix := "/", ctx := 1, upstream := some "up",
     limitExcept := some { methods, rules := [{ allow := false }], requireAuth := false } }]

def conditional (cond : Cond) : List LocationBlock :=
  [{ pathPrefix := "/", ctx := 1, upstream := some "up", program := [.branch false cond 1, .ret 444 1 false] }]

#eval do
  let cex ← equivCex "PURGE" (limited ["GET"]) (limited ["GET", "PURGE"])
  assertEq "PURGE" cex.method (.other "PURGE")
  expectCertified "method order" (limited ["GET", "PURGE"]) (limited ["PURGE", "GET"])

  let cex ← equivCex "request_method" (conditional (.equal [.method] [.lit "POST"]))
    (conditional (.equal [.method] [.lit "BAN"]))
  assertEq "request_method" (cex.method.name == "POST" || cex.method.name == "BAN") true
  -- `-e` is `-f` or `-d`
  let cex ← equivCex "-e" (conditional (.entry [.lit "/srv", .uri])) (conditional (.file [.lit "/srv", .uri]))
  assertEq "-e: a directory" cex.dirs.isEmpty false
  expectCertified "-d" (conditional (.dir [.lit "/srv", .uri])) (conditional (.dir [.lit "/srv", .uri, .lit "/"]))
''')

    def test_unsupported_constructs(self) -> None:
        self.assert_eval_ok(r'''
def captureSite (path : String) (isOpaque : Bool) : List LocationBlock :=
  [{ pathPrefix := path, ctx := 1, isOpaque, upstream := some "up",
     program := [.rewrite (.seq .bol (.group 1 (.lit "/a"))) [.lit "/b", .capture 1] .last] }]

#eval do
  let l := captureSite "/" false
  match checkNginxEquiv l l with
  | .unsupported => pure ()
  | other => throw <| IO.userError s!"expected unsupported, got {repr other}"
  assertEq "supported" (nginxSupported l, equivSupported l l) (false, false)
  -- No request reaches the replacement.
  expectCertified "unreachable capture" (captureSite "/c" false) (captureSite "/c" false)
  expectCertified "opaque" (captureSite "/" true) (captureSite "/" true)
''')

    def test_captured_rewrites(self) -> None:
        self.assert_eval_ok(CAPTURES + r'''
def old : Regex := .seq .bol (.seq (.lit "/old/") (.seq (.group 1 any) .eol))

#eval do
  let new : Template := [.lit "/new/", .capture 1]
  let site := breakSite old new
  expectCertified "same site" site site
  -- `^/old(/.*)$ /new$1` gives the same names.
  expectCertified "slash in the group" site
    (breakSite (.seq .bol (.seq (.lit "/old") (.seq (.group 1 (.seq (.lit "/") any)) .eol))) [.lit "/new", .capture 1])

  let cex ← equivCex "another text" site (breakSite old [.lit "/new/x", .capture 1])
  assertEq "another text: prefix" ("/old/".toList.isPrefixOf cex.path) true
  -- Without `$` the pattern also matches when the rest has a newline, and leaves the end out.
  let start := breakSite (.seq .bol (.seq (.lit "/old/") (.group 1 any))) new
  expectCertified "no `$`" start start
  let cex ← equivCex "end of the pattern" site start
  assertEq "end of the pattern: newline" (cex.path.contains '\n') true

  -- `^/old/([^/]+)/(.*)$ /new/$1/$2` does not match `/old/x`.
  let two : Regex := .seq .bol (.seq (.lit "/old/") (.seq (.group 1 segment) (.seq (.lit "/") (.seq (.group 2 any) .eol))))
  let cex ← equivCex "two groups" site (breakSite two [.lit "/new/", .capture 1, .lit "/", .capture 2])
  assertEq "two groups: the first one matches" ("/old/".toList.isPrefixOf cex.path) true
  expectCertified "two groups as one" (breakSite two [.lit "/new/", .capture 1, .lit "/", .capture 2])
    (breakSite (.seq .bol (.seq (.lit "/old/") (.seq (.group 1 (.seq segment (.seq (.lit "/") any))) .eol))) new)

  -- The new URI selects a location.
  let moved (up : String) (text : String) : List LocationBlock := [
    { pathPrefix := "/", ctx := 1, program := [.rewrite old [.lit text, .capture 1] .last] },
    { pathPrefix := "/new/a", kind := .exact, ctx := 2, upstream := some up } ]
  expectCertified "last" (moved "x" "/new/") (moved "x" "/new/")
  let cex ← equivCex "last: upstream" (moved "x" "/new/") (moved "y" "/new/")
  assertEq "last: path" (["/old/a", "/new/a", "/old/a\n"].contains (String.ofList cex.path)) true
  let cex ← equivCex "last: text" (moved "x" "/new/") (moved "x" "/new")
  assertEq "last: text" (String.ofList (cex.path.take 5)) "/old/"
''')

    def test_captures_agree_with_the_evaluation(self) -> None:
        """Every short path, with the file that the new URI names."""
        self.assert_eval_ok(CAPTURES + r'''
def words : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => [] :: (words n).flatMap fun w => ['/', 'a', '?', '\n'].map (· :: w)

def sites : List (String × Regex × Template) := [
  ("dollar", .seq .bol (.seq (.lit "/a") (.seq (.group 1 any) .eol)), [.lit "/n/", .capture 1]),
  ("no dollar", .seq .bol (.seq (.lit "/a") (.group 1 any)), [.lit "/n", .capture 1, .lit ".x"]),
  ("literal in the group", .seq .bol (.seq (.group 1 (.seq (.lit "/a") any)) .eol), [.capture 1, .lit "/"]),
  ("whole path", .seq .bol (.seq (.group 1 any) .eol), [.lit "/n", .capture 1]),
  ("two groups", .seq .bol (.seq (.lit "/") (.seq (.group 1 segment) (.seq (.lit "/") (.seq (.group 2 any) .eol)))),
    [.lit "/n/", .capture 1, .lit "/", .capture 2]),
  ("segment", .seq .bol (.seq (.lit "/") (.seq (.group 1 segment) .eol)), [.lit "/n/", .capture 1]),
  ("letters", .seq .bol (.seq (.lit "/") (.seq (.group 1 (.rep (.cls false [(97, 122)]) 1 none true)) .eol)),
    [.lit "/n/", .capture 1]),
  ("text after", .seq .bol (.seq (.lit "/") (.seq (.group 1 any) (.seq (.lit "a") .eol))), [.lit "/n/", .capture 1, .lit "ab"])
]

#eval show IO Unit from do
  for (name, rx, replacement) in sites do
    let site := breakSite rx replacement
    let some parts := symEvalNginx site | throw <| IO.userError s!"{name} is not supported"
    let mut matched := 0
    for word in words 4 do
      let path := String.ofList ('/' :: word)
      let uri := ((rx.search false path).map fun captures =>
        evalTemplate (mkReq path).toHttpRequest .GET path [] captures replacement).getD path
      if uri != path then matched := matched + 1
      for files in [["/srv" ++ uri], []] do
        let r := { mkReq path with files }
        assertEq s!"{name}, {repr path}" (lookupPartition parts r) (some (evalNginx site r.toHttpRequest))
    assertEq s!"{name}: some paths match" (decide (matched > 3)) true
''')

    def test_captures_that_stay_unsupported(self) -> None:
        self.assert_eval_ok(CAPTURES + r'''
#eval show IO Unit from do
  let rest : Regex := .seq (.group 1 any) .eol
  for (name, rx, replacement) in ([
    ("no `^`", .seq (.lit "/a") rest, [.lit "/n", .capture 1]),
    ("optional text", .seq .bol (.seq (.rep (.lit "/a") 0 (some 1) true) rest), [.lit "/n", .capture 1]),
    ("text in a class", .seq .bol (.seq (.cls false [(47, 47), (97, 98)]) rest), [.lit "/n", .capture 1]),
    ("class without `$`", .seq .bol (.seq (.lit "/") (.group 1 segment)), [.lit "/n/", .capture 1]),
    ("group in a group", .seq .bol (.seq (.group 1 (.group 2 any)) .eol), [.lit "/n", .capture 1]),
    ("second group only", .seq .bol (.seq (.lit "/") (.seq (.group 1 segment) (.seq (.lit "/") (.group 2 any)))),
      [.lit "/n/", .capture 2]),
    ("text after the group", .seq .bol (.seq (.lit "/") (.seq (.group 1 any) (.seq (.lit ".a") .eol))), [.capture 1]),
    ("twice", .seq .bol rest, [.capture 1, .capture 1]),
    ("with the path", .seq .bol rest, [.uri, .capture 1])
  ] : List (String × Regex × Template)) do
    let site := breakSite rx replacement
    match checkNginxEquiv site site with
    | .unsupported => assertEq name (equivSupported site site) false
    | other => throw <| IO.userError s!"{name}: expected unsupported, got {repr other}"
''')

    def test_evolution_with_static_files(self) -> None:
        self.assert_eval_ok(FILE_LOCATIONS + r'''
def noProxyB (o : HttpOutcome) : Bool :=
  match o with
  | .proxyPass "up_b" _ _ => false
  | _ => true

def everyFile : FileSafety noProxyB := FileSafety.all fun _ _ _ => rfl

#eval do
  let l1 := trySite [([.uri], false)] (.code 404)
  let l2 := trySite [([.uri], false)] (.named "a")
  let l3 := trySite [([.uri], false)] (.named "b")
  -- The safety predicate is a function: without a description of the safe names it is not decided.
  match checkNginxEvolution l1 l2 SymSet.univ noProxyB with
  | .unsupported => pure ()
  | other => throw <| IO.userError s!"expected unsupported, got {repr other}"
  match checkNginxEvolution l1 l2 SymSet.univ noProxyB (some everyFile) with
  | .certified => pure ()
  | other => throw <| IO.userError s!"expected certified, got {repr other}"
  match checkNginxEvolution l1 l3 SymSet.univ noProxyB (some everyFile) with
  | .safetyViolation cex => assertEq "unsafe" (noProxyB (evalNginx l3 cex.toHttpRequest)) false
  | other => throw <| IO.userError s!"expected a safety violation, got {repr other}"
  match checkNginxEvolution l1 l2 (HttpReqSet.ofPath (DFA.prefixPath "/new")) noProxyB (some everyFile) with
  | .regression cex =>
    assertEq "regression" (evalNginx l1 cex.toHttpRequest == evalNginx l2 cex.toHttpRequest) false
  | other => throw <| IO.userError s!"expected a regression, got {repr other}"
''')


if __name__ == "__main__":
    unittest.main()

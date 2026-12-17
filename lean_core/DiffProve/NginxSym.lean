/-
  DiffProve.NginxSym
  ------------------
  Verified symbolic evaluation of Nginx configurations, and differential checkers whose theorems
  range over every `Http.HttpRequest`: every path, method name, body size and client address, every
  set of files and directories, every answer of the regular expressions that are not interpreted,
  and every index of the selected server.

  Method:
    1. The evaluation of `DiffProve.Http` is mirrored by a decision tree (`Tree`) whose questions
       (`Atom`) are either a set of requests (`HttpReqSet`) or one query to the environment: does
       the file, the directory or the match of an uninterpreted pattern exist for this name? The
       name is a `UriExpr`, an expression over the request path.
    2. `Tree.explore` follows the tree with a `Box`: a set of requests and the answers given so
       far. Two queries can denote the same name for some paths. A box with opposite answers
       excludes these paths, which form a regular language (`DFA.textPaths`, `DFA.dirPaths`), so a
       box is empty exactly when its set of requests is empty.
    3. `Box.choose` gives a complete request: its world has the finite set of files, directories
       and matches that were answered positively.

  Main theorems: `symEvalNginx_correct`, `checkNginxEquiv_certified_iff`,
  `checkNginxEquiv_counterexample`, `checkNginxEvolution_certified_iff`, and the same for lists of
  servers (`checkServersEquiv_certified_iff`, `checkServersEvolution_certified_iff`). An index out
  of range selects no server: `Http.evalServers` answers `unmodeled 0`, and the server theorems
  cover this case.

  Supported fragment. The predicates `nginxSupported`, `equivSupported` and `evolutionSupported`
  are computed. They are false, and the checkers answer `unsupported`, when some request reaches
  one of these constructs:
    - a regular expression that `DFA.ofRegex` rejects (an anchor that stays inside the pattern when
      its alternations are taken apart, as in `a^b` or `(?:a$)+`, or more than 4096 states),
      applied to a text that depends on the path;
    - a replacement of `rewrite` that uses a capture (`$1`), unless `captureParts` recognises it. It
      does so when the two conditions below hold, and the captures are then the end of the URI:
        - the pattern is `^`, a literal text, capturing groups with literal texts between or after
          them, and possibly `$` (`^/old/(.*)$`, `^(/old/.*)$`, `^/([^/]+)/(.*)$`, `^/(.*)\.html$`).
          No text is optional or variable outside the groups. With `$`, the match cannot end with a
          newline, or its last part is a class with the newline that is repeated without limit
          (`[^/]+`). Without `$`, the last part is `.*` or `.+` and no part matches a newline;
        - the replacement has all the groups in the same order, with the same texts between and
          after them (`/new/$1`, `/new/$1/$2`, `/new/$1.html`), and no other capture;
    - a replacement that uses a capture, for the URIs with a newline that the pattern leaves out of
      the match, when the URI was already cut in this way or has a text with a newline added to it;
    - a comparison of two names where only one of them lost the end of the path from a newline on,
      for the paths with a newline among the first characters, which the other name does not have
      (`DFA.newlineGuard`), or when a constant text of a name contains a newline;
    - `$request_uri` in a text, and `$request_method` in a text while the method is the one of the
      client, except in a comparison with a constant text (`$request_method = POST`);
    - a text that contains the request path twice (`$uri$uri`, `$uri` next to a capture);
    - a `try_files` fallback that contains the request path, for the paths that contain `?`;
    - in `checkNginxEvolution` and `checkServersEvolution`, a static file whose name depends on the
      path when no `FileSafety` describes the safe names;
    - an automaton over the limits of `DFA.Machine.toDFA`.
  A construct that no request reaches does not matter. Nothing is certified over a restricted set
  of requests or environments.
-/

import DiffProve.SymSet
import DiffProve.RegexDFA
import DiffProve.Http
import DiffProve.Core

namespace DiffProve.NginxSym

open DiffProve
open DiffProve.Http

/-! ## 1. Requests and sets of requests -/

instance : Fresh Method :=
  Fresh.ofInjective (fun i => Method.other (freshName i)) fun i j h =>
    freshName_inj i j (Method.other.inj h)

/-- The part of a request that does not involve files or uninterpreted patterns. -/
structure RequestCore where
  path             : List Char
  method           : Method
  bodySize         : Nat
  hasContentLength : Bool
  hasAuth          : Bool
  clientAddr       : Nat
  server           : Nat := 0
  deriving DecidableEq, Repr

def RequestCore.of (r : HttpRequest) : RequestCore where
  path             := r.path.toList
  method           := r.method
  bodySize         := r.bodySize
  hasContentLength := r.hasContentLength
  hasAuth          := r.hasAuth
  clientAddr       := r.world.clientAddr
  server           := r.server

/-- A request that can be printed: its environment is given by finite lists. The files and the
    directories that are not listed do not exist, and the patterns that are not listed do not
    match. -/
structure SymHttpRequest extends RequestCore where
  files     : List String := []
  dirs      : List String := []           -- without a trailing slash
  regexes   : List Nat := []              -- patterns that match the request path
  regexAts  : List (Nat × String) := []   -- patterns that match a redirected URI
  deriving DecidableEq, Repr

namespace SymHttpRequest

def toHttpRequest (s : SymHttpRequest) : HttpRequest :=
  let w : World := {
    clientAddr := s.clientAddr
    fileExists := fun p => decide (p ∈ s.files)
    dirExists  := fun p => decide (p ∈ s.dirs)
    requestUri := String.ofList s.path
    regexAt    := fun i uri => decide ((i, uri) ∈ s.regexAts)
  }
  let env : RequestEnv := {
    regex  := fun i => decide (i ∈ s.regexes)
    server := s.server
    world  := w
  }
  { path             := String.ofList s.path
    method           := s.method
    bodySize         := s.bodySize
    hasAuth          := s.hasAuth
    hasContentLength := s.hasContentLength
    env              := env }

theorem core_toHttpRequest (s : SymHttpRequest) : RequestCore.of s.toHttpRequest = s.toRequestCore := by
  show (⟨(String.ofList s.path).toList, s.method, s.bodySize, s.hasContentLength, s.hasAuth,
    s.clientAddr, s.server⟩ : RequestCore) = s.toRequestCore
  rw [String.toList_ofList]

end SymHttpRequest

abbrev RequestTuple : Type := List Char × Method × Nat × Bool × Bool × Nat × Nat

instance : RecordTuple RequestCore RequestTuple where
  toTuple r := (r.path, r.method, r.bodySize, r.hasContentLength, r.hasAuth, r.clientAddr, r.server)
  ofTuple t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  toTuple_ofTuple _ := rfl

/-- The fields of `RequestCore` other than the path. -/
abbrev RestTuple : Type := Method × Nat × Bool × Bool × Nat × Nat

def RequestCore.rest (c : RequestCore) : RestTuple :=
  (c.method, c.bodySize, c.hasContentLength, c.hasAuth, c.clientAddr, c.server)

def RequestCore.ofParts (path : List Char) (t : RestTuple) : RequestCore :=
  ⟨path, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩

/-- One component per field of `RequestCore` other than the path. -/
abbrev RestCube : Type :=
  CubeSet (FinCofin Method)
    (CubeSet NatSet
      (CubeSet (EnumSet Bool)
        (CubeSet (EnumSet Bool)
          (CubeSet NatSet NatSet))))

abbrev HttpReqCube : Type := CubeSet DFA RestCube

/-- A set of requests that does not depend on files or on uninterpreted patterns. -/
abbrev HttpReqSet : Type := RecordSet HttpReqCube RequestCore

namespace HttpReqSet

/-- The requests with each field in the given set. -/
def box (path : DFA := DFA.univ)
    (method : FinCofin Method := FinCofin.univ)
    (bodySize : NatSet := NatSet.univ)
    (hasCL : EnumSet Bool := EnumSet.univ)
    (hasAuth : EnumSet Bool := EnumSet.univ)
    (addr : NatSet := NatSet.univ)
    (server : NatSet := NatSet.univ) : HttpReqSet :=
  ⟨CubeSet.cube path
    (CubeSet.cube method
      (CubeSet.cube bodySize
        (CubeSet.cube hasCL
          (CubeSet.cube hasAuth
            (CubeSet.cube addr server)))))⟩

theorem mem_box (path : DFA) (method : FinCofin Method) (bodySize : NatSet)
    (hasCL : EnumSet Bool) (hasAuth : EnumSet Bool) (addr server : NatSet) (r : RequestCore) :
    SymSet.mem (box path method bodySize hasCL hasAuth addr server) r ↔
      path.mem r.path ∧ method.mem r.method ∧ bodySize.mem r.bodySize ∧
      hasCL.mem r.hasContentLength ∧ hasAuth.mem r.hasAuth ∧ addr.mem r.clientAddr ∧
      server.mem r.server := by
  show (CubeSet.cube path (CubeSet.cube method (CubeSet.cube bodySize
    (CubeSet.cube hasCL (CubeSet.cube hasAuth (CubeSet.cube addr server)))))).mem
    (r.path, r.method, r.bodySize, r.hasContentLength, r.hasAuth, r.clientAddr, r.server) ↔ _
  rw [CubeSet.mem_cube]
  refine and_congr Iff.rfl ((CubeSet.mem_cube ..).trans (and_congr Iff.rfl ?_))
  refine (CubeSet.mem_cube ..).trans (and_congr Iff.rfl ?_)
  refine (CubeSet.mem_cube ..).trans (and_congr Iff.rfl ?_)
  refine (CubeSet.mem_cube ..).trans (and_congr Iff.rfl ?_)
  exact CubeSet.mem_cube ..

def ofPath (d : DFA) : HttpReqSet := box (path := d)

theorem mem_ofPath (d : DFA) (r : RequestCore) :
    SymSet.mem (ofPath d) r ↔ d.accepts r.path = true := by
  rw [ofPath, mem_box]
  simp [DFA.mem, FinCofin.mem_univ, EnumSet.mem_univ, NatSet.mem_univ]

def ofMethod (m : FinCofin Method) : HttpReqSet := box (method := m)

theorem mem_ofMethod (m : FinCofin Method) (r : RequestCore) :
    SymSet.mem (ofMethod m) r ↔ m.mem r.method := by
  rw [ofMethod, mem_box]
  simp [DFA.mem_univ, EnumSet.mem_univ, NatSet.mem_univ]

def ofBodySize (b : NatSet) : HttpReqSet := box (bodySize := b)

theorem mem_ofBodySize (b : NatSet) (r : RequestCore) :
    SymSet.mem (ofBodySize b) r ↔ b.mem r.bodySize := by
  rw [ofBodySize, mem_box]
  simp [DFA.mem_univ, FinCofin.mem_univ, EnumSet.mem_univ, NatSet.mem_univ]

def ofHasCL (b : EnumSet Bool) : HttpReqSet := box (hasCL := b)

theorem mem_ofHasCL (b : EnumSet Bool) (r : RequestCore) :
    SymSet.mem (ofHasCL b) r ↔ b.mem r.hasContentLength := by
  rw [ofHasCL, mem_box]
  simp [DFA.mem_univ, FinCofin.mem_univ, EnumSet.mem_univ, NatSet.mem_univ]

def ofHasAuth (b : EnumSet Bool) : HttpReqSet := box (hasAuth := b)

theorem mem_ofHasAuth (b : EnumSet Bool) (r : RequestCore) :
    SymSet.mem (ofHasAuth b) r ↔ b.mem r.hasAuth := by
  rw [ofHasAuth, mem_box]
  simp [DFA.mem_univ, FinCofin.mem_univ, EnumSet.mem_univ, NatSet.mem_univ]

def ofAddr (a : NatSet) : HttpReqSet := box (addr := a)

theorem mem_ofAddr (a : NatSet) (r : RequestCore) :
    SymSet.mem (ofAddr a) r ↔ a.mem r.clientAddr := by
  rw [ofAddr, mem_box]
  simp [DFA.mem_univ, FinCofin.mem_univ, EnumSet.mem_univ, NatSet.mem_univ]

def ofServer (s : NatSet) : HttpReqSet := box (server := s)

theorem mem_ofServer (s : NatSet) (r : RequestCore) :
    SymSet.mem (ofServer s) r ↔ s.mem r.server := by
  rw [ofServer, mem_box]
  simp [DFA.mem_univ, FinCofin.mem_univ, EnumSet.mem_univ, NatSet.mem_univ]

end HttpReqSet

/-! ## 2. Queries to the environment and boxes -/

/-- What a configuration can ask about a name, besides the request itself. -/
inductive OracleKind where
  | regex (id : Nat)     -- uninterpreted pattern, for the request path; the name is ignored
  | regexAt (id : Nat)   -- uninterpreted pattern, for a redirected URI
  | file
  | dir
  deriving DecidableEq, Repr

/-- The answer of the environment of a request. -/
def oracle (r : HttpRequest) : OracleKind → List Char → Bool
  | .regex i, _ => r.regex i
  | .regexAt i, name => r.world.regexAt i (String.ofList name)
  | .file, name => r.world.fileExists (String.ofList name)
  | .dir, name => r.world.dirExists (String.ofList (trimSlashes name))

/-- Whether every environment gives the same answer for the two names. -/
def sameKey : OracleKind → List Char → List Char → Bool
  | .regex _, _, _ => true
  | .regexAt _, a, b => decide (a = b)
  | .file, a, b => decide (a = b)
  | .dir, a, b => decide (trimSlashes a = trimSlashes b)

theorem oracle_congr (r : HttpRequest) (k : OracleKind) (a b : List Char)
    (h : sameKey k a b = true) : oracle r k a = oracle r k b := by
  cases k with
  | regex i => rfl
  | regexAt i =>
    exact congrArg (fun x => r.world.regexAt i (String.ofList x)) (of_decide_eq_true h)
  | file => exact congrArg (fun x => r.world.fileExists (String.ofList x)) (of_decide_eq_true h)
  | dir => exact congrArg (fun x => r.world.dirExists (String.ofList x)) (of_decide_eq_true h)

theorem sameKey_comm (k : OracleKind) (a b : List Char) : sameKey k a b = sameKey k b a := by
  cases k with
  | regex i => rfl
  | regexAt i => exact decide_eq_decide.2 eq_comm
  | file => exact decide_eq_decide.2 eq_comm
  | dir => exact decide_eq_decide.2 eq_comm

theorem sameKey_self (k : OracleKind) (a : List Char) : sameKey k a a = true := by
  cases k <;> simp [sameKey]

/-- The paths for which the two queries have the same answer in every environment. -/
def keyPaths (k : OracleKind) (a b : PathExpr) : Option DFA :=
  match k with
  | .regex _ => some (DFA.const true)
  | .regexAt _ => DFA.textPaths a b
  | .file => DFA.textPaths a b
  | .dir => DFA.dirPaths a b

theorem keyPaths_accepts (k : OracleKind) (a b : PathExpr) (d : DFA) (h : keyPaths k a b = some d)
    (w : List Char) : d.accepts w = sameKey k (a.eval w) (b.eval w) := by
  unfold keyPaths at h
  cases k with
  | regex i => cases h; rw [DFA.accepts_const]; rfl
  | regexAt i =>
    rw [Bool.eq_iff_iff, DFA.textPaths_accepts a b d h w]
    simp [sameKey]
  | file =>
    rw [Bool.eq_iff_iff, DFA.textPaths_accepts a b d h w]
    simp [sameKey]
  | dir =>
    rw [Bool.eq_iff_iff, DFA.dirPaths_accepts a b d h w]
    simp [sameKey]

/-- `keyPaths` for names without the end of the path. Exact for the paths whose first characters,
    `DFA.newlineGuard a b` of them, contain no newline. -/
def keyCuts (k : OracleKind) (a b : UriExpr) : Option DFA :=
  match k with
  | .regex _ => some (DFA.const true)
  | _ => DFA.sameValues (keyPaths k) a b

theorem keyCuts_accepts (k : OracleKind) (a b : UriExpr) (d : DFA) (h : keyCuts k a b = some d)
    (w : List Char) (hw : '\n' ∉ w.take (DFA.newlineGuard a b)) :
    d.accepts w = sameKey k (a.eval w) (b.eval w) := by
  unfold keyCuts at h
  cases k with
  | regex i => cases h; rw [DFA.accepts_const]; rfl
  | regexAt i =>
    refine Bool.eq_iff_iff.2 ((DFA.sameValues_accepts _ id (fun _ => rfl) (fun p q d hd u => ?_)
      a b d h w hw).trans decide_eq_true_iff.symm)
    rw [keyPaths_accepts _ p q d hd u]
    exact decide_eq_true_iff
  | file =>
    refine Bool.eq_iff_iff.2 ((DFA.sameValues_accepts _ id (fun _ => rfl) (fun p q d hd u => ?_)
      a b d h w hw).trans decide_eq_true_iff.symm)
    rw [keyPaths_accepts _ p q d hd u]
    exact decide_eq_true_iff
  | dir =>
    refine Bool.eq_iff_iff.2 ((DFA.sameValues_accepts _ trimSlashes
      (count_trimSlashes (by decide)) (fun p q d hd u => ?_) a b d h w hw).trans
        decide_eq_true_iff.symm)
    rw [keyPaths_accepts _ p q d hd u]
    exact decide_eq_true_iff

/-- No path of the language has a newline among its first `n` characters. -/
def startsClean (path : DFA) (n : Nat) : Bool :=
  if n = 0 then true
  else
    match DFA.cleanStart n with
    | none => false
    | some d => (path.diff d).isEmpty

theorem startsClean_spec (path : DFA) (n : Nat) (h : startsClean path n = true) (w : List Char)
    (hw : path.accepts w = true) : '\n' ∉ w.take n := by
  unfold startsClean at h
  split at h
  · next hn => rw [hn]; simp
  · split at h
    · cases h
    · next d hd =>
      have hno : (path.diff d).accepts w ≠ true := (DFA.isEmpty_iff _).1 h w
      rw [DFA.accepts_diff, hw, Bool.true_and, DFA.cleanStart_accepts n d hd] at hno
      simpa using hno

/-- A question about a request. -/
inductive Atom where
  | path (set : DFA)
  | rest (set : RestCube)
  | oracle (kind : OracleKind) (name : UriExpr)

def Atom.holds (r : HttpRequest) : Atom → Bool
  | .path set => set.accepts r.path.toList
  | .rest set => SymSet.contains set (RequestCore.of r).rest
  | .oracle kind name => NginxSym.oracle r kind (name.eval r.path.toList)

/-- The same automaton, field by field: a cheap check that two questions are one. -/
def sameDFA (a b : DFA) : Bool :=
  decide (a.partition = b.partition) && decide (a.numStates = b.numStates) &&
    decide (a.start = b.start) && decide (a.accept = b.accept) && decide (a.trans = b.trans)

theorem sameDFA_eq {a b : DFA} (h : sameDFA a b = true) : a = b := by
  simp only [sameDFA, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  cases a; cases b
  dsimp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

/-- The two questions are the same, so that a request gives them the same answer. -/
def Atom.same : Atom → Atom → Bool
  | .path a, .path b => sameDFA a b
  | .rest a, .rest b => decide (a = b)
  | .oracle k e, .oracle k' e' => decide (k = k') && decide (e = e')
  | _, _ => false

theorem Atom.same_holds {a b : Atom} (h : a.same b = true) (r : HttpRequest) : a.holds r = b.holds r := by
  cases a <;> cases b <;> simp only [Atom.same, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
  · rw [sameDFA_eq h]
  · rw [h]
  · rw [h.1, h.2]

/-- The word is in `path` and in no language of `avoid`. -/
def Allowed (path : DFA) (avoid : List DFA) (w : List Char) : Prop :=
  path.accepts w = true ∧ ∀ a ∈ avoid, a.accepts w = false

instance (path : DFA) (avoid : List DFA) (w : List Char) : Decidable (Allowed path avoid w) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A set of requests: those with a path that is allowed and the other fields in `rest`, whose
    environment answers yes to the queries of `pos` and no to the queries of `neg`. For the allowed
    paths, no query of `pos` denotes the same name as a query of `neg`. `hint` is a word that is
    probably allowed: as long as it is, the paths are not an empty set. -/
structure Box where
  path  : DFA
  avoid : List DFA
  hint  : List Char
  rest  : RestCube
  pos   : List (OracleKind × UriExpr)
  neg   : List (OracleKind × UriExpr)
  separate : ∀ p ∈ pos, ∀ n ∈ neg, p.1 = n.1 → ∀ w, Allowed path avoid w →
    sameKey p.1 (p.2.eval w) (n.2.eval w) = false

/-- The paths of `path` for which the query has the same name as one of the list, as several
    languages. -/
def clashes (path : DFA) (k : OracleKind) (e : UriExpr) :
    List (OracleKind × UriExpr) → Option (List DFA)
  | [] => some []
  | q :: rest =>
    if k = q.1 then
      if startsClean path (DFA.newlineGuard e q.2) then
        match keyCuts k e q.2, clashes path k e rest with
        | some d, some ds => if d.numStates = 1 ∧ d.accepts [] = false then some ds else some (d :: ds)
        | _, _ => none
      else none
    else clashes path k e rest

theorem clashes_spec (path : DFA) (k : OracleKind) (e : UriExpr) (w : List Char)
    (hw : path.accepts w = true) :
    ∀ (l : List (OracleKind × UriExpr)) (ds : List DFA), clashes path k e l = some ds →
      ((∀ d ∈ ds, d.accepts w = false) ↔
        ∀ q ∈ l, k = q.1 → sameKey k (e.eval w) (q.2.eval w) = false)
  | [], ds, h => by
    simp only [clashes] at h
    cases h
    simp
  | q :: rest, ds, h => by
    simp only [clashes] at h
    rw [List.forall_mem_cons]
    split at h
    · next hk =>
      split at h
      · next hclean =>
        split at h
        · next d ds' hd hds =>
          have ih := clashes_spec path k e w hw rest ds' hds
          have hkey := keyCuts_accepts k e q.2 d hd w (startsClean_spec path _ hclean w hw)
          split at h
          · next hone =>
            cases h
            rw [ih, ← hkey, DFA.accepts_of_one d hone.1 w, hone.2]
            exact ⟨fun h => ⟨fun _ => rfl, h⟩, fun h => h.2⟩
          · cases h
            rw [List.forall_mem_cons, ih, hkey]
            exact ⟨fun h => ⟨fun _ => h.1, h.2⟩, fun h => ⟨h.1 hk, h.2⟩⟩
        · cases h
      · cases h
    · next hk =>
      rw [clashes_spec path k e w hw rest ds h]
      exact ⟨fun h => ⟨fun h' => absurd h' hk, h⟩, fun h => h.2⟩

theorem allowed_append (path : DFA) (xs ys : List DFA) (w : List Char) :
    Allowed path (xs ++ ys) w ↔ Allowed path ys w ∧ ∀ d ∈ xs, d.accepts w = false := by
  unfold Allowed
  simp only [List.mem_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun a ha => h2 a (Or.inr ha)⟩, fun a ha => h2 a (Or.inl ha)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun a ha => ha.elim (h3 a) (h2 a)⟩

theorem allowed_diff (path a : DFA) (avoid : List DFA) (ha : a ∈ avoid) (w : List Char) :
    Allowed (path.diff a) avoid w ↔ Allowed path avoid w := by
  unfold Allowed
  rw [DFA.accepts_diff, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 a ha⟩, h.2⟩⟩

/-- `path` without the languages of the list. -/
def removeAll (path : DFA) : List DFA → DFA
  | [] => path
  | a :: rest => removeAll (path.diff a) rest

theorem removeAll_accepts (w : List Char) : ∀ (l : List DFA) (path : DFA),
    (removeAll path l).accepts w = true ↔ Allowed path l w
  | [], path => by simp [removeAll, Allowed]
  | a :: rest, path => by
    unfold removeAll
    rw [removeAll_accepts w rest]
    unfold Allowed
    rw [DFA.accepts_diff, Bool.and_eq_true, Bool.not_eq_true', List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- Looks for an allowed word, trying `hint` first. Languages of `avoid` are removed from `path`
    only when they contain the word that was found. -/
def findAllowed : Nat → DFA → List DFA → List Char → Option (DFA × List Char)
  | fuel, path, avoid, hint =>
    if Allowed path avoid hint then some (path, hint)
    else
      match fuel with
      | 0 =>
        let all := removeAll path avoid
        all.choose.map fun w => (all, w)
      | fuel + 1 =>
        match path.choose with
        | none => none
        | some w =>
          match avoid.find? (fun a => a.accepts w) with
          | none => some (path, w)
          | some a => findAllowed fuel (path.diff a) avoid w

theorem findAllowed_some : ∀ (fuel : Nat) (path : DFA) (avoid : List DFA) (hint : List Char)
    (path' : DFA) (w : List Char), findAllowed fuel path avoid hint = some (path', w) →
      Allowed path' avoid w ∧ ∀ u, Allowed path' avoid u ↔ Allowed path avoid u := by
  intro fuel
  induction fuel with
  | zero =>
    intro path avoid hint path' w h
    unfold findAllowed at h
    split at h
    · next ha => cases h; exact ⟨ha, fun _ => Iff.rfl⟩
    · dsimp only at h
      obtain ⟨w', hw, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      have hiff : ∀ u, Allowed (removeAll path avoid) avoid u ↔ Allowed path avoid u := fun u =>
        ⟨fun h => (removeAll_accepts u avoid path).1 h.1,
          fun h => ⟨(removeAll_accepts u avoid path).2 h, h.2⟩⟩
      exact ⟨(hiff _).2 ((removeAll_accepts _ avoid path).1 (DFA.choose_mem _ _ hw)), hiff⟩
  | succ fuel ih =>
    intro path avoid hint path' w h
    unfold findAllowed at h
    split at h
    · next ha => cases h; exact ⟨ha, fun _ => Iff.rfl⟩
    · dsimp only at h
      split at h
      · cases h
      · next w' hw =>
        split at h
        · next hf =>
          cases h
          refine ⟨⟨DFA.choose_mem _ _ hw, fun a ha => ?_⟩, fun _ => Iff.rfl⟩
          exact Bool.eq_false_iff.2 (List.find?_eq_none.1 hf a ha)
        · next a hf =>
          obtain ⟨h1, h2⟩ := ih _ _ _ _ _ h
          exact ⟨h1, fun u => (h2 u).trans (allowed_diff path a avoid (List.mem_of_find?_eq_some hf) u)⟩

theorem findAllowed_none : ∀ (fuel : Nat) (path : DFA) (avoid : List DFA) (hint : List Char),
    findAllowed fuel path avoid hint = none → ∀ u, ¬ Allowed path avoid u := by
  intro fuel
  induction fuel with
  | zero =>
    intro path avoid hint h u hu
    unfold findAllowed at h
    split at h
    · cases h
    · dsimp only at h
      have hc := Option.map_eq_none_iff.1 h
      exact (DFA.isEmpty_iff _).1 ((DFA.choose_none_iff _).1 hc) u ((removeAll_accepts u avoid path).2 hu)
  | succ fuel ih =>
    intro path avoid hint h u hu
    unfold findAllowed at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · next hc => exact (DFA.isEmpty_iff _).1 ((DFA.choose_none_iff _).1 hc) u hu.1
      · split at h
        · cases h
        · next a hf =>
          exact ih _ _ _ h u ((allowed_diff path a avoid (List.mem_of_find?_eq_some hf) u).2 hu)

namespace Box

def univ : Box := ⟨DFA.univ, [], ['/'], SymSet.univ, [], [], fun _ hp => (by cases hp)⟩

def mem (b : Box) (r : HttpRequest) : Prop :=
  (Allowed b.path b.avoid r.path.toList ∧ SymSet.mem b.rest (RequestCore.of r).rest) ∧
  (∀ p ∈ b.pos, oracle r p.1 (p.2.eval r.path.toList) = true) ∧
  ∀ n ∈ b.neg, oracle r n.1 (n.2.eval r.path.toList) = false

def contains (b : Box) (r : HttpRequest) : Bool :=
  (decide (Allowed b.path b.avoid r.path.toList) && SymSet.contains b.rest (RequestCore.of r).rest) &&
  (b.pos.all (fun p => oracle r p.1 (p.2.eval r.path.toList)) &&
    b.neg.all (fun n => !oracle r n.1 (n.2.eval r.path.toList)))

theorem contains_iff (b : Box) (r : HttpRequest) : b.contains r = true ↔ b.mem r := by
  unfold contains mem
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, SymSet.contains_iff,
    List.all_eq_true, List.all_eq_true]
  simp only [Bool.not_eq_true']

theorem mem_univ (r : HttpRequest) : univ.mem r :=
  ⟨⟨⟨DFA.mem_univ _, fun _ ha => (by cases ha)⟩, SymSet.mem_univ _⟩, fun _ hp => (by cases hp),
    fun _ hn => (by cases hn)⟩

/-- The same box with an allowed word as `hint`, or `none` if it is empty. -/
def refresh (b : Box) : Option Box :=
  if SymSet.isEmpty b.rest then none
  else
    match h : findAllowed b.avoid.length b.path b.avoid b.hint with
    | none => none
    | some found => some { b with
        path := found.1, hint := found.2
        separate := fun p hp n hn hk w hw =>
          b.separate p hp n hn hk w (((findAllowed_some _ _ _ _ _ _ h).2 w).1 hw) }

theorem refresh_some (b b' : Box) (h : b.refresh = some b') :
    Allowed b'.path b'.avoid b'.hint ∧ ∀ r, b'.mem r ↔ b.mem r := by
  unfold refresh at h
  split at h
  · cases h
  · split at h
    · cases h
    · next found hf =>
      cases h
      obtain ⟨h1, h2⟩ := findAllowed_some _ _ _ _ _ _ hf
      refine ⟨h1, fun r => ?_⟩
      unfold mem
      dsimp only
      rw [h2]

theorem refresh_none (b : Box) (h : b.refresh = none) (r : HttpRequest) : ¬ b.mem r := by
  intro hr
  unfold refresh at h
  split at h
  · next he => exact (SymSet.isEmpty_iff _).1 he _ hr.1.2
  · split at h
    · next hf => exact findAllowed_none _ _ _ _ hf _ hr.1.1
    · cases h

/-- No request. -/
def clear (b : Box) : Box := { b with rest := SymSet.empty }

theorem not_mem_clear (b : Box) (r : HttpRequest) : ¬ b.clear.mem r :=
  fun h => SymSet.mem_empty _ h.1.2

def addPos (b : Box) (k : OracleKind) (e : UriExpr) : Option Box :=
  match h : clashes b.path k e b.neg with
  | none => none
  | some ds => some { b with
      avoid := ds ++ b.avoid, pos := (k, e) :: b.pos
      separate := fun p hp n hn hk w hw => by
        obtain ⟨h1, h2⟩ := (allowed_append _ _ _ w).1 hw
        rcases List.mem_cons.1 hp with rfl | hp
        · exact (clashes_spec b.path k e w h1.1 b.neg ds h).1 h2 n hn hk
        · exact b.separate p hp n hn hk w h1 }

def addNeg (b : Box) (k : OracleKind) (e : UriExpr) : Option Box :=
  match h : clashes b.path k e b.pos with
  | none => none
  | some ds => some { b with
      avoid := ds ++ b.avoid, neg := (k, e) :: b.neg
      separate := fun p hp n hn hk w hw => by
        obtain ⟨h1, h2⟩ := (allowed_append _ _ _ w).1 hw
        rcases List.mem_cons.1 hn with rfl | hn
        · have hs := (clashes_spec b.path k e w h1.1 b.pos ds h).1 h2 p hp hk.symm
          rw [sameKey_comm, show p.1 = k from hk]
          exact hs
        · exact b.separate p hp n hn hk w h1 }

def restrictPath (b : Box) (path : DFA) (h : ∀ w, path.accepts w = true → b.path.accepts w = true) :
    Box :=
  { b with
    path := path
    separate := fun p hp n hn hk w hw => b.separate p hp n hn hk w ⟨h w hw.1, hw.2⟩ }

/-- The requests of the box for which the answer to the question is `v`. -/
def add (b : Box) : Atom → Bool → Option Box
  | .path d, true => some (b.restrictPath (b.path.inter d) fun w hw => ((DFA.mem_inter _ _ w).1 hw).1)
  | .path d, false => some (b.restrictPath (b.path.diff d) fun w hw => ((DFA.mem_diff _ _ w).1 hw).1)
  | .rest s, true => some { b with rest := SymSet.inter b.rest s }
  | .rest s, false => some { b with rest := SymSet.diff b.rest s }
  | .oracle k e, true =>
    if (k, e) ∈ b.pos then some b
    else if (k, e) ∈ b.neg then some b.clear
    else b.addPos k e
  | .oracle k e, false =>
    if (k, e) ∈ b.neg then some b
    else if (k, e) ∈ b.pos then some b.clear
    else b.addNeg k e

theorem addPos_mem (b b' : Box) (k : OracleKind) (e : UriExpr) (h : b.addPos k e = some b')
    (r : HttpRequest) :
    b'.mem r ↔ b.mem r ∧ oracle r k (e.eval r.path.toList) = true := by
  unfold addPos at h
  split at h
  · cases h
  · next ds hds =>
    cases h
    unfold mem
    simp only [List.forall_mem_cons]
    rw [allowed_append]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, h5⟩, ⟨h2, h3⟩, h4⟩; exact ⟨⟨⟨h1, h5⟩, h3, h4⟩, h2⟩
    · rintro ⟨⟨⟨h1, h5⟩, h3, h4⟩, h2⟩
      refine ⟨⟨⟨h1, (clashes_spec b.path k e _ h1.1 b.neg ds hds).2 fun q hq hk => ?_⟩, h5⟩,
        ⟨h2, h3⟩, h4⟩
      cases hs : sameKey k (e.eval r.path.toList) (q.2.eval r.path.toList) with
      | false => rfl
      | true =>
        have h5 := oracle_congr r k _ _ hs
        have h6 := h4 q hq
        rw [← hk] at h6
        exact absurd (h2.symm.trans (h5.trans h6)) (by decide)

theorem addNeg_mem (b b' : Box) (k : OracleKind) (e : UriExpr) (h : b.addNeg k e = some b')
    (r : HttpRequest) :
    b'.mem r ↔ b.mem r ∧ oracle r k (e.eval r.path.toList) = false := by
  unfold addNeg at h
  split at h
  · cases h
  · next ds hds =>
    cases h
    unfold mem
    simp only [List.forall_mem_cons]
    rw [allowed_append]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, h5⟩, h3, h2, h4⟩; exact ⟨⟨⟨h1, h5⟩, h3, h4⟩, h2⟩
    · rintro ⟨⟨⟨h1, h5⟩, h3, h4⟩, h2⟩
      refine ⟨⟨⟨h1, (clashes_spec b.path k e _ h1.1 b.pos ds hds).2 fun q hq hk => ?_⟩, h5⟩,
        h3, h2, h4⟩
      cases hs : sameKey k (e.eval r.path.toList) (q.2.eval r.path.toList) with
      | false => rfl
      | true =>
        have h5 := oracle_congr r k _ _ hs
        have h6 := h3 q hq
        rw [← hk] at h6
        exact absurd (h2.symm.trans (h5.trans h6)) (by decide)

theorem add_mem (b b' : Box) (a : Atom) (v : Bool) (h : b.add a v = some b') (r : HttpRequest) :
    b'.mem r ↔ b.mem r ∧ a.holds r = v := by
  cases a with
  | path d =>
    show _ ↔ b.mem r ∧ d.accepts r.path.toList = v
    cases v with
    | true =>
      simp only [add] at h
      cases h
      unfold mem restrictPath Allowed
      dsimp only
      rw [DFA.accepts_inter, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact ⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h2⟩
      · rintro ⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h2⟩; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    | false =>
      simp only [add] at h
      cases h
      unfold mem restrictPath Allowed
      dsimp only
      rw [DFA.accepts_diff, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact ⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h2⟩
      · rintro ⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h2⟩; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  | rest s =>
    show _ ↔ b.mem r ∧ SymSet.contains s (RequestCore.of r).rest = v
    have hs : SymSet.contains s (RequestCore.of r).rest = true ↔ SymSet.mem s (RequestCore.of r).rest :=
      SymSet.contains_iff _ _
    cases v with
    | true =>
      simp only [add] at h
      cases h
      unfold mem
      dsimp only
      rw [SymSet.mem_inter, hs]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩
      · rintro ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
    | false =>
      simp only [add] at h
      cases h
      unfold mem
      dsimp only
      rw [SymSet.mem_diff, ← hs, Bool.not_eq_true]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩
      · rintro ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
  | oracle k e =>
    show _ ↔ b.mem r ∧ NginxSym.oracle r k (e.eval r.path.toList) = v
    cases v with
    | true =>
      simp only [add] at h
      split at h
      · next hp =>
        cases h
        exact ⟨fun hr => ⟨hr, hr.2.1 _ hp⟩, fun hr => hr.1⟩
      · split at h
        · next hn =>
          cases h
          refine ⟨fun hr => absurd hr (b.not_mem_clear r), fun hr => ?_⟩
          exact absurd (hr.2.symm.trans (hr.1.2.2 _ hn)) (by decide)
        · exact addPos_mem b b' k e h r
    | false =>
      simp only [add] at h
      split at h
      · next hn =>
        cases h
        exact ⟨fun hr => ⟨hr, hr.2.2 _ hn⟩, fun hr => hr.1⟩
      · split at h
        · next hp =>
          cases h
          refine ⟨fun hr => absurd hr (b.not_mem_clear r), fun hr => ?_⟩
          exact absurd (hr.2.symm.trans (hr.1.2.1 _ hp)) (by decide)
        · exact addNeg_mem b b' k e h r

/-- `(b.add q true, b.add q false)`, except that a box whose paths all give the same answer is kept
    as it is. For a server with many locations, this is the usual case. -/
def split (b : Box) : Atom → Option Box × Option Box
  | .path d =>
    let yes := b.path.inter d
    if yes.numStates = 1 ∧ yes.accepts [] = false then (some b.clear, some b)
    else
      let no := b.path.diff d
      if no.numStates = 1 ∧ no.accepts [] = false then (some b, some b.clear)
      else
        (some (b.restrictPath yes fun w hw => ((DFA.mem_inter _ _ w).1 hw).1),
          some (b.restrictPath no fun w hw => ((DFA.mem_diff _ _ w).1 hw).1))
  | q => (b.add q true, b.add q false)

theorem split_mem (b yes no : Box) (q : Atom) (h : b.split q = (some yes, some no))
    (r : HttpRequest) :
    (yes.mem r ↔ b.mem r ∧ q.holds r = true) ∧ (no.mem r ↔ b.mem r ∧ q.holds r = false) := by
  cases q with
  | path d =>
    simp only [split] at h
    split at h
    · next he =>
      cases h
      have hno : b.mem r → d.accepts r.path.toList = false := fun hr => by
        have h1 := DFA.accepts_of_one _ he.1 r.path.toList
        rw [he.2, DFA.accepts_inter, hr.1.1.1, Bool.true_and] at h1
        exact h1
      refine ⟨⟨fun hr => absurd hr (b.not_mem_clear r), fun hr => ?_⟩,
        ⟨fun hr => ⟨hr, hno hr⟩, fun hr => hr.1⟩⟩
      exact absurd ((hno hr.1).symm.trans hr.2) (by decide)
    · split at h
      · next he =>
        cases h
        have hyes : b.mem r → d.accepts r.path.toList = true := fun hr => by
          have h1 := DFA.accepts_of_one _ he.1 r.path.toList
          rw [he.2, DFA.accepts_diff, hr.1.1.1, Bool.true_and] at h1
          simpa using h1
        refine ⟨⟨fun hr => ⟨hr, hyes hr⟩, fun hr => hr.1⟩,
          ⟨fun hr => absurd hr (b.not_mem_clear r), fun hr => ?_⟩⟩
        exact absurd ((hyes hr.1).symm.trans hr.2) (by decide)
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact ⟨b.add_mem yes (.path d) true h1 r, b.add_mem no (.path d) false h2 r⟩
  | rest s =>
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact ⟨b.add_mem yes _ true h1 r, b.add_mem no _ false h2 r⟩
  | oracle k e =>
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact ⟨b.add_mem yes _ true h1 r, b.add_mem no _ false h2 r⟩

/-- The request `c` in the world where the queries of `pos` are the only ones answered by yes. -/
def witness (b : Box) (c : RequestCore) : SymHttpRequest where
  toRequestCore := c
  files := b.pos.filterMap fun p =>
    if p.1 = .file then some (String.ofList (p.2.eval c.path)) else none
  dirs := b.pos.filterMap fun p =>
    if p.1 = .dir then some (String.ofList (trimSlashes (p.2.eval c.path))) else none
  regexes := b.pos.filterMap fun p =>
    match p.1 with
    | .regex i => some i
    | _ => none
  regexAts := b.pos.filterMap fun p =>
    match p.1 with
    | .regexAt i => some (i, String.ofList (p.2.eval c.path))
    | _ => none

theorem witness_oracle (b : Box) (c : RequestCore) (k : OracleKind) (name : List Char) :
    oracle (b.witness c).toHttpRequest k name = true ↔
      ∃ p ∈ b.pos, p.1 = k ∧ sameKey k (p.2.eval c.path) name = true := by
  cases k with
  | regex i =>
    show decide (i ∈ (b.witness c).regexes) = true ↔ _
    rw [decide_eq_true_iff]
    unfold witness
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨p, hp, h⟩
      split at h
      · next j hj => cases h; exact ⟨p, hp, hj, rfl⟩
      · cases h
    · rintro ⟨p, hp, hk, _⟩
      exact ⟨p, hp, by rw [hk]⟩
  | regexAt i =>
    show decide ((i, String.ofList name) ∈ (b.witness c).regexAts) = true ↔ _
    rw [decide_eq_true_iff]
    unfold witness
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨p, hp, h⟩
      split at h
      · next j hj =>
        injection h with h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact ⟨p, hp, by rw [hj, h1], decide_eq_true (String.ofList_injective h2)⟩
      · cases h
    · rintro ⟨p, hp, hk, h⟩
      exact ⟨p, hp, by rw [hk]; exact congrArg (fun x => some (i, String.ofList x)) (of_decide_eq_true h)⟩
  | file =>
    show decide (String.ofList name ∈ (b.witness c).files) = true ↔ _
    rw [decide_eq_true_iff]
    unfold witness
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨p, hp, h⟩
      split at h
      · next hk => exact ⟨p, hp, hk, decide_eq_true (String.ofList_injective (Option.some.inj h))⟩
      · cases h
    · rintro ⟨p, hp, hk, h⟩
      exact ⟨p, hp, by rw [ite_eq_left hk]; exact congrArg (fun x => some (String.ofList x)) (of_decide_eq_true h)⟩
  | dir =>
    show decide (String.ofList (trimSlashes name) ∈ (b.witness c).dirs) = true ↔ _
    rw [decide_eq_true_iff]
    unfold witness
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨p, hp, h⟩
      split at h
      · next hk => exact ⟨p, hp, hk, decide_eq_true (String.ofList_injective (Option.some.inj h))⟩
      · cases h
    · rintro ⟨p, hp, hk, h⟩
      exact ⟨p, hp, by rw [ite_eq_left hk]; exact congrArg (fun x => some (String.ofList x)) (of_decide_eq_true h)⟩

/-- A request of the box, with its world. -/
def choose (b : Box) : Option SymHttpRequest :=
  match b.refresh with
  | none => none
  | some b => (SymSet.choose b.rest).map fun t => b.witness (.ofParts b.hint t)

theorem witness_mem (b : Box) (c : RequestCore) (hpath : Allowed b.path b.avoid c.path)
    (hrest : SymSet.mem b.rest c.rest) : b.mem (b.witness c).toHttpRequest := by
  have hcore : RequestCore.of (b.witness c).toHttpRequest = c := SymHttpRequest.core_toHttpRequest _
  have hw : (b.witness c).toHttpRequest.path.toList = c.path := congrArg RequestCore.path hcore
  refine ⟨⟨by rw [hw]; exact hpath, by rw [hcore]; exact hrest⟩, fun p hp => ?_, fun n hn => ?_⟩
  · rw [hw]
    exact (witness_oracle b c p.1 _).2 ⟨p, hp, rfl, sameKey_self _ _⟩
  · rw [hw]
    cases ho : oracle (b.witness c).toHttpRequest n.1 (n.2.eval c.path) with
    | false => rfl
    | true =>
      obtain ⟨p, hp, hk, hs⟩ := (witness_oracle b c n.1 _).1 ho
      have := b.separate p hp n hn hk c.path hpath
      rw [hk] at this
      rw [this] at hs
      cases hs

theorem choose_mem (b : Box) (s : SymHttpRequest) (h : b.choose = some s) : b.mem s.toHttpRequest := by
  unfold choose at h
  split at h
  · cases h
  · next b' hb =>
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hw, hiff⟩ := refresh_some b b' hb
    exact (hiff _).1 (b'.witness_mem (.ofParts b'.hint t) hw (SymSet.choose_mem _ _ ht))

theorem choose_none (b : Box) (h : b.choose = none) (r : HttpRequest) : ¬ b.mem r := by
  intro hr
  unfold choose at h
  split at h
  · next hb => exact b.refresh_none hb r hr
  · next b' hb =>
    have h1 := Option.map_eq_none_iff.1 h
    exact (SymSet.isEmpty_iff _).1 ((SymSet.choose_none_iff _).1 h1) _
      (((refresh_some b b' hb).2 r).2 hr).1.2

end Box

/-! ## 3. Decision trees -/

/-- A computation that asks questions about the request. `fail` is an unsupported construct. -/
inductive Tree (α : Type) where
  | fail
  | leaf (value : α)
  | ask (question : Atom) (next : Bool → Tree α)

namespace Tree

variable {α β : Type}

/-- The result for a request, `none` if an unsupported construct is reached. -/
def run (r : HttpRequest) : Tree α → Option α
  | fail => none
  | leaf a => some a
  | ask q next => run r (next (q.holds r))

def bind (t : Tree α) (f : α → Tree β) : Tree β :=
  match t with
  | fail => fail
  | leaf a => f a
  | ask q next => ask q fun b => (next b).bind f

theorem run_bind (r : HttpRequest) (t : Tree α) (f : α → Tree β) :
    (t.bind f).run r = (t.run r).bind fun a => (f a).run r := by
  induction t with
  | fail => rfl
  | leaf a => rfl
  | ask q next ih => exact ih (q.holds r)

/-- The pair of results of two trees. Where both ask the same question, it is asked once, so that
    two trees with the same structure give a tree of that size and not of the product of the sizes. -/
def zip (t1 : Tree α) (t2 : Tree β) : Tree (α × β) :=
  match t1, t2 with
  | fail, _ => fail
  | leaf a, t2 => t2.bind fun b => leaf (a, b)
  | ask q next, ask q' next' =>
    if q.same q' then ask q fun v => zip (next v) (next' v)
    else ask q fun v => zip (next v) (ask q' next')
  | ask q next, t2 => ask q fun v => zip (next v) t2

theorem run_zip (r : HttpRequest) (t1 : Tree α) (t2 : Tree β) :
    (zip t1 t2).run r = (t1.run r).bind fun a => (t2.run r).map fun b => (a, b) := by
  induction t1 generalizing t2 with
  | fail => cases t2 <;> rfl
  | leaf a =>
    show (t2.bind fun b => leaf (a, b)).run r = _
    rw [run_bind]
    show _ = (t2.run r).map fun b => (a, b)
    cases t2.run r <;> rfl
  | ask q next ih =>
    cases t2 with
    | fail => exact ih (q.holds r) fail
    | leaf b => exact ih (q.holds r) (leaf b)
    | ask q' next' =>
      unfold zip
      split
      · next hs =>
        show (zip (next (q.holds r)) (next' (q.holds r))).run r = _
        rw [ih]
        show _ = ((next (q.holds r)).run r).bind fun a => ((next' (q'.holds r)).run r).map fun b => (a, b)
        rw [Atom.same_holds hs r]
      · exact ih (q.holds r) (ask q' next')

/-- The result has the property `P`, if there is one. -/
def Holds (t : Tree α) (r : HttpRequest) (P : α → Prop) : Prop := ∀ a, t.run r = some a → P a

theorem Holds.leaf {r : HttpRequest} {P : α → Prop} {a : α} (h : P a) : (Tree.leaf a).Holds r P := by
  intro b hb
  have hb' : some a = some b := hb
  cases hb'
  exact h

theorem Holds.fail {r : HttpRequest} {P : α → Prop} : (Tree.fail : Tree α).Holds r P := by
  intro b hb
  have hb' : (none : Option α) = some b := hb
  cases hb'

theorem Holds.bind {r : HttpRequest} {t : Tree α} {f : α → Tree β} {Q : α → Prop} {P : β → Prop}
    (h : t.Holds r Q) (hf : ∀ a, Q a → (f a).Holds r P) : (t.bind f).Holds r P := by
  intro b hb
  rw [run_bind] at hb
  obtain ⟨a, ha, hb'⟩ := Option.bind_eq_some_iff.1 hb
  exact hf a (h a ha) b hb'

theorem Holds.imp {r : HttpRequest} {t : Tree α} {P Q : α → Prop} (h : t.Holds r P)
    (hPQ : ∀ a, P a → Q a) : t.Holds r Q := fun a ha => hPQ a (h a ha)

theorem Holds.ite {r : HttpRequest} {c : Prop} [Decidable c] {t e : Tree α} {P : α → Prop}
    (ht : c → t.Holds r P) (he : ¬ c → e.Holds r P) : (if c then t else e).Holds r P := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ht h
  · rw [ite_eq_right h]; exact he h

/-- The results of the requests of a box, as a list of boxes that are not empty. -/
def explore : Tree α → Box → Option (List (Box × α))
  | fail, b =>
    match b.refresh with
    | none => some []
    | some _ => none
  | leaf a, b =>
    match b.refresh with
    | none => some []
    | some b => some [(b, a)]
  | ask q next, b =>
    match b.refresh with
    | none => some []
    | some b =>
      match b.split q with
      | (some yes, some no) =>
        match (next true).explore yes, (next false).explore no with
        | some xs, some ys => some (xs ++ ys)
        | _, _ => none
      | _ => none

theorem explore_correct : ∀ (t : Tree α) (b : Box) (out : List (Box × α)), t.explore b = some out →
    (∀ r, b.mem r → ∃ p ∈ out, p.1.mem r) ∧
    (∀ p ∈ out, ∀ r, p.1.mem r → b.mem r ∧ t.run r = some p.2) := by
  intro t
  induction t with
  | fail =>
    intro b out h
    simp only [explore] at h
    split at h
    · next he =>
      cases h
      exact ⟨fun r hr => absurd hr (b.refresh_none he r), fun _ hp => (by cases hp)⟩
    · cases h
  | leaf a =>
    intro b out h
    simp only [explore] at h
    split at h
    · next he =>
      cases h
      exact ⟨fun r hr => absurd hr (b.refresh_none he r), fun _ hp => (by cases hp)⟩
    · next b0 hb0 =>
      cases h
      have hiff := (b.refresh_some b0 hb0).2
      refine ⟨fun r hr => ⟨_, List.mem_singleton.2 rfl, (hiff r).2 hr⟩, fun p hp r hr => ?_⟩
      cases List.mem_singleton.1 hp
      exact ⟨(hiff r).1 hr, rfl⟩
  | ask q next ih =>
    intro b out h
    simp only [explore] at h
    split at h
    · next he =>
      cases h
      exact ⟨fun r hr => absurd hr (b.refresh_none he r), fun _ hp => (by cases hp)⟩
    · next b0 hb0 =>
      have hiff := (b.refresh_some b0 hb0).2
      simp only [← hiff]
      split at h
      · next yes no hsplit =>
        have hmem := Box.split_mem b0 yes no q hsplit
        split at h
        · next xs ys hxs hys =>
          cases h
          obtain ⟨hcov1, hsnd1⟩ := ih true yes xs hxs
          obtain ⟨hcov2, hsnd2⟩ := ih false no ys hys
          constructor
          · intro r hr
            cases hq : q.holds r with
            | true =>
              obtain ⟨p, hp, hm⟩ := hcov1 r ((hmem r).1.2 ⟨hr, hq⟩)
              exact ⟨p, List.mem_append_left _ hp, hm⟩
            | false =>
              obtain ⟨p, hp, hm⟩ := hcov2 r ((hmem r).2.2 ⟨hr, hq⟩)
              exact ⟨p, List.mem_append_right _ hp, hm⟩
          · intro p hp r hr
            rcases List.mem_append.1 hp with hp | hp
            · obtain ⟨hm, hrun⟩ := hsnd1 p hp r hr
              obtain ⟨hb, hq⟩ := (hmem r).1.1 hm
              refine ⟨hb, ?_⟩
              show (next (q.holds r)).run r = some p.2
              rw [hq]; exact hrun
            · obtain ⟨hm, hrun⟩ := hsnd2 p hp r hr
              obtain ⟨hb, hq⟩ := (hmem r).2.1 hm
              refine ⟨hb, ?_⟩
              show (next (q.holds r)).run r = some p.2
              rw [hq]; exact hrun
        · cases h
      · cases h

/-- No request reaches an unsupported construct. -/
def supported (t : Tree α) : Bool := (t.explore Box.univ).isSome

/-- Outcome of the search for a request. -/
inductive Search where
  | unsupported
  | absent
  | found (s : SymHttpRequest)

/-- Looks for a request whose result is `true`. -/
def find (t : Tree Bool) : Search :=
  match t.explore Box.univ with
  | none => .unsupported
  | some out =>
    match out.findSome? (fun p => if p.2 then p.1.choose else none) with
    | none => .absent
    | some s => .found s

theorem find_found (t : Tree Bool) (s : SymHttpRequest) (h : t.find = .found s) :
    t.run s.toHttpRequest = some true := by
  unfold find at h
  split at h
  · cases h
  · next out hout =>
    split at h
    · cases h
    · next s' hs =>
      cases h
      obtain ⟨p, hp, hc⟩ := List.exists_of_findSome?_eq_some hs
      split at hc
      · next hv =>
        have := ((explore_correct t _ out hout).2 p hp _ (p.1.choose_mem _ hc)).2
        rw [this, hv]
      · cases hc

theorem find_absent (t : Tree Bool) (h : t.find = .absent) (r : HttpRequest) :
    t.run r = some false := by
  unfold find at h
  split at h
  · cases h
  · next out hout =>
    split at h
    · next hs =>
      obtain ⟨hcov, hsnd⟩ := explore_correct t _ out hout
      obtain ⟨p, hp, hm⟩ := hcov r (Box.mem_univ r)
      have hrun := (hsnd p hp r hm).2
      have hnone := List.findSome?_eq_none_iff.1 hs p hp
      cases hv : p.2 with
      | false => rw [hrun, hv]
      | true =>
        rw [hv] at hnone
        exact absurd hm (p.1.choose_none hnone r)
    · cases h

theorem find_unsupported (t : Tree Bool) (h : t.find = .unsupported) : t.supported = false := by
  unfold find at h
  unfold supported
  split at h
  · next hn => rw [hn]; rfl
  · split at h <;> cases h

end Tree

/-! ### A static condition on trees

  `Tree.static` is computed from a tree alone, following every branch, without any exploration:
  the tree cannot reach `fail`, and its questions to the environment are pairwise compatible
  (`namesCompatible`). Then `Box.addPos` and `Box.addNeg` never fail, so no exploration of the tree
  is `unsupported` (`Tree.explore_some_of_static`, `Tree.find_ne_of_static`). -/

section Static

variable {α : Type}

/-- The questions to the environment that the tree can ask, following every branch, or `none` if
    it can reach `fail`. -/
def Tree.oracles : Tree α → Option (List (OracleKind × UriExpr))
  | .fail => none
  | .leaf _ => some []
  | .ask q next =>
    match (next true).oracles, (next false).oracles with
    | some a, some c => some ((match q with | .oracle k e => [(k, e)] | _ => []) ++ a ++ c)
    | _, _ => none

/-- Every value of a leaf, following every branch. -/
def Tree.leaves : Tree α → List α
  | .fail => []
  | .leaf a => [a]
  | .ask _ next => (next true).leaves ++ (next false).leaves

/-- Two questions to the environment that `Box.addPos` and `Box.addNeg` can always combine: the
    same one, two of different kinds, or two names that need no newline guard and whose common
    values form an automaton (`keyCuts`). -/
def namesCompatible (a b : OracleKind × UriExpr) : Bool :=
  decide (a = b) || decide (a.1 ≠ b.1) ||
    (decide (DFA.newlineGuard a.2 b.2 = 0) && (keyCuts a.1 a.2 b.2).isSome)

def allCompatible (ns : List (OracleKind × UriExpr)) : Bool :=
  ns.all fun a => ns.all fun b => namesCompatible a b

/-- **Static condition.** The tree cannot reach `fail`, and its questions to the environment are
    pairwise compatible. -/
def Tree.static (t : Tree α) : Bool :=
  match t.oracles with
  | some ns => allCompatible ns.eraseDups
  | none => false

/-- The questions to the environment of the box are among `ns`. -/
def Box.namesIn (b : Box) (ns : List (OracleKind × UriExpr)) : Prop :=
  (∀ x ∈ b.pos, x ∈ ns) ∧ ∀ x ∈ b.neg, x ∈ ns

theorem Box.univ_namesIn (ns : List (OracleKind × UriExpr)) : Box.univ.namesIn ns :=
  ⟨fun _ h => (by simp [Box.univ] at h), fun _ h => (by simp [Box.univ] at h)⟩

theorem clashes_isSome (path : DFA) (k : OracleKind) (e : UriExpr) :
    ∀ l : List (OracleKind × UriExpr),
      (∀ q ∈ l, k = q.1 → DFA.newlineGuard e q.2 = 0 ∧ (keyCuts k e q.2).isSome = true) →
      (clashes path k e l).isSome = true
  | [], _ => rfl
  | q :: rest, h => by
    have ih := clashes_isSome path k e rest fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    unfold clashes
    split
    · next hk =>
      obtain ⟨hg, hc⟩ := h q List.mem_cons_self hk
      rw [hg]
      simp only [startsClean, ↓reduceIte]
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hc
      obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 ih
      rw [hd, hds]
      dsimp only
      split <;> rfl
    · exact ih

theorem Box.refresh_names {b b' : Box} (h : b.refresh = some b') : b'.pos = b.pos ∧ b'.neg = b.neg := by
  unfold refresh at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩

section

variable {ns : List (OracleKind × UriExpr)}

/-- What a question must satisfy, so that a box whose questions are among `ns` can take it. -/
def Fits (ns : List (OracleKind × UriExpr)) (x : OracleKind × UriExpr) : Prop :=
  x ∈ ns ∧ ∀ c ∈ ns, namesCompatible x c = true

theorem Box.add_some {b : Box}
    (hb : b.namesIn ns) (q : Atom) (hq : ∀ k e, q = .oracle k e → Fits ns (k, e)) (v : Bool) :
    ∃ b', b.add q v = some b' ∧ b'.namesIn ns := by
  cases q with
  | path d => cases v <;> exact ⟨_, rfl, hb⟩
  | rest s => cases v <;> exact ⟨_, rfl, hb⟩
  | oracle k e =>
    obtain ⟨he, hc⟩ := hq k e rfl
    have key : ∀ l : List (OracleKind × UriExpr), (∀ x ∈ l, x ∈ ns) → (k, e) ∉ l →
        (clashes b.path k e l).isSome = true := fun l hl hn =>
      clashes_isSome _ _ _ l fun x hx hk => by
        have := hc _ (hl x hx)
        simp only [namesCompatible, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at this
        rcases this with (h | h) | ⟨h1, h2⟩
        · exact absurd (h ▸ hx) hn
        · exact absurd hk h
        · exact ⟨h1, h2⟩
    cases v with
    | true =>
      simp only [add]
      split
      · exact ⟨_, rfl, hb⟩
      · split
        · exact ⟨_, rfl, hb⟩
        · next _ hn =>
          unfold addPos
          have hs := key b.neg hb.2 hn
          split
          · next h => rw [h] at hs; cases hs
          · refine ⟨_, rfl, fun x hx => ?_, hb.2⟩
            rcases List.mem_cons.1 hx with rfl | hx
            · exact he
            · exact hb.1 x hx
    | false =>
      simp only [add]
      split
      · exact ⟨_, rfl, hb⟩
      · split
        · exact ⟨_, rfl, hb⟩
        · next _ hn =>
          unfold addNeg
          have hs := key b.pos hb.1 hn
          split
          · next h => rw [h] at hs; cases hs
          · refine ⟨_, rfl, hb.1, fun x hx => ?_⟩
            rcases List.mem_cons.1 hx with rfl | hx
            · exact he
            · exact hb.2 x hx

theorem Box.split_some {b : Box}
    (hb : b.namesIn ns) (q : Atom) (hq : ∀ k e, q = .oracle k e → Fits ns (k, e)) :
    ∃ y n, b.split q = (some y, some n) ∧ y.namesIn ns ∧ n.namesIn ns := by
  cases q with
  | path d =>
    simp only [split]
    split
    · exact ⟨_, _, rfl, hb, hb⟩
    · split
      · exact ⟨_, _, rfl, hb, hb⟩
      · exact ⟨_, _, rfl, hb, hb⟩
  | rest s =>
    obtain ⟨y, hy, hy'⟩ := Box.add_some hb (.rest s) hq true
    obtain ⟨n, hn, hn'⟩ := Box.add_some hb (.rest s) hq false
    exact ⟨y, n, by show (b.add _ true, b.add _ false) = _; rw [hy, hn], hy', hn'⟩
  | oracle k e =>
    obtain ⟨y, hy, hy'⟩ := Box.add_some hb (.oracle k e) hq true
    obtain ⟨n, hn, hn'⟩ := Box.add_some hb (.oracle k e) hq false
    exact ⟨y, n, by show (b.add _ true, b.add _ false) = _; rw [hy, hn], hy', hn'⟩

theorem Tree.explore_some_of_oracles :
    ∀ (t : Tree α) (l : List (OracleKind × UriExpr)), t.oracles = some l → (∀ x ∈ l, Fits ns x) →
      ∀ b : Box, b.namesIn ns → ∃ out, t.explore b = some out ∧ ∀ p ∈ out, p.1.namesIn ns := by
  intro t
  induction t with
  | fail => intro l ht; cases ht
  | leaf a =>
    intro _ _ _ b hb
    simp only [Tree.explore]
    cases hr : b.refresh with
    | none => exact ⟨[], rfl, fun _ h => by cases h⟩
    | some b0 =>
      refine ⟨_, rfl, fun p hp => ?_⟩
      rcases List.mem_singleton.1 hp with rfl
      obtain ⟨h1, h2⟩ := Box.refresh_names hr
      exact ⟨h1 ▸ hb.1, h2 ▸ hb.2⟩
  | ask q next ih =>
    intro l ht hl b hb
    simp only [Tree.oracles] at ht
    split at ht
    · next a c ha hc' =>
      cases ht
      have hq : ∀ k e, q = .oracle k e → Fits ns (k, e) := fun k e h => hl _ (by subst h; simp)
      simp only [Tree.explore]
      cases hr : b.refresh with
      | none => exact ⟨[], rfl, fun _ h => by cases h⟩
      | some b0 =>
        obtain ⟨h1, h2⟩ := Box.refresh_names hr
        have hb0 : b0.namesIn ns := ⟨h1 ▸ hb.1, h2 ▸ hb.2⟩
        obtain ⟨y, n, hs, hy, hn⟩ := Box.split_some hb0 q hq
        obtain ⟨xs, hxs, hxs'⟩ := ih true a ha (fun x hx => hl x (by simp [hx])) y hy
        obtain ⟨ys, hys, hys'⟩ := ih false c hc' (fun x hx => hl x (by simp [hx])) n hn
        simp only [hs, hxs, hys]
        exact ⟨xs ++ ys, rfl, fun p hp => (List.mem_append.1 hp).elim (hxs' p) (hys' p)⟩
    · cases ht

end

theorem allCompatible_iff (ns : List (OracleKind × UriExpr)) :
    allCompatible ns.eraseDups = true ↔ ∀ a ∈ ns, ∀ c ∈ ns, namesCompatible a c = true := by
  simp only [allCompatible, List.all_eq_true, List.mem_eraseDups]

/-- **Static condition.** An exploration of a static tree is never `unsupported`, from a box whose
    questions are those of the tree. -/
theorem Tree.explore_some_of_static {t : Tree α} (h : t.static = true) :
    ∃ ns, t.oracles = some ns ∧ ∀ b : Box, b.namesIn ns →
      ∃ out, t.explore b = some out ∧ ∀ p ∈ out, p.1.namesIn ns := by
  unfold Tree.static at h
  split at h
  · next ns hns =>
    exact ⟨ns, hns, Tree.explore_some_of_oracles t ns hns
      fun x hx => ⟨hx, (allCompatible_iff ns).1 h x hx⟩⟩
  · cases h

/-- A tree without question to the environment and without `fail` can be explored from any box. -/
theorem Tree.explore_some_of_plain {t : Tree α} (h : t.oracles = some []) (b : Box) :
    ∃ out, t.explore b = some out :=
  let ⟨out, ho, _⟩ := Tree.explore_some_of_oracles (ns := b.pos ++ b.neg) t [] h
    (fun _ hx => by cases hx) b
    ⟨fun x hx => List.mem_append_left _ hx, fun x hx => List.mem_append_right _ hx⟩
  ⟨out, ho⟩

theorem Tree.find_ne_of_static {t : Tree Bool} (h : t.static = true) : t.find ≠ .unsupported := by
  obtain ⟨ns, _, he⟩ := Tree.explore_some_of_static h
  obtain ⟨out, ho, _⟩ := he Box.univ (Box.univ_namesIn ns)
  unfold Tree.find
  rw [ho]
  dsimp only
  split <;> exact fun h => by cases h

/-- The values of the boxes that an exploration gives are values of leaves. -/
theorem Tree.explore_leaves : ∀ (t : Tree α) (b : Box) (out : List (Box × α)), t.explore b = some out →
    ∀ p ∈ out, p.2 ∈ t.leaves := by
  intro t
  induction t with
  | fail =>
    intro b out h p hp
    simp only [Tree.explore] at h
    split at h
    · cases h; cases hp
    · cases h
  | leaf a =>
    intro b out h p hp
    simp only [Tree.explore] at h
    split at h
    · cases h; cases hp
    · cases h
      rcases List.mem_singleton.1 hp with rfl
      exact List.mem_singleton.2 rfl
  | ask q next ih =>
    intro b out h p hp
    simp only [Tree.explore] at h
    split at h
    · cases h; cases hp
    · split at h
      · split at h
        · next xs ys hxs hys =>
          cases h
          rcases List.mem_append.1 hp with hp | hp
          · exact List.mem_append_left _ (ih true _ xs hxs p hp)
          · exact List.mem_append_right _ (ih false _ ys hys p hp)
        · cases h
      · cases h

end Static

open Tree (Holds)

/-! ## 4. Questions about texts -/

/-- The value of the expression for a request. -/
def _root_.DiffProve.UriExpr.str (e : UriExpr) (r : HttpRequest) : String :=
  String.ofList (e.eval r.path.toList)

theorem toList_str (e : UriExpr) (r : HttpRequest) : (e.str r).toList = e.eval r.path.toList := by
  simp [UriExpr.str]

theorem str_eq_iff (a b : UriExpr) (r : HttpRequest) :
    a.str r = b.str r ↔ a.eval r.path.toList = b.eval r.path.toList :=
  ⟨fun h => String.ofList_injective h, fun h => congrArg String.ofList h⟩

theorem str_of_constant (e : UriExpr) (h : e.hole = none) (r : HttpRequest) :
    e.str r = String.ofList (e.eval []) := congrArg String.ofList (e.eval_of_constant h _ _)

def lit (text : String) : UriExpr := .const text.toList

theorem str_lit (text : String) (r : HttpRequest) : (lit text).str r = text :=
  String.ext (by rw [toList_str, lit, UriExpr.eval_const])

theorem str_path (r : HttpRequest) : UriExpr.path.str r = r.path :=
  String.ext (by rw [toList_str, UriExpr.eval_path])

theorem str_append (a b c : UriExpr) (h : a.append b = some c) (r : HttpRequest) :
    c.str r = a.str r ++ b.str r :=
  String.ext (by
    rw [toList_str, String.toList_append, toList_str, toList_str, UriExpr.eval_append a b c h])

def askPath (d : DFA) : Tree Bool :=
  if d.numStates = 1 then .leaf (d.accepts []) else .ask (.path d) .leaf

theorem askPath_holds (d : DFA) (r : HttpRequest) :
    (askPath d).Holds r (· = d.accepts r.path.toList) := by
  refine Holds.ite (fun h => Holds.leaf (d.accepts_of_one h _).symm) fun _ => ?_
  intro b hb
  have hb' : some (d.accepts r.path.toList) = some b := hb
  cases hb'
  rfl

def askRest (s : RestCube) : Tree Bool := .ask (.rest s) .leaf

theorem askRest_holds (s : RestCube) (r : HttpRequest) :
    (askRest s).Holds r fun b => b = true ↔ SymSet.mem s (RequestCore.of r).rest := by
  intro b hb
  have hb' : some (SymSet.contains s (RequestCore.of r).rest) = some b := hb
  cases hb'
  exact SymSet.contains_iff _ _

/-- The request is in one of the cubes. -/
def askCubes : List (DFA × RestCube) → Tree Bool
  | [] => .leaf false
  | c :: cs => (askPath c.1).bind fun path =>
    if path then (askRest c.2).bind fun rest => if rest then .leaf true else askCubes cs
    else askCubes cs

theorem askCubes_holds (r : HttpRequest) : ∀ cs : List (DFA × RestCube),
    (askCubes cs).Holds r fun b => b = true ↔
      ∃ c ∈ cs, c.1.accepts r.path.toList = true ∧ SymSet.mem c.2 (RequestCore.of r).rest
  | [] => Holds.leaf (by simp)
  | c :: cs => by
    have ih := askCubes_holds r cs
    have skip : ¬ (c.1.accepts r.path.toList = true ∧ SymSet.mem c.2 (RequestCore.of r).rest) →
        (askCubes cs).Holds r fun b => b = true ↔
          ∃ c' ∈ c :: cs, c'.1.accepts r.path.toList = true ∧ SymSet.mem c'.2 (RequestCore.of r).rest := by
      intro hno
      refine ih.imp fun b hb => hb.trans ?_
      constructor
      · rintro ⟨c', hc, h⟩; exact ⟨c', List.mem_cons_of_mem _ hc, h⟩
      · rintro ⟨c', hc, h⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd h hno
        · exact ⟨c', hc, h⟩
    unfold askCubes
    refine (askPath_holds c.1 r).bind ?_
    rintro _ rfl
    refine Holds.ite (fun hpath => (askRest_holds c.2 r).bind fun b hb => ?_) fun hpath =>
      skip fun h => hpath h.1
    refine Holds.ite (fun hrest => Holds.leaf ?_) fun hrest => skip fun h => hrest (hb.2 h.2)
    exact ⟨fun _ => ⟨c, List.mem_cons_self .., hpath, hb.1 hrest⟩, fun _ => rfl⟩

def askCore (s : HttpReqSet) : Tree Bool := askCubes s.tuples.cubes

theorem askCore_holds (s : HttpReqSet) (r : HttpRequest) (v : Bool)
    (h : SymSet.mem s (RequestCore.of r) ↔ v = true) : (askCore s).Holds r (· = v) := by
  refine (askCubes_holds r s.tuples.cubes).imp fun b hb => Bool.eq_iff_iff.2 (Iff.trans ?_ h)
  exact hb

def askOracle (k : OracleKind) (e : UriExpr) : Tree Bool := .ask (.oracle k e) .leaf

theorem askOracle_holds (k : OracleKind) (e : UriExpr) (r : HttpRequest) :
    (askOracle k e).Holds r (· = oracle r k (e.eval r.path.toList)) := by
  intro b hb
  have hb' : some (oracle r k (e.eval r.path.toList)) = some b := hb
  cases hb'
  rfl

/-- The path is in the language, `none` being an automaton that could not be built. -/
def onPath : Option DFA → Tree Bool
  | none => .fail
  | some d => askPath d

theorem onPath_holds (o : Option DFA) (r : HttpRequest) (v : Bool)
    (h : ∀ d, o = some d → d.accepts r.path.toList = v) : (onPath o).Holds r (· = v) := by
  cases o with
  | none => exact Holds.fail
  | some d => exact (askPath_holds d r).imp fun b hb => hb.trans (h d rfl)

/-- The value of the expression is in the language. -/
def inLanguage (e : UriExpr) (d : DFA) : Tree Bool :=
  if e.hole = none then .leaf (d.accepts (e.eval []))
  else onPath ((d.preimage e.plain).bind (DFA.cutPreimage e.cut))

theorem inLanguage_holds (e : UriExpr) (d : DFA) (r : HttpRequest) :
    (inLanguage e d).Holds r (· = d.accepts (e.eval r.path.toList)) := by
  refine Holds.ite (fun h => Holds.leaf ?_) fun _ => onPath_holds _ r _ fun d' h' => ?_
  · rw [e.eval_of_constant h [] r.path.toList]
  · obtain ⟨d0, h0, h1⟩ := Option.bind_eq_some_iff.1 h'
    rw [DFA.cutPreimage_accepts _ _ _ h1, DFA.preimage_accepts d e.plain d0 h0, e.eval_plain]

/-- The pattern matches the value of the expression. -/
def searches (nocase : Bool) (rx : Regex) (e : UriExpr) : Tree Bool :=
  if e.hole = none then .leaf (rx.test nocase (String.ofList (e.eval [])))
  else
    match DFA.ofRegex nocase rx with
    | none => .fail
    | some d => inLanguage e d

theorem searches_holds (nocase : Bool) (rx : Regex) (e : UriExpr) (r : HttpRequest) :
    (searches nocase rx e).Holds r (· = rx.test nocase (e.str r)) := by
  refine Holds.ite (fun h => Holds.leaf ?_) fun _ => ?_
  · rw [str_of_constant e h]
  · split
    · exact Holds.fail
    · next d hd =>
      refine (inLanguage_holds e d r).imp fun b hb => ?_
      rw [hb, ← toList_str]
      exact DFA.ofRegex_sound nocase rx 4096 d hd _

/-- The path has no newline among its first `n` characters. -/
def cleanPath (n : Nat) : Tree Bool := onPath (DFA.cleanStart n)

theorem cleanPath_holds (n : Nat) (r : HttpRequest) :
    (cleanPath n).Holds r (· = decide ('\n' ∉ r.path.toList.take n)) :=
  onPath_holds _ r _ fun d hd => DFA.cleanStart_accepts n d hd _

def sameValue (a b : UriExpr) : Tree Bool :=
  if a = b then .leaf true
  else if a.hole = none ∧ b.hole = none then .leaf (decide (a.eval [] = b.eval []))
  else (cleanPath (DFA.newlineGuard a b)).bind fun clean =>
    if clean then onPath (DFA.sameValues DFA.sameText a b) else .fail

theorem sameValue_holds (a b : UriExpr) (r : HttpRequest) :
    (sameValue a b).Holds r (· = (a.str r == b.str r)) := by
  refine Holds.ite (fun h => Holds.leaf ?_) fun _ => Holds.ite (fun h => Holds.leaf ?_) fun _ =>
    (cleanPath_holds _ r).bind ?_
  · rw [h]; simp
  · rw [Bool.eq_iff_iff, beq_iff_eq, str_eq_iff, decide_eq_true_iff,
      a.eval_of_constant h.1 [] r.path.toList, b.eval_of_constant h.2 [] r.path.toList]
  · rintro _ rfl
    refine Holds.ite (fun hclean => onPath_holds _ r _ fun d hd => ?_) fun _ => Holds.fail
    rw [Bool.eq_iff_iff, beq_iff_eq, str_eq_iff]
    exact DFA.sameValues_accepts _ id (fun _ => rfl) DFA.sameText_accepts a b d hd _
      (of_decide_eq_true hclean)

theorem code_beq (c t : Char) : Nat.beq c.toNat t.toNat = decide (c = t) := by
  by_cases h : c = t
  · subst h; simp
  · rw [decide_eq_false h]
    cases hb : Nat.beq c.toNat t.toNat with
    | false => rfl
    | true => exact absurd (CharPartition.char_eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb)) h

theorem endsWithSlash_eq (s : String) :
    endsWithSlash s = decide (s.toList.getLast? = some '/') := by
  unfold endsWithSlash
  cases s.toList.getLast? with
  | none => simp
  | some c =>
    show Nat.beq c.toNat '/'.toNat = _
    rw [code_beq]
    simp

def hasSlash (e : UriExpr) : Tree Bool :=
  match e.suf.getLast? with
  | some c => .leaf (decide (c = '/'))
  | none =>
    match DFA.endsSlash with
    | none => .fail
    | some d => inLanguage e d

theorem hasSlash_holds (e : UriExpr) (r : HttpRequest) :
    (hasSlash e).Holds r (· = endsWithSlash (e.str r)) := by
  unfold hasSlash
  split
  · next c hc =>
    refine Holds.leaf ?_
    rw [endsWithSlash_eq, toList_str]
    simp [UriExpr.eval, List.getLast?_append, hc]
  · split
    · exact Holds.fail
    · next d hd =>
      refine (inLanguage_holds e d r).imp fun b hb => ?_
      rw [hb, endsWithSlash_eq, toList_str]
      exact DFA.endsSlash_accepts d hd _

theorem dropTrailingSlashes_eq (s : String) :
    dropTrailingSlashes s = String.ofList (trimSlashes s.toList) := by
  unfold dropTrailingSlashes
  apply congrArg String.ofList
  have hbeq : (fun c : Char => Nat.beq c.toNat 47) = fun c => decide (c = '/') := by
    funext c
    exact code_beq c '/'
  rw [hbeq]
  induction s.toList with
  | nil => rfl
  | cons c t ih =>
    rw [List.reverse_cons, List.dropWhile_append]
    by_cases ht : t.reverse.dropWhile (fun c => decide (c = '/')) = []
    · have ht' : trimSlashes t = [] := by rw [← ih, ht]; rfl
      rw [ht]
      by_cases hc : c = '/' <;> simp [trimSlashes, ht', hc]
    · have ht' : trimSlashes t ≠ [] := by
        rw [← ih]
        intro h
        exact ht (List.reverse_eq_nil_iff.1 h)
      have hne : (t.reverse.dropWhile (fun c => decide (c = '/'))).isEmpty = false := by
        cases hd : t.reverse.dropWhile (fun c => decide (c = '/')) with
        | nil => exact absurd hd ht
        | cons _ _ => rfl
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      rw [ih]
      simp only [trimSlashes]
      rw [ite_eq_right fun h => ht' h.2]

def askFile (e : UriExpr) : Tree Bool :=
  (hasSlash e).bind fun slash => if slash then .leaf false else askOracle .file e

theorem askFile_holds (e : UriExpr) (r : HttpRequest) :
    (askFile e).Holds r (· = isFile r.world (e.str r)) := by
  refine (hasSlash_holds e r).bind ?_
  rintro _ rfl
  refine Holds.ite (fun h => Holds.leaf ?_) fun h => (askOracle_holds _ e r).imp fun b hb => ?_
  · simp [isFile, h]
  · rw [hb]
    simp only [isFile, Bool.eq_false_iff.2 h, Bool.not_false, Bool.true_and]
    rfl

def askDir (e : UriExpr) : Tree Bool := askOracle .dir e

theorem askDir_holds (e : UriExpr) (r : HttpRequest) :
    (askDir e).Holds r (· = isDir r.world (e.str r)) := by
  refine (askOracle_holds _ e r).imp fun b hb => ?_
  rw [hb, isDir, dropTrailingSlashes_eq, toList_str]
  rfl

def askEntry (e : UriExpr) : Tree Bool :=
  (askFile e).bind fun file => if file then .leaf true else askDir e

theorem askEntry_holds (e : UriExpr) (r : HttpRequest) :
    (askEntry e).Holds r (· = isEntry r.world (e.str r)) := by
  refine (askFile_holds e r).bind ?_
  rintro _ rfl
  refine Holds.ite (fun h => Holds.leaf ?_) fun h => (askDir_holds e r).imp fun b hb => ?_
  · simp [isEntry, h]
  · simp [isEntry, hb, Bool.eq_false_iff.2 h]

/-! ### `alias`, `root` and arguments -/

/-- The cut path has at least `n` characters. -/
def longEnough (cut : Cut) (n : Nat) : Tree Bool :=
  onPath ((DFA.lengthAtLeast n).bind (DFA.cutPreimage cut))

theorem longEnough_holds (cut : Cut) (n : Nat) (r : HttpRequest) :
    (longEnough cut n).Holds r (· = decide (n ≤ (cut.apply r.path.toList).length)) :=
  onPath_holds _ r _ fun d hd => by
    obtain ⟨d0, h0, h1⟩ := Option.bind_eq_some_iff.1 hd
    rw [DFA.cutPreimage_accepts _ _ _ h1, DFA.lengthAtLeast_accepts n d0 h0]

/-- The text `w.drop k ++ suf` without its first `m` characters, `w` being the cut path, when
    `w.drop k` has at most `j` characters or `j = m`. -/
def dropLoop (cut : Cut) (k : Nat) (suf : List Char) (m : Nat) : Nat → Tree UriExpr
  | 0 => .leaf (.const (suf.drop m))
  | j + 1 => (longEnough cut (k + j + 1)).bind fun long =>
    if long then
      .leaf (if j + 1 = m then ⟨[], some (k + m), suf, cut⟩ else .const (suf.drop (m - (j + 1))))
    else dropLoop cut k suf m j

theorem dropLoop_holds (cut : Cut) (k : Nat) (suf : List Char) (m : Nat) (hm : 0 < m)
    (r : HttpRequest) :
    ∀ j, j ≤ m → (j = m ∨ ((cut.apply r.path.toList).drop k).length ≤ j) →
      (dropLoop cut k suf m j).Holds r fun x =>
        x.eval r.path.toList = ((cut.apply r.path.toList).drop k ++ suf).drop m := by
  intro j
  induction j with
  | zero =>
    intro _ h
    have hnil : (cut.apply r.path.toList).drop k = [] := by
      rcases h with h | h
      · omega
      · exact List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    refine Holds.leaf ?_
    rw [UriExpr.eval_const, hnil, List.nil_append]
  | succ j ih =>
    intro hj h
    refine (longEnough_holds cut _ r).bind ?_
    rintro _ rfl
    refine Holds.ite (fun hlong => Holds.leaf ?_) fun hlong => ih (by omega) (Or.inr ?_)
    · have hlong' := of_decide_eq_true hlong
      by_cases hjm : j + 1 = m
      · rw [ite_eq_left hjm, List.drop_append_of_le_length (by rw [List.length_drop]; omega)]
        simp [UriExpr.eval, dropHole, List.drop_drop]
      · rw [ite_eq_right hjm, UriExpr.eval_const]
        have hlen : ((cut.apply r.path.toList).drop k).length = j + 1 := by
          have := h.resolve_left hjm
          rw [List.length_drop] at this ⊢
          omega
        have hnil : ((cut.apply r.path.toList).drop k).drop m = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [List.drop_append, hnil, hlen, List.nil_append]
    · have hlong' : ¬ (k + j + 1 ≤ (cut.apply r.path.toList).length) :=
        fun h => hlong (decide_eq_true h)
      rw [List.length_drop]
      omega

/-- The value without its first `n` characters. -/
def dropChars (n : Nat) (e : UriExpr) : Tree UriExpr :=
  match e.hole with
  | none => .leaf (.const ((e.eval []).drop n))
  | some k =>
    if n ≤ e.pre.length then .leaf ⟨e.pre.drop n, some k, e.suf, e.cut⟩
    else if e.suf = [] then .leaf ⟨[], some (k + (n - e.pre.length)), [], e.cut⟩
    else dropLoop e.cut k e.suf (n - e.pre.length) (n - e.pre.length)

theorem dropChars_holds (n : Nat) (e : UriExpr) (r : HttpRequest) :
    (dropChars n e).Holds r fun x => x.eval r.path.toList = (e.eval r.path.toList).drop n := by
  unfold dropChars
  split
  · next h =>
    refine Holds.leaf ?_
    rw [UriExpr.eval_const, e.eval_of_constant h [] r.path.toList]
  · next k h =>
    have heval : e.eval r.path.toList =
        e.pre ++ ((e.cut.apply r.path.toList).drop k ++ e.suf) := by
      simp [UriExpr.eval, h, dropHole]
    refine Holds.ite (fun hn => Holds.leaf ?_) fun hn => ?_
    · rw [heval, List.drop_append_of_le_length hn]
      simp [UriExpr.eval, dropHole]
    · have hskip : (e.eval r.path.toList).drop n =
          ((e.cut.apply r.path.toList).drop k ++ e.suf).drop (n - e.pre.length) := by
        have hnil : e.pre.drop n = [] := List.drop_eq_nil_of_le (by omega)
        rw [heval, List.drop_append, hnil, List.nil_append]
      rw [hskip]
      refine Holds.ite (fun hs => Holds.leaf ?_) fun _ =>
        dropLoop_holds e.cut k e.suf _ (by omega) r _ (Nat.le_refl _) (Or.inl rfl)
      rw [hs]
      simp [UriExpr.eval, dropHole, List.drop_drop]

def underRoot (root : Root) (e : UriExpr) : Tree UriExpr :=
  (dropChars root.strip e).bind fun x => .leaf { x with pre := root.dir.toList ++ x.pre }

theorem underRoot_holds (root : Root) (e : UriExpr) (r : HttpRequest) :
    (underRoot root e).Holds r fun x => x.str r = root.path (e.str r) := by
  refine (dropChars_holds root.strip e r).bind fun x hx => Holds.leaf ?_
  apply String.ext
  rw [toList_str, Root.path, String.toList_append, toList_str, ← hx]
  simp [UriExpr.eval]

/-- The part of a text before the first `?`. -/
def beforeArgs (l : List Char) : List Char := l.takeWhile fun c => !Nat.beq c.toNat 63

theorem beforeArgs_append (a b : List Char) :
    beforeArgs (a ++ b) = if beforeArgs a = a then a ++ beforeArgs b else beforeArgs a := by
  unfold beforeArgs
  rw [List.takeWhile_append]
  by_cases h : a.takeWhile (fun c => !Nat.beq c.toNat 63) = a
  · have hl : (a.takeWhile (fun c => !Nat.beq c.toNat 63)).length = a.length := by rw [h]
    rw [ite_eq_left hl, ite_eq_left h]
  · have hl : ¬ (a.takeWhile (fun c => !Nat.beq c.toNat 63)).length = a.length :=
      fun hl => h ((List.takeWhile_prefix _).eq_of_length hl)
    rw [ite_eq_right hl, ite_eq_right h]

theorem beforeArgs_of_not_mem (l : List Char) (h : '?' ∉ l) : beforeArgs l = l := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    have hc : c ≠ '?' := fun e => h (e ▸ List.mem_cons_self ..)
    have hb : Nat.beq c.toNat 63 = false := (code_beq c '?').trans (decide_eq_false hc)
    unfold beforeArgs at ih ⊢
    rw [List.takeWhile_cons, hb]
    simp only [Bool.not_false, ↓reduceIte]
    rw [ih fun hm => h (List.mem_cons_of_mem _ hm)]

/-- `Http.withoutArgs`. -/
def dropArgs (e : UriExpr) : Tree UriExpr :=
  if e.hole = none then .leaf (.const (beforeArgs (e.eval [])))
  else if beforeArgs e.pre = e.pre then
    match DFA.containsChar '?' with
    | none => .fail
    | some d => (inLanguage ⟨[], e.hole, [], e.cut⟩ d).bind fun found =>
      if found then .fail else .leaf { e with suf := beforeArgs e.suf }
  else .leaf (.const (beforeArgs e.pre))

theorem dropArgs_holds (e : UriExpr) (r : HttpRequest) :
    (dropArgs e).Holds r fun x => x.str r = withoutArgs (e.str r) := by
  have hgoal : ∀ x : UriExpr, x.eval r.path.toList = beforeArgs (e.eval r.path.toList) →
      x.str r = withoutArgs (e.str r) := by
    intro x hx
    unfold withoutArgs
    rw [toList_str]
    exact congrArg String.ofList hx
  refine Holds.ite (fun h => Holds.leaf (hgoal _ ?_)) fun _ => Holds.ite (fun hpre => ?_)
    fun hpre => Holds.leaf (hgoal _ ?_)
  · rw [UriExpr.eval_const, e.eval_of_constant h [] r.path.toList]
  · split
    · exact Holds.fail
    · next d hd =>
      refine (inLanguage_holds _ d r).bind ?_
      rintro _ rfl
      refine Holds.ite (fun _ => Holds.fail) fun hno => Holds.leaf (hgoal _ ?_)
      have hmem : '?' ∉ dropHole e.hole (e.cut.apply r.path.toList) := by
        intro hm
        apply hno
        rw [DFA.containsChar_accepts '?' d hd]
        simpa [UriExpr.eval] using hm
      unfold UriExpr.eval
      rw [beforeArgs_append, ite_eq_left hpre, beforeArgs_append,
        ite_eq_left (beforeArgs_of_not_mem _ hmem)]
  · rw [UriExpr.eval_const]
    unfold UriExpr.eval
    rw [beforeArgs_append, ite_eq_right hpre]

/-! ### Texts without their end -/

theorem chopNewline_append (a b : List Char) (h : b ≠ []) :
    chopNewline (a ++ b) = a ++ chopNewline b := by
  revert h
  refine snoc_induction (P := fun b => b ≠ [] → chopNewline (a ++ b) = a ++ chopNewline b)
    (fun h => absurd rfl h) (fun u c _ _ => ?_) b
  rw [← List.append_assoc, chopNewline_snoc, chopNewline_snoc]
  by_cases hc : c = '\n'
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc, List.append_assoc]

theorem chopNewline_drop (w : List Char) (k : Nat) :
    chopNewline (w.drop k) = (chopNewline w).drop k := by
  by_cases h : w.drop k = []
  · rw [h]
    have hlen := List.drop_eq_nil_iff.1 h
    have := (Cut.chop.apply_prefix w).length_le
    exact (List.drop_eq_nil_of_le (Nat.le_trans this hlen)).symm
  · have hw := chopNewline_append (w.take k) (w.drop k) h
    rw [List.take_append_drop] at hw
    have hlen : (w.take k).length = k := by
      have : ¬ w.length ≤ k := fun hk => h (List.drop_eq_nil_of_le hk)
      rw [List.length_take]; omega
    rw [hw, List.drop_append_of_le_length (Nat.le_of_eq hlen.symm),
      List.drop_eq_nil_of_le (Nat.le_of_eq hlen), List.nil_append]

/-- The value without a final newline. -/
def chopValue (e : UriExpr) : Tree UriExpr :=
  if e.hole = none then .leaf (.const (chopNewline (e.eval [])))
  else if e.suf ≠ [] then .leaf { e with suf := chopNewline e.suf }
  else
    match DFA.endsNewline with
    | none => .fail
    | some d => (inLanguage e d).bind fun ends =>
      if ends then
        if e.cut = .all ∧ '\n' ∉ e.pre then .leaf { e with cut := .chop } else .fail
      else .leaf e

theorem chopValue_holds (e : UriExpr) (r : HttpRequest) :
    (chopValue e).Holds r fun x => x.eval r.path.toList = chopNewline (e.eval r.path.toList) := by
  refine Holds.ite (fun h => Holds.leaf ?_) fun _ => Holds.ite (fun hs => Holds.leaf ?_) fun hs => ?_
  · rw [UriExpr.eval_const, e.eval_of_constant h [] r.path.toList]
  · unfold UriExpr.eval
    rw [chopNewline_append _ _ fun h => hs (List.append_eq_nil_iff.1 h).2, chopNewline_append _ _ hs]
  · split
    · exact Holds.fail
    · next d hd =>
      refine (inLanguage_holds e d r).bind ?_
      rintro _ rfl
      rw [DFA.endsNewline_accepts d hd]
      refine Holds.ite (fun _ => Holds.ite (fun hc => Holds.leaf ?_) fun _ => Holds.fail)
        fun hno => Holds.leaf (chopNewline_of_ne fun h => hno (decide_eq_true h)).symm
      have hsuf : e.suf = [] := Classical.byContradiction hs
      cases hh : e.hole with
      | none => simp [UriExpr.eval, hh, hsuf, dropHole, chopNewline_of_ne (w := e.pre)
          fun h => hc.2 (List.mem_of_getLast? h)]
      | some k =>
        simp only [UriExpr.eval, hh, hsuf, hc.1, dropHole, List.append_nil, Cut.apply]
        rw [← chopNewline_drop]
        by_cases hnil : r.path.toList.drop k = []
        · rw [hnil, List.append_nil]
          exact (List.append_nil _).trans
            (chopNewline_of_ne fun h => hc.2 (List.mem_of_getLast? h)).symm
        · exact (chopNewline_append _ _ hnil).symm

/-- The value up to its first newline. -/
def lineValue (e : UriExpr) : Tree UriExpr :=
  if e.hole = none then .leaf (.const (firstLine (e.eval [])))
  else
    match DFA.containsChar '\n' with
    | none => .fail
    | some d => (inLanguage e d).bind fun found =>
      if found then
        if '\n' ∈ e.pre then .leaf (.const (firstLine e.pre))
        else if '\n' ∈ e.suf then .fail
        else (cleanPath (e.hole.getD 0)).bind fun clean =>
          if clean then .leaf ⟨e.pre, e.hole, [], .line⟩ else .fail
      else .leaf e

theorem lineValue_holds (e : UriExpr) (r : HttpRequest) :
    (lineValue e).Holds r fun x => x.eval r.path.toList = firstLine (e.eval r.path.toList) := by
  refine Holds.ite (fun h => Holds.leaf ?_) fun hh => ?_
  · rw [UriExpr.eval_const, e.eval_of_constant h [] r.path.toList]
  · split
    · exact Holds.fail
    · next d hd =>
      refine (inLanguage_holds e d r).bind ?_
      rintro _ rfl
      rw [DFA.containsChar_accepts '\n' d hd]
      refine Holds.ite (fun hfound => ?_)
        fun hno => Holds.leaf (firstLine_of_not_mem fun h => hno (decide_eq_true h)).symm
      refine Holds.ite (fun hpre => Holds.leaf ?_) fun hpre => Holds.ite (fun _ => Holds.fail)
        fun hsuf => (cleanPath_holds _ r).bind ?_
      · rw [UriExpr.eval_const]
        exact (firstLine_append_of_mem _ hpre).symm
      · rintro _ rfl
        refine Holds.ite (fun hclean => Holds.leaf ?_) fun _ => Holds.fail
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hh
        have hclean := of_decide_eq_true hclean
        have hmem := of_decide_eq_true hfound
        rw [hk] at hclean
        obtain ⟨t, ht⟩ := e.cut.apply_prefix r.path.toList
        simp only [UriExpr.eval, hk, dropHole, List.mem_append, hpre, hsuf, false_or, or_false]
          at hmem
        have htake : '\n' ∉ (e.cut.apply r.path.toList).take k := fun hm => hclean (by
          show '\n' ∈ r.path.toList.take k
          rw [← ht, List.take_append]
          exact List.mem_append_left _ hm)
        have hline : firstLine r.path.toList = firstLine (e.cut.apply r.path.toList) := by
          conv => lhs; rw [← ht]
          exact firstLine_append_of_mem _ (List.mem_of_mem_drop hmem)
        simp only [UriExpr.eval, hk, dropHole, List.append_nil]
        rw [show Cut.apply .line r.path.toList = firstLine r.path.toList from rfl,
          firstLine_append_of_not_mem _ hpre, firstLine_append_of_mem _ hmem, firstLine_drop htake,
          hline]

def cutValue : Cut → UriExpr → Tree UriExpr
  | .all, e => .leaf e
  | .chop, e => chopValue e
  | .line, e => lineValue e

theorem cutValue_holds (cut : Cut) (e : UriExpr) (r : HttpRequest) :
    (cutValue cut e).Holds r fun x => x.eval r.path.toList = cut.apply (e.eval r.path.toList) := by
  cases cut with
  | all => exact Holds.leaf rfl
  | chop => exact chopValue_holds e r
  | line => exact lineValue_holds e r

/-! ### Methods, sizes and addresses -/

/-- The method of the state: the one of the request, or the one set by `error_page`. -/
def methodOf (m : Option Method) (r : HttpRequest) : Method := m.getD r.method

def methodIn (m : Option Method) (l : List Method) : Tree Bool :=
  match m with
  | some m => .leaf (decide (m ∈ l))
  | none => askCore (.ofMethod (.fin l))

theorem methodIn_holds (m : Option Method) (l : List Method) (r : HttpRequest) :
    (methodIn m l).Holds r (· = decide (methodOf m r ∈ l)) := by
  cases m with
  | some m => exact Holds.leaf rfl
  | none =>
    refine askCore_holds _ r _ ?_
    rw [HttpReqSet.mem_ofMethod, decide_eq_true_iff]
    exact Iff.rfl

/-- The methods with a name in the list. -/
def namedMethods (names : List String) : List Method :=
  ([.GET, .POST, .PUT, .DELETE, .HEAD, .OPTIONS, .PATCH] : List Method).filter
    (fun m => names.contains m.name) ++ names.map .other

theorem mem_namedMethods (names : List String) (m : Method) :
    m ∈ namedMethods names ↔ names.contains m.name = true := by
  unfold namedMethods
  rw [List.mem_append, List.mem_filter, List.mem_map]
  cases m <;> simp [Method.name]

def methodNamed (m : Option Method) (names : List String) : Tree Bool :=
  methodIn m (namedMethods names)

theorem methodNamed_holds (m : Option Method) (names : List String) (r : HttpRequest) :
    (methodNamed m names).Holds r (· = names.contains (methodOf m r).name) := by
  refine (methodIn_holds m _ r).imp fun b hb => ?_
  rw [hb, Bool.eq_iff_iff, decide_eq_true_iff, mem_namedMethods]

def canRead (m : Option Method) : Tree Bool := methodIn m [.GET, .HEAD, .POST]

theorem canRead_holds (m : Option Method) (r : HttpRequest) :
    (canRead m).Holds r (· = (methodOf m r).canRead) := by
  refine (methodIn_holds m _ r).imp fun b hb => ?_
  rw [hb]
  cases methodOf m r <;> simp [Method.canRead]

/-- The body is over the limit, and its size is declared or not. -/
def bodyOver (declared : Bool) : Option Nat → Tree Bool
  | none => .leaf false
  | some n => askCore (.box (bodySize := NatSet.atLeast (n + 1)) (hasCL := EnumSet.ofList [declared]))

theorem bodyOver_holds (declared : Bool) (limit : Option Nat) (r : HttpRequest) :
    (bodyOver declared limit).Holds r
      (· = ((r.hasContentLength == declared) && exceedsLimit r.bodySize limit)) := by
  cases limit with
  | none => exact Holds.leaf (by simp [exceedsLimit])
  | some n =>
    refine askCore_holds _ r _ ?_
    rw [HttpReqSet.mem_box, NatSet.mem_atLeast, EnumSet.mem_ofList, Bool.and_eq_true, beq_iff_eq]
    show _ ∧ _ ∧ n + 1 ≤ r.bodySize ∧ r.hasContentLength ∈ [declared] ∧ _ ∧ _ ∧ _ ↔
      _ ∧ decide (r.bodySize > n) = true
    rw [decide_eq_true_iff, List.mem_singleton]
    constructor
    · rintro ⟨_, _, h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨DFA.mem_univ _, FinCofin.mem_univ _, h1, h2, EnumSet.mem_univ _, NatSet.mem_univ _,
        NatSet.mem_univ _⟩

def addressVerdict : List AccessRule → Tree (Option Bool)
  | [] => .leaf none
  | rule :: rest =>
    match rule.range with
    | none => .leaf (some rule.allow)
    | some range => (askCore (.ofAddr (NatSet.range range.1 range.2))).bind fun covered =>
      if covered then .leaf (some rule.allow) else addressVerdict rest

theorem addressVerdict_holds (r : HttpRequest) : ∀ rules : List AccessRule,
    (addressVerdict rules).Holds r (· = addressAllowed r.world.clientAddr rules)
  | [] => Holds.leaf rfl
  | rule :: rest => by
    unfold addressVerdict addressAllowed
    cases hr : rule.range with
    | none =>
      refine Holds.leaf ?_
      simp [AccessRule.covers, hr]
    | some range =>
      dsimp only
      refine (askCore_holds _ r (rule.covers r.world.clientAddr) ?_).bind ?_
      · rw [HttpReqSet.mem_ofAddr, NatSet.mem_range]
        show range.1 ≤ r.world.clientAddr ∧ r.world.clientAddr ≤ range.2 ↔ _
        simp [AccessRule.covers, hr]
      · rintro _ rfl
        refine Holds.ite (fun h => Holds.leaf ?_) fun h =>
          (addressVerdict_holds r rest).imp fun b hb => ?_
        · rw [ite_eq_left h]
        · rw [ite_eq_right h, hb]

theorem refusal_without_auth (v : Option Bool) (a b any : Bool) :
    Http.refusal v false a any = Http.refusal v false b any := by
  unfold Http.refusal
  simp

def refusalWith (rules : List AccessRule) (requireAuth satisfyAny : Bool) : Tree (Option Nat) :=
  (addressVerdict rules).bind fun v =>
    if requireAuth then
      (askCore (.ofHasAuth (EnumSet.ofList [true]))).bind fun auth =>
        .leaf (Http.refusal v true auth satisfyAny)
    else .leaf (Http.refusal v false false satisfyAny)

theorem refusalWith_holds (rules : List AccessRule) (requireAuth satisfyAny : Bool)
    (r : HttpRequest) :
    (refusalWith rules requireAuth satisfyAny).Holds r
      (· = Http.refusal (addressAllowed r.world.clientAddr rules) requireAuth r.hasAuth satisfyAny) := by
  refine (addressVerdict_holds r rules).bind ?_
  rintro _ rfl
  refine Holds.ite (fun h => ?_) fun h => Holds.leaf ?_
  · refine (askCore_holds _ r r.hasAuth ?_).bind ?_
    · rw [HttpReqSet.mem_ofHasAuth, EnumSet.mem_ofList]
      show r.hasAuth ∈ [true] ↔ _
      simp
    · rintro _ rfl
      exact Holds.leaf (by rw [h])
  · rw [Bool.eq_false_iff.2 h]
    exact refusal_without_auth _ _ _ _

def symRefusal (loc : LocationBlock) (m : Option Method) : Tree (Option Nat) :=
  match loc.limitExcept with
  | none => refusalWith loc.rules loc.requireAuth loc.satisfyAny
  | some l => (methodNamed m l.methods).bind fun listed =>
    if listed then refusalWith loc.rules loc.requireAuth loc.satisfyAny
    else refusalWith l.rules l.requireAuth loc.satisfyAny

theorem symRefusal_holds (loc : LocationBlock) (m : Option Method) (r : HttpRequest) :
    (symRefusal loc m).Holds r (· = loc.refusal r (methodOf m r)) := by
  unfold symRefusal LocationBlock.refusal
  cases loc.limitExcept with
  | none => exact refusalWith_holds _ _ _ r
  | some l =>
    refine (methodNamed_holds m l.methods r).bind ?_
    rintro _ rfl
    dsimp only
    refine Holds.ite (fun h => ?_) fun h => ?_
    · rw [ite_eq_left h]; exact refusalWith_holds _ _ _ r
    · rw [ite_eq_right h]; exact refusalWith_holds _ _ _ r

/-! ## 5. Location selection -/

/-- Whether prefix location `a` beats prefix location `b` in `Http.longestPrefix`
    when `aBeforeB = true` means `a` appears strictly before `b` in `locs`. -/
def prefixBeats (a b : LocationBlock) (aBeforeB : Bool) : Bool :=
  decide (a.pathPrefix.length > b.pathPrefix.length) ||
  (decide (a.pathPrefix.length = b.pathPrefix.length) && aBeforeB)

/-- The paths for which `loc`, at position `idx`, is the longest matching prefix location. Only the
    locations whose prefix extends that of `loc` can beat it, so that the others are not subtracted:
    with many locations, the automaton of each one stays small. -/
def prefixWinDFA (locs : List LocationBlock) (idx : Nat) (loc : LocationBlock) : DFA :=
  locs.zipIdx.foldl (fun acc (other, j) =>
    if (other.kind == .plain || other.kind == .noRegex) && prefixBeats other loc (decide (j < idx)) &&
        strStartsWith other.pathPrefix loc.pathPrefix then
      DFA.diff acc (DFA.prefixPath other.pathPrefix)
    else
      acc) (DFA.prefixPath loc.pathPrefix)

theorem mem_prefixWinDFA_fold (idx : Nat) (loc : LocationBlock)
    (w : List Char) :
    ∀ (xs : List (LocationBlock × Nat)) (acc : DFA),
      (xs.foldl (fun acc (other, j) =>
        if (other.kind == .plain || other.kind == .noRegex) && prefixBeats other loc (decide (j < idx)) &&
            strStartsWith other.pathPrefix loc.pathPrefix then
          DFA.diff acc (DFA.prefixPath other.pathPrefix)
        else acc) acc).mem w ↔
      acc.mem w ∧
        ∀ p ∈ xs,
          (p.1.kind = .plain ∨ p.1.kind = .noRegex) →
          prefixBeats p.1 loc (decide (p.2 < idx)) = true →
          strStartsWith p.1.pathPrefix loc.pathPrefix = true →
          ¬ (DFA.prefixPath p.1.pathPrefix).mem w := by
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons hd tl ih =>
    intro acc
    obtain ⟨other, j⟩ := hd
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hcond : ((other.kind == .plain || other.kind == .noRegex) &&
        prefixBeats other loc (decide (j < idx)) && strStartsWith other.pathPrefix loc.pathPrefix) = true
    · rw [ite_eq_left hcond, DFA.mem_diff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
      constructor
      · rintro ⟨⟨ha, hno⟩, htl⟩
        refine ⟨ha, fun p hp hk hb hs => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact hno
        · exact htl p hp' hk hb hs
      · rintro ⟨ha, hall⟩
        exact ⟨⟨ha, hall (other, j) (List.mem_cons_self ..) hcond.1.1 hcond.1.2 hcond.2⟩,
          fun p hp hk hb hs => hall p (List.mem_cons_of_mem _ hp) hk hb hs⟩
    · rw [ite_eq_right hcond]
      constructor
      · rintro ⟨ha, htl⟩
        refine ⟨ha, fun p hp hk hb hs => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp'
        · exfalso; apply hcond
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
          exact ⟨⟨hk, hb⟩, hs⟩
        · exact htl p hp' hk hb hs
      · rintro ⟨ha, hall⟩
        exact ⟨ha, fun p hp hk hb hs => hall p (List.mem_cons_of_mem _ hp) hk hb hs⟩

/-- Two prefixes of one path, the second one at least as long: the first one is a prefix of the
    second. So a location whose prefix does not extend that of `loc` never beats it on a path. -/
theorem startsWith_of_beats {path : String} {a b : LocationBlock} {before : Bool}
    (ha : strStartsWith path a.pathPrefix = true) (hb : strStartsWith path b.pathPrefix = true)
    (hbeats : prefixBeats b a before = true) : strStartsWith b.pathPrefix a.pathPrefix = true := by
  unfold strStartsWith at *
  rw [List.isPrefixOf_iff_prefix] at *
  have hlen : a.pathPrefix.toList.length ≤ b.pathPrefix.toList.length := by
    simp only [prefixBeats, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbeats
    simp only [String.length_toList]
    omega
  exact List.prefix_of_prefix_length_le ha hb hlen

theorem mem_prefixWinDFA (locs : List LocationBlock) (idx : Nat) (loc : LocationBlock) (path : String) :
    (prefixWinDFA locs idx loc).mem path.toList ↔
      strStartsWith path loc.pathPrefix = true ∧
      ∀ j (hj : j < locs.length),
        locs[j].matchesPrefix path = true →
        prefixBeats locs[j] loc (decide (j < idx)) = false := by
  unfold prefixWinDFA
  rw [mem_prefixWinDFA_fold]
  have hbase : (DFA.prefixPath loc.pathPrefix).mem path.toList ↔ strStartsWith path loc.pathPrefix = true := by
    exact DFA.accepts_prefixPath loc.pathPrefix path.toList
  rw [hbase]
  refine and_congr_right fun hloc => ⟨?_, ?_⟩
  · intro hall j hj hm
    have hmem : (locs[j], j) ∈ locs.zipIdx := by
      have := List.getElem_mem (l := locs.zipIdx) (n := j) (by simp [hj])
      simpa [List.getElem_zipIdx] using this
    have hk : locs[j].kind = .plain ∨ locs[j].kind = .noRegex := by
      unfold LocationBlock.matchesPrefix at hm
      cases h : locs[j].kind <;> simp [h] at hm
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsw : strStartsWith path locs[j].pathPrefix = true := by
      unfold LocationBlock.matchesPrefix at hm
      cases h : locs[j].kind <;> simp [h] at hm ⊢ <;> exact hm
    cases hb : prefixBeats locs[j] loc (decide (j < idx))
    · rfl
    · exact absurd ((DFA.accepts_prefixPath locs[j].pathPrefix path.toList).2 hsw)
        (hall (locs[j], j) hmem hk hb (startsWith_of_beats hloc hsw hb))
  · intro hall p hp hk hb _ hmem
    obtain ⟨j, hj, hpeq⟩ := List.getElem_of_mem hp
    have hj' : j < locs.length := by simpa using hj
    simp only [List.getElem_zipIdx, Nat.zero_add] at hpeq
    subst hpeq
    have hsw : strStartsWith path locs[j].pathPrefix = true :=
      (DFA.accepts_prefixPath locs[j].pathPrefix path.toList).1 hmem
    have hm : locs[j].matchesPrefix path = true := by
      unfold LocationBlock.matchesPrefix
      dsimp only at hk
      rcases hk with hk | hk <;> simp [hk, hsw]
    have := hall j hj' hm
    rw [hb] at this; cases this

/-- Characterization of `Http.longestPrefix` by index and length. -/
theorem longestPrefix_go_spec (path : String) :
    ∀ (locs : List LocationBlock) (best : Option (LocationBlock × Nat)),
      let res := longestPrefix path locs (best.map (·.1))
      (res = none ↔ best = none ∧ ∀ loc ∈ locs, loc.matchesPrefix path = false) ∧
      (∀ b, res = some b →
        (∃ i, ∃ _hi : i < locs.length, locs[i] = b ∧ locs[i].matchesPrefix path = true ∧
          (∀ j (hj : j < locs.length), locs[j].matchesPrefix path = true →
            prefixBeats locs[j] b (decide (j < i)) = false) ∧
          (∀ b0 k0, best = some (b0, k0) → b.pathPrefix.length > b0.pathPrefix.length)) ∨
        (∃ k0, best = some (b, k0) ∧
          ∀ j (hj : j < locs.length), locs[j].matchesPrefix path = true →
            locs[j].pathPrefix.length ≤ b.pathPrefix.length)) := by
  intro locs
  induction locs with
  | nil =>
    intro best
    cases best with
    | none => simp [longestPrefix]
    | some bk =>
      obtain ⟨b0, k0⟩ := bk
      simp only [longestPrefix, Option.map_some, Option.some.injEq]
      refine ⟨by simp, fun b hb => Or.inr ⟨k0, by subst hb; rfl, fun j hj => by simp at hj⟩⟩
  | cons hd tl ih =>
    intro best
    unfold longestPrefix
    by_cases hhd : hd.matchesPrefix path = true
    · rw [ite_eq_left hhd]
      cases best with
      | none =>
        simp only [Option.map_none]
        obtain ⟨hnone, hsome⟩ := ih (some (hd, 0))
        refine ⟨?_, ?_⟩
        · exact ⟨fun h => absurd (hnone.1 h).1 (by simp), fun ⟨_, hall⟩ => by
            have := hall hd (List.mem_cons_self ..); rw [hhd] at this; cases this⟩
        · intro b hb
          rcases hsome b hb with ⟨i, hi, rfl, hmi, hwin, hgt⟩ | ⟨_, hEq, hle⟩
          · refine Or.inl ⟨i + 1, by simp [hi], rfl, hmi, ?_, fun _ _ h => by cases h⟩
            intro j hj hmj
            cases j with
            | zero =>
              have hlen : tl[i].pathPrefix.length > hd.pathPrefix.length := hgt hd 0 rfl
              simp [prefixBeats]; omega
            | succ j' =>
              have h1 := hwin j' (by simp at hj; omega) hmj
              simpa [prefixBeats] using h1
          · cases hEq
            refine Or.inl ⟨0, by simp, rfl, hhd, ?_, fun _ _ h => by cases h⟩
            intro j hj hmj
            cases j with
            | zero => simp [prefixBeats]
            | succ j' =>
              have h1 := hle j' (by simp at hj; omega) hmj
              simp [prefixBeats]; omega
      | some bk =>
        obtain ⟨b0, k0⟩ := bk
        simp only [Option.map_some]
        by_cases hgt0 : hd.pathPrefix.length > b0.pathPrefix.length
        · rw [ite_eq_left (by simpa using hgt0)]
          obtain ⟨hnone, hsome⟩ := ih (some (hd, 0))
          refine ⟨?_, ?_⟩
          · exact ⟨fun h => absurd (hnone.1 h).1 (by simp), fun ⟨h, _⟩ => by cases h⟩
          · intro b hb
            rcases hsome b hb with ⟨i, hi, rfl, hmi, hwin, hgt⟩ | ⟨_, hEq, hle⟩
            · refine Or.inl ⟨i + 1, by simp [hi], rfl, hmi, ?_, fun b0' k0' heq => ?_⟩
              · intro j hj hmj
                cases j with
                | zero =>
                  have hlen := hgt hd 0 rfl
                  simp [prefixBeats]; omega
                | succ j' =>
                  have h1 := hwin j' (by simp at hj; omega) hmj
                  simpa [prefixBeats] using h1
              · cases heq; have := hgt hd 0 rfl; omega
            · cases hEq
              refine Or.inl ⟨0, by simp, rfl, hhd, ?_, fun b0' k0' heq => by cases heq; exact hgt0⟩
              intro j hj hmj
              cases j with
              | zero => simp [prefixBeats]
              | succ j' =>
                have h1 := hle j' (by simp at hj; omega) hmj
                simp [prefixBeats]; omega
        · rw [ite_eq_right (by simpa using hgt0)]
          obtain ⟨hnone, hsome⟩ := ih (some (b0, k0))
          refine ⟨?_, ?_⟩
          · exact ⟨fun h => absurd (hnone.1 h).1 (by simp), fun ⟨h, _⟩ => by cases h⟩
          · intro b hb
            rcases hsome b hb with ⟨i, hi, rfl, hmi, hwin, hgt⟩ | ⟨_, hEq, hle⟩
            · refine Or.inl ⟨i + 1, by simp [hi], rfl, hmi, ?_, hgt⟩
              intro j hj hmj
              cases j with
              | zero =>
                have hlen := hgt b0 k0 rfl
                simp [prefixBeats]; omega
              | succ j' =>
                have h1 := hwin j' (by simp at hj; omega) hmj
                simpa [prefixBeats] using h1
            · cases hEq
              refine Or.inr ⟨k0, rfl, fun j hj hmj => ?_⟩
              cases j with
              | zero => simp only [List.getElem_cons_zero]; omega
              | succ j' => exact hle j' (by simp at hj; omega) hmj
    · have hfalse : hd.matchesPrefix path = false := by
        cases hb : hd.matchesPrefix path <;> simp_all
      rw [ite_eq_right hhd]
      obtain ⟨hnone, hsome⟩ := ih best
      refine ⟨?_, ?_⟩
      · rw [hnone]
        simp [hfalse]
      · intro b hb
        rcases hsome b hb with ⟨i, hi, rfl, hmi, hwin, hgt⟩ | ⟨k0, hEq, hle⟩
        · refine Or.inl ⟨i + 1, by simp [hi], rfl, hmi, ?_, hgt⟩
          intro j hj hmj
          cases j with
          | zero => simp [hfalse] at hmj
          | succ j' =>
            have h1 := hwin j' (by simp at hj; omega) hmj
            simpa [prefixBeats] using h1
        · refine Or.inr ⟨k0, hEq, fun j hj hmj => ?_⟩
          cases j with
          | zero => simp [hfalse] at hmj
          | succ j' => exact hle j' (by simp at hj; omega) hmj

theorem longestPrefix_eq_some_iff (path : String) (locs : List LocationBlock) (loc : LocationBlock)
    (idx : Nat) (hidx : idx < locs.length) (hloc : locs[idx] = loc) :
    (locs[idx].matchesPrefix path = true ∧
      ∀ j (hj : j < locs.length), locs[j].matchesPrefix path = true →
        prefixBeats locs[j] loc (decide (j < idx)) = false) →
    longestPrefix path locs none = some loc := by
  rintro ⟨hm, hwin⟩
  obtain ⟨hnone, hsome⟩ := longestPrefix_go_spec path locs none
  cases hres : longestPrefix path locs none with
  | none =>
    have hno := (hnone.1 hres).2 loc (hloc ▸ List.getElem_mem hidx)
    rw [hloc] at hm; rw [hno] at hm; cases hm
  | some b =>
    rcases hsome b hres with ⟨i, hi, hbi, hmi, hwini, _⟩ | ⟨_, hEq, _⟩
    · have h1 := hwin i hi hmi
      have h2 := hwini idx hidx hm
      rw [hbi] at h1
      rw [hloc] at h2
      have hlen : b.pathPrefix.length = loc.pathPrefix.length := by
        simp only [prefixBeats, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1 h2
        omega
      have hieq : i = idx := by
        simp only [prefixBeats, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1 h2
        omega
      subst hieq
      rw [← hbi, hloc]
    · cases hEq

/-- A condition of location selection, compiled when possible. -/
inductive Guard where
  | dfa (d : DFA)
  | oracle (id : Nat)
  | search (r : Regex) (nocase : Bool)   -- a pattern that `DFA.ofRegex` rejects

def Guard.holds (path : String) (regex : Nat → Bool) : Guard → Bool
  | .dfa d => d.accepts path.toList
  | .oracle i => regex i
  | .search r nocase => r.test nocase path

def exactGuard (loc : LocationBlock) : Option (Guard × LocationBlock) :=
  match loc.kind with
  | .exact => some (.dfa (DFA.exactPath loc.pathPrefix), loc)
  | _ => none

def regexGuard (loc : LocationBlock) : Option (Guard × LocationBlock) :=
  match loc.kind with
  | .regex i => some (.oracle i, loc)
  | .pattern r nocase =>
    match DFA.ofRegex nocase r with
    | some d => some (.dfa d, loc)
    | none => some (.search r nocase, loc)
  | _ => none

def prefixGuards (locs : List LocationBlock) (kind : MatchKind) : List (Guard × LocationBlock) :=
  locs.zipIdx.filterMap fun (loc, i) =>
    if loc.kind == kind then some (.dfa (prefixWinDFA locs i loc), loc) else none

/-- The conditions in the order of precedence: `=`, then `^~` if it is the longest prefix, then
    the patterns in the order of the file, then the longest prefix. -/
def locationGuards (locs : List LocationBlock) : List (Guard × LocationBlock) :=
  locs.filterMap exactGuard ++
    (prefixGuards locs .noRegex ++ (locs.filterMap regexGuard ++ prefixGuards locs .plain))

/-- The location of the first condition that holds. -/
def firstGuard (path : String) (regex : Nat → Bool) (gs : List (Guard × LocationBlock)) :
    Option LocationBlock :=
  (gs.find? fun g => g.1.holds path regex).map (·.2)

theorem firstGuard_append (path : String) (regex : Nat → Bool) (xs ys : List (Guard × LocationBlock)) :
    firstGuard path regex (xs ++ ys) =
      (firstGuard path regex xs).or (firstGuard path regex ys) := by
  unfold firstGuard
  rw [List.find?_append]
  cases xs.find? (fun g => g.1.holds path regex) <;> rfl

theorem firstGuard_filterMap (path : String) (regex : Nat → Bool)
    (mk : LocationBlock → Option (Guard × LocationBlock)) (q : LocationBlock → Bool)
    (hnone : ∀ loc, mk loc = none → q loc = false)
    (hsome : ∀ loc g, mk loc = some g → g.2 = loc ∧ g.1.holds path regex = q loc) :
    ∀ locs : List LocationBlock, firstGuard path regex (locs.filterMap mk) = locs.find? q
  | [] => rfl
  | loc :: rest => by
    have ih := firstGuard_filterMap path regex mk q hnone hsome rest
    unfold firstGuard at ih ⊢
    rw [List.filterMap_cons, List.find?_cons]
    cases hmk : mk loc with
    | none => rw [hnone loc hmk]; exact ih
    | some g =>
      obtain ⟨h1, h2⟩ := hsome loc g hmk
      dsimp only
      rw [List.find?_cons, h2]
      cases q loc with
      | true => simp [h1]
      | false => exact ih

theorem firstGuard_exact (path : String) (regex : Nat → Bool) (locs : List LocationBlock) :
    firstGuard path regex (locs.filterMap exactGuard) = locs.find? (·.matchesExact path) := by
  refine firstGuard_filterMap path regex exactGuard _ ?_ ?_ locs
  · intro loc h
    unfold exactGuard at h
    unfold LocationBlock.matchesExact
    cases hk : loc.kind with
    | exact => rw [hk] at h; cases h
    | plain => rfl
    | noRegex => rfl
    | regex i => rfl
    | pattern r nocase => rfl
    | named => rfl
  · intro loc g h
    unfold exactGuard at h
    split at h
    · next hk =>
      cases h
      refine ⟨rfl, ?_⟩
      unfold LocationBlock.matchesExact
      rw [hk, Bool.eq_iff_iff]
      show (DFA.exactPath loc.pathPrefix).accepts path.toList = true ↔ (path == loc.pathPrefix) = true
      rw [DFA.accepts_exactPath, beq_iff_eq]
      exact ⟨fun h => String.ext h, fun h => by rw [h]⟩
    · cases h

theorem firstGuard_regex (path : String) (regex : Nat → Bool) (locs : List LocationBlock) :
    firstGuard path regex (locs.filterMap regexGuard) = locs.find? (·.matchesRegex path regex) := by
  refine firstGuard_filterMap path regex regexGuard _ ?_ ?_ locs
  · intro loc h
    unfold regexGuard at h
    unfold LocationBlock.matchesRegex
    cases hk : loc.kind with
    | regex i => rw [hk] at h; cases h
    | pattern r nocase =>
      rw [hk] at h
      dsimp only at h
      split at h <;> cases h
    | plain => rfl
    | exact => rfl
    | noRegex => rfl
    | named => rfl
  · intro loc g h
    unfold regexGuard at h
    unfold LocationBlock.matchesRegex
    cases hk : loc.kind with
    | regex i => rw [hk] at h; cases h; exact ⟨rfl, rfl⟩
    | pattern r nocase =>
      rw [hk] at h
      dsimp only at h
      split at h
      · next d hd => cases h; exact ⟨rfl, DFA.ofRegex_sound nocase r 4096 d hd path⟩
      · cases h; exact ⟨rfl, rfl⟩
    | plain => rw [hk] at h; cases h
    | exact => rw [hk] at h; cases h
    | noRegex => rw [hk] at h; cases h
    | named => rw [hk] at h; cases h

/-- The guards of the prefix locations of one kind select the longest prefix, if it has this kind. -/
theorem firstGuard_prefix (path : String) (regex : Nat → Bool) (locs : List LocationBlock)
    (kind : MatchKind) (hkind : kind = .noRegex ∨ kind = .plain) :
    firstGuard path regex (prefixGuards locs kind) =
      (longestPrefix path locs none).filter (fun b => b.kind == kind) := by
  have hhit : ∀ g ∈ prefixGuards locs kind, g.1.holds path regex = true →
      longestPrefix path locs none = some g.2 ∧ g.2.kind = kind := by
    intro g hg hacc
    obtain ⟨⟨loc, i⟩, hmem, hsome⟩ := List.mem_filterMap.1 hg
    dsimp only at hsome
    by_cases hk : (loc.kind == kind) = true
    · rw [ite_eq_left hk] at hsome
      cases hsome
      have hkeq : loc.kind = kind := eq_of_beq hk
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      have hj' : j < locs.length := by simpa using hj
      simp only [List.getElem_zipIdx, Nat.zero_add] at hjeq
      injection hjeq with hloc_eq hi_eq
      subst hi_eq
      have hwin := (mem_prefixWinDFA locs j loc path).1 hacc
      have hm : locs[j].matchesPrefix path = true := by
        unfold LocationBlock.matchesPrefix
        rw [hloc_eq, hkeq]
        rcases hkind with rfl | rfl <;> exact hwin.1
      exact ⟨longestPrefix_eq_some_iff path locs loc j hj' hloc_eq ⟨hm, hwin.2⟩, hkeq⟩
    · rw [ite_eq_right hk] at hsome; cases hsome
  have hcover : ∀ b, longestPrefix path locs none = some b → b.kind = kind →
      ∃ g ∈ prefixGuards locs kind, g.1.holds path regex = true := by
    intro b hlp hbk
    obtain ⟨_, hsome⟩ := longestPrefix_go_spec path locs none
    rcases hsome b hlp with ⟨i, hi, hbi, hmi, hwin, _⟩ | ⟨_, hEq, _⟩
    · have hsw : strStartsWith path b.pathPrefix = true := by
        unfold LocationBlock.matchesPrefix at hmi
        rw [hbi, hbk] at hmi
        rcases hkind with rfl | rfl <;> exact hmi
      have hzip : (b, i) ∈ locs.zipIdx := by
        have := List.getElem_mem (l := locs.zipIdx) (n := i) (by simp [hi])
        simpa [List.getElem_zipIdx, hbi] using this
      exact ⟨(.dfa (prefixWinDFA locs i b), b), List.mem_filterMap.2 ⟨(b, i), hzip, by simp [hbk]⟩,
        (mem_prefixWinDFA locs i b path).2 ⟨hsw, hwin⟩⟩
    · cases hEq
  unfold firstGuard
  cases hf : (prefixGuards locs kind).find? (fun g => g.1.holds path regex) with
  | some g =>
    obtain ⟨h1, h2⟩ := hhit g (List.mem_of_find?_eq_some hf)
      (List.find?_some (p := fun g : Guard × LocationBlock => g.1.holds path regex) hf)
    rw [h1]
    simp [Option.filter, h2]
  | none =>
    cases hlp : longestPrefix path locs none with
    | none => rfl
    | some b =>
      by_cases hbk : b.kind = kind
      · obtain ⟨g, hg, hh⟩ := hcover b hlp hbk
        exact absurd hh (List.find?_eq_none.1 hf g hg)
      · simp [Option.filter, hbk]

theorem longestPrefix_kind (path : String) (locs : List LocationBlock) (b : LocationBlock)
    (h : longestPrefix path locs none = some b) : b.kind = .plain ∨ b.kind = .noRegex := by
  obtain ⟨_, hsome⟩ := longestPrefix_go_spec path locs none
  rcases hsome b h with ⟨i, hi, hbi, hmi, _, _⟩ | ⟨_, hEq, _⟩
  · unfold LocationBlock.matchesPrefix at hmi
    rw [hbi] at hmi
    cases hk : b.kind with
    | plain => exact Or.inl rfl
    | noRegex => exact Or.inr rfl
    | exact => rw [hk] at hmi; cases hmi
    | regex i => rw [hk] at hmi; cases hmi
    | pattern r n => rw [hk] at hmi; cases hmi
    | named => rw [hk] at hmi; cases hmi
  · cases hEq

/-- The first condition that holds gives the location that nginx selects. -/
theorem locationGuards_select (locs : List LocationBlock) (path : String) (regex : Nat → Bool) :
    firstGuard path regex (locationGuards locs) = selectLocation locs path regex := by
  unfold locationGuards selectLocation selectRegex
  rw [firstGuard_append, firstGuard_append, firstGuard_append, firstGuard_exact, firstGuard_regex,
    firstGuard_prefix path regex locs .noRegex (Or.inl rfl),
    firstGuard_prefix path regex locs .plain (Or.inr rfl)]
  cases locs.find? (·.matchesExact path) with
  | some loc => rfl
  | none =>
    cases hlp : longestPrefix path locs none with
    | none =>
      cases locs.find? (·.matchesRegex path regex) <;> rfl
    | some b =>
      rcases longestPrefix_kind path locs b hlp with hk | hk
      · cases locs.find? (·.matchesRegex path regex) <;> simp [Option.filter, hk]
      · simp [Option.filter, hk]

/-- The conditions as automata, if there is no uninterpreted or rejected pattern. -/
def dfaGuards : List (Guard × LocationBlock) → Option (List (DFA × Option LocationBlock))
  | [] => some []
  | (.dfa d, loc) :: rest => (dfaGuards rest).map ((d, some loc) :: ·)
  | _ :: _ => none

theorem dfaGuards_first (path : String) (regex : Nat → Bool) :
    ∀ (gs : List (Guard × LocationBlock)) (ps : List (DFA × Option LocationBlock)),
      dfaGuards gs = some ps → SymSet.firstMatch ps none path.toList = firstGuard path regex gs
  | [], ps, h => by
    simp only [dfaGuards] at h
    cases h
    rfl
  | (.dfa d, loc) :: rest, ps, h => by
    simp only [dfaGuards] at h
    obtain ⟨qs, hqs, rfl⟩ := Option.map_eq_some_iff.1 h
    have ih := dfaGuards_first path regex rest qs hqs
    show (if d.accepts path.toList then some loc else SymSet.firstMatch qs none path.toList) = _
    rw [ih]
    unfold firstGuard
    rw [List.find?_cons]
    show _ = Option.map _ (match d.accepts path.toList with | true => _ | false => _)
    cases d.accepts path.toList <;> rfl
  | (.oracle i, loc) :: rest, ps, h => by simp [dfaGuards] at h
  | (.search r n, loc) :: rest, ps, h => by simp [dfaGuards] at h

/-- Location selection as a partition of the paths, for servers without uninterpreted patterns. -/
def symSelectLocation (locs : List LocationBlock) : Option (List (DFA × Option LocationBlock)) :=
  (dfaGuards (locationGuards locs)).map fun gs => SymSet.partition gs none

theorem symSelectLocation_correct (locs : List LocationBlock)
    (pieces : List (DFA × Option LocationBlock)) (h : symSelectLocation locs = some pieces) :
    (pieces.Pairwise fun p q => SymSet.Disjoint p.1 q.1) ∧
    (∀ w : List Char, ∃ p ∈ pieces, DFA.mem p.1 w) ∧
    (∀ p ∈ pieces, ∀ (path : String) (rx : Nat → Bool),
      DFA.mem p.1 path.toList → p.2 = selectLocation locs path rx) := by
  obtain ⟨gs, hgs, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2, h3⟩ := SymSet.partition_correct gs (none : Option LocationBlock)
  refine ⟨h1, h2, fun p hp path rx hm => ?_⟩
  rw [h3 p hp path.toList hm, dfaGuards_first path rx _ gs hgs, locationGuards_select]

/-! ## 6. States, texts with variables and the rewrite phase -/

/-- Variables defined by `set`. -/
abbrev SymVars := List (String × UriExpr)

def varsOf (r : HttpRequest) (vars : SymVars) : List (String × String) :=
  vars.map fun v => (v.1, v.2.str r)

theorem varsOf_find (r : HttpRequest) (name : String) : ∀ vars : SymVars,
    (varsOf r vars).find? (·.1 == name) =
      (vars.find? (·.1 == name)).map fun v => (v.1, v.2.str r)
  | [] => rfl
  | v :: rest => by
    have ih := varsOf_find r name rest
    unfold varsOf at ih ⊢
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    show (match v.1 == name with | true => _ | false => _) = _
    cases hv : v.1 == name with
    | true => rfl
    | false => exact ih

/-- The expression of a part. With `captured`, a capture has no expression on its own (`replace`
    handles it); without it there is no match, and a capture is empty. -/
def partExpr (captured : Bool) (m : Option Method) (uri : UriExpr) (vars : SymVars) :
    Part → Option UriExpr
  | .lit text => some (lit text)
  | .capture _ => if captured then none else some (lit "")
  | .uri => some uri
  | .requestUri => none
  | .method => m.map fun m => lit m.name
  | .var name =>
    match vars.find? (·.1 == name) with
    | some v => some v.2
    | none => some (lit "")

theorem partExpr_str (captured : Bool) (m : Option Method) (uri : UriExpr) (vars : SymVars)
    (captures : List (Nat × List Char)) (hc : captured = false → captures = []) (r : HttpRequest)
    (p : Part) (e : UriExpr) (h : partExpr captured m uri vars p = some e) :
    e.str r = p.eval r (methodOf m r) (uri.str r) (varsOf r vars) captures := by
  cases p with
  | lit text => cases h; exact str_lit text r
  | capture i =>
    simp only [partExpr] at h
    cases hcap : captured with
    | true => rw [hcap] at h; cases h
    | false =>
      rw [hcap] at h
      cases h
      rw [hc hcap, str_lit]
      rfl
  | uri => cases h; rfl
  | requestUri => cases h
  | method =>
    cases m with
    | none => cases h
    | some m => cases h; exact str_lit _ r
  | var name =>
    simp only [partExpr] at h
    simp only [Part.eval, varsOf_find]
    cases hf : vars.find? (·.1 == name) with
    | none => rw [hf] at h; cases h; exact str_lit "" r
    | some v => rw [hf] at h; cases h; rfl

def templateExpr (captured : Bool) (m : Option Method) (uri : UriExpr) (vars : SymVars) :
    Template → Option UriExpr
  | [] => some (lit "")
  | [p] => partExpr captured m uri vars p
  | p :: q :: rest =>
    match partExpr captured m uri vars p, templateExpr captured m uri vars (q :: rest) with
    | some a, some b => a.append b
    | _, _ => none

theorem templateExpr_str (captured : Bool) (m : Option Method) (uri : UriExpr) (vars : SymVars)
    (captures : List (Nat × List Char)) (hc : captured = false → captures = []) (r : HttpRequest) :
    ∀ (t : Template) (e : UriExpr), templateExpr captured m uri vars t = some e →
      e.str r = evalTemplate r (methodOf m r) (uri.str r) (varsOf r vars) captures t
  | [], e, h => by
    simp only [templateExpr] at h
    cases h
    exact str_lit "" r
  | [p], e, h => partExpr_str captured m uri vars captures hc r p e h
  | p :: q :: rest, e, h => by
    simp only [templateExpr] at h
    split at h
    · next a b ha hb =>
      rw [str_append a b e h, partExpr_str captured m uri vars captures hc r p a ha,
        templateExpr_str captured m uri vars captures hc r (q :: rest) b hb]
      rfl
    · cases h

def expand (captured : Bool) (m : Option Method) (uri : UriExpr) (vars : SymVars) (t : Template) :
    Tree UriExpr :=
  match templateExpr captured m uri vars t with
  | none => .fail
  | some e => .leaf e

theorem expand_holds (captured : Bool) (m : Option Method) (uri : UriExpr) (vars : SymVars)
    (captures : List (Nat × List Char)) (hc : captured = false → captures = []) (r : HttpRequest)
    (t : Template) : (expand captured m uri vars t).Holds r fun x =>
      x.str r = evalTemplate r (methodOf m r) (uri.str r) (varsOf r vars) captures t := by
  unfold expand
  split
  · exact Holds.fail
  · next e he => exact Holds.leaf (templateExpr_str captured m uri vars captures hc r t e he)

/-! ### Captures -/

open DiffProve.Captures (Piece CaptureShape captureShape piecesText)

theorem evalTemplate_cons (r : HttpRequest) (m : Method) (uri : String)
    (vars : List (String × String)) (captures : List (Nat × List Char)) (p : Part) (t : Template) :
    evalTemplate r m uri vars captures (p :: t) =
      p.eval r m uri vars captures ++ evalTemplate r m uri vars captures t := by
  cases t with
  | nil => simp [evalTemplate]
  | cons q t => rfl

/-- The rest of the template after the pieces: the same groups in the same order, with the same
    texts between them. The last text can be the beginning of a text of the template. -/
def takePieces : List Piece → Template → Option Template
  | [], t => some t
  | .group i :: ps, .capture j :: t => if i = j then takePieces ps t else none
  | .text a :: ps, .lit b :: t =>
    if a = b then takePieces ps t
    else if ps = [] ∧ a.toList <+: b.toList then
      some (.lit (String.ofList (b.toList.drop a.toList.length)) :: t)
    else none
  | _, _ => none

theorem takePieces_eval (r : HttpRequest) (m : Method) (uri : String)
    (vars : List (String × String)) (captures : List (Nat × List Char)) :
    ∀ (ps : List Piece) (t after : Template), takePieces ps t = some after →
      evalTemplate r m uri vars captures t =
        String.ofList (piecesText captures ps) ++ evalTemplate r m uri vars captures after := by
  intro ps
  induction ps with
  | nil =>
    intro t after h
    simp only [takePieces] at h
    cases h
    simp [piecesText]
  | cons p ps ih =>
    intro t after h
    unfold takePieces at h
    split at h
    · next heq => cases heq
    · next i ps' j t' heq =>
      cases heq
      split at h
      · next hij =>
        subst hij
        rw [evalTemplate_cons, ih t' after h]
        simp [piecesText, Part.eval, String.ofList_append, String.append_assoc]
      · cases h
    · next a ps' b t' heq =>
      cases heq
      split at h
      · next hab =>
        subst hab
        rw [evalTemplate_cons, ih t' after h]
        simp [piecesText, Part.eval, String.ofList_append, String.append_assoc]
      · split at h
        · next hc =>
          cases h
          obtain ⟨hps, u, hu⟩ := hc
          subst hps
          rw [evalTemplate_cons, evalTemplate_cons, ← String.append_assoc]
          congr 1
          apply String.ext
          simp [piecesText, Part.eval, ← hu]
        · cases h
    · cases h

/-- The parts of the template before and after the first occurrence of the pieces. -/
def findPieces (ps : List Piece) : Template → Option (Template × Template)
  | [] => none
  | p :: t =>
    match takePieces ps (p :: t) with
    | some after => some ([], after)
    | none => (findPieces ps t).map fun found => (p :: found.1, found.2)

theorem findPieces_eval (r : HttpRequest) (m : Method) (uri : String)
    (vars : List (String × String)) (captures : List (Nat × List Char)) (ps : List Piece) :
    ∀ (t : Template) (found : Template × Template), findPieces ps t = some found →
      evalTemplate r m uri vars captures t = evalTemplate r m uri vars captures found.1 ++
        (String.ofList (piecesText captures ps) ++ evalTemplate r m uri vars captures found.2)
  | [], found, h => by cases h
  | p :: t, found, h => by
    unfold findPieces at h
    split at h
    · next after ha =>
      cases h
      rw [takePieces_eval r m uri vars captures ps _ _ ha]
      simp [evalTemplate]
    · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
      dsimp only
      rw [evalTemplate_cons, evalTemplate_cons, findPieces_eval r m uri vars captures ps t f hf,
        String.append_assoc]

/-- A pattern and a replacement whose captures are a part of the subject: what `captureShape` reads
    in the pattern, and the replacement before and after this part. -/
def captureParts (rx : Regex) (t : Template) : Option (CaptureShape × Template × Template) :=
  (captureShape rx).bind fun shape => (findPieces shape.parts t).map fun found => (shape, found)

/-- No capture is left once the recognised ones are replaced. It only explains an answer. -/
def capturesCovered (rx : Regex) (t : Template) : Bool :=
  let free (t : Template) : Bool := t.all fun
    | .capture _ => false
    | _ => true
  free t || match captureParts rx t with
    | some (_, before, after) => free before && free after
    | none => false

/-- The replacement of a `rewrite` whose pattern matches. -/
def replace (m : Option Method) (uri : UriExpr) (vars : SymVars) (rx : Regex) (t : Template) :
    Tree UriExpr :=
  match templateExpr true m uri vars t with
  | some e => .leaf e
  | none =>
    match captureParts rx t with
    | none => .fail
    | some (shape, before, after) =>
      (expand true m uri vars before).bind fun a => (expand true m uri vars after).bind fun b =>
        (dropChars shape.skip uri).bind fun x => (cutValue shape.cut x).bind fun y =>
          match a.append y with
          | none => .fail
          | some c =>
            match c.append b with
            | none => .fail
            | some e => .leaf e

theorem replace_holds (m : Option Method) (uri : UriExpr) (vars : SymVars) (rx : Regex)
    (captures : List (Nat × List Char)) (r : HttpRequest)
    (hs : rx.search false (uri.str r) = some captures) (t : Template) :
    (replace m uri vars rx t).Holds r fun x =>
      x.str r = evalTemplate r (methodOf m r) (uri.str r) (varsOf r vars) captures t := by
  have hc : true = false → captures = [] := fun h => by cases h
  unfold replace
  split
  · next e he => exact Holds.leaf (templateExpr_str true m uri vars captures hc r t e he)
  · split
    · exact Holds.fail
    · next shape before after hparts =>
      obtain ⟨shape', hshape, hfound⟩ := Option.bind_eq_some_iff.1 hparts
      obtain ⟨found, hfound, heq⟩ := Option.map_eq_some_iff.1 hfound
      cases heq
      refine (expand_holds true m uri vars captures hc r _).bind fun a ha => ?_
      refine (expand_holds true m uri vars captures hc r _).bind fun b hb => ?_
      refine (dropChars_holds _ uri r).bind fun x hx => ?_
      refine (cutValue_holds _ x r).bind fun y hy => ?_
      split
      · exact Holds.fail
      · next c hac =>
        split
        · exact Holds.fail
        · next e hce =>
          refine Holds.leaf ?_
          have hy' : y.str r = String.ofList (piecesText captures shape.parts) := by
            refine congrArg String.ofList ?_
            rw [hy, hx, Captures.captureShape_search rx shape hshape _ captures hs, toList_str]
          rw [str_append _ _ _ hce, str_append _ _ _ hac, ha, hb, hy',
            findPieces_eval r _ _ _ captures _ t _ hfound, String.append_assoc]

/-- `Http.Frame`. -/
structure SymFrame where
  uri     : UriExpr
  vars    : SymVars
  changed : Bool := false
  rewrote : Bool := false
  taken   : Bool := false

def SymFrame.denote (f : SymFrame) (r : HttpRequest) : Frame :=
  ⟨f.uri.str r, varsOf r f.vars, f.changed, f.rewrote, f.taken⟩

/-- A text without captures. -/
def SymFrame.text (f : SymFrame) (m : Option Method) (t : Template) : Tree UriExpr :=
  expand false m f.uri f.vars t

theorem SymFrame.text_holds (f : SymFrame) (m : Option Method) (t : Template) (r : HttpRequest) :
    (f.text m t).Holds r fun x =>
      x.str r = evalTemplate r (methodOf m r) (f.denote r).uri (f.denote r).vars [] t :=
  expand_holds false m f.uri f.vars [] (fun _ => rfl) r t

def symCond (m : Option Method) (f : SymFrame) : Cond → Tree Bool
  | .truthy v => (f.text m v).bind fun x =>
    (sameValue x (lit "")).bind fun empty =>
      if empty then .leaf false else (sameValue x (lit "0")).bind fun zero => .leaf (!zero)
  | .equal v e =>
    if v = [.method] ∧ m = none then
      (f.text m e).bind fun y =>
        if y.hole = none then methodNamed none [String.ofList (y.eval [])] else .fail
    else (f.text m v).bind fun x => (f.text m e).bind fun y => sameValue x y
  | .search v rx nocase => (f.text m v).bind fun x => searches nocase rx x
  | .file p => (f.text m p).bind askFile
  | .dir p => (f.text m p).bind askDir
  | .entry p => (f.text m p).bind askEntry

theorem symCond_holds (m : Option Method) (f : SymFrame) (c : Cond) (r : HttpRequest) :
    (symCond m f c).Holds r (· = c.eval r (methodOf m r) (f.denote r)) := by
  cases c with
  | truthy v =>
    refine (f.text_holds m v r).bind fun x hx => ?_
    refine (sameValue_holds x _ r).bind ?_
    rintro _ rfl
    simp only [Cond.eval, ← hx]
    rw [str_lit]
    refine Holds.ite (fun h => Holds.leaf ?_) fun h => ?_
    · rw [h]; rfl
    · refine (sameValue_holds x _ r).bind ?_
      rintro _ rfl
      rw [str_lit]
      exact Holds.leaf (by rw [Bool.eq_false_iff.2 h]; rfl)
  | equal v e =>
    refine Holds.ite (fun h => ?_) fun _ => ?_
    · obtain ⟨rfl, rfl⟩ := h
      refine (f.text_holds none e r).bind fun y hy => ?_
      refine Holds.ite (fun hh => ?_) fun _ => Holds.fail
      refine (methodNamed_holds none _ r).imp fun b hb => ?_
      simp only [Cond.eval, ← hy]
      rw [hb, str_of_constant y hh, Bool.eq_iff_iff, beq_iff_eq]
      show _ ↔ (methodOf none r).name = _
      simp
    · refine (f.text_holds m v r).bind fun x hx => ?_
      refine (f.text_holds m e r).bind fun y hy => ?_
      simp only [Cond.eval, ← hx, ← hy]
      exact sameValue_holds x y r
  | search v rx nocase =>
    refine (f.text_holds m v r).bind fun x hx => ?_
    simp only [Cond.eval, ← hx]
    exact searches_holds nocase rx x r
  | file p =>
    refine (f.text_holds m p r).bind fun x hx => ?_
    simp only [Cond.eval, ← hx]
    exact askFile_holds x r
  | dir p =>
    refine (f.text_holds m p r).bind fun x hx => ?_
    simp only [Cond.eval, ← hx]
    exact askDir_holds x r
  | entry p =>
    refine (f.text_holds m p r).bind fun x hx => ?_
    simp only [Cond.eval, ← hx]
    exact askEntry_holds x r

/-- `Http.ProgramResult`. -/
inductive SymProgram where
  | stop (code : Nat) (ctx : Nat) (plain : Bool)
  | next (f : SymFrame)

def SymProgram.denote (r : HttpRequest) : SymProgram → ProgramResult
  | .stop code ctx plain => .stop code ctx plain
  | .next f => .next (f.denote r)

/-- `Http.exec`. -/
def symExec (m : Option Method) : Nat → List Instr → SymFrame → Tree SymProgram
  | _, [], f => .leaf (.next f)
  | skip + 1, _ :: rest, f => symExec m skip rest f
  | 0, .set name value :: rest, f =>
    (f.text m value).bind fun x => symExec m 0 rest { f with vars := (name, x) :: f.vars }
  | 0, .ret code ctx plain :: _, _ => .leaf (.stop code ctx plain)
  | 0, .branch negated cond size :: rest, f =>
    (symCond m f cond).bind fun b =>
      if b != negated then symExec m 0 rest { f with taken := true } else symExec m size rest f
  | 0, .rewrite rx replacement flag :: rest, f =>
    (searches false rx f.uri).bind fun hit =>
      if hit then
        match flag with
        | .redirect code ctx => .leaf (.stop code ctx false)
        | .next => (replace m f.uri f.vars rx replacement).bind fun x =>
          symExec m 0 rest { f with uri := x, changed := true, rewrote := true }
        | .last => (replace m f.uri f.vars rx replacement).bind fun x =>
          .leaf (.next { f with uri := x, changed := true, rewrote := true })
        | .stop => (replace m f.uri f.vars rx replacement).bind fun x =>
          .leaf (.next { f with uri := x, changed := false, rewrote := true })
      else symExec m 0 rest f

theorem symExec_holds (m : Option Method) (r : HttpRequest) (program : List Instr) :
    ∀ (skip : Nat) (f : SymFrame), (symExec m skip program f).Holds r fun x =>
      x.denote r = exec r (methodOf m r) skip program (f.denote r) := by
  induction program with
  | nil =>
    intro skip f
    cases skip <;> exact Holds.leaf rfl
  | cons instr rest ih =>
    intro skip f
    cases skip with
    | succ skip => exact ih skip f
    | zero =>
      cases instr with
      | set name value =>
        refine (f.text_holds m value r).bind fun x hx => ?_
        refine (ih 0 _).imp fun y hy => hy.trans ?_
        simp only [exec]
        rw [← hx]
        rfl
      | ret code ctx plain => exact Holds.leaf rfl
      | branch negated cond size =>
        refine (symCond_holds m f cond r).bind ?_
        rintro _ rfl
        simp only [exec]
        refine Holds.ite (fun h => ?_) fun h => ?_
        · rw [ite_eq_left h]; exact ih 0 _
        · rw [ite_eq_right h]; exact ih size f
      | rewrite rx replacement flag =>
        refine (searches_holds false rx f.uri r).bind ?_
        rintro _ rfl
        simp only [exec]
        cases hs : rx.search false (f.denote r).uri with
        | none =>
          have ht : rx.test false (f.uri.str r) = false := by
            show (rx.search false (f.denote r).uri).isSome = false
            rw [hs]; rfl
          rw [ht]
          exact ih 0 f
        | some captures =>
          have ht : rx.test false (f.uri.str r) = true := by
            show (rx.search false (f.denote r).uri).isSome = true
            rw [hs]; rfl
          rw [ht, ite_eq_left rfl]
          have hx := replace_holds m f.uri f.vars rx captures r hs replacement
          cases flag with
          | redirect code ctx => exact Holds.leaf rfl
          | next =>
            refine hx.bind fun x hx => ?_
            refine (ih 0 _).imp fun y hy => hy.trans ?_
            dsimp only [SymFrame.denote]
            rw [← hx]
          | last =>
            refine hx.bind fun x hx => Holds.leaf ?_
            dsimp only [SymFrame.denote, SymProgram.denote]
            rw [← hx]
          | stop =>
            refine hx.bind fun x hx => Holds.leaf ?_
            dsimp only [SymFrame.denote, SymProgram.denote]
            rw [← hx]

/-! ## 7. Processing in one location -/

/-- `Http.State`. `method` is `none` for the method of the request. -/
structure SymState where
  uri        : UriExpr
  method     : Option Method := none
  name       : Option String := none
  isInternal : Bool := false
  bodyDone   : Bool := false
  errorUsed  : Bool := false
  vars       : SymVars := []
  via        : List Hop := []

def SymState.denote (s : SymState) (r : HttpRequest) : State where
  uri        := s.uri.str r
  method     := methodOf s.method r
  name       := s.name
  isInternal := s.isInternal
  bodyDone   := s.bodyDone
  errorUsed  := s.errorUsed
  vars       := varsOf r s.vars
  via        := s.via

/-- `Http.HttpOutcome`, where the name of a static file can depend on the path. -/
inductive SymOutcome where
  | proxyPass (upstream : String) (ctx : Nat) (via : List Hop)
  | status (code : Nat) (ctx : Nat) (via : List Hop)
  | file (path : UriExpr) (ctx : Nat) (via : List Hop)
  | unmodeled (ctx : Nat) (via : List Hop)
  deriving DecidableEq, Repr

def SymOutcome.denote (r : HttpRequest) : SymOutcome → HttpOutcome
  | .proxyPass u ctx via => .proxyPass u ctx via
  | .status code ctx via => .status code ctx via
  | .file path ctx via => .file (path.str r) ctx via
  | .unmodeled ctx via => .unmodeled ctx via

inductive SymStep where
  | done (outcome : SymOutcome)
  | goto (next : SymState)

def SymStep.denote (r : HttpRequest) : SymStep → Step
  | .done o => .done (o.denote r)
  | .goto s => .goto (s.denote r)

/-- `LocationBlock.fail`. -/
def symFail (loc : LocationBlock) (s : SymState) (code ctx : Nat) : Tree SymStep :=
  if s.errorUsed then .leaf (.done (.status code ctx s.via))
  else
    match loc.errorPages.find? (·.codes.contains code) with
    | none => .leaf (.done (.status code ctx s.via))
    | some page =>
      match page.target with
      | .redirect code' ctx' => .leaf (.done (.status code' ctx' (⟨loc.hopCtx, .error code⟩ :: s.via)))
      | .uri value => (methodIn s.method [.HEAD]).bind fun head =>
        .leaf (.goto { s with
          uri := lit value, name := none, isInternal := true, errorUsed := true
          method := some (if head then .HEAD else .GET)
          via := ⟨loc.hopCtx, .error code⟩ :: s.via })
      | .named name =>
        .leaf (.goto { s with
          name := some name, isInternal := true, errorUsed := true
          via := ⟨loc.hopCtx, .error code⟩ :: s.via })

theorem symFail_holds (loc : LocationBlock) (s : SymState) (code ctx : Nat) (r : HttpRequest) :
    (symFail loc s code ctx).Holds r fun x => x.denote r = loc.fail (s.denote r) code ctx := by
  unfold symFail LocationBlock.fail
  refine Holds.ite (fun h => Holds.leaf ?_) fun h => ?_
  · rw [ite_eq_left (show (s.denote r).errorUsed = true from h)]; rfl
  · rw [ite_eq_right (show ¬ (s.denote r).errorUsed = true from h)]
    cases loc.errorPages.find? (·.codes.contains code) with
    | none => exact Holds.leaf rfl
    | some page =>
      dsimp only
      cases page.target with
      | redirect code' ctx' => exact Holds.leaf rfl
      | named name => exact Holds.leaf rfl
      | uri value =>
        refine (methodIn_holds s.method [.HEAD] r).bind ?_
        rintro _ rfl
        refine Holds.leaf ?_
        have hmethod : methodOf (some (if decide (methodOf s.method r ∈ [Method.HEAD]) then
            Method.HEAD else Method.GET)) r =
            if (s.denote r).method = .HEAD then .HEAD else .GET := by
          by_cases hm : (s.denote r).method = .HEAD
          · rw [ite_eq_left hm, show decide (methodOf s.method r ∈ [Method.HEAD]) = true from
              decide_eq_true (List.mem_singleton.2 hm)]
            rfl
          · rw [ite_eq_right hm, show decide (methodOf s.method r ∈ [Method.HEAD]) = false from
              decide_eq_false (fun h => hm (List.mem_singleton.1 h))]
            rfl
        show Step.goto { s.denote r with
          uri := (lit value).str r, name := none, isInternal := true, errorUsed := true
          method := methodOf (some (if decide (methodOf s.method r ∈ [Method.HEAD]) then
            Method.HEAD else Method.GET)) r
          via := ⟨loc.hopCtx, .error code⟩ :: s.via } = _
        rw [str_lit, hmethod]
        rfl

/-- `Http.IndexResult`. -/
inductive SymIndex where
  | redirect (uri : UriExpr)
  | missingDir
  | noIndex

def SymIndex.denote (r : HttpRequest) : SymIndex → IndexResult
  | .redirect uri => .redirect (uri.str r)
  | .missingDir => .missingDir
  | .noIndex => .noIndex

/-- `Http.findIndex`. -/
def symFindIndex (root : Root) (uri : UriExpr) : Bool → List String → Tree SymIndex
  | _, [] => .leaf .noIndex
  | dirChecked, name :: rest =>
    if strStartsWith name "/" then .leaf (.redirect (lit name))
    else
      (underRoot root uri).bind fun dir =>
        match dir.append (lit name), uri.append (lit name) with
        | some file, some next => (askEntry file).bind fun found =>
          if found then .leaf (.redirect next)
          else if dirChecked then symFindIndex root uri true rest
          else (askDir dir).bind fun isDir =>
            if isDir then symFindIndex root uri true rest else .leaf .missingDir
        | _, _ => .fail

theorem symFindIndex_holds (root : Root) (uri : UriExpr) (r : HttpRequest) (names : List String) :
    ∀ checked : Bool, (symFindIndex root uri checked names).Holds r fun x =>
      x.denote r = findIndex r.world root (uri.str r) checked names := by
  induction names with
  | nil => intro checked; exact Holds.leaf rfl
  | cons name rest ih =>
    intro checked
    unfold symFindIndex findIndex
    refine Holds.ite (fun h => Holds.leaf ?_) fun h => ?_
    · rw [ite_eq_left h]
      show IndexResult.redirect ((lit name).str r) = _
      rw [str_lit]
    · rw [ite_eq_right h]
      refine (underRoot_holds root uri r).bind fun dir hdir => ?_
      split
      · next file next hfile hnext =>
        have hf : file.str r = root.path (uri.str r) ++ name := by
          rw [str_append _ _ _ hfile, str_lit, hdir]
        have hn : next.str r = uri.str r ++ name := by rw [str_append _ _ _ hnext, str_lit]
        refine (askEntry_holds file r).bind ?_
        rintro _ rfl
        rw [hf]
        refine Holds.ite (fun he => Holds.leaf ?_) fun he => ?_
        · rw [ite_eq_left he]
          show IndexResult.redirect (next.str r) = _
          rw [hn]
        · rw [ite_eq_right he]
          refine Holds.ite (fun hc => ?_) fun hc => ?_
          · rw [hc]
            exact ih true
          · rw [Bool.eq_false_iff.2 hc, Bool.false_or]
            refine (askDir_holds dir r).bind ?_
            rintro _ rfl
            rw [hdir]
            refine Holds.ite (fun hd => ?_) fun hd => Holds.leaf ?_
            · rw [ite_eq_left hd]; exact ih true
            · rw [ite_eq_right hd]; rfl
      · exact Holds.fail

/-- `LocationBlock.serveFile`. -/
def symServeFile (loc : LocationBlock) (root : Root) (s : SymState) : Tree SymStep :=
  (canRead s.method).bind fun read =>
    if !read then symFail loc s 405 loc.ctx
    else (hasSlash s.uri).bind fun slash =>
      if slash then (symFindIndex root s.uri false loc.index).bind fun
        | .redirect uri => .leaf (.goto { s with
            uri := uri, name := none, isInternal := true, via := ⟨loc.hopCtx, .index⟩ :: s.via })
        | .missingDir => symFail loc s 404 loc.ctx
        | .noIndex => symFail loc s 403 loc.ctx
      else (underRoot root s.uri).bind fun path => (askFile path).bind fun file =>
        if file then (methodIn s.method [.POST]).bind fun post =>
          if post then symFail loc s 405 loc.ctx else .leaf (.done (.file path loc.ctx s.via))
        else (askDir path).bind fun dir =>
          if dir then .leaf (.done (.status 301 loc.ctx s.via)) else symFail loc s 404 loc.ctx

theorem symServeFile_holds (loc : LocationBlock) (root : Root) (s : SymState) (r : HttpRequest) :
    (symServeFile loc root s).Holds r fun x =>
      x.denote r = loc.serveFile r root (s.denote r) := by
  unfold symServeFile LocationBlock.serveFile
  refine (canRead_holds s.method r).bind ?_
  rintro _ rfl
  refine Holds.ite (fun h => ?_) fun h => ?_
  · rw [ite_eq_left (show (!(s.denote r).method.canRead) = true from h)]
    exact symFail_holds loc s _ _ r
  · rw [ite_eq_right (show ¬ (!(s.denote r).method.canRead) = true from h)]
    refine (hasSlash_holds s.uri r).bind ?_
    rintro _ rfl
    refine Holds.ite (fun hs => ?_) fun hs => ?_
    · rw [ite_eq_left (show endsWithSlash (s.denote r).uri = true from hs)]
      refine (symFindIndex_holds root s.uri r loc.index false).bind fun i hi => ?_
      rw [show findIndex r.world root (s.denote r).uri false loc.index = i.denote r from hi.symm]
      cases i with
      | redirect uri => exact Holds.leaf rfl
      | missingDir => exact symFail_holds loc s _ _ r
      | noIndex => exact symFail_holds loc s _ _ r
    · rw [ite_eq_right (show ¬ endsWithSlash (s.denote r).uri = true from hs)]
      refine (underRoot_holds root s.uri r).bind fun path hpath => ?_
      rw [show root.path (s.denote r).uri = path.str r from hpath.symm]
      refine (askFile_holds path r).bind ?_
      rintro _ rfl
      refine Holds.ite (fun hf => ?_) fun hf => ?_
      · rw [ite_eq_left hf]
        refine (methodIn_holds s.method [.POST] r).bind ?_
        rintro _ rfl
        refine Holds.ite (fun hp => ?_) fun hp => Holds.leaf ?_
        · rw [ite_eq_left (show (s.denote r).method = .POST from
            List.mem_singleton.1 (of_decide_eq_true hp))]
          exact symFail_holds loc s _ _ r
        · rw [ite_eq_right (show ¬ (s.denote r).method = .POST from
            fun h => hp (decide_eq_true (List.mem_singleton.2 h)))]
          rfl
      · rw [ite_eq_right hf]
        refine (askDir_holds path r).bind ?_
        rintro _ rfl
        refine Holds.ite (fun hd => Holds.leaf ?_) fun hd => ?_
        · rw [ite_eq_left hd]; rfl
        · rw [ite_eq_right hd]; exact symFail_holds loc s _ _ r

/-- `LocationBlock.content`. -/
def symContent (loc : LocationBlock) (s : SymState) : Tree SymStep :=
  match loc.upstream with
  | some u => (if s.bodyDone then .leaf false else bodyOver false loc.maxBodyBytes).bind fun over =>
    if over then symFail loc { s with bodyDone := true } 413 loc.ctx
    else .leaf (.done (.proxyPass u loc.ctx s.via))
  | none =>
    match loc.root with
    | some root => symServeFile loc root s
    | none => (canRead s.method).bind fun read => symFail loc s (if read then 404 else 405) loc.ctx

theorem symContent_holds (loc : LocationBlock) (s : SymState) (r : HttpRequest) :
    (symContent loc s).Holds r fun x => x.denote r = loc.content r (s.denote r) := by
  unfold symContent LocationBlock.content
  cases loc.upstream with
  | some u =>
    dsimp only
    have hover : Holds (if s.bodyDone then .leaf false else bodyOver false loc.maxBodyBytes) r
        (· = (!(s.denote r).bodyDone &&
          (!r.hasContentLength && exceedsLimit r.bodySize loc.maxBodyBytes))) := by
      refine Holds.ite (fun h => Holds.leaf ?_) fun h => (bodyOver_holds _ _ r).imp fun b hb => ?_
      · rw [show (s.denote r).bodyDone = true from h]; rfl
      · rw [hb, show (s.denote r).bodyDone = false from Bool.eq_false_iff.2 h]
        cases r.hasContentLength <;> rfl
    refine hover.bind ?_
    rintro _ rfl
    refine Holds.ite (fun h => ?_) fun h => Holds.leaf ?_
    · rw [ite_eq_left h]; exact symFail_holds loc { s with bodyDone := true } _ _ r
    · rw [ite_eq_right h]; rfl
  | none =>
    dsimp only
    cases loc.root with
    | some root => exact symServeFile_holds loc root s r
    | none =>
      refine (canRead_holds s.method r).bind ?_
      rintro _ rfl
      exact symFail_holds loc s _ _ r

/-- `Http.findCandidate`. -/
def symFindCandidate (root : Root) (s : SymState) : List (Template × Bool) → Tree (Option UriExpr)
  | [] => .leaf none
  | (template, wantDir) :: rest =>
    (expand false s.method s.uri s.vars template).bind fun uri =>
      (if template = [.uri] then underRoot root uri
        else .leaf { uri with pre := root.dir.toList ++ uri.pre }).bind fun path =>
        (if wantDir then askDir path else askFile path).bind fun found =>
          if found then .leaf (some uri) else symFindCandidate root s rest

theorem symFindCandidate_holds (root : Root) (s : SymState) (r : HttpRequest) :
    ∀ candidates : List (Template × Bool), (symFindCandidate root s candidates).Holds r fun x =>
      x.map (·.str r) = findCandidate r root (s.denote r) candidates
  | [] => Holds.leaf rfl
  | (template, wantDir) :: rest => by
    unfold symFindCandidate findCandidate
    refine (expand_holds false s.method s.uri s.vars [] (fun _ => rfl) r template).bind
      fun uri huri => ?_
    rw [show evalTemplate r (s.denote r).method (s.denote r).uri (s.denote r).vars [] template =
      uri.str r from huri.symm]
    dsimp only
    unfold candidateExists
    have hpath : Holds (if template = [.uri] then underRoot root uri
        else .leaf { uri with pre := root.dir.toList ++ uri.pre }) r fun x =>
          x.str r = if template = [.uri] then root.path (uri.str r) else root.dir ++ uri.str r := by
      refine Holds.ite (fun h => ?_) fun h => Holds.leaf ?_
      · rw [ite_eq_left h]; exact underRoot_holds root uri r
      · rw [ite_eq_right h]
        apply String.ext
        rw [toList_str, String.toList_append, toList_str]
        simp [UriExpr.eval]
    refine hpath.bind fun path hp => ?_
    rw [← hp]
    have hfound : Holds (if wantDir then askDir path else askFile path) r
        (· = if wantDir then isDir r.world (path.str r) else isFile r.world (path.str r)) := by
      refine Holds.ite (fun h => ?_) fun h => ?_
      · rw [ite_eq_left h]; exact askDir_holds path r
      · rw [ite_eq_right h]; exact askFile_holds path r
    refine hfound.bind ?_
    rintro _ rfl
    refine Holds.ite (fun h => Holds.leaf ?_) fun h => ?_
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]; exact symFindCandidate_holds root s r rest

/-- `LocationBlock.serve`. -/
def symServe (loc : LocationBlock) (tryFiles : Option TryFiles) (s : SymState) : Tree SymStep :=
  match tryFiles with
  | none => symContent loc s
  | some t => (symFindCandidate (loc.root.getD ⟨"html", 0⟩) s t.candidates).bind fun
    | some uri => symContent loc { s with uri := uri }
    | none =>
      match t.fallback with
      | .code code => symFail loc s code loc.ctx
      | .uri value => (expand false s.method s.uri s.vars value).bind fun x =>
        (dropArgs x).bind fun uri => .leaf (.goto { s with
          uri := uri, name := none, isInternal := true, via := ⟨loc.hopCtx, .tryFiles⟩ :: s.via })
      | .named name => .leaf (.goto { s with
          name := some name, isInternal := true, via := ⟨loc.hopCtx, .tryFiles⟩ :: s.via })

theorem symServe_holds (loc : LocationBlock) (tryFiles : Option TryFiles) (s : SymState)
    (r : HttpRequest) :
    (symServe loc tryFiles s).Holds r fun x => x.denote r = loc.serve r tryFiles (s.denote r) := by
  unfold symServe LocationBlock.serve
  cases tryFiles with
  | none => exact symContent_holds loc s r
  | some t =>
    dsimp only
    refine (symFindCandidate_holds _ s r t.candidates).bind fun found hfound => ?_
    rw [← hfound]
    cases found with
    | some uri => exact symContent_holds loc { s with uri := uri } r
    | none =>
      simp only [Option.map_none]
      cases t.fallback with
      | code code => exact symFail_holds loc s _ _ r
      | named name => exact Holds.leaf rfl
      | uri value =>
        refine (expand_holds false s.method s.uri s.vars [] (fun _ => rfl) r value).bind
          fun x hx => (dropArgs_holds x r).bind fun uri huri => Holds.leaf ?_
        dsimp only
        rw [show evalTemplate r (s.denote r).method (s.denote r).uri (s.denote r).vars [] value =
          x.str r from hx.symm, ← huri]
        rfl

/-- `LocationBlock.afterRewrite`. -/
def symAfterRewrite (loc : LocationBlock) (s : SymState) (f : SymFrame) : Tree SymStep :=
  let s' := { s with
    uri := f.uri, vars := f.vars
    via := if f.rewrote then ⟨loc.hopCtx, .rewrite⟩ :: s.via else s.via }
  if f.changed then .leaf (.goto { s' with name := none, isInternal := true })
  else (symRefusal loc s.method).bind fun
    | some code => symFail loc s' code loc.ctx
    | none => symServe loc (if f.taken then none else loc.tryFiles) s'

theorem symAfterRewrite_holds (loc : LocationBlock) (s : SymState) (f : SymFrame) (r : HttpRequest) :
    (symAfterRewrite loc s f).Holds r fun x =>
      x.denote r = loc.afterRewrite r (s.denote r) (f.denote r) := by
  unfold symAfterRewrite LocationBlock.afterRewrite
  dsimp only
  refine Holds.ite (fun h => Holds.leaf ?_) fun h => ?_
  · rw [ite_eq_left (show (f.denote r).changed = true from h)]; rfl
  · rw [ite_eq_right (show ¬ (f.denote r).changed = true from h)]
    refine (symRefusal_holds loc s.method r).bind fun refusal hrefusal => ?_
    rw [show loc.refusal r (s.denote r).method = refusal from hrefusal.symm]
    cases refusal with
    | some code => exact symFail_holds loc _ _ _ r
    | none => exact symServe_holds loc _ _ r

/-- `LocationBlock.step`. -/
def symStep (loc : LocationBlock) (s : SymState) : Tree SymStep :=
  if loc.isOpaque then .leaf (.done (.unmodeled loc.ctx s.via))
  else if s.name.isNone && (loc.isInternal && !s.isInternal) then symFail loc s 404 loc.ctx
  else (if s.name.isNone && !s.bodyDone then bodyOver true loc.maxBodyBytes else .leaf false).bind
    fun over =>
      if over then symFail loc { s with bodyDone := true } 413 loc.ctx
      else
        match loc.returnStatus with
        | some code => .leaf (.done (.status code loc.ctx s.via))
        | none => (symExec s.method 0 loc.program { uri := s.uri, vars := s.vars }).bind fun
          | .stop code ctx plain =>
            if plain then symFail loc s code ctx else .leaf (.done (.status code ctx s.via))
          | .next f => symAfterRewrite loc s f

theorem symStep_holds (loc : LocationBlock) (s : SymState) (r : HttpRequest) :
    (symStep loc s).Holds r fun x => x.denote r = loc.step r (s.denote r) := by
  unfold symStep LocationBlock.step
  refine Holds.ite (fun h => Holds.leaf ?_) fun h => ?_
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]
    refine Holds.ite (fun h => ?_) fun h => ?_
    · rw [ite_eq_left (show ((s.denote r).name.isNone &&
        (loc.isInternal && !(s.denote r).isInternal)) = true from h)]
      exact symFail_holds loc s _ _ r
    · rw [ite_eq_right (show ¬ ((s.denote r).name.isNone &&
        (loc.isInternal && !(s.denote r).isInternal)) = true from h)]
      have hover : Holds (if s.name.isNone && !s.bodyDone then bodyOver true loc.maxBodyBytes
          else .leaf false) r (· = ((s.denote r).name.isNone && (!(s.denote r).bodyDone &&
            (r.hasContentLength && exceedsLimit r.bodySize loc.maxBodyBytes)))) := by
        show Holds _ r (· = (s.name.isNone && (!s.bodyDone &&
          (r.hasContentLength && exceedsLimit r.bodySize loc.maxBodyBytes))))
        refine Holds.ite (fun h => (bodyOver_holds _ _ r).imp fun b hb => ?_) fun h => Holds.leaf ?_
        · rw [hb, ← Bool.and_assoc, h]
          cases r.hasContentLength <;> rfl
        · rw [← Bool.and_assoc, Bool.eq_false_iff.2 h]; rfl
      refine hover.bind ?_
      rintro _ rfl
      refine Holds.ite (fun h => ?_) fun h => ?_
      · rw [ite_eq_left h]; exact symFail_holds loc { s with bodyDone := true } _ _ r
      · rw [ite_eq_right h]
        cases loc.returnStatus with
        | some code => exact Holds.leaf rfl
        | none =>
          dsimp only
          refine (symExec_holds s.method r loc.program 0 _).bind fun res hres => ?_
          rw [show exec r (s.denote r).method 0 loc.program
            { uri := (s.denote r).uri, vars := (s.denote r).vars } = res.denote r from hres.symm]
          cases res with
          | stop code ctx plain =>
            show Holds _ r fun x : SymStep => x.denote r =
              if plain then loc.fail (s.denote r) code ctx else .done (.status code ctx s.via)
            refine Holds.ite (fun h => ?_) fun h => Holds.leaf ?_
            · rw [ite_eq_left h]; exact symFail_holds loc s _ _ r
            · rw [ite_eq_right h]; rfl
          | next f => exact symAfterRewrite_holds loc s f r

/-! ## 8. Evaluation -/

def askGuard (s : SymState) : Guard → Tree Bool
  | .dfa d => inLanguage s.uri d
  | .oracle i =>
    if s.isInternal then askOracle (.regexAt i) s.uri else askOracle (.regex i) (lit "")
  | .search rx nocase => searches nocase rx s.uri

theorem askGuard_holds (s : SymState) (g : Guard) (r : HttpRequest) :
    (askGuard s g).Holds r (· = g.holds (s.denote r).uri ((s.denote r).regex r)) := by
  cases g with
  | dfa d =>
    refine (inLanguage_holds s.uri d r).imp fun b hb => ?_
    rw [hb]
    show _ = d.accepts (s.uri.str r).toList
    rw [toList_str]
  | oracle i =>
    show Holds _ r (· = (s.denote r).regex r i)
    unfold State.regex
    refine Holds.ite (fun h => ?_) fun h => ?_
    · rw [ite_eq_left (show (s.denote r).isInternal = true from h)]
      exact askOracle_holds _ _ r
    · rw [ite_eq_right (show ¬ (s.denote r).isInternal = true from h)]
      exact askOracle_holds _ _ r
  | search rx nocase => exact searches_holds nocase rx s.uri r

def askGuards (s : SymState) : List (Guard × LocationBlock) → Tree (Option LocationBlock)
  | [] => .leaf none
  | g :: rest => (askGuard s g.1).bind fun b => if b then .leaf (some g.2) else askGuards s rest

theorem askGuards_holds (s : SymState) (r : HttpRequest) : ∀ gs : List (Guard × LocationBlock),
    (askGuards s gs).Holds r (· = firstGuard (s.denote r).uri ((s.denote r).regex r) gs)
  | [] => Holds.leaf rfl
  | g :: rest => by
    unfold askGuards firstGuard
    refine (askGuard_holds s g.1 r).bind fun b hb => ?_
    rw [List.find?_cons, ← hb]
    cases b with
    | true => exact Holds.leaf rfl
    | false => exact askGuards_holds s r rest

/-- `Http.selectState`, `guards` being `locationGuards locs`. -/
def symSelect (locs : List LocationBlock) (guards : List (Guard × LocationBlock)) (s : SymState) :
    Tree (Option LocationBlock) :=
  match s.name with
  | some name => .leaf (locs.find? (·.isNamed name))
  | none => askGuards s guards

theorem symSelect_holds (locs : List LocationBlock) (s : SymState) (r : HttpRequest) :
    (symSelect locs (locationGuards locs) s).Holds r (· = selectState locs r (s.denote r)) := by
  unfold symSelect selectState
  show Holds _ r (fun found : Option LocationBlock => found = match s.name with
    | some name => locs.find? (fun loc => loc.isNamed name)
    | none => selectLocation locs (s.denote r).uri ((s.denote r).regex r))
  cases s.name with
  | some name => exact Holds.leaf rfl
  | none =>
    dsimp only
    rw [← locationGuards_select]
    exact askGuards_holds s r _

/-- One round of `Http.evalFrom`, `next` being applied to the state after an internal redirect. -/
def symRound (locs : List LocationBlock) (guards : List (Guard × LocationBlock))
    (next : SymState → Tree SymOutcome) (s : SymState) : Tree SymOutcome :=
  (symSelect locs guards s).bind fun
    | none => .leaf (.status (if s.name.isNone then 404 else 500) 0 s.via)
    | some loc => (symStep loc s).bind fun
      | .done o => .leaf o
      | .goto s' => next s'

/-- `Http.evalFrom`. -/
def symEvalFrom (locs : List LocationBlock) (guards : List (Guard × LocationBlock)) :
    Nat → SymState → Tree SymOutcome
  | 0 => symRound locs guards fun s => .leaf (.status 500 0 s.via)
  | left + 1 => symRound locs guards (symEvalFrom locs guards left)

theorem symEvalFrom_holds (locs : List LocationBlock) (r : HttpRequest) (left : Nat) :
    ∀ s : SymState, (symEvalFrom locs (locationGuards locs) left s).Holds r fun o =>
      o.denote r = evalFrom locs r left (s.denote r) := by
  induction left with
  | zero =>
    intro s
    unfold symEvalFrom symRound evalFrom
    refine (symSelect_holds locs s r).bind fun found hfound => ?_
    rw [← hfound]
    cases found with
    | none => exact Holds.leaf rfl
    | some loc =>
      dsimp only
      refine (symStep_holds loc s r).bind fun step hstep => ?_
      rw [← hstep]
      cases step with
      | done o => exact Holds.leaf rfl
      | goto s' => exact Holds.leaf rfl
  | succ left ih =>
    intro s
    unfold symEvalFrom symRound evalFrom
    refine (symSelect_holds locs s r).bind fun found hfound => ?_
    rw [← hfound]
    cases found with
    | none => exact Holds.leaf rfl
    | some loc =>
      dsimp only
      refine (symStep_holds loc s r).bind fun step hstep => ?_
      rw [← hstep]
      cases step with
      | done o => exact Holds.leaf rfl
      | goto s' => exact ih s'

/-- The decision tree of a server. -/
def nginxTree (locs : List LocationBlock) : Tree SymOutcome :=
  symEvalFrom locs (locationGuards locs) maxRedirects { uri := UriExpr.path }

/-- The tree computes the function, for the requests that reach no unsupported construct. -/
def Computes (t : Tree SymOutcome) (f : HttpRequest → HttpOutcome) : Prop :=
  ∀ r, t.Holds r fun o => o.denote r = f r

theorem nginxTree_computes (locs : List LocationBlock) : Computes (nginxTree locs) (evalNginx locs) := by
  intro r
  refine (symEvalFrom_holds locs r maxRedirects _).imp fun o ho => ho.trans ?_
  unfold evalNginx
  apply congrArg
  unfold SymState.denote State.init
  dsimp only
  rw [str_path]
  rfl

/-- The decision tree of a list of servers, the first one being at position `i`. -/
def serversTreeAt : Nat → List (List LocationBlock) → Tree SymOutcome
  | _, [] => .leaf (.unmodeled 0 [])
  | i, locs :: rest =>
    -- built once, outside the function: the conditions of location selection are compiled once
    let t := nginxTree locs
    (askCore (.ofServer (NatSet.singleton i))).bind fun selected =>
      if selected then t else serversTreeAt (i + 1) rest

theorem serversTreeAt_holds (r : HttpRequest) : ∀ (servers : List (List LocationBlock)) (i : Nat),
    i ≤ r.server → (serversTreeAt i servers).Holds r fun o =>
      o.denote r = match servers[r.server - i]? with
        | none => HttpOutcome.unmodeled 0
        | some locs => evalNginx locs r
  | [], i, _ => Holds.leaf rfl
  | locs :: rest, i, hi => by
    unfold serversTreeAt
    refine (askCore_holds _ r (decide (r.server = i)) ?_).bind ?_
    · rw [HttpReqSet.mem_ofServer, NatSet.mem_singleton, decide_eq_true_iff]
      exact Iff.rfl
    · rintro _ rfl
      refine Holds.ite (fun h => ?_) fun h => ?_
      · rw [of_decide_eq_true h, Nat.sub_self]
        exact nginxTree_computes locs r
      · have hne : r.server ≠ i := fun e => h (decide_eq_true e)
        have hsub : r.server - i = (r.server - (i + 1)) + 1 := by omega
        rw [hsub]
        exact serversTreeAt_holds r rest (i + 1) (by omega)

/-- The decision tree of a list of servers, the first one being at position `i`: a path with a null
    byte gets 400 before any server is selected (`Http.evalServers`). -/
def serversTree (i : Nat) (servers : List (List LocationBlock)) : Tree SymOutcome :=
  match DFA.containsChar '\x00' with
  | none => .fail
  | some d =>
    let t := serversTreeAt i servers
    (askCore (.ofPath d)).bind fun bad => if bad then .leaf (.status 400 0 []) else t

theorem serversTree_holds (r : HttpRequest) (servers : List (List LocationBlock)) (i : Nat)
    (hi : i ≤ r.server) : (serversTree i servers).Holds r fun o =>
      o.denote r = if hasNullByte r.path then HttpOutcome.status 400 else
        match servers[r.server - i]? with
        | none => HttpOutcome.unmodeled 0
        | some locs => evalNginx locs r := by
  unfold serversTree
  split
  · exact Holds.fail
  · next d hd =>
    refine (askCore_holds _ r (hasNullByte r.path) ?_).bind ?_
    · rw [HttpReqSet.mem_ofPath, DFA.containsChar_accepts '\x00' d hd, hasNullByte,
        decide_eq_true_iff, List.contains_iff_mem]
      exact Iff.rfl
    · rintro _ rfl
      refine Holds.ite (fun h => Holds.leaf ?_) fun h => ?_
      · rw [ite_eq_left h]
        rfl
      · have hf : hasNullByte r.path = false := by simpa using h
        simp only [hf, Bool.false_eq_true, ite_false]
        exact serversTreeAt_holds r servers i hi

theorem serversTree_computes (servers : List (List LocationBlock)) :
    Computes (serversTree 0 servers) (evalServers servers) :=
  fun r => (serversTree_holds r servers 0 (Nat.zero_le _)).imp fun o ho => by
    rw [ho, evalServers, Nat.sub_zero]
    rfl

/-- The outcomes of a server as a list of boxes, or `none` if it is not supported. -/
def symEvalNginx (locs : List LocationBlock) : Option (List (Box × SymOutcome)) :=
  (nginxTree locs).explore Box.univ

/-- The symbolic evaluation of the server reaches no unsupported construct. -/
def nginxSupported (locs : List LocationBlock) : Bool := (nginxTree locs).supported

theorem symEvalNginx_correct (locs : List LocationBlock) (pieces : List (Box × SymOutcome))
    (h : symEvalNginx locs = some pieces) :
    (∀ r : HttpRequest, ∃ p ∈ pieces, p.1.mem r) ∧
    (∀ p ∈ pieces, ∀ r : HttpRequest, p.1.mem r → p.2.denote r = evalNginx locs r) := by
  obtain ⟨hcov, hsnd⟩ := Tree.explore_correct _ _ _ h
  exact ⟨fun r => hcov r (Box.mem_univ r),
    fun p hp r hr => nginxTree_computes locs r _ (hsnd p hp r hr).2⟩

/-- `symEvalNginx` for servers whose locations are all direct. -/
def symEvalDirect (locs : List LocationBlock) : Option (List (Box × SymOutcome)) :=
  if locs.all (·.isDirect) then symEvalNginx locs else none

theorem symEvalDirect_correct (locs : List LocationBlock) (pieces : List (Box × SymOutcome))
    (h : symEvalDirect locs = some pieces) :
    (∀ r : HttpRequest, ∃ p ∈ pieces, p.1.mem r) ∧
    (∀ p ∈ pieces, ∀ r : HttpRequest, p.1.mem r → p.2.denote r = evalDirect locs r) := by
  unfold symEvalDirect at h
  split at h
  · next hd =>
    obtain ⟨hcov, hsnd⟩ := symEvalNginx_correct locs pieces h
    exact ⟨hcov, fun p hp r hr => (hsnd p hp r hr).trans (evalNginx_direct locs r hd)⟩
  · cases h

/-! ## 9. Comparison of two computations -/

/-- Result of an executable symbolic equivalence check. -/
inductive CheckResult (α : Type) where
  | unsupported
  | certified
  | counterexample (cex : α)
  deriving DecidableEq, Repr

/-- Result of an executable differential evolution check. -/
inductive EvolutionResult where
  | unsupported
  | certified
  | safetyViolation (cex : SymHttpRequest)
  | ineffective
  | regression (cex : SymHttpRequest)
  deriving DecidableEq, Repr

/-- The two outcomes are different. -/
def differ : SymOutcome → SymOutcome → Tree Bool
  | .file a c1 v1, .file b c2 v2 =>
    if c1 = c2 ∧ v1 = v2 then (sameValue a b).bind fun same => .leaf (!same) else .leaf true
  | o1, o2 => .leaf (decide (o1 ≠ o2))

theorem differ_holds (o1 o2 : SymOutcome) (r : HttpRequest) :
    (differ o1 o2).Holds r fun b => b = true ↔ o1.denote r ≠ o2.denote r := by
  cases o1 with
  | file a c1 v1 =>
    cases o2 with
    | file b c2 v2 =>
      refine Holds.ite (fun h => (sameValue_holds a b r).bind ?_) fun h => Holds.leaf ?_
      · rintro _ rfl
        obtain ⟨rfl, rfl⟩ := h
        refine Holds.leaf ?_
        simp [SymOutcome.denote]
      · simp only [SymOutcome.denote, true_iff]
        intro he
        injection he with _ h2 h3
        exact h ⟨h2, h3⟩
    | proxyPass u c v => exact Holds.leaf (by simp [SymOutcome.denote])
    | status u c v => exact Holds.leaf (by simp [SymOutcome.denote])
    | unmodeled c v => exact Holds.leaf (by simp [SymOutcome.denote])
  | proxyPass u c v =>
    cases o2 <;> exact Holds.leaf (by rw [decide_eq_true_iff]; simp [SymOutcome.denote])
  | status u c v =>
    cases o2 <;> exact Holds.leaf (by rw [decide_eq_true_iff]; simp [SymOutcome.denote])
  | unmodeled c v =>
    cases o2 <;> exact Holds.leaf (by rw [decide_eq_true_iff]; simp [SymOutcome.denote])

/-- Whether the two computations differ for a request. -/
def diffTree (t1 t2 : Tree SymOutcome) : Tree Bool :=
  (Tree.zip t1 t2).bind fun p => differ p.1 p.2

theorem diffTree_holds {t1 t2 : Tree SymOutcome} {f1 f2 : HttpRequest → HttpOutcome}
    (h1 : Computes t1 f1) (h2 : Computes t2 f2) (r : HttpRequest) :
    (diffTree t1 t2).Holds r fun b => b = true ↔ f1 r ≠ f2 r := by
  refine Holds.bind (Q := fun p => p.1.denote r = f1 r ∧ p.2.denote r = f2 r) ?_ fun p hp => ?_
  · intro p hp
    rw [Tree.run_zip, Option.bind_eq_some_iff] at hp
    obtain ⟨o1, ho1, hp⟩ := hp
    obtain ⟨o2, ho2, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨h1 r o1 ho1, h2 r o2 ho2⟩
  · rw [← hp.1, ← hp.2]
    exact differ_holds p.1 p.2 r

def checkEquiv (t1 t2 : Tree SymOutcome) : CheckResult SymHttpRequest :=
  match (diffTree t1 t2).find with
  | .unsupported => .unsupported
  | .absent => .certified
  | .found s => .counterexample s

theorem checkEquiv_certified {t1 t2 : Tree SymOutcome} {f1 f2 : HttpRequest → HttpOutcome}
    (h1 : Computes t1 f1) (h2 : Computes t2 f2) (h : checkEquiv t1 t2 = .certified) (r : HttpRequest) :
    f1 r = f2 r := by
  unfold checkEquiv at h
  split at h
  · cases h
  · next ha =>
    have hiff := diffTree_holds h1 h2 r false (Tree.find_absent _ ha r)
    exact Classical.byContradiction fun hne => by cases hiff.2 hne
  · cases h

theorem checkEquiv_counterexample {t1 t2 : Tree SymOutcome} {f1 f2 : HttpRequest → HttpOutcome}
    (h1 : Computes t1 f1) (h2 : Computes t2 f2) (s : SymHttpRequest)
    (h : checkEquiv t1 t2 = .counterexample s) : f1 s.toHttpRequest ≠ f2 s.toHttpRequest := by
  unfold checkEquiv at h
  split at h
  · cases h
  · cases h
  · next s' hf =>
    cases h
    exact (diffTree_holds h1 h2 _ true (Tree.find_found _ _ hf)).1 rfl

theorem checkEquiv_unsupported {t1 t2 : Tree SymOutcome} (h : checkEquiv t1 t2 = .unsupported) :
    (diffTree t1 t2).supported = false := by
  unfold checkEquiv at h
  split at h
  · next hu => exact Tree.find_unsupported _ hu
  · cases h
  · cases h

theorem checkEquiv_certified_iff {t1 t2 : Tree SymOutcome} {f1 f2 : HttpRequest → HttpOutcome}
    (h1 : Computes t1 f1) (h2 : Computes t2 f2) (hs : (diffTree t1 t2).supported = true) :
    checkEquiv t1 t2 = .certified ↔ ∀ r : HttpRequest, f1 r = f2 r := by
  constructor
  · exact checkEquiv_certified h1 h2
  · intro hall
    cases hc : checkEquiv t1 t2 with
    | certified => rfl
    | unsupported => rw [checkEquiv_unsupported hc] at hs; cases hs
    | counterexample s => exact absurd (hall _) (checkEquiv_counterexample h1 h2 s hc)

/-- The names of static files that a safety predicate accepts, as a language. It is needed when
    the name depends on the request path, because the predicate is an arbitrary function. -/
structure FileSafety (safeOut : HttpOutcome → Bool) where
  names : Nat → List Hop → DFA
  spec  : ∀ path ctx via, safeOut (.file path ctx via) = (names ctx via).accepts path.toList

/-- For a predicate that accepts every static file. -/
def FileSafety.all {safeOut : HttpOutcome → Bool}
    (h : ∀ path ctx via, safeOut (.file path ctx via) = true) : FileSafety safeOut :=
  ⟨fun _ _ => DFA.univ, fun path ctx via =>
    (h path ctx via).trans (DFA.accepts_const true path.toList).symm⟩

/-- The outcome is refused by the safety predicate. -/
def unsafeOut (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut)) :
    SymOutcome → Tree Bool
  | .proxyPass u ctx via => .leaf (!safeOut (.proxyPass u ctx via))
  | .status code ctx via => .leaf (!safeOut (.status code ctx via))
  | .unmodeled ctx via => .leaf (!safeOut (.unmodeled ctx via))
  | .file path ctx via =>
    if path.hole = none then .leaf (!safeOut (.file (String.ofList (path.eval [])) ctx via))
    else
      match files with
      | none => .fail
      | some fs => (inLanguage path (fs.names ctx via)).bind fun safe => .leaf (!safe)

theorem unsafeOut_holds (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut))
    (o : SymOutcome) (r : HttpRequest) :
    (unsafeOut safeOut files o).Holds r (· = !safeOut (o.denote r)) := by
  cases o with
  | proxyPass u c v => exact Holds.leaf rfl
  | status u c v => exact Holds.leaf rfl
  | unmodeled c v => exact Holds.leaf rfl
  | file path c v =>
    refine Holds.ite (fun h => Holds.leaf ?_) fun _ => ?_
    · rw [← str_of_constant path h r]; rfl
    · cases files with
      | none => exact Holds.fail
      | some fs =>
        refine (inLanguage_holds path _ r).bind ?_
        rintro _ rfl
        refine Holds.leaf ?_
        show _ = !safeOut (.file (path.str r) c v)
        rw [fs.spec, toList_str]

/-- The requests that V2 handles unsafely. -/
def unsafeTree (t2 : Tree SymOutcome) (safeOut : HttpOutcome → Bool)
    (files : Option (FileSafety safeOut)) : Tree Bool :=
  t2.bind (unsafeOut safeOut files)

/-- The requests inside (or outside) `delta` for which the two computations differ. -/
def changeTree (t1 t2 : Tree SymOutcome) (delta : HttpReqSet) (inside : Bool) : Tree Bool :=
  (askCore delta).bind fun d => if d = inside then diffTree t1 t2 else .leaf false

theorem unsafeTree_holds {t2 : Tree SymOutcome} {f2 : HttpRequest → HttpOutcome} (h2 : Computes t2 f2)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut)) (r : HttpRequest) :
    (unsafeTree t2 safeOut files).Holds r (· = !safeOut (f2 r)) := by
  refine (h2 r).bind fun o ho => ?_
  rw [← ho]
  exact unsafeOut_holds safeOut files o r

theorem changeTree_holds {t1 t2 : Tree SymOutcome} {f1 f2 : HttpRequest → HttpOutcome}
    (h1 : Computes t1 f1) (h2 : Computes t2 f2) (delta : HttpReqSet) (inside : Bool) (r : HttpRequest) :
    (changeTree t1 t2 delta inside).Holds r fun b => b = true ↔
      (SymSet.contains delta (RequestCore.of r) = inside ∧ f1 r ≠ f2 r) := by
  refine (askCore_holds delta r _ (SymSet.contains_iff _ _).symm).bind ?_
  rintro _ rfl
  refine Holds.ite (fun h => ?_) fun h => Holds.leaf ?_
  · refine (diffTree_holds h1 h2 r).imp fun b hb => hb.trans ?_
    exact ⟨fun hne => ⟨h, hne⟩, fun hne => hne.2⟩
  · exact ⟨fun hf => (by cases hf), fun hc => absurd hc.1 h⟩

/-- The contract of an evolution, over every request and every environment. -/
def requestContract (f1 f2 : HttpRequest → HttpOutcome) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) : DiffContract HttpRequest HttpOutcome where
  v1         := f1
  v2         := f2
  validInput := fun _ => True
  inDelta    := fun r => SymSet.mem delta (RequestCore.of r)
  specV2     := fun _ out => safeOut out = true

def checkEvolution (t1 t2 : Tree SymOutcome) (delta : HttpReqSet) (safeOut : HttpOutcome → Bool)
    (files : Option (FileSafety safeOut)) : EvolutionResult :=
  match (unsafeTree t2 safeOut files).find with
  | .unsupported => .unsupported
  | .found s => .safetyViolation s
  | .absent =>
    match (changeTree t1 t2 delta true).find with
    | .unsupported => .unsupported
    | .absent => .ineffective
    | .found _ =>
      match (changeTree t1 t2 delta false).find with
      | .unsupported => .unsupported
      | .found s => .regression s
      | .absent => .certified

/-- The three searches of `checkEvolution` reach no unsupported construct. -/
def treesSupported (t1 t2 : Tree SymOutcome) (delta : HttpReqSet) (safeOut : HttpOutcome → Bool)
    (files : Option (FileSafety safeOut)) : Bool :=
  (unsafeTree t2 safeOut files).supported &&
    ((changeTree t1 t2 delta true).supported && (changeTree t1 t2 delta false).supported)

section

variable {t1 t2 : Tree SymOutcome} {f1 f2 : HttpRequest → HttpOutcome}

theorem checkEvolution_certified (h1 : Computes t1 f1) (h2 : Computes t2 f2) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut))
    (h : checkEvolution t1 t2 delta safeOut files = .certified) :
    CertifiedEvolution (requestContract f1 f2 delta safeOut) := by
  unfold checkEvolution at h
  split at h
  · cases h
  · cases h
  · next hsafe =>
    split at h
    · cases h
    · cases h
    · next wit heff =>
      split at h
      · cases h
      · cases h
      · next hreg =>
        refine ⟨fun r _ => ?_, ⟨wit.toHttpRequest, trivial, ?_⟩, fun r _ hout => ?_⟩
        · have := unsafeTree_holds h2 safeOut files r false (Tree.find_absent _ hsafe r)
          show safeOut (f2 r) = true
          cases hv : safeOut (f2 r) with
          | true => rfl
          | false => rw [hv] at this; cases this
        · have := (changeTree_holds h1 h2 delta true _ true (Tree.find_found _ _ heff)).1 rfl
          exact ⟨(SymSet.contains_iff _ _).1 this.1, this.2⟩
        · have := changeTree_holds h1 h2 delta false r false (Tree.find_absent _ hreg r)
          have hc : SymSet.contains delta (RequestCore.of r) = false :=
            Bool.eq_false_iff.2 fun hc => hout ((SymSet.contains_iff _ _).1 hc)
          exact Classical.byContradiction fun hne => by cases this.2 ⟨hc, hne⟩

theorem checkEvolution_safetyViolation (h2 : Computes t2 f2) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut)) (s : SymHttpRequest)
    (h : checkEvolution t1 t2 delta safeOut files = .safetyViolation s) :
    safeOut (f2 s.toHttpRequest) = false := by
  unfold checkEvolution at h
  split at h
  · cases h
  · next s' hf =>
    cases h
    have := unsafeTree_holds h2 safeOut files _ true (Tree.find_found _ _ hf)
    cases hv : safeOut (f2 s.toHttpRequest) with
    | false => rfl
    | true => rw [hv] at this; cases this
  · split at h
    · cases h
    · cases h
    · split at h <;> cases h

theorem checkEvolution_ineffective (h1 : Computes t1 f1) (h2 : Computes t2 f2) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut))
    (h : checkEvolution t1 t2 delta safeOut files = .ineffective) (r : HttpRequest)
    (hr : SymSet.mem delta (RequestCore.of r)) : f1 r = f2 r := by
  unfold checkEvolution at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    · next ha =>
      have := changeTree_holds h1 h2 delta true r false (Tree.find_absent _ ha r)
      exact Classical.byContradiction fun hne => by
        cases this.2 ⟨(SymSet.contains_iff _ _).2 hr, hne⟩
    · split at h <;> cases h

theorem checkEvolution_regression (h1 : Computes t1 f1) (h2 : Computes t2 f2) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut)) (s : SymHttpRequest)
    (h : checkEvolution t1 t2 delta safeOut files = .regression s) :
    ¬ SymSet.mem delta s.toRequestCore ∧ f1 s.toHttpRequest ≠ f2 s.toHttpRequest := by
  unfold checkEvolution at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    · cases h
    · split at h
      · cases h
      · next s' hf =>
        cases h
        have := (changeTree_holds h1 h2 delta false _ true (Tree.find_found _ _ hf)).1 rfl
        rw [SymHttpRequest.core_toHttpRequest] at this
        refine ⟨fun hm => ?_, this.2⟩
        rw [(SymSet.contains_iff _ _).2 hm] at this
        cases this.1
      · cases h

theorem checkEvolution_unsupported (delta : HttpReqSet) (safeOut : HttpOutcome → Bool)
    (files : Option (FileSafety safeOut))
    (h : checkEvolution t1 t2 delta safeOut files = .unsupported) :
    treesSupported t1 t2 delta safeOut files = false := by
  unfold checkEvolution at h
  unfold treesSupported
  split at h
  · next hu => rw [Tree.find_unsupported _ hu]; rfl
  · cases h
  · split at h
    · next hu => rw [Tree.find_unsupported _ hu]; simp
    · cases h
    · split at h
      · next hu => rw [Tree.find_unsupported _ hu]; simp
      · cases h
      · cases h

theorem checkEvolution_certified_iff (h1 : Computes t1 f1) (h2 : Computes t2 f2) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut))
    (hs : treesSupported t1 t2 delta safeOut files = true) :
    checkEvolution t1 t2 delta safeOut files = .certified ↔
      CertifiedEvolution (requestContract f1 f2 delta safeOut) := by
  constructor
  · exact checkEvolution_certified h1 h2 delta safeOut files
  · rintro ⟨hsafe, ⟨wit, _, hin, hne⟩, hreg⟩
    cases hc : checkEvolution t1 t2 delta safeOut files with
    | certified => rfl
    | unsupported => rw [checkEvolution_unsupported delta safeOut files hc] at hs; cases hs
    | safetyViolation s =>
      have hbad := checkEvolution_safetyViolation h2 delta safeOut files s hc
      have hok : safeOut (f2 s.toHttpRequest) = true := hsafe s.toHttpRequest trivial
      rw [hbad] at hok; cases hok
    | ineffective =>
      exact absurd (checkEvolution_ineffective h1 h2 delta safeOut files hc wit hin) hne
    | regression s =>
      obtain ⟨hout, hd⟩ := checkEvolution_regression h1 h2 delta safeOut files s hc
      refine absurd (hreg s.toHttpRequest trivial fun hm => hout ?_) hd
      have hm' : SymSet.mem delta (RequestCore.of s.toHttpRequest) := hm
      rw [SymHttpRequest.core_toHttpRequest] at hm'
      exact hm'

end

/-! ## 10. Checkers for one server -/

/-- Equivalence of two servers for every request and every environment. -/
def checkNginxEquiv (locs1 locs2 : List LocationBlock) : CheckResult SymHttpRequest :=
  checkEquiv (nginxTree locs1) (nginxTree locs2)

/-- The comparison of the two servers reaches no unsupported construct. -/
def equivSupported (locs1 locs2 : List LocationBlock) : Bool :=
  (diffTree (nginxTree locs1) (nginxTree locs2)).supported

theorem checkNginxEquiv_certified (locs1 locs2 : List LocationBlock)
    (h : checkNginxEquiv locs1 locs2 = .certified) (req : HttpRequest) :
    evalNginx locs1 req = evalNginx locs2 req :=
  checkEquiv_certified (nginxTree_computes locs1) (nginxTree_computes locs2) h req

theorem checkNginxEquiv_certified_iff (locs1 locs2 : List LocationBlock)
    (h : equivSupported locs1 locs2 = true) :
    checkNginxEquiv locs1 locs2 = .certified ↔
      ∀ req : HttpRequest, evalNginx locs1 req = evalNginx locs2 req :=
  checkEquiv_certified_iff (nginxTree_computes locs1) (nginxTree_computes locs2) h

theorem checkNginxEquiv_counterexample (locs1 locs2 : List LocationBlock) (cex : SymHttpRequest)
    (h : checkNginxEquiv locs1 locs2 = .counterexample cex) :
    evalNginx locs1 cex.toHttpRequest ≠ evalNginx locs2 cex.toHttpRequest :=
  checkEquiv_counterexample (nginxTree_computes locs1) (nginxTree_computes locs2) cex h

/-- The contract of the evolution of a server from `locs1` to `locs2`. -/
def nginxContract (locs1 locs2 : List LocationBlock) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) : DiffContract HttpRequest HttpOutcome :=
  requestContract (evalNginx locs1) (evalNginx locs2) delta safeOut

/-- Safety, effectiveness and non-regression for every request and every environment. -/
def checkNginxEvolution (locs1 locs2 : List LocationBlock) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut) := none) : EvolutionResult :=
  checkEvolution (nginxTree locs1) (nginxTree locs2) delta safeOut files

def evolutionSupported (locs1 locs2 : List LocationBlock) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut) := none) : Bool :=
  treesSupported (nginxTree locs1) (nginxTree locs2) delta safeOut files

theorem checkNginxEvolution_certified (locs1 locs2 : List LocationBlock) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut))
    (h : checkNginxEvolution locs1 locs2 delta safeOut files = .certified) :
    CertifiedEvolution (nginxContract locs1 locs2 delta safeOut) :=
  checkEvolution_certified (nginxTree_computes locs1) (nginxTree_computes locs2) delta safeOut files h

theorem checkNginxEvolution_certified_iff (locs1 locs2 : List LocationBlock) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut))
    (h : evolutionSupported locs1 locs2 delta safeOut files = true) :
    checkNginxEvolution locs1 locs2 delta safeOut files = .certified ↔
      CertifiedEvolution (nginxContract locs1 locs2 delta safeOut) :=
  checkEvolution_certified_iff (nginxTree_computes locs1) (nginxTree_computes locs2) delta safeOut files h

theorem checkNginxEvolution_safetyViolation (locs1 locs2 : List LocationBlock) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut)) (cex : SymHttpRequest)
    (h : checkNginxEvolution locs1 locs2 delta safeOut files = .safetyViolation cex) :
    safeOut (evalNginx locs2 cex.toHttpRequest) = false :=
  checkEvolution_safetyViolation (nginxTree_computes locs2) delta safeOut files cex h

theorem checkNginxEvolution_ineffective (locs1 locs2 : List LocationBlock) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut))
    (h : checkNginxEvolution locs1 locs2 delta safeOut files = .ineffective) (req : HttpRequest)
    (hreq : SymSet.mem delta (RequestCore.of req)) : evalNginx locs1 req = evalNginx locs2 req :=
  checkEvolution_ineffective (nginxTree_computes locs1) (nginxTree_computes locs2) delta safeOut files
    h req hreq

theorem checkNginxEvolution_regression (locs1 locs2 : List LocationBlock) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut)) (cex : SymHttpRequest)
    (h : checkNginxEvolution locs1 locs2 delta safeOut files = .regression cex) :
    ¬ SymSet.mem delta cex.toRequestCore ∧
      evalNginx locs1 cex.toHttpRequest ≠ evalNginx locs2 cex.toHttpRequest :=
  checkEvolution_regression (nginxTree_computes locs1) (nginxTree_computes locs2) delta safeOut files
    cex h

/-! ## 11. Checkers for lists of servers -/

/-- Equivalence of two lists of servers, whatever the selected index. -/
def checkServersEquiv (servers1 servers2 : List (List LocationBlock)) : CheckResult SymHttpRequest :=
  checkEquiv (serversTree 0 servers1) (serversTree 0 servers2)

def serversEquivSupported (servers1 servers2 : List (List LocationBlock)) : Bool :=
  (diffTree (serversTree 0 servers1) (serversTree 0 servers2)).supported

theorem checkServersEquiv_certified_iff (servers1 servers2 : List (List LocationBlock))
    (h : serversEquivSupported servers1 servers2 = true) :
    checkServersEquiv servers1 servers2 = .certified ↔
      ∀ req : HttpRequest, evalServers servers1 req = evalServers servers2 req :=
  checkEquiv_certified_iff (serversTree_computes servers1) (serversTree_computes servers2) h

theorem checkServersEquiv_certified (servers1 servers2 : List (List LocationBlock))
    (h : checkServersEquiv servers1 servers2 = .certified) (req : HttpRequest) :
    evalServers servers1 req = evalServers servers2 req :=
  checkEquiv_certified (serversTree_computes servers1) (serversTree_computes servers2) h req

theorem checkServersEquiv_counterexample (servers1 servers2 : List (List LocationBlock))
    (cex : SymHttpRequest) (h : checkServersEquiv servers1 servers2 = .counterexample cex) :
    evalServers servers1 cex.toHttpRequest ≠ evalServers servers2 cex.toHttpRequest :=
  checkEquiv_counterexample (serversTree_computes servers1) (serversTree_computes servers2) cex h

def serversContract (servers1 servers2 : List (List LocationBlock)) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) : DiffContract HttpRequest HttpOutcome :=
  requestContract (evalServers servers1) (evalServers servers2) delta safeOut

def checkServersEvolution (servers1 servers2 : List (List LocationBlock)) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut) := none) : EvolutionResult :=
  checkEvolution (serversTree 0 servers1) (serversTree 0 servers2) delta safeOut files

def serversEvolutionSupported (servers1 servers2 : List (List LocationBlock)) (delta : HttpReqSet)
    (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut) := none) : Bool :=
  treesSupported (serversTree 0 servers1) (serversTree 0 servers2) delta safeOut files

theorem checkServersEvolution_certified_iff (servers1 servers2 : List (List LocationBlock))
    (delta : HttpReqSet) (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut))
    (h : serversEvolutionSupported servers1 servers2 delta safeOut files = true) :
    checkServersEvolution servers1 servers2 delta safeOut files = .certified ↔
      CertifiedEvolution (serversContract servers1 servers2 delta safeOut) :=
  checkEvolution_certified_iff (serversTree_computes servers1) (serversTree_computes servers2) delta
    safeOut files h

theorem checkServersEvolution_certified (servers1 servers2 : List (List LocationBlock))
    (delta : HttpReqSet) (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut))
    (h : checkServersEvolution servers1 servers2 delta safeOut files = .certified) :
    CertifiedEvolution (serversContract servers1 servers2 delta safeOut) :=
  checkEvolution_certified (serversTree_computes servers1) (serversTree_computes servers2) delta
    safeOut files h

theorem checkServersEvolution_safetyViolation (servers1 servers2 : List (List LocationBlock))
    (delta : HttpReqSet) (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut))
    (cex : SymHttpRequest)
    (h : checkServersEvolution servers1 servers2 delta safeOut files = .safetyViolation cex) :
    safeOut (evalServers servers2 cex.toHttpRequest) = false :=
  checkEvolution_safetyViolation (serversTree_computes servers2) delta safeOut files cex h

theorem checkServersEvolution_regression (servers1 servers2 : List (List LocationBlock))
    (delta : HttpReqSet) (safeOut : HttpOutcome → Bool) (files : Option (FileSafety safeOut))
    (cex : SymHttpRequest)
    (h : checkServersEvolution servers1 servers2 delta safeOut files = .regression cex) :
    ¬ SymSet.mem delta cex.toRequestCore ∧
      evalServers servers1 cex.toHttpRequest ≠ evalServers servers2 cex.toHttpRequest :=
  checkEvolution_regression (serversTree_computes servers1) (serversTree_computes servers2) delta
    safeOut files cex h

end DiffProve.NginxSym

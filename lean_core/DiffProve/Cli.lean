/-
  DiffProve.Cli
  -------------
  Native executable `diffprove-check`: the verified symbolic checkers behind a JSON protocol.

  It reads one JSON object on the standard input and prints one JSON object. The protocol is
  documented in `docs/diffprove-check.md`.

  `certified` is printed only when a theorem applies to the decoded input:
    - `firewall`: `checkRulesetEquiv_none_iff` and `checkRulesetEvolution_none_iff`, after the
      evaluation of `isStatelessChains` on both rulesets;
    - `firewall_stateful`: `checkStatefulRulesetFullEquiv_none_iff` and
      `checkStatefulRulesetFullEvolution_none_iff`, after the evaluation of `isStatefulChains km` on
      both rulesets, for the key map `km` read from their `recent` matches. They compare the decision
      and the persistent state that each version leaves (`Network.evalRulesetFull`); in an evolution
      the persistent state may change in the delta only with `state_changes`. An evolution with
      `compare: decisions` compares the decisions only (`checkStatefulRulesetEvolution_none_iff`);
    - `firewall_intent`: `CliSpec.firewallIntent_complete`, for the meaning of the intent stated in
      `Intent.lean`;
    - `nginx_intent`: `CliSpec.nginxIntent_complete`, for the meaning of the intent stated in
      `Intent.lean`;
    - `nginx`: `checkServersCached_absent_iff` and `checkRegionsCached_certified` below (plus
      `checkServers_absent_iff` and `checkRegions_certified` for the uncached paths), for lists of
      servers. They range over every `HttpRequest` that a client can send (`Sendable`, the
      `validInput` of `regionContract`): every path that the normalization of nginx can give
      (`normalizedPath`), every set of files, every answer of the uninterpreted patterns, every
      index of a server, every method under its own name and every address of 32 bits. `checkRegionsCached_certified_iff` adds the converse when `regionsCachedSupported`
      holds;
    - `python`: `PyCheck.check_certified`, over every typed input of the endpoints, for the
      programs of the embedding `Python.lean`. `PyCheck.check_certified_iff` adds the converse when
      no obligation is `unsupported`. The kind `python_eval` only evaluates a function, for the
      differential tests of the embedding against CPython.
  Any other input gets `unsupported` with a reason. A request for a witness in a given region only
  adds a condition to `certified`.

  `run` decodes a request (`decode`) and answers it (`answer`). `CliSpec.lean` proves what the
  printed status means for the decoded request: `run_sound`, `run_refutes` and `run_complete` relate
  it to `Holds j`, the contract that the request denotes, and `runCached_fst` shows that the serve
  mode gives the same answers. What is trusted here, and not proved: `Json.parse`, `Json.compress`,
  the IO loops of `main` and `serve`, and the compilation of the checkers to native code.

  Contents:
    1. Nginx evolutions whose safety obligations depend on the request, with their theorem
    2. Decoding: generic part, firewall, nginx
    3. Encoding of packets, requests and outcomes
    4. Answers
    5. Requests
    6. Serve mode
-/

import Lean.Data.Json
import DiffProve.FirewallSym
import DiffProve.FirewallStatefulSym
import DiffProve.NginxSym
import DiffProve.PyCheck
import DiffProve.Intent

namespace DiffProve.Cli

open Lean (Json toJson)
open DiffProve
open DiffProve.Http
open DiffProve.NginxSym

/-! ## 1. Nginx evolutions with safety obligations by region -/

/-- The methods that have their own constructor in `Http.Method`. -/
def standardMethods : List String := ["GET", "POST", "PUT", "DELETE", "HEAD", "OPTIONS", "PATCH"]

/-- One step of `normalizedPath`. States: 0 the start, 1 after a `/`, 2 in the segment `.`, 3 in the
    segment `..`, 4 in another segment, 5 dead. A null byte leads to the dead state. -/
def normalizedStep (state : Nat) (c : Char) : Nat :=
  if c = '\x00' then 5 else
  match state with
  | 0 => if c = '/' then 1 else if c = '.' then 2 else 4
  | 1 => if c = '/' then 5 else if c = '.' then 2 else 4
  | 2 => if c = '/' then 5 else if c = '.' then 3 else 4
  | 3 => if c = '/' then 5 else 4
  | 4 => if c = '/' then 1 else 4
  | _ => 5

theorem normalizedStep_lt (state : Nat) (c : Char) : normalizedStep state c < 6 := by
  unfold normalizedStep
  split
  · omega
  · split <;> (try split) <;> (try split) <;> omega

/-- The paths that location selection can see: nginx removes the segments `.` and `..` of the URI, and
    merges the slashes (`merge_slashes on`, the default, which the model assumes), before it selects a
    location. So no segment is `.` or `..`, and no segment is empty but the last one, after a final `/`.
    No path has a null byte either: nginx answers 400 to such a request, in every configuration
    (`Http.evalServers`), so no change is seen there. -/
def normalizedPath : DFA :=
  let p := CharPartition.ofList (DFA.stringBounds ['\x00', '/', '.'])
  { partition := p
    numStates := 6
    start := 0
    accept := #[true, true, false, false, true, false]
    trans := Array.ofFn fun (i : Fin 6) =>
      Array.ofFn fun (k : Fin p.numClasses) => normalizedStep i.1 (p.rep k.1)
    start_lt := by omega
    accept_size := rfl
    trans_size := by simp
    trans_row_size i hi := by simp
    trans_lt i hi k hk := by
      simp only [Array.getElem_ofFn]
      exact normalizedStep_lt _ _ }

/-- The requests that a client can send, as far as the type of requests tells, with a path that the
    normalization of nginx can give (`normalizedPath`). `Method.other "GET"` is not the method GET of
    the model, and an IPv4 address has 32 bits. -/
def sendable : HttpReqSet :=
  .box (path := normalizedPath) (method := .cofin (standardMethods.map .other))
    (addr := NatSet.range 0 4294967295)

/-- The requests of `set` for which the result is `true`. -/
def onlyIn (set : HttpReqSet) (t : Tree Bool) : Tree Bool :=
  (askCore set).bind fun inside => if inside then t else .leaf false

theorem onlyIn_holds (set : HttpReqSet) {t : Tree Bool} {r : HttpRequest} {P : Prop}
    (h : t.Holds r fun b => b = true ↔ P) :
    (onlyIn set t).Holds r fun b => b = true ↔ (SymSet.mem set (RequestCore.of r) ∧ P) := by
  refine (askCore_holds set r _ (SymSet.contains_iff _ _).symm).bind ?_
  rintro _ rfl
  refine Tree.Holds.ite (fun hin => h.imp fun b hb => ?_) fun hout => Tree.Holds.leaf ?_
  · exact hb.trans ⟨fun hp => ⟨(SymSet.contains_iff _ _).1 hin, hp⟩, fun hp => hp.2⟩
  · exact ⟨fun hf => (by cases hf), fun hp => absurd ((SymSet.contains_iff _ _).2 hp.1) hout⟩

/-- A client can send the request: the `validInput` of `regionContract`. -/
def Sendable (r : HttpRequest) : Prop := SymSet.mem sendable (RequestCore.of r)

/-! ### Null bytes: the paths a client can send have none -/

/-- A null byte leads from any state of `normalizedPath` to its dead state 5. -/
private theorem normalizedStep_null (state : Nat) : normalizedStep state '\x00' = 5 := by
  unfold normalizedStep
  simp

private theorem normalizedPath_numStates : normalizedPath.numStates = 6 := rfl

private theorem normalizedPath_numClasses : normalizedPath.partition.numClasses = 5 := by rfl

/-- `normalizedPath.next 5 k` is the dead state, for every class `k`. -/
private theorem normalizedPath_next_five (k : Nat)
    (hk : k < normalizedPath.partition.numClasses) : normalizedPath.next 5 k = 5 := by
  rw [normalizedPath_numClasses] at hk
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl <;> decide

/-- From any state, reading a null byte leads to the dead state 5. -/
private theorem step_normalizedPath_null (s0 : Nat) (hs0 : s0 < normalizedPath.numStates) :
    (normalizedPath.step s0 hs0 '\x00').1 = 5 := by
  have h1 : (normalizedPath.step s0 hs0 '\x00').1
      = normalizedPath.next s0 (normalizedPath.partition.classify '\x00') := by
    rw [DFA.step, ← DFA.next_eq_stepClass normalizedPath s0 hs0
      (normalizedPath.partition.classify '\x00') (normalizedPath.partition.classify_lt '\x00')]
  rw [h1]
  have hclass : normalizedPath.partition.classify '\x00' = 0 := by decide
  rw [hclass]
  have hcase : s0 = 0 ∨ s0 = 1 ∨ s0 = 2 ∨ s0 = 3 ∨ s0 = 4 ∨ s0 = 5 := by
    rw [normalizedPath_numStates] at hs0
    omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The run of `normalizedPath` from state 5 stays at 5. -/
private theorem runFrom_normalizedPath_five : ∀ (h5 : 5 < normalizedPath.numStates)
    (v : List Char), (normalizedPath.runFrom 5 h5 v).1 = 5 := by
  intro h5 v
  induction v with
  | nil => rfl
  | cons ch cs ih =>
    have hnull : normalizedPath.step 5 h5 ch = ⟨5, by decide⟩ := by
      refine Subtype.ext ?_
      have h1 : (normalizedPath.step 5 h5 ch).1
          = normalizedPath.next 5 (normalizedPath.partition.classify ch) := by
        rw [DFA.step, ← DFA.next_eq_stepClass normalizedPath 5 h5
          (normalizedPath.partition.classify ch) (normalizedPath.partition.classify_lt ch)]
      rw [h1]
      exact normalizedPath_next_five _ (normalizedPath.partition.classify_lt ch)
    show (normalizedPath.runFrom (normalizedPath.step 5 h5 ch).1
        (normalizedPath.step 5 h5 ch).2 cs).1 = 5
    rw [hnull]
    exact ih

/-- The run of `normalizedPath` from any state on a word that holds a null byte ends at the dead
    state: the null byte leads to 5, and 5 stays. -/
private theorem runFrom_normalizedPath_null : ∀ (s0 : Nat)
    (hs0 : s0 < normalizedPath.numStates) (v : List Char),
    (normalizedPath.runFrom s0 hs0 ('\x00' :: v)).1 = 5 := by
  intro s0 hs0 v
  have hnull : normalizedPath.step s0 hs0 '\x00' = ⟨5, by decide⟩ :=
    Subtype.ext (step_normalizedPath_null s0 hs0)
  show (normalizedPath.runFrom (normalizedPath.step s0 hs0 '\x00').1
      (normalizedPath.step s0 hs0 '\x00').2 v).1 = 5
  rw [hnull]
  exact runFrom_normalizedPath_five _ v

/-- A member of a list heads an append of the list: `a ∈ l → ∃ u v, l = u ++ (a :: v)`. -/
private theorem exists_cons_of_mem {α : Type} : ∀ (a : α) (l : List α), a ∈ l →
    ∃ u v, l = u ++ (a :: v) := by
  intro a l
  induction l with
  | nil => intro h; cases h
  | cons b rest ih =>
    intro h
    rw [List.mem_cons] at h
    cases h with
    | inl hab => exact ⟨[], rest, by rw [hab]; rfl⟩
    | inr hrest =>
      obtain ⟨u, v, hu⟩ := ih hrest
      exact ⟨b :: u, v, by rw [hu]; rfl⟩

/-- **A word with a null byte is not accepted by `normalizedPath`.** The null byte leads to the
    dead state, and the dead state stays and does not accept. -/
private theorem normalizedPath_null_not_accepts (w : List Char) (h : '\x00' ∈ w) :
    DFA.accepts normalizedPath w = false := by
  obtain ⟨u, v, hu⟩ := exists_cons_of_mem '\x00' w h
  have hrun : (normalizedPath.runFrom 0 normalizedPath.start_lt w).1 = 5 := by
    rw [hu, DFA.runFrom_append normalizedPath 0 normalizedPath.start_lt u ('\x00' :: v)]
    exact runFrom_normalizedPath_null _ _ v
  rw [DFA.accepts_eq_of_runFrom normalizedPath w (by decide) hrun]
  decide

/-- **A path that `normalizedPath` accepts has no null byte.** -/
theorem normalizedPath_no_null_byte (w : List Char)
    (h : DFA.accepts normalizedPath w = true) : hasNullByte (String.ofList w) = false := by
  rw [hasNullByte, String.toList_ofList]
  by_cases hmem : '\x00' ∈ w
  · rw [normalizedPath_null_not_accepts w hmem] at h
    cases h
  · simp [List.contains_iff_mem, hmem]

/-- **A request that a client can send has no null byte in its path**: `sendable` requires the
    path to be accepted by `normalizedPath`, which refuses the words with a null byte — and nginx
    answers 400 to such a request before it selects a location (`Http.evalServers`). -/
theorem Sendable_no_null {r : HttpRequest} (h : Sendable r) : hasNullByte r.path = false := by
  have hmem : DFA.mem normalizedPath (RequestCore.of r).path :=
    ((HttpReqSet.mem_box normalizedPath
      (FinCofin.cofin (standardMethods.map Method.other)) NatSet.univ EnumSet.univ EnumSet.univ
      (NatSet.range 0 4294967295) NatSet.univ (RequestCore.of r)).1 h).1
  have hacc : DFA.accepts normalizedPath r.path.toList = true := hmem
  have h2 := normalizedPath_no_null_byte r.path.toList hacc
  rwa [String.ofList_toList] at h2

/-- `Tree.find` among the requests that a client can send. -/
def look (t : Tree Bool) : Tree.Search := (onlyIn sendable t).find

theorem look_absent {t : Tree Bool} {r : HttpRequest} {P : Prop} (h : look t = .absent)
    (hr : Sendable r) (ht : t.Holds r fun b => b = true ↔ P) : ¬ P := fun hp => by
  cases (onlyIn_holds sendable ht false (Tree.find_absent _ h r)).2 ⟨hr, hp⟩

theorem look_found {t : Tree Bool} {s : SymHttpRequest} {P : Prop} (h : look t = .found s)
    (ht : t.Holds s.toHttpRequest fun b => b = true ↔ P) : Sendable s.toHttpRequest ∧ P :=
  (onlyIn_holds sendable ht true (Tree.find_found _ _ h)).1 rfl

def isFileOutcome : HttpOutcome → Bool
  | .file .. => true
  | _ => false

/-- A conjunction of obligations: every request of the region gets one of the outcomes. -/
abbrev OutcomeSpec : Type := List (HttpReqSet × List HttpOutcome)

/-- A list without static file refuses all of them, whatever their names are. -/
def fileNames (allowed : List HttpOutcome) : Option (FileSafety fun out => allowed.contains out) :=
  if h : allowed.any isFileOutcome = false then
    some ⟨fun _ _ => DFA.const false, fun path ctx via => by
      rw [DFA.accepts_const]
      refine Bool.eq_false_iff.2 fun hc => ?_
      exact absurd (List.any_eq_true.2 ⟨_, List.contains_iff_mem.1 hc, rfl⟩) (by rw [h]; decide)⟩
  else none

/-- The requests that violate an obligation. -/
def violationTree (t2 : Tree SymOutcome) (o : HttpReqSet × List HttpOutcome) : Tree Bool :=
  onlyIn o.1 (unsafeTree t2 (fun out => o.2.contains out) (fileNames o.2))

theorem violationTree_holds {t2 : Tree SymOutcome} {f2 : HttpRequest → HttpOutcome}
    (h2 : Computes t2 f2) (o : HttpReqSet × List HttpOutcome) (r : HttpRequest) :
    (violationTree t2 o).Holds r fun b => b = true ↔
      (SymSet.mem o.1 (RequestCore.of r) ∧ o.2.contains (f2 r) = false) := by
  refine onlyIn_holds o.1 ((unsafeTree_holds h2 _ _ r).imp fun b hb => ?_)
  rw [hb, Bool.not_eq_true']

/-- `NginxSym.serversContract`, with a specification that depends on the request, for the requests that
    a client can send: every environment, every index of a server, every method under its own name and
    every address of 32 bits. -/
def regionContract (servers1 servers2 : List (List LocationBlock)) (delta : HttpReqSet)
    (spec : OutcomeSpec) : DiffContract HttpRequest HttpOutcome where
  v1         := evalServers servers1
  v2         := evalServers servers2
  validInput := Sendable
  inDelta   := fun r => SymSet.mem delta (RequestCore.of r)
  specV2     := fun r out => ∀ o ∈ spec, SymSet.mem o.1 (RequestCore.of r) → o.2.contains out = true

/-- The result of each search: a violation of each obligation, a change in the delta, and a change
    outside. -/
structure Findings where
  safety     : List Tree.Search
  effect     : Tree.Search
  regression : Tree.Search

def isSettled : Tree.Search → Bool
  | .unsupported => false
  | _ => true

def foundIn : Tree.Search → Option SymHttpRequest
  | .found s => some s
  | _ => none

theorem foundIn_some {x : Tree.Search} {s : SymHttpRequest} (h : foundIn x = some s) : x = .found s := by
  cases x <;> cases h
  rfl

theorem absent_of_settled {x : Tree.Search} (h : isSettled x = true) (hn : foundIn x = none) :
    x = .absent := by
  cases x with
  | unsupported => cases h
  | absent => rfl
  | found s => cases hn

def Findings.supported (f : Findings) : Bool :=
  f.safety.all isSettled && (isSettled f.effect && isSettled f.regression)

def Findings.verdict (f : Findings) : EvolutionResult :=
  if f.supported then
    match f.safety.findSome? foundIn with
    | some s => .safetyViolation s
    | none =>
      match foundIn f.effect with
      | none => .ineffective
      | some _ =>
        match foundIn f.regression with
        | some s => .regression s
        | none => .certified
  else .unsupported

def searchRegionsPrepared (t1 t2 : Tree SymOutcome) (delta : HttpReqSet)
    (spec : OutcomeSpec) : Findings :=
  { safety     := spec.map fun o => look (violationTree t2 o)
    effect     := look (changeTree t1 t2 delta true)
    regression := look (changeTree t1 t2 delta false) }

def searchRegions (servers1 servers2 : List (List LocationBlock)) (delta : HttpReqSet)
    (spec : OutcomeSpec) : Findings :=
  searchRegionsPrepared (serversTree 0 servers1) (serversTree 0 servers2) delta spec

/-- The three obligations, for every request that a client can send. -/
def checkRegions (servers1 servers2 : List (List LocationBlock)) (delta : HttpReqSet)
    (spec : OutcomeSpec) : EvolutionResult :=
  (searchRegions servers1 servers2 delta spec).verdict

/-- No search reaches an unsupported construct with a request that a client can send. -/
def regionsSupported (servers1 servers2 : List (List LocationBlock)) (delta : HttpReqSet)
    (spec : OutcomeSpec) : Bool :=
  (searchRegions servers1 servers2 delta spec).supported

section

variable {servers1 servers2 : List (List LocationBlock)} {delta : HttpReqSet} {spec : OutcomeSpec}

theorem change_iff (inside : Bool) (r : HttpRequest) :
    (changeTree (serversTree 0 servers1) (serversTree 0 servers2) delta inside).Holds r fun b =>
      b = true ↔ (SymSet.contains delta (RequestCore.of r) = inside ∧
        evalServers servers1 r ≠ evalServers servers2 r) :=
  changeTree_holds (serversTree_computes servers1) (serversTree_computes servers2) delta inside r

/-- A certified evolution, for every request that a client can send. No other condition is needed. -/
theorem checkRegions_certified (h : checkRegions servers1 servers2 delta spec = .certified) :
    CertifiedEvolution (regionContract servers1 servers2 delta spec) := by
  unfold checkRegions Findings.verdict at h
  split at h
  · next hsup =>
    unfold Findings.supported at hsup
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hsup
    split at h
    · cases h
    · next hsafe =>
      split at h
      · cases h
      · next wit heff =>
        split at h
        · cases h
        · next hreg =>
          obtain ⟨hwit, hin, hne⟩ := look_found (foundIn_some heff) (change_iff true _)
          refine ⟨fun r hv o ho hr => ?_,
            ⟨wit.toHttpRequest, hwit, (SymSet.contains_iff _ _).1 hin, hne⟩, fun r hv hout => ?_⟩
          · have hmem : look (violationTree (serversTree 0 servers2) o) ∈
                (searchRegions servers1 servers2 delta spec).safety := List.mem_map.2 ⟨o, ho, rfl⟩
            have habs := absent_of_settled (hsup.1 _ hmem) (List.findSome?_eq_none_iff.1 hsafe _ hmem)
            have hno := look_absent habs hv (violationTree_holds (serversTree_computes servers2) o r)
            show o.2.contains (evalServers servers2 r) = true
            cases hc : o.2.contains (evalServers servers2 r) with
            | true => rfl
            | false => exact absurd ⟨hr, hc⟩ hno
          · have hno := look_absent (absent_of_settled hsup.2.2 hreg) hv (change_iff false r)
            refine Classical.byContradiction fun hne => hno ⟨Bool.eq_false_iff.2 fun hc => ?_, hne⟩
            exact hout ((SymSet.contains_iff _ _).1 hc)
  · cases h

theorem checkRegions_safetyViolation {s : SymHttpRequest}
    (h : checkRegions servers1 servers2 delta spec = .safetyViolation s) :
    Sendable s.toHttpRequest ∧ ∃ o ∈ spec, SymSet.mem o.1 s.toRequestCore ∧
      o.2.contains (evalServers servers2 s.toHttpRequest) = false := by
  unfold checkRegions Findings.verdict at h
  split at h
  · split at h
    · next s0 hs =>
      cases h
      obtain ⟨x, hx, hfound⟩ := List.exists_of_findSome?_eq_some hs
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hv, hbad⟩ := look_found (foundIn_some hfound)
        (violationTree_holds (serversTree_computes servers2) o _)
      rw [SymHttpRequest.core_toHttpRequest] at hbad
      exact ⟨hv, o, ho, hbad⟩
    · split at h
      · cases h
      · split at h <;> cases h
  · cases h

theorem checkRegions_ineffective (h : checkRegions servers1 servers2 delta spec = .ineffective)
    (r : HttpRequest) (hv : Sendable r) (hr : SymSet.mem delta (RequestCore.of r)) :
    evalServers servers1 r = evalServers servers2 r := by
  unfold checkRegions Findings.verdict at h
  split at h
  · next hsup =>
    unfold Findings.supported at hsup
    rw [Bool.and_eq_true, Bool.and_eq_true] at hsup
    split at h
    · cases h
    · split at h
      · next heff =>
        have hno := look_absent (absent_of_settled hsup.2.1 heff) hv (change_iff true r)
        exact Classical.byContradiction fun hne => hno ⟨(SymSet.contains_iff _ _).2 hr, hne⟩
      · split at h <;> cases h
  · cases h

theorem checkRegions_regression {s : SymHttpRequest}
    (h : checkRegions servers1 servers2 delta spec = .regression s) :
    Sendable s.toHttpRequest ∧ ¬ SymSet.mem delta s.toRequestCore ∧
      evalServers servers1 s.toHttpRequest ≠ evalServers servers2 s.toHttpRequest := by
  unfold checkRegions Findings.verdict at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · next s0 hs =>
          cases h
          obtain ⟨hv, hout, hne⟩ := look_found (foundIn_some hs) (change_iff false _)
          rw [SymHttpRequest.core_toHttpRequest] at hout
          exact ⟨hv, fun hm => (Bool.eq_false_iff.1 hout) ((SymSet.contains_iff _ _).2 hm), hne⟩
        · cases h
  · cases h

theorem checkRegions_unsupported (h : checkRegions servers1 servers2 delta spec = .unsupported) :
    regionsSupported servers1 servers2 delta spec = false := by
  unfold checkRegions Findings.verdict at h
  unfold regionsSupported
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  · next hn => exact Bool.eq_false_iff.2 hn

/-- `checkRegions` decides `CertifiedEvolution` on its fragment. -/
theorem checkRegions_certified_iff (hs : regionsSupported servers1 servers2 delta spec = true) :
    checkRegions servers1 servers2 delta spec = .certified ↔
      CertifiedEvolution (regionContract servers1 servers2 delta spec) := by
  constructor
  · exact checkRegions_certified
  · rintro ⟨hsafe, ⟨wit, hwit, hin, hne⟩, hreg⟩
    cases hc : checkRegions servers1 servers2 delta spec with
    | certified => rfl
    | unsupported => rw [checkRegions_unsupported hc] at hs; cases hs
    | safetyViolation s =>
      obtain ⟨hv, o, ho, hr, hbad⟩ := checkRegions_safetyViolation hc
      have hok : o.2.contains (evalServers servers2 s.toHttpRequest) = true :=
        hsafe s.toHttpRequest hv o ho (by rw [SymHttpRequest.core_toHttpRequest]; exact hr)
      rw [hbad] at hok; cases hok
    | ineffective => exact absurd (checkRegions_ineffective hc wit hwit hin) hne
    | regression s =>
      obtain ⟨hv, hout, hd⟩ := checkRegions_regression hc
      refine absurd (hreg s.toHttpRequest hv fun hm => hout ?_) hd
      have hm' : SymSet.mem delta (RequestCore.of s.toHttpRequest) := hm
      rw [SymHttpRequest.core_toHttpRequest] at hm'
      exact hm'

end

/-- Equivalence of two lists of servers: `NginxSym.checkServersEquiv` for the requests that a client
    can send. -/
def checkServers (servers1 servers2 : List (List LocationBlock)) : Tree.Search :=
  look (diffTree (serversTree 0 servers1) (serversTree 0 servers2))

theorem checkServers_absent_iff {servers1 servers2 : List (List LocationBlock)}
    (hs : isSettled (checkServers servers1 servers2) = true) :
    checkServers servers1 servers2 = .absent ↔
      ∀ r : HttpRequest, Sendable r → evalServers servers1 r = evalServers servers2 r := by
  have hdiff := diffTree_holds (serversTree_computes servers1) (serversTree_computes servers2)
  constructor
  · exact fun h r hr => Classical.byContradiction (look_absent h hr (hdiff r))
  · intro hall
    cases hc : checkServers servers1 servers2 with
    | absent => rfl
    | unsupported => rw [hc] at hs; cases hs
    | found s =>
      obtain ⟨hv, hne⟩ := look_found hc (hdiff _)
      exact absurd (hall _ hv) hne

/-! ### Cached Nginx exploration and its soundness/completeness theorems -/

structure NginxPrepared where
  old       : List (List LocationBlock)
  new       : List (List LocationBlock)
  t1        : Tree SymOutcome
  t2        : Tree SymOutcome
  diffBoxes : Option (List Box)
  /-- Only the safety obligations read it: it is computed when one of them needs it. -/
  t2Boxes   : Thunk (Option (List (Box × SymOutcome)))

def prepareNginx (old new : List (List LocationBlock)) : NginxPrepared :=
  let t1 := serversTree 0 old
  let t2 := serversTree 0 new
  let diffBoxes := ((onlyIn sendable (diffTree t1 t2)).explore Box.univ).map
    (List.filterMap fun p => if p.2 then some p.1 else none)
  let t2Boxes := Thunk.mk fun _ => (((askCore sendable).bind fun s =>
      if s then t2.bind fun o => .leaf (some o) else .leaf none).explore Box.univ).map
    (List.filterMap fun p => p.2.map fun o => (p.1, o))
  { old, new, t1, t2, diffBoxes, t2Boxes }

def searchBoxesAux (t : Tree Bool) : List Box → Tree.Search
  | [] => .absent
  | b :: rest =>
    match t.explore b with
    | none => .unsupported
    | some out =>
      match out.findSome? fun p => if p.2 then p.1.choose else none with
      | some s => .found s
      | none => searchBoxesAux t rest

def searchBoxes (boxes : List Box) (region : HttpReqSet) : Tree.Search :=
  searchBoxesAux (onlyIn region (Tree.leaf true)) boxes

def searchViolationBoxesAux (o : HttpReqSet × List HttpOutcome) (safeOut : HttpOutcome → Bool)
    (files : Option (FileSafety safeOut)) : List (Box × SymOutcome) → Tree.Search
  | [] => .absent
  | (b, out) :: rest =>
    match unsafeOut safeOut files out with
    | .leaf false => searchViolationBoxesAux o safeOut files rest
    | u =>
      match (onlyIn o.1 u).explore b with
      | none => .unsupported
      | some ps =>
        match ps.findSome? fun p => if p.2 then p.1.choose else none with
        | some s => .found s
        | none => searchViolationBoxesAux o safeOut files rest

def searchViolationBoxes (boxes : List (Box × SymOutcome)) (o : HttpReqSet × List HttpOutcome) :
    Tree.Search :=
  searchViolationBoxesAux o (fun out => o.2.contains out) (fileNames o.2) boxes

def searchRegionsCached (prepared : NginxPrepared) (delta : HttpReqSet)
    (spec : OutcomeSpec) : Findings :=
  let safety := spec.map fun o => match prepared.t2Boxes.get with
    | some boxes => searchViolationBoxes boxes o
    | none => look (violationTree prepared.t2 o)
  match prepared.diffBoxes with
  | some boxes =>
    { safety
      effect     := searchBoxes boxes delta
      regression := searchBoxes boxes (SymSet.compl delta) }
  | none =>
    { safety
      effect     := look (changeTree prepared.t1 prepared.t2 delta true)
      regression := look (changeTree prepared.t1 prepared.t2 delta false) }

def checkServersCached (prepared : NginxPrepared) : Tree.Search :=
  match prepared.diffBoxes with
  | some boxes =>
    match boxes.findSome? (·.choose) with
    | none => .absent
    | some r => .found r
  | none => look (diffTree prepared.t1 prepared.t2)

def checkRegionsCached (old new : List (List LocationBlock)) (delta : HttpReqSet)
    (spec : OutcomeSpec) : EvolutionResult :=
  (searchRegionsCached (prepareNginx old new) delta spec).verdict

def regionsCachedSupported (old new : List (List LocationBlock)) (delta : HttpReqSet)
    (spec : OutcomeSpec) : Bool :=
  (searchRegionsCached (prepareNginx old new) delta spec).supported

section CachedProofs

private theorem findSome?_choose_some {out : List (Box × Bool)} {s : SymHttpRequest}
    (h : (out.findSome? fun p => if p.2 then p.1.choose else none) = some s) :
    ∃ p ∈ out, p.2 = true ∧ p.1.mem s.toHttpRequest := by
  obtain ⟨p, hp, hch⟩ := List.exists_of_findSome?_eq_some h
  cases hb : p.2 with
  | false => rw [hb] at hch; cases hch
  | true =>
    rw [hb] at hch
    exact ⟨p, hp, hb, Box.choose_mem p.1 s hch⟩

private theorem findSome?_choose_none {out : List (Box × Bool)}
    (h : (out.findSome? fun p => if p.2 then p.1.choose else none) = none)
    {p : Box × Bool} (hp : p ∈ out) (hb : p.2 = true) (r : HttpRequest) : ¬ p.1.mem r := by
  have h1 := List.findSome?_eq_none_iff.1 h p hp
  rw [hb] at h1
  exact Box.choose_none p.1 h1 r

private theorem searchBoxes_go_found {boxes : List Box} {region : HttpReqSet} {s : SymHttpRequest}
    (h : searchBoxes boxes region = .found s) :
    ∃ b ∈ boxes, b.mem s.toHttpRequest ∧ SymSet.mem region (RequestCore.of s.toHttpRequest) := by
  unfold searchBoxes at h
  induction boxes with
  | nil => simp [searchBoxesAux] at h
  | cons b rest ih =>
    unfold searchBoxesAux at h
    split at h
    · cases h
    · next out hexp =>
      split at h
      · next s' hs =>
        cases h
        obtain ⟨p, hp, hp2, hmem⟩ := findSome?_choose_some hs
        have ⟨hbmem, hrun⟩ := (Tree.explore_correct _ b out hexp).2 p hp s.toHttpRequest hmem
        have hholds := onlyIn_holds region (t := Tree.leaf true) (r := s.toHttpRequest)
          (P := True) (Tree.Holds.leaf (by simp))
        have hr := (hholds p.2 hrun).1 hp2
        exact ⟨b, List.Mem.head _, hbmem, hr.1⟩
      · obtain ⟨b', hb', hmem, hreg⟩ := ih h
        exact ⟨b', List.Mem.tail _ hb', hmem, hreg⟩

private theorem searchBoxes_go_absent {boxes : List Box} {region : HttpReqSet}
    (h : searchBoxes boxes region = .absent) :
    ∀ b ∈ boxes, ∀ r, b.mem r → ¬ SymSet.mem region (RequestCore.of r) := by
  unfold searchBoxes at h
  induction boxes with
  | nil => intro b hb; cases hb
  | cons b rest ih =>
    unfold searchBoxesAux at h
    split at h
    · cases h
    · next out hexp =>
      split at h
      · cases h
      · next hnone =>
        intro b' hb' r hr hreg
        cases hb' with
        | head =>
          obtain ⟨p, hp, hpmem⟩ := (Tree.explore_correct _ b out hexp).1 r hr
          have ⟨_, hrun⟩ := (Tree.explore_correct _ b out hexp).2 p hp r hpmem
          have hholds := onlyIn_holds region (t := Tree.leaf true) (r := r)
            (P := True) (Tree.Holds.leaf (by simp))
          have hp2 : p.2 = true := (hholds p.2 hrun).2 ⟨hreg, trivial⟩
          exact findSome?_choose_none hnone hp hp2 r hpmem
        | tail _ htail => exact ih h b' htail r hr hreg

private theorem searchViolationBoxes_go_found {boxes : List (Box × SymOutcome)}
    {o : HttpReqSet × List HttpOutcome} {s : SymHttpRequest}
    (h : searchViolationBoxes boxes o = .found s) :
    ∃ p ∈ boxes, p.1.mem s.toHttpRequest ∧ SymSet.mem o.1 (RequestCore.of s.toHttpRequest) ∧
      o.2.contains (p.2.denote s.toHttpRequest) = false := by
  unfold searchViolationBoxes at h
  induction boxes with
  | nil => simp [searchViolationBoxesAux] at h
  | cons p rest ih =>
    rcases p with ⟨b, out⟩
    unfold searchViolationBoxesAux at h
    split at h
    · obtain ⟨q, hq, hm, ho, hc⟩ := ih h
      exact ⟨q, List.Mem.tail _ hq, hm, ho, hc⟩
    · next u _ =>
      split at h
      · cases h
      · next ps hexp =>
        split at h
        · next s' hs =>
          cases h
          obtain ⟨q, hq, hq2, hmem⟩ := findSome?_choose_some hs
          have ⟨hbmem, hrun⟩ := (Tree.explore_correct _ b ps hexp).2 q hq s.toHttpRequest hmem
          have hbase := unsafeOut_holds (fun x => o.2.contains x) (fileNames o.2) out s.toHttpRequest
          have hholds := onlyIn_holds o.1 (hbase.imp fun b hb => by rw [hb, Bool.not_eq_true'])
          have hr := (hholds q.2 hrun).1 hq2
          exact ⟨(b, out), List.Mem.head _, hbmem, hr.1, hr.2⟩
        · obtain ⟨q, hq, hm, ho, hc⟩ := ih h
          exact ⟨q, List.Mem.tail _ hq, hm, ho, hc⟩

private theorem searchViolationBoxes_go_absent {boxes : List (Box × SymOutcome)}
    {o : HttpReqSet × List HttpOutcome}
    (h : searchViolationBoxes boxes o = .absent) :
    ∀ p ∈ boxes, ∀ r, p.1.mem r →
      ¬ (SymSet.mem o.1 (RequestCore.of r) ∧ o.2.contains (p.2.denote r) = false) := by
  unfold searchViolationBoxes at h
  induction boxes with
  | nil => intro p hp; cases hp
  | cons p rest ih =>
    rcases p with ⟨b, out⟩
    unfold searchViolationBoxesAux at h
    split at h
    · next hu =>
      intro q hq r hr ⟨ho, hbad⟩
      cases hq with
      | head =>
        have hbase := unsafeOut_holds (fun x => o.2.contains x) (fileNames o.2) out r
        rw [hu] at hbase
        have hfalse := hbase false rfl
        rw [hbad] at hfalse
        cases hfalse
      | tail _ htail => exact ih h q htail r hr ⟨ho, hbad⟩
    · next u _ =>
      split at h
      · cases h
      · next ps hexp =>
        split at h
        · cases h
        · next hnone =>
          intro q hq r hr ⟨ho, hbad⟩
          cases hq with
          | head =>
            obtain ⟨c, hc, hcmem⟩ := (Tree.explore_correct _ b ps hexp).1 r hr
            have ⟨_, hrun⟩ := (Tree.explore_correct _ b ps hexp).2 c hc r hcmem
            have hbase := unsafeOut_holds (fun x => o.2.contains x) (fileNames o.2) out r
            have hholds := onlyIn_holds o.1 (hbase.imp fun b hb => by rw [hb, Bool.not_eq_true'])
            have hc2 : c.2 = true := (hholds c.2 hrun).2 ⟨ho, hbad⟩
            exact findSome?_choose_none hnone hc hc2 r hcmem
          | tail _ htail => exact ih h q htail r hr ⟨ho, hbad⟩

private theorem prepareNginx_diffBoxes {old new : List (List LocationBlock)} {boxes : List Box}
    (h : (prepareNginx old new).diffBoxes = some boxes) :
    (∀ r, Sendable r → evalServers old r ≠ evalServers new r → ∃ b ∈ boxes, b.mem r) ∧
    (∀ b ∈ boxes, ∀ r, b.mem r → Sendable r ∧ evalServers old r ≠ evalServers new r) := by
  unfold prepareNginx at h
  dsimp only at h
  cases hexp : (onlyIn sendable (diffTree (serversTree 0 old) (serversTree 0 new))).explore Box.univ with
  | none => rw [hexp] at h; cases h
  | some all =>
    rw [hexp] at h
    cases h
    have hcorr := Tree.explore_correct _ Box.univ all hexp
    have hdiff := diffTree_holds (serversTree_computes old) (serversTree_computes new)
    constructor
    · intro r hsend hne
      obtain ⟨p, hp, hpmem⟩ := hcorr.1 r (Box.mem_univ r)
      have ⟨_, hrun⟩ := hcorr.2 p hp r hpmem
      have hp2 : p.2 = true := (onlyIn_holds sendable (hdiff r) p.2 hrun).2 ⟨hsend, hne⟩
      refine ⟨p.1, List.mem_filterMap.2 ⟨p, hp, by simp [hp2]⟩, hpmem⟩
    · intro b hb r hbr
      obtain ⟨p, hp, hfb⟩ := List.mem_filterMap.1 hb
      cases hp2 : p.2 with
      | false => rw [hp2] at hfb; cases hfb
      | true =>
        rw [hp2] at hfb
        cases hfb
        have ⟨_, hrun⟩ := hcorr.2 p hp r hbr
        exact (onlyIn_holds sendable (hdiff r) p.2 hrun).1 hp2

private theorem prepareNginx_t2Boxes {old new : List (List LocationBlock)}
    {boxes : List (Box × SymOutcome)} (h : (prepareNginx old new).t2Boxes.get = some boxes) :
    (∀ r, Sendable r → ∃ p ∈ boxes, p.1.mem r ∧ p.2.denote r = evalServers new r) ∧
    (∀ p ∈ boxes, ∀ r, p.1.mem r → Sendable r ∧ p.2.denote r = evalServers new r) := by
  unfold prepareNginx at h
  dsimp only at h
  cases hexp : ((askCore sendable).bind fun s =>
      if s then (serversTree 0 new).bind fun o => .leaf (some o) else .leaf none).explore Box.univ with
  | none => rw [hexp] at h; cases h
  | some all =>
    rw [hexp] at h
    cases h
    have hcorr := Tree.explore_correct _ Box.univ all hexp
    have hcomp := serversTree_computes new
    have htree : ∀ r, ((askCore sendable).bind fun s =>
        if s then (serversTree 0 new).bind fun o => .leaf (some o) else .leaf none).Holds r
        fun opt => match opt with
          | none => ¬ Sendable r
          | some o => Sendable r ∧ o.denote r = evalServers new r := by
      intro r
      refine (askCore_holds sendable r _ (SymSet.contains_iff _ _).symm).bind ?_
      rintro _ rfl
      refine Tree.Holds.ite (fun hs => ?_) (fun hns => Tree.Holds.leaf fun hmem =>
        hns ((SymSet.contains_iff _ _).2 hmem))
      refine (hcomp r).bind ?_
      intro o ho
      exact Tree.Holds.leaf ⟨(SymSet.contains_iff _ _).1 hs, ho⟩
    constructor
    · intro r hsend
      obtain ⟨p, hp, hpmem⟩ := hcorr.1 r (Box.mem_univ r)
      have ⟨_, hrun⟩ := hcorr.2 p hp r hpmem
      have hres := htree r p.2 hrun
      cases hopt : p.2 with
      | none => rw [hopt] at hres; exact absurd hsend hres
      | some o =>
        rw [hopt] at hres
        exact ⟨(p.1, o), List.mem_filterMap.2 ⟨p, hp, by simp [hopt]⟩, hpmem, hres.2⟩
    · intro q hq r hqr
      obtain ⟨p, hp, hfp⟩ := List.mem_filterMap.1 hq
      cases hopt : p.2 with
      | none => rw [hopt] at hfp; cases hfp
      | some o =>
        rw [hopt] at hfp
        cases hfp
        have ⟨_, hrun⟩ := hcorr.2 p hp r hqr
        have hres := htree r p.2 hrun
        rw [hopt] at hres
        exact hres

theorem checkServersCached_found {old new : List (List LocationBlock)} {s : SymHttpRequest}
    (h : checkServersCached (prepareNginx old new) = .found s) :
    Sendable s.toHttpRequest ∧ evalServers old s.toHttpRequest ≠ evalServers new s.toHttpRequest := by
  unfold checkServersCached at h
  cases hdb : (prepareNginx old new).diffBoxes with
  | none =>
    rw [hdb] at h; dsimp only at h
    exact look_found h (diffTree_holds (serversTree_computes old) (serversTree_computes new) _)
  | some boxes =>
    rw [hdb] at h; dsimp only at h
    split at h
    · cases h
    · next s' hch =>
      cases h
      obtain ⟨b, hb, hmem⟩ := List.exists_of_findSome?_eq_some hch
      exact (prepareNginx_diffBoxes hdb).2 b hb s.toHttpRequest (Box.choose_mem b s hmem)

theorem checkServersCached_absent_iff {old new : List (List LocationBlock)}
    (hs : isSettled (checkServersCached (prepareNginx old new)) = true) :
    checkServersCached (prepareNginx old new) = .absent ↔
      ∀ r : HttpRequest, Sendable r → evalServers old r = evalServers new r := by
  constructor
  · intro h r hsend
    unfold checkServersCached at h
    cases hdb : (prepareNginx old new).diffBoxes with
    | none =>
      rw [hdb] at h; dsimp only at h
      exact Classical.byContradiction
        (look_absent h hsend (diffTree_holds (serversTree_computes old) (serversTree_computes new) r))
    | some boxes =>
      rw [hdb] at h; dsimp only at h
      split at h
      · next hch =>
        refine Classical.byContradiction fun hne => ?_
        obtain ⟨b, hb, hbr⟩ := (prepareNginx_diffBoxes hdb).1 r hsend hne
        exact Box.choose_none b (List.findSome?_eq_none_iff.1 hch b hb) r hbr
      · cases h
  · intro hall
    cases hc : checkServersCached (prepareNginx old new) with
    | absent => rfl
    | unsupported => rw [hc] at hs; cases hs
    | found s =>
      obtain ⟨hv, hne⟩ := checkServersCached_found hc
      exact absurd (hall _ hv) hne

private theorem cached_safety_found {old new : List (List LocationBlock)}
    {o : HttpReqSet × List HttpOutcome} {s : SymHttpRequest}
    (hf : (match (prepareNginx old new).t2Boxes.get with
      | some boxes => searchViolationBoxes boxes o
      | none => look (violationTree (serversTree 0 new) o)) = .found s) :
    Sendable s.toHttpRequest ∧ SymSet.mem o.1 (RequestCore.of s.toHttpRequest) ∧
      o.2.contains (evalServers new s.toHttpRequest) = false := by
  cases ht2 : (prepareNginx old new).t2Boxes.get with
  | none =>
    rw [ht2] at hf
    exact look_found hf (violationTree_holds (serversTree_computes new) o _)
  | some boxes =>
    rw [ht2] at hf
    obtain ⟨p, hp, hpmem, ho, hbad⟩ := searchViolationBoxes_go_found hf
    obtain ⟨hsend, heval⟩ := (prepareNginx_t2Boxes ht2).2 p hp s.toHttpRequest hpmem
    rw [heval] at hbad
    exact ⟨hsend, ho, hbad⟩

private theorem cached_safety_absent {old new : List (List LocationBlock)}
    {o : HttpReqSet × List HttpOutcome}
    (ha : (match (prepareNginx old new).t2Boxes.get with
      | some boxes => searchViolationBoxes boxes o
      | none => look (violationTree (serversTree 0 new) o)) = .absent)
    {r : HttpRequest} (hsend : Sendable r) (ho : SymSet.mem o.1 (RequestCore.of r)) :
    o.2.contains (evalServers new r) = true := by
  cases ht2 : (prepareNginx old new).t2Boxes.get with
  | none =>
    rw [ht2] at ha
    have hno := look_absent ha hsend (violationTree_holds (serversTree_computes new) o r)
    cases hc : o.2.contains (evalServers new r) with
    | true => rfl
    | false => exact absurd ⟨ho, hc⟩ hno
  | some boxes =>
    rw [ht2] at ha
    obtain ⟨p, hp, hpmem, heval⟩ := (prepareNginx_t2Boxes ht2).1 r hsend
    have hno := searchViolationBoxes_go_absent ha p hp r hpmem
    cases hc : o.2.contains (evalServers new r) with
    | true => rfl
    | false =>
      rw [← heval] at hc
      exact absurd ⟨ho, hc⟩ hno

theorem cached_effect_found {old new : List (List LocationBlock)} {delta : HttpReqSet}
    {spec : OutcomeSpec} {s : SymHttpRequest}
    (hf : (searchRegionsCached (prepareNginx old new) delta spec).effect = .found s) :
    Sendable s.toHttpRequest ∧ SymSet.mem delta (RequestCore.of s.toHttpRequest) ∧
      evalServers old s.toHttpRequest ≠ evalServers new s.toHttpRequest := by
  unfold searchRegionsCached at hf
  dsimp only at hf
  cases hdb : (prepareNginx old new).diffBoxes with
  | none =>
    rw [hdb] at hf
    obtain ⟨hv, hin, hne⟩ := look_found hf (change_iff true _)
    exact ⟨hv, (SymSet.contains_iff _ _).1 hin, hne⟩
  | some boxes =>
    rw [hdb] at hf
    obtain ⟨b, hb, hmem, hreg⟩ := searchBoxes_go_found hf
    obtain ⟨hv, hne⟩ := (prepareNginx_diffBoxes hdb).2 b hb s.toHttpRequest hmem
    exact ⟨hv, hreg, hne⟩

theorem cached_effect_absent {old new : List (List LocationBlock)} {delta : HttpReqSet}
    {spec : OutcomeSpec}
    (ha : (searchRegionsCached (prepareNginx old new) delta spec).effect = .absent)
    {r : HttpRequest} (hsend : Sendable r) (hr : SymSet.mem delta (RequestCore.of r)) :
    evalServers old r = evalServers new r := by
  unfold searchRegionsCached at ha
  dsimp only at ha
  cases hdb : (prepareNginx old new).diffBoxes with
  | none =>
    rw [hdb] at ha
    have hno := look_absent ha hsend (change_iff true r)
    exact Classical.byContradiction fun hne => hno ⟨(SymSet.contains_iff _ _).2 hr, hne⟩
  | some boxes =>
    rw [hdb] at ha
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨b, hb, hbr⟩ := (prepareNginx_diffBoxes hdb).1 r hsend hne
    exact searchBoxes_go_absent ha b hb r hbr hr

private theorem cached_regression_found {old new : List (List LocationBlock)} {delta : HttpReqSet}
    {spec : OutcomeSpec} {s : SymHttpRequest}
    (hf : (searchRegionsCached (prepareNginx old new) delta spec).regression = .found s) :
    Sendable s.toHttpRequest ∧ ¬ SymSet.mem delta s.toRequestCore ∧
      evalServers old s.toHttpRequest ≠ evalServers new s.toHttpRequest := by
  unfold searchRegionsCached at hf
  dsimp only at hf
  cases hdb : (prepareNginx old new).diffBoxes with
  | none =>
    rw [hdb] at hf
    obtain ⟨hv, hout, hne⟩ := look_found hf (change_iff false _)
    rw [SymHttpRequest.core_toHttpRequest] at hout
    exact ⟨hv, fun hm => (Bool.eq_false_iff.1 hout) ((SymSet.contains_iff _ _).2 hm), hne⟩
  | some boxes =>
    rw [hdb] at hf
    obtain ⟨b, hb, hmem, hreg⟩ := searchBoxes_go_found hf
    obtain ⟨hv, hne⟩ := (prepareNginx_diffBoxes hdb).2 b hb s.toHttpRequest hmem
    rw [SymSet.mem_compl, SymHttpRequest.core_toHttpRequest] at hreg
    exact ⟨hv, hreg, hne⟩

private theorem cached_regression_absent {old new : List (List LocationBlock)} {delta : HttpReqSet}
    {spec : OutcomeSpec}
    (ha : (searchRegionsCached (prepareNginx old new) delta spec).regression = .absent)
    {r : HttpRequest} (hsend : Sendable r) (hout : ¬ SymSet.mem delta (RequestCore.of r)) :
    evalServers old r = evalServers new r := by
  unfold searchRegionsCached at ha
  dsimp only at ha
  cases hdb : (prepareNginx old new).diffBoxes with
  | none =>
    rw [hdb] at ha
    have hno := look_absent ha hsend (change_iff false r)
    refine Classical.byContradiction fun hne => hno ⟨Bool.eq_false_iff.2 fun hc => ?_, hne⟩
    exact hout ((SymSet.contains_iff _ _).1 hc)
  | some boxes =>
    rw [hdb] at ha
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨b, hb, hbr⟩ := (prepareNginx_diffBoxes hdb).1 r hsend hne
    exact searchBoxes_go_absent ha b hb r hbr ((SymSet.mem_compl _ _).2 hout)

private theorem cached_safety_mem {old new : List (List LocationBlock)} {delta : HttpReqSet}
    {spec : OutcomeSpec} :
    (searchRegionsCached (prepareNginx old new) delta spec).safety =
      spec.map fun o => match (prepareNginx old new).t2Boxes.get with
        | some boxes => searchViolationBoxes boxes o
        | none => look (violationTree (serversTree 0 new) o) := by
  unfold searchRegionsCached
  cases (prepareNginx old new).diffBoxes <;>
    cases (prepareNginx old new).t2Boxes.get <;> rfl

theorem checkRegionsCached_certified {old new : List (List LocationBlock)} {delta : HttpReqSet}
    {spec : OutcomeSpec} (h : checkRegionsCached old new delta spec = .certified) :
    CertifiedEvolution (regionContract old new delta spec) := by
  unfold checkRegionsCached Findings.verdict at h
  split at h
  · next hsup =>
    unfold Findings.supported at hsup
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hsup
    split at h
    · cases h
    · next hsafe =>
      split at h
      · cases h
      · next wit heff =>
        split at h
        · cases h
        · next hreg =>
          obtain ⟨hwit, hin, hne⟩ := cached_effect_found (foundIn_some heff)
          refine ⟨fun r hv o ho hr => ?_, ⟨wit.toHttpRequest, hwit, hin, hne⟩, fun r hv hout => ?_⟩
          · have hmem : (match (prepareNginx old new).t2Boxes.get with
                | some boxes => searchViolationBoxes boxes o
                | none => look (violationTree (serversTree 0 new) o)) ∈
                (searchRegionsCached (prepareNginx old new) delta spec).safety := by
              rw [cached_safety_mem]; exact List.mem_map.2 ⟨o, ho, rfl⟩
            have habs := absent_of_settled (hsup.1 _ hmem) (List.findSome?_eq_none_iff.1 hsafe _ hmem)
            exact cached_safety_absent habs hv hr
          · exact cached_regression_absent (absent_of_settled hsup.2.2 hreg) hv hout
  · cases h

theorem checkRegionsCached_safetyViolation {old new : List (List LocationBlock)}
    {delta : HttpReqSet} {spec : OutcomeSpec} {s : SymHttpRequest}
    (h : checkRegionsCached old new delta spec = .safetyViolation s) :
    Sendable s.toHttpRequest ∧ ∃ o ∈ spec, SymSet.mem o.1 s.toRequestCore ∧
      o.2.contains (evalServers new s.toHttpRequest) = false := by
  unfold checkRegionsCached Findings.verdict at h
  split at h
  · split at h
    · next s0 hs =>
      cases h
      obtain ⟨x, hx, hfound⟩ := List.exists_of_findSome?_eq_some hs
      rw [cached_safety_mem] at hx
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hv, hro, hbad⟩ := cached_safety_found (foundIn_some hfound)
      rw [SymHttpRequest.core_toHttpRequest] at hro
      exact ⟨hv, o, ho, hro, hbad⟩
    · split at h
      · cases h
      · split at h <;> cases h
  · cases h

theorem checkRegionsCached_ineffective {old new : List (List LocationBlock)} {delta : HttpReqSet}
    {spec : OutcomeSpec} (h : checkRegionsCached old new delta spec = .ineffective)
    (r : HttpRequest) (hv : Sendable r) (hr : SymSet.mem delta (RequestCore.of r)) :
    evalServers old r = evalServers new r := by
  unfold checkRegionsCached Findings.verdict at h
  split at h
  · next hsup =>
    unfold Findings.supported at hsup
    rw [Bool.and_eq_true, Bool.and_eq_true] at hsup
    split at h
    · cases h
    · split at h
      · next heff => exact cached_effect_absent (absent_of_settled hsup.2.1 heff) hv hr
      · split at h <;> cases h
  · cases h

theorem checkRegionsCached_regression {old new : List (List LocationBlock)} {delta : HttpReqSet}
    {spec : OutcomeSpec} {s : SymHttpRequest}
    (h : checkRegionsCached old new delta spec = .regression s) :
    Sendable s.toHttpRequest ∧ ¬ SymSet.mem delta s.toRequestCore ∧
      evalServers old s.toHttpRequest ≠ evalServers new s.toHttpRequest := by
  unfold checkRegionsCached Findings.verdict at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · next s0 hs => cases h; exact cached_regression_found (foundIn_some hs)
        · cases h
  · cases h

theorem checkRegionsCached_unsupported {old new : List (List LocationBlock)} {delta : HttpReqSet}
    {spec : OutcomeSpec} (h : checkRegionsCached old new delta spec = .unsupported) :
    regionsCachedSupported old new delta spec = false := by
  unfold checkRegionsCached Findings.verdict at h
  unfold regionsCachedSupported
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  · next hn => exact Bool.eq_false_iff.2 hn

theorem checkRegionsCached_certified_iff {old new : List (List LocationBlock)} {delta : HttpReqSet}
    {spec : OutcomeSpec} (hs : regionsCachedSupported old new delta spec = true) :
    checkRegionsCached old new delta spec = .certified ↔
      CertifiedEvolution (regionContract old new delta spec) := by
  constructor
  · exact checkRegionsCached_certified
  · rintro ⟨hsafe, ⟨wit, hwit, hin, hne⟩, hreg⟩
    cases hc : checkRegionsCached old new delta spec with
    | certified => rfl
    | unsupported => rw [checkRegionsCached_unsupported hc] at hs; cases hs
    | safetyViolation s =>
      obtain ⟨hv, o, ho, hr, hbad⟩ := checkRegionsCached_safetyViolation hc
      have hok : o.2.contains (evalServers new s.toHttpRequest) = true :=
        hsafe s.toHttpRequest hv o ho (by rw [SymHttpRequest.core_toHttpRequest]; exact hr)
      rw [hbad] at hok; cases hok
    | ineffective => exact absurd (checkRegionsCached_ineffective hc wit hwit hin) hne
    | regression s =>
      obtain ⟨hv, hout, hd⟩ := checkRegionsCached_regression hc
      refine absurd (hreg s.toHttpRequest hv fun hm => hout ?_) hd
      have hm' : SymSet.mem delta (RequestCore.of s.toHttpRequest) := hm
      rw [SymHttpRequest.core_toHttpRequest] at hm'
      exact hm'

end CachedProofs

theorem checkServers_found {servers1 servers2 : List (List LocationBlock)} {s : SymHttpRequest}
    (h : checkServers servers1 servers2 = .found s) :
    evalServers servers1 s.toHttpRequest ≠ evalServers servers2 s.toHttpRequest :=
  (look_found h (diffTree_holds (serversTree_computes servers1) (serversTree_computes servers2) _)).2

/-- The whole check as one Boolean, for the generated files that evaluate it in the kernel. -/
def certifiesNginx (servers1 servers2 : List (List LocationBlock)) (delta : HttpReqSet)
    (spec : OutcomeSpec) : Bool :=
  match checkRegions servers1 servers2 delta spec with
  | .certified => true
  | _ => false

theorem certifiesNginx_sound {servers1 servers2 : List (List LocationBlock)} {delta : HttpReqSet}
    {spec : OutcomeSpec} (h : certifiesNginx servers1 servers2 delta spec = true) :
    CertifiedEvolution (regionContract servers1 servers2 delta spec) := by
  unfold certifiesNginx at h
  split at h
  · next hc => exact checkRegions_certified hc
  · cases h

/-- The outcomes differ by more than context ids and redirects, and neither is `unmodeled`. -/
def visiblyDiffer : SymOutcome → SymOutcome → Tree Bool
  | .unmodeled .., _ | _, .unmodeled .. => .leaf false
  | .proxyPass u _ _, .proxyPass u' _ _ => .leaf (u != u')
  | .status c _ _, .status c' _ _ => .leaf (c != c')
  | .file p _ _, .file p' _ _ => (sameValue p p').bind fun same => .leaf (!same)
  | _, _ => .leaf true

/-- A request of `region` whose two outcomes visibly differ. -/
def lookVisible (servers1 servers2 : List (List LocationBlock)) (region : HttpReqSet) : Tree.Search :=
  look (onlyIn region ((serversTree 0 servers1).bind fun o1 =>
    (serversTree 0 servers2).bind fun o2 => visiblyDiffer o1 o2))

/-! ## 2. Decoding -/

abbrev Decode := Except String

/-- Bound on the nesting of regions and regular expressions, which makes their decoders total. -/
def maxNesting : Nat := 100000

/-- An unknown key is an error: ignoring a misspelled obligation would weaken the verdict. -/
def checkKeys (what : String) (allowed : List String) (j : Json) : Decode Unit :=
  match j with
  | .obj entries =>
    match entries.toList.find? fun e => !allowed.contains e.1 with
    | some e => throw s!"unknown key `{e.1}` in {what}"
    | none => pure ()
  | _ => throw s!"{what} must be an object"

def required (j : Json) (key : String) (decode : Json → Decode α) : Decode α :=
  match j.getObjVal? key with
  | .ok v => (decode v).mapError fun e => s!"{key}: {e}"
  | .error _ => throw s!"missing key `{key}`"

def optional (j : Json) (key : String) (decode : Json → Decode α) (default : α) : Decode α :=
  match j.getObjVal? key with
  | .ok v => (decode v).mapError fun e => s!"{key}: {e}"
  | .error _ => pure default

def nat (j : Json) : Decode Nat := j.getNat?
def str (j : Json) : Decode String := j.getStr?
def bool (j : Json) : Decode Bool := j.getBool?

def listOf (decode : Json → Decode α) (j : Json) : Decode (List α) := do
  (← j.getArr?).toList.mapM decode

def nullable (decode : Json → Decode α) : Json → Decode (Option α)
  | .null => pure none
  | j => some <$> decode j

def natPair (j : Json) : Decode (Nat × Nat) := do
  match (← j.getArr?).toList with
  | [lo, hi] => pure (← nat lo, ← nat hi)
  | _ => throw "expected a pair of numbers"

/-- `[tag, arg, ...]` -/
def tagged (j : Json) : Decode (String × List Json) := do
  match (← j.getArr?).toList with
  | tag :: args => pure (← str tag, args)
  | [] => throw "expected a non-empty array"

/-! ### Firewall -/

open DiffProve.Network (Action ConnState Field RecentOp Match Target Update Chains Packet)
open DiffProve.FirewallSym (PacketSet SafetySpec)
open DiffProve.FirewallStatefulSym (RecentKeyMap)

def interval (j : Json) : Decode Network.Interval := do
  let (lo, hi) ← natPair j
  pure ⟨lo, hi⟩

def action (j : Json) : Decode Action := do
  match ← str j with
  | "accept" => pure .accept
  | "drop" => pure .drop
  | "reject" => pure .reject
  | other => throw s!"unknown action `{other}`"

def actionName : Action → String
  | .accept => "accept"
  | .drop => "drop"
  | .reject => "reject"

def connStateNames : List (String × ConnState) :=
  [("new", .new), ("established", .established), ("related", .related), ("invalid", .invalid),
   ("untracked", .untracked)]

def connState (j : Json) : Decode ConnState := do
  let name ← str j
  match connStateNames.lookup name with
  | some s => pure s
  | none => throw s!"unknown connection state `{name}`"

def connStateName (s : ConnState) : String :=
  ((connStateNames.find? fun e => e.2 == s).map (·.1)).getD ""

def fieldNames : List (String × Field) := [
  ("length", .length), ("ttl", .ttl), ("tos", .tos), ("pktType", .pktType),
  ("srcType", .srcType), ("dstType", .dstType), ("srcTypeIn", .srcTypeIn), ("dstTypeIn", .dstTypeIn),
  ("srcTypeOut", .srcTypeOut), ("dstTypeOut", .dstTypeOut),
  ("socket", .socket), ("uid", .uid), ("gid", .gid),
  ("ctReply", .ctReply), ("ctStatus", .ctStatus), ("ctProto", .ctProto),
  ("ctOrigSrc", .ctOrigSrc), ("ctOrigDst", .ctOrigDst),
  ("ctOrigSrcPort", .ctOrigSrcPort), ("ctOrigDstPort", .ctOrigDstPort),
  ("ctReplSrc", .ctReplSrc), ("ctReplDst", .ctReplDst),
  ("ctReplSrcPort", .ctReplSrcPort), ("ctReplDstPort", .ctReplDstPort), ("ctExpire", .ctExpire)]

/-- The name of a bounded attribute, or `connsFrom n` and `connsTo n` for a prefix length `n`. -/
def field (j : Json) : Decode Field := do
  let name ← str j
  match fieldNames.lookup name with
  | some f => pure f
  | none =>
    match (name.splitOn " ").map fun w => (w, w.toNat?) with
    | [("connsFrom", _), (_, some n)] => pure (.connsFrom n)
    | [("connsTo", _), (_, some n)] => pure (.connsTo n)
    | _ => throw s!"unknown attribute `{name}`"

def fieldName : Field → String
  | .connsFrom n => s!"connsFrom {n}"
  | .connsTo n => s!"connsTo {n}"
  | f => ((fieldNames.find? fun e => e.2 == f).map (·.1)).getD ""

def recentOp (j : Json) : Decode RecentOp := do
  match ← str j with
  | "check" => pure .check
  | "set" => pure .set
  | "update" => pure .update
  | "remove" => pure .remove
  | other => throw s!"unknown `recent` operation `{other}`"

/-- `[kind, argument, ...]`, with the kinds and arguments of `CONDITION_KINDS` in the frontend. -/
def matchTest (j : Json) : Decode Match := do
  match ← tagged j with
  | ("src", [lo, hi]) => pure (.srcRange ⟨← nat lo, ← nat hi⟩)
  | ("dst", [lo, hi]) => pure (.dstRange ⟨← nat lo, ← nat hi⟩)
  | ("proto", [n]) => .proto <$> nat n
  | ("sport", [rs]) => .srcPorts <$> listOf interval rs
  | ("dport", [rs]) => .dstPorts <$> listOf interval rs
  | ("ports", [rs]) => .eitherPorts <$> listOf interval rs
  | ("in_iface", [name, wildcard]) => pure (.inIface (← str name).toList (← bool wildcard))
  | ("out_iface", [name, wildcard]) => pure (.outIface (← str name).toList (← bool wildcard))
  | ("state", [ss]) => .states <$> listOf connState ss
  | ("state_or_nat", [ss, bits]) => pure (.statesOrStatus (← listOf connState ss) (← nat bits))
  | ("tcp_flags", [mask, comp]) => pure (.tcpFlags (← nat mask) (← nat comp))
  | ("icmp", [type, code]) => pure (.icmp (← nat type) (← nullable nat code))
  | ("has_src_mac", []) => pure .hasSrcMac
  | ("src_mac", [a]) => .srcMac <$> nat a
  | ("attr_in", [f, rs]) => pure (.attrIn (← field f) (← listOf interval rs))
  | ("attr_bits", [f, mask, value]) => pure (.attrBits (← field f) (← nat mask) (← nat value))
  | ("attr_any_bit", [f, mask]) => pure (.attrAnyBit (← field f) (← nat mask))
  | ("mark", [mask, value]) => pure (.mark (← nat mask) (← nat value))
  | ("connmark", [mask, value]) => pure (.connmark (← nat mask) (← nat value))
  | ("limit", [bucket]) => .limit <$> nat bucket
  | ("recent", [op, list, dst, mask, window, count, ttl]) =>
    pure (.recent (← recentOp op) (← nat list) (← bool dst) (← nat mask) (← nullable nat window)
      (← nat count) (← bool ttl))
  | ("in_set", [n, dims]) => pure (.inSet (← nat n) (← listOf bool dims))
  | ("opaque", [i]) => .opaque <$> nat i
  | ("opaque_at", [i, source]) => pure (.opaqueAt (← nat i) (← nat source))
  | ("opaque_each", [i]) => .opaqueEach <$> nat i
  | (kind, _) => throw s!"unknown match `{kind}`, or wrong number of arguments"

def condition (j : Json) : Decode Network.Cond := do
  checkKeys "a condition" ["negated", "test"] j
  pure { negated := ← optional j "negated" bool false, test := ← required j "test" matchTest }

def update (j : Json) : Decode Update := do
  match ← tagged j with
  | ("mark", [keep, value]) => pure (.mark (← nat keep) (← nat value))
  | ("connmark", [keep, value]) => pure (.connmark (← nat keep) (← nat value))
  | ("save_mark", [keep, mask]) => pure (.saveMark (← nat keep) (← nat mask))
  | ("restore_mark", [keep, mask]) => pure (.restoreMark (← nat keep) (← nat mask))
  | ("bump", [source, change]) => pure (.bump (← nat source) (← nat change))
  | ("set_member", [n, dims, add]) => pure (.setMember (← nat n) (← listOf bool dims) (← bool add))
  | (name, _) => throw s!"unknown update `{name}`, or wrong number of arguments"

def target (j : Json) : Decode Target := do
  match ← tagged j with
  | ("accept", []) => pure .accept
  | ("drop", []) => pure .drop
  | ("reject", []) => pure .reject
  | ("continue", []) => pure .continue
  | ("return", []) => pure .return
  | ("jump", [chain]) => .jump <$> str chain
  | ("goto", [chain]) => .goto <$> str chain
  | ("update", [effect]) => .update <$> update effect
  | (name, _) => throw s!"unknown target `{name}`, or wrong number of arguments"

def rule (j : Json) : Decode Network.Rule := do
  checkKeys "a rule" ["conds", "target"] j
  pure { conds := ← required j "conds" (listOf condition), target := ← required j "target" target }

/-- A ruleset: the policy of its built-in chain, the depth of nested calls, and its chains. -/
abbrev Ruleset := Intent.Version

def ruleset (j : Json) : Decode Ruleset := do
  checkKeys "a ruleset" ["policy", "depth", "chains"] j
  let chain (c : Json) : Decode (String × List Network.Rule) := do
    checkKeys "a chain" ["name", "rules"] c
    pure (← required c "name" str, ← required c "rules" (listOf rule))
  let chains ← required j "chains" (listOf chain)
  let names := chains.map (·.1)
  if names.eraseDups.length != names.length then throw "two chains have the same name"
  pure { policy := ← required j "policy" action, depth := ← required j "depth" nat, chains }

/-- A region: `["all"]`, `["none"]`, `["not", r]`, `["and", r, ...]`, `["or", r, ...]`, or a leaf. -/
def region [SymSet σ α] (leaf : Json → Decode σ) : Nat → Json → Decode σ
  | 0, _ => throw "region nested too deep"
  | fuel + 1, j => do
    match ← tagged j with
    | ("all", []) => pure SymSet.univ
    | ("none", []) => pure SymSet.empty
    | ("not", [r]) => SymSet.compl <$> region leaf fuel r
    | ("and", rs) => return (← rs.mapM (region leaf fuel)).foldl SymSet.inter SymSet.univ
    | ("or", rs) => return (← rs.mapM (region leaf fuel)).foldl SymSet.union SymSet.empty
    | _ => leaf j

/-- The leaves of a region of packets are the matches of `isStatelessMatch`. -/
def packetRegion (j : Json) : Decode PacketSet :=
  region (fun leaf => do
    let m ← matchTest leaf
    if FirewallSym.isStatelessMatch m then pure (FirewallSym.compileMatch m)
    else throw "a region can only test header fields and uninterpreted tests") maxNesting j

def obligation (region : Json → Decode σ) (allowed : Json → Decode β) (j : Json) :
    Decode (σ × List β) := do
  checkKeys "a safety obligation" ["region", "allowed"] j
  pure (← required j "region" region, ← required j "allowed" (listOf allowed))

/-! ### Firewall intents

The intent of `docs/firewall-intent.md`, with the keys of its YAML file. The values are resolved to
numbers: a CIDR block or a list of them is a list of `[lo, hi]` address ranges, a port or a list of
ports a list of ranges, a protocol its number, an ICMP type `[type, code or null]`, the TCP flags
`[mask, set]`, a MAC address its number or `null` for none, `delta.limit` the number of its bucket in
the rulesets. -/

def intentFieldKeys : List String := ["source_cidr", "destination_cidr", "proto", "dst_port",
  "src_port", "in_interface", "out_interface", "state", "icmp_type", "tcp_flags", "source_mac"]

def intentField (key : String) (v : Json) : Decode Intent.Field :=
  match key with
  | "source_cidr" => .sourceCidr <$> listOf interval v
  | "destination_cidr" => .destinationCidr <$> listOf interval v
  | "proto" => .proto <$> nat v
  | "dst_port" => .dstPort <$> listOf interval v
  | "src_port" => .srcPort <$> listOf interval v
  | "in_interface" => .inInterface <$> str v
  | "out_interface" => .outInterface <$> str v
  | "state" => .state <$> listOf connState v
  | "icmp_type" => do
    match (← v.getArr?).toList with
    | [t, c] => pure (.icmpType (← nat t) (← nullable nat c))
    | _ => throw "expected [type, code or null]"
  | "tcp_flags" => do
    let (mask, comp) ← natPair v
    pure (.tcpFlags mask comp)
  | "source_mac" => .sourceMac <$> nullable nat v
  | other => throw s!"unknown field `{other}`"

/-- The fields of a change or of an exception, in the order of `intentFieldKeys`. -/
def intentFields (j : Json) : Decode (List Intent.Field) :=
  (intentFieldKeys.filter fun k => (j.getObjVal? k).toOption.isSome).mapM fun k =>
    required j k (intentField k)

def intentChange (j : Json) : Decode Intent.FwChange := do
  checkKeys "a change" (intentFieldKeys ++ ["from", "to", "except", "partial"]) j
  let exception (e : Json) : Decode (List Intent.Field) := do
    checkKeys "an exception" intentFieldKeys e
    intentFields e
  pure { fields := ← intentFields j, excepts := ← optional j "except" (listOf exception) []
         before := ← required j "from" (listOf action), after := ← required j "to" (listOf action)
         isPartial := ← optional j "partial" bool false }

def intentInvariant (j : Json) : Decode Intent.FwInvariant := do
  checkKeys "a security invariant" ["dst_port", "proto", "must_be", "except_source_cidr"] j
  pure { dstPort := ← required j "dst_port" nat, proto := ← required j "proto" nat
         mustBe := ← required j "must_be" action
         except := ← optional j "except_source_cidr" (nullable interval) none }

/-- A `delta`. With `preserve_earlier_rules`, the change must be in one chain, with the same policy,
    as for the proof engine; `delta.limit` is then not used. `limit` is the number of the bucket. -/
def intentDelta (old new : Ruleset) (j : Json) : Decode Intent.FwDelta := do
  checkKeys "a delta" ["source_cidr", "dst_port", "proto", "expected_action", "witness_ip",
    "preserve_earlier_rules", "limit", "over_limit_action"] j
  let preserve ← optional j "preserve_earlier_rules" bool false
  let limit ← optional j "limit" (nullable nat) none
  let limited : Intent.FwReference ← match limit with
    | some bucket => pure (.limit bucket (← required j "over_limit_action" action))
    | none => pure .none
  -- Without a change, `preserve_earlier_rules` says nothing
  let reference : Intent.FwReference ← if !preserve then pure limited else
      match Intent.changedChains old new with
      | [] => pure limited
      | [chain] =>
        if old.policy = new.policy then pure (.preserve chain)
        else throw "`preserve_earlier_rules` needs the same policy in both versions"
      | _ => throw "`preserve_earlier_rules` needs a change in a single chain"
  pure { source := ← required j "source_cidr" interval, dstPort := ← required j "dst_port" nat
         proto := ← required j "proto" nat, expected := ← required j "expected_action" action
         witnessIp := ← optional j "witness_ip" (nullable nat) none, reference }

/-- `state_changes: allowed`: the persistent state may change in the delta or in the regions of the
    changes. -/
def stateChangesKey (j : Json) : Decode Bool := do
  match ← str j with
  | "allowed" => pure true
  | "kept" => pure false
  | other => throw s!"`state_changes` is `allowed` or `kept`, not `{other}`"

/-- An intent, and whether it allows changes of the persistent state. -/
def firewallIntent (main : String) (old new : Ruleset) (j : Json) : Decode (Intent.FwIntent × Bool) := do
  checkKeys "a firewall intent" ["chain", "delta", "changes", "security_invariants", "state_changes"] j
  let chain ← optional j "chain" str main
  if chain != main then throw s!"the intent is about the chain `{chain}`, the request about `{main}`"
  let invariants ← optional j "security_invariants" (listOf intentInvariant) []
  let allowed ← optional j "state_changes" stateChangesKey false
  match (j.getObjVal? "delta").toOption, (j.getObjVal? "changes").toOption with
  | some _, none => pure (.delta (← required j "delta" (intentDelta old new)) invariants, allowed)
  | none, some _ => pure (.changes (← required j "changes" (listOf intentChange)) invariants, allowed)
  | _, _ => throw "an intent has either `delta` or `changes`"

/-! ### Nginx -/

def regex : Nat → Json → Decode Regex
  | 0, _ => throw "regular expression nested too deep"
  | fuel + 1, j => do
    match ← tagged j with
    | ("empty", []) => pure .empty
    | ("lit", [text]) => .lit <$> str text
    | ("cls", [negated, ranges]) => pure (.cls (← bool negated) (← listOf natPair ranges))
    | ("bol", []) => pure .bol
    | ("eol", []) => pure .eol
    | ("seq", [a, b]) => pure (.seq (← regex fuel a) (← regex fuel b))
    | ("alt", [a, b]) => pure (.alt (← regex fuel a) (← regex fuel b))
    | ("rep", [r, min, max, greedy]) =>
      pure (.rep (← regex fuel r) (← nat min) (← nullable nat max) (← bool greedy))
    | ("group", [index, r]) => pure (.group (← nat index) (← regex fuel r))
    | (name, _) => throw s!"unknown regular expression `{name}`, or wrong number of arguments"

def template (j : Json) : Decode Template :=
  listOf (fun part => do
    match ← tagged part with
    | ("lit", [text]) => .lit <$> str text
    | ("capture", [index]) => .capture <$> nat index
    | ("uri", []) => pure .uri
    | ("requestUri", []) => pure .requestUri
    | ("method", []) => pure .method
    | ("var", [name]) => .var <$> str name
    | (name, _) => throw s!"unknown template part `{name}`, or wrong number of arguments") j

def httpCond (j : Json) : Decode Http.Cond := do
  match ← tagged j with
  | ("truthy", [v]) => .truthy <$> template v
  | ("equal", [v, e]) => pure (.equal (← template v) (← template e))
  | ("search", [v, r, nocase]) => pure (.search (← template v) (← regex maxNesting r) (← bool nocase))
  | ("file", [p]) => .file <$> template p
  | ("dir", [p]) => .dir <$> template p
  | ("entry", [p]) => .entry <$> template p
  | (name, _) => throw s!"unknown `if` condition `{name}`, or wrong number of arguments"

def rewriteFlag (j : Json) : Decode RewriteFlag := do
  match ← tagged j with
  | ("next", []) => pure .next
  | ("last", []) => pure .last
  | ("stop", []) => pure .stop
  | ("redirect", [code, ctx]) => pure (.redirect (← nat code) (← nat ctx))
  | (name, _) => throw s!"unknown rewrite flag `{name}`, or wrong number of arguments"

def instr (j : Json) : Decode Instr := do
  match ← tagged j with
  | ("set", [name, value]) => pure (.set (← str name) (← template value))
  | ("ret", [code, ctx, plain]) => pure (.ret (← nat code) (← nat ctx) (← bool plain))
  | ("branch", [negated, cond, size]) => pure (.branch (← bool negated) (← httpCond cond) (← nat size))
  | ("rewrite", [r, replacement, flag]) =>
    pure (.rewrite (← regex maxNesting r) (← template replacement) (← rewriteFlag flag))
  | (name, _) => throw s!"unknown directive `{name}`, or wrong number of arguments"

def accessRule (j : Json) : Decode AccessRule := do
  match (← j.getArr?).toList with
  | [allow, range] => pure { allow := ← bool allow, range := ← nullable natPair range }
  | _ => throw "an access rule is a pair: allow, range or null"

def limitExcept (j : Json) : Decode LimitExcept := do
  match (← j.getArr?).toList with
  | [methods, rules, auth] => pure ⟨← listOf str methods, ← listOf accessRule rules, ← bool auth⟩
  | _ => throw "expected methods, access rules, authentication"

def fallback (j : Json) : Decode Fallback := do
  match ← tagged j with
  | ("code", [code]) => .code <$> nat code
  | ("uri", [value]) => .uri <$> template value
  | ("named", [name]) => .named <$> str name
  | (name, _) => throw s!"unknown fallback `{name}`, or wrong number of arguments"

def tryFiles (j : Json) : Decode TryFiles := do
  let candidate (c : Json) : Decode (Template × Bool) := do
    match (← c.getArr?).toList with
    | [t, isDir] => pure (← template t, ← bool isDir)
    | _ => throw "expected a template and whether it is a directory"
  match (← j.getArr?).toList with
  | [candidates, last] => pure ⟨← listOf candidate candidates, ← fallback last⟩
  | _ => throw "expected candidates and a fallback"

def errorTarget (j : Json) : Decode ErrorTarget := do
  match ← tagged j with
  | ("uri", [value]) => .uri <$> str value
  | ("named", [name]) => .named <$> str name
  | ("redirect", [code, ctx]) => pure (.redirect (← nat code) (← nat ctx))
  | (name, _) => throw s!"unknown `error_page` target `{name}`, or wrong number of arguments"

def errorPage (j : Json) : Decode ErrorPage := do
  match (← j.getArr?).toList with
  | [codes, page] => pure ⟨← listOf nat codes, ← errorTarget page⟩
  | _ => throw "expected codes and a target"

def matchKind (j : Json) : Decode MatchKind := do
  match ← tagged j with
  | ("plain", []) => pure .plain
  | ("exact", []) => pure .exact
  | ("noRegex", []) => pure .noRegex
  | ("named", []) => pure .named
  | ("regex", [i]) => .regex <$> nat i
  | ("pattern", [r, nocase]) => pure (.pattern (← regex maxNesting r) (← bool nocase))
  | (name, _) => throw s!"unknown location kind `{name}`, or wrong number of arguments"

def root (j : Json) : Decode Root := do
  match (← j.getArr?).toList with
  | [dir, strip] => pure ⟨← str dir, ← nat strip⟩
  | _ => throw "expected a directory and a number of characters"

/-- Every key but `path` and `kind` is optional, with the default value of `LocationBlock`. -/
def location (j : Json) : Decode LocationBlock := do
  checkKeys "a location" ["path", "kind", "max_body_bytes", "require_auth", "upstream", "return_status",
    "opaque", "ctx", "internal", "rules", "satisfy_any", "limit_except", "program", "try_files", "root",
    "index", "error_pages", "hop_ctx"] j
  let base : LocationBlock := { pathPrefix := ← required j "path" str }
  pure { base with
    kind         := ← required j "kind" matchKind
    maxBodyBytes := ← optional j "max_body_bytes" (nullable nat) base.maxBodyBytes
    requireAuth  := ← optional j "require_auth" bool base.requireAuth
    upstream     := ← optional j "upstream" (nullable str) base.upstream
    returnStatus := ← optional j "return_status" (nullable nat) base.returnStatus
    isOpaque     := ← optional j "opaque" bool base.isOpaque
    ctx          := ← optional j "ctx" nat base.ctx
    isInternal   := ← optional j "internal" bool base.isInternal
    rules        := ← optional j "rules" (listOf accessRule) base.rules
    satisfyAny   := ← optional j "satisfy_any" bool base.satisfyAny
    limitExcept  := ← optional j "limit_except" (nullable limitExcept) base.limitExcept
    program      := ← optional j "program" (listOf instr) base.program
    tryFiles     := ← optional j "try_files" (nullable tryFiles) base.tryFiles
    root         := ← optional j "root" (nullable root) base.root
    index        := ← optional j "index" (listOf str) base.index
    errorPages   := ← optional j "error_pages" (listOf errorPage) base.errorPages
    hopCtx       := ← optional j "hop_ctx" nat base.hopCtx }

/-- A test of the path, of the fields of the request or of the index of the server. A method is given by
    its name, whatever it is. -/
def requestRegion (j : Json) : Decode HttpReqSet :=
  region (fun leaf => do
    match ← tagged leaf with
    | ("path", [path]) => pure (HttpReqSet.ofPath (DFA.exactPath (← str path)))
    | ("path_prefix", [path]) => pure (HttpReqSet.ofPath (DFA.prefixPath (← str path)))
    | ("method", [names]) => pure (HttpReqSet.ofMethod (.fin (namedMethods (← listOf str names))))
    | ("has_auth", [b]) => pure (HttpReqSet.ofHasAuth (EnumSet.ofList [← bool b]))
    | ("has_content_length", [b]) => pure (HttpReqSet.ofHasCL (EnumSet.ofList [← bool b]))
    | ("body_size", [lo, hi]) =>
      let lo ← nat lo
      let sizes := match ← nullable nat hi with
        | none => NatSet.atLeast lo
        | some hi => NatSet.range lo hi
      pure (HttpReqSet.ofBodySize sizes)
    | ("client_address", [lo, hi]) => pure (HttpReqSet.ofAddr (NatSet.range (← nat lo) (← nat hi)))
    | ("server", [index]) => pure (HttpReqSet.ofServer (NatSet.singleton (← nat index)))
    | (name, _) => throw s!"unknown region `{name}`, or wrong number of arguments") maxNesting j

/-- `["proxy_pass", upstream, ctx]` or `["status", code, ctx]`, reached without internal redirect. -/
def outcome (j : Json) : Decode HttpOutcome := do
  match ← tagged j with
  | ("proxy_pass", [upstream, ctx]) => pure (.proxyPass (← str upstream) (← nat ctx))
  | ("status", [code, ctx]) => pure (.status (← nat code) (← nat ctx))
  | (name, _) => throw s!"unknown outcome `{name}`, or wrong number of arguments"

/-! ### Nginx intents

The intent of `docs/nginx-intent.md`, with the keys of its YAML file and the values resolved: a
server is its index, a path holds one character per byte, a size is a number of bytes, a CIDR
block an address range, and the location of a `delta` or of an invariant gives its context id
(`context`) and body limit (`max_body_bytes`). An outcome is `{"proxy": u}`, `{"status": n}` or
`{"file": dir}` (`""` for any file), with `redirected` and `context` when they are given. The texts
of `directives` come with the tables of context ids that leave them out (`old_contexts`,
`new_contexts`). -/

def ngAnswer (j : Json) : Decode Intent.NgAnswer := do
  checkKeys "an outcome" ["proxy", "status", "file", "redirected", "context"] j
  let get (k : String) := (j.getObjVal? k).toOption
  let kind : Intent.NgKind ← match get "proxy", get "status", get "file" with
    | some u, none, none => Intent.NgKind.proxy <$> str u
    | none, some c, none => Intent.NgKind.status <$> nat c
    | none, none, some d => Intent.NgKind.file <$> str d
    | _, _, _ => throw "an outcome has one of `proxy`, `status` and `file`"
  pure { kind, redirected := ← optional j "redirected" (nullable bool) none
         ctx := ← optional j "context" (nullable nat) none }

def ngHeaderKeys : List String :=
  ["server", "path", "path_prefix", "method", "authenticated", "body_larger_than", "body_up_to", "client"]

def ngHeader (j : Json) : Decode Intent.NgHeader := do
  let exact ← optional j "path" (listOf str) []
  let prefixes ← optional j "path_prefix" (listOf str) []
  pure { servers := ← optional j "server" (nullable (listOf nat)) none
         paths := exact.map (false, ·) ++ prefixes.map (true, ·)
         methods := ← optional j "method" (nullable (listOf str)) none
         authenticated := ← optional j "authenticated" (nullable bool) none
         largerThan := ← optional j "body_larger_than" (nullable nat) none
         upTo := ← optional j "body_up_to" (nullable nat) none
         clients := ← optional j "client" (nullable (listOf interval)) none }

def ngChange (j : Json) : Decode Intent.NgChange := do
  checkKeys "a change" (ngHeaderKeys ++ ["from", "to", "except", "partial", "directives"]) j
  let exception (e : Json) : Decode Intent.NgHeader := do
    checkKeys "an exception" ngHeaderKeys e
    ngHeader e
  let claim : Intent.NgClaim ← match (j.getObjVal? "directives").toOption with
    | some d => do
      checkKeys "`directives`" ["removed", "added", "old_contexts", "new_contexts"] d
      let _ ← optional d "removed" (listOf str) []
      let _ ← optional d "added" (listOf str) []
      pure (.directives (← required d "old_contexts" (listOf natPair))
        (← required d "new_contexts" (listOf natPair)))
    | none => pure (.outcomes (← required j "from" (listOf ngAnswer)) (← required j "to" (listOf ngAnswer)))
  pure { header := ← ngHeader j, excepts := ← optional j "except" (listOf exception) [], claim
         isPartial := ← optional j "partial" bool false }

def ngInvariant (j : Json) : Decode Intent.NgInvariant := do
  checkKeys "a security invariant" ["server", "path", "unauthenticated_status", "max_body_bytes", "context"] j
  pure { server := ← required j "server" nat, path := ← required j "path" str
         status := ← required j "unauthenticated_status" nat
         limit := ← optional j "max_body_bytes" (nullable nat) none
         ctx := ← optional j "context" (nullable nat) none }

/-- A `delta`. A limit of `null` is no limit; the sizes in `(lower, upper]` are those whose outcome
    may change, between the two limits. -/
def ngDelta (j : Json) : Decode Intent.NgDelta := do
  checkKeys "a delta" ["server", "path", "prefix", "redirected", "old_max_body", "new_max_body",
    "expected_upstream", "context", "witness_body"] j
  let oldMax ← required j "old_max_body" (nullable nat)
  let newMax ← required j "new_max_body" (nullable nat)
  let (lower, upper) ← match oldMax, newMax with
    | none, none => throw "both limits are unlimited: nothing changes"
    | some a, none | none, some a => pure (a, none)
    | some a, some b => pure (min a b, some (max a b))
  let witness := if upper = some lower then lower else lower + 1
  pure { server := ← required j "server" nat, path := ← required j "path" str
         isPrefix := ← optional j "prefix" bool false
         redirected := ← optional j "redirected" (nullable str) none, lower, upper, newMax
         upstream := ← required j "expected_upstream" str, ctx := ← required j "context" nat
         witness := ← optional j "witness_body" nat witness }

def nginxIntent (old new : List (List LocationBlock)) (j : Json) : Decode Intent.NgIntent := do
  checkKeys "an nginx intent" ["delta", "changes", "security_invariants"] j
  let invariants ← optional j "security_invariants" (listOf ngInvariant) []
  match (j.getObjVal? "delta").toOption, (j.getObjVal? "changes").toOption with
  | some _, none => pure (.delta (← required j "delta" ngDelta) invariants)
  | none, some _ =>
    if old.length != new.length then
      throw "V1 and V2 have another number of servers, so `changes` cannot match them"
    pure (.changes (← required j "changes" (listOf ngChange)) invariants)
  | _, _ => throw "an intent has either `delta` or `changes`"

/-! ## 3. Encoding -/

/-- The conditions of two rulesets, and a membership test for the element that each SET target
    writes. They tell which part of the environment is worth printing. -/
def testsOf (old new : Ruleset) : List Match :=
  (old.chains ++ new.chains).flatMap fun c => c.2.flatMap fun r =>
    r.conds.map (·.test) ++
      match r.target with
      | .update (.setMember n dims _) => [.inSet n dims]
      | _ => []

/-- The key of each `recent` list, and the flags of each ip set: those of its first match.
    `isStatefulChains` checks the others. -/
def recentKeys (tests : List Match) : RecentKeyMap :=
  let add (km : RecentKeyMap) (t : Match) : RecentKeyMap :=
    match t with
    | .recent _ l dst mask _ _ _ =>
      if (km.lists.lookup l).isSome then km else { km with lists := km.lists ++ [(l, (dst, mask))] }
    | .inSet n dims =>
      if (km.sets.lookup n).isSome then km else { km with sets := km.sets ++ [(n, dims)] }
    | _ => km
  tests.foldl add {}

/-- For each ip set of the rules: its number, the element of the packet, and whether the set
    `contents` holds it. -/
def setsJson (keys : RecentKeyMap) (p : Packet) (contents : Nat → List Nat → Bool) : Json :=
  toJson (keys.sets.map fun (n, dims) =>
    let key := p.setKey n dims
    [toJson n, toJson key, toJson (contents n key)])

/-- The time windows in which the hits of a `recent` list are counted. -/
def windowsOf (tests : List Match) (list : Nat) : List (Option Nat) :=
  tests.filterMap fun (t : Match) =>
    match t with
    | .recent _ l _ _ window _ _ => if l = list then some window else none
    | _ => none

def fieldsOf (tests : List Match) : List Field :=
  tests.filterMap fun (t : Match) =>
    match t with
    | .attrIn f _ | .attrBits f _ _ | .attrAnyBit f _ => some f
    | _ => none

def bucketsOf (tests : List Match) : List Nat :=
  tests.filterMap fun (t : Match) =>
    match t with
    | .limit b => some b
    | _ => none

/-- The uninterpreted tests that read no version. -/
def opaquesOf (tests : List Match) : List Nat :=
  tests.filterMap fun (t : Match) =>
    match t with
    | .opaque i => some i
    | _ => none

/-- What the rules of two rulesets test, as `packetJson`, `stateJson` and `changedCells` show it:
    gathered once from the tests of the rulesets, not again at each packet. -/
structure Shown where
  fields  : List Field
  buckets : List Nat
  keys    : RecentKeyMap
  /-- For each `recent` list: the windows of the hits of a packet, and those of a state
      (`shownWindows`). -/
  windows : List (Nat × List (Option Nat) × List (Option Nat))
  opaques : List Nat

def Shown.of (tests : List Match) : Shown :=
  let keys := recentKeys tests
  { fields := (fieldNames.map (·.2) ++ fieldsOf tests).eraseDups
    buckets := (bucketsOf tests).eraseDups
    keys
    windows := keys.lists.map fun (l, _) =>
      let w := windowsOf tests l
      (l, (none :: w).eraseDups, (none :: some 0 :: w).eraseDups)
    opaques := (opaquesOf tests).eraseDups }

/-- The windows of the hits of list `l` in a packet. -/
def Shown.packetWindows (s : Shown) (l : Nat) : List (Option Nat) :=
  ((s.windows.lookup l).map (·.1)).getD []

/-- The windows of list `l` that are shown in a state: those of the rules, all hits, and the
    shortest one. -/
def Shown.stateWindows (s : Shown) (l : Nat) : List (Option Nat) :=
  ((s.windows.lookup l).map (·.2)).getD []

def packetJson (shown : Shown) (p : Packet) : Json :=
  let attributes := shown.fields.filterMap fun f =>
    if p.attr f = f.default then none else some [toJson (fieldName f), toJson (p.attr f)]
  let buckets := shown.buckets
  let recent := shown.keys.lists.map fun (l, dst, mask) =>
    let address := p.recentKey dst mask
    let entry := p.recent l address
    let hits := (shown.packetWindows l).map fun w => [toJson w, toJson (entry.hits w)]
    Json.mkObj [("list", toJson l), ("address", toJson address), ("same_ttl", toJson entry.sameTtl),
      ("hits", toJson hits)]
  Json.mkObj [
    ("src_ip", toJson p.srcIp), ("dst_ip", toJson p.dstIp), ("src_port", toJson p.srcPort),
    ("dst_port", toJson p.dstPort), ("proto", toJson p.proto),
    ("in_iface", toJson (String.ofList p.inIface)), ("out_iface", toJson (String.ofList p.outIface)),
    ("conn_state", toJson (connStateName p.connState)), ("tcp_flags", toJson p.tcpFlags),
    ("icmp_type", toJson p.icmpType), ("icmp_code", toJson p.icmpCode), ("src_mac", toJson p.srcMac),
    ("mark", toJson p.mark), ("connmark", toJson p.connmark),
    ("attributes", toJson attributes),
    ("tokens", toJson (buckets.map fun b => [b, p.tokens b])),
    ("recent", toJson recent),
    ("sets", setsJson shown.keys p p.sets),
    ("set_ports", toJson (shown.keys.sets.filterMap fun (n, _) =>
      if p.setPorts n = [false] then none else some [toJson n, toJson (p.setPorts n)])),
    ("opaque", toJson (shown.opaques.map fun i => [toJson i, toJson (p.oracle i 0)]))]

def causeJson : Cause → Json
  | .rewrite => toJson "rewrite"
  | .tryFiles => toJson "try_files"
  | .index => toJson "index"
  | .error code => toJson code

def outcomeJson (o : HttpOutcome) : Json :=
  let render (kind : String) (value : Json) (ctx : Nat) (via : List Hop) : Json :=
    Json.mkObj [("kind", toJson kind), ("value", value), ("ctx", toJson ctx),
      ("via", toJson (via.map fun h => [toJson h.ctx, causeJson h.cause]))]
  match o with
  | .proxyPass u ctx via => render "proxy_pass" (toJson u) ctx via
  | .status code ctx via => render "status" (toJson code) ctx via
  | .file path ctx via => render "file" (toJson path) ctx via
  | .unmodeled ctx via => render "unmodeled" Json.null ctx via

/-- The request and its world: the files, the directories and the matches of the uninterpreted patterns
    that are not listed do not exist. `matching` is about the path of the request, and `matching_at` about
    the URIs that an internal redirect gives. -/
def requestJson (r : SymHttpRequest) : Json :=
  Json.mkObj [
    ("path", toJson (String.ofList r.path)), ("method", toJson r.method.name),
    ("body_size", toJson r.bodySize), ("has_content_length", toJson r.hasContentLength),
    ("has_auth", toJson r.hasAuth), ("client_address", toJson r.clientAddr), ("server", toJson r.server),
    ("files", toJson r.files.eraseDups), ("directories", toJson r.dirs.eraseDups),
    ("matching", toJson r.regexes.eraseDups),
    ("matching_at", toJson (r.regexAts.eraseDups.map fun (i, uri) => [toJson i, toJson uri]))]

/-! ### Unsupported nginx constructs

`Tree.fail` does not tell which construct was reached. The functions below list the constructs of a
configuration that can be the reason, from its text only. They have no part in a verdict. -/

def textProblems (t : Template) : List String :=
  let mayHoldPath : Part → Bool := fun
    | .uri | .var _ => true
    | _ => false
  (if t.contains .requestUri then ["`$request_uri` in a text"] else []) ++
    (if t.contains .method then ["`$request_method` in a text"] else []) ++
    (if 2 ≤ (t.filter mayHoldPath).length then ["a text that can contain the path twice"] else [])

def patternProblems (r : Regex) (nocase : Bool) : List String :=
  if (DFA.ofRegex nocase r).isSome then []
  else ["a regular expression with an anchor inside that does not come to an edge when its alternations are taken apart, or with a too large automaton"]

def condProblems : Http.Cond → List String
  | .truthy v | .file v | .dir v | .entry v => textProblems v
  | .equal v e => (if v = [.method] then [] else textProblems v) ++ textProblems e
  | .search v r nocase => textProblems v ++ patternProblems r nocase

def instrProblems : Instr → List String
  | .set _ value => textProblems value
  | .ret .. => []
  | .branch _ cond _ => condProblems cond
  | .rewrite r _ (.redirect ..) => patternProblems r false
  | .rewrite r replacement _ =>
    let isCapture : Part → Bool := fun
      | .capture _ => true
      | _ => false
    let captures := replacement.any isCapture
    patternProblems r false ++
      (if !capturesCovered r replacement then
        ["a `rewrite` that uses a capture which is not the end of the URI"]
      else if captures && replacement.contains .uri then ["a `rewrite` that uses a capture and `$uri`"]
      else []) ++ textProblems replacement

def tryFilesProblems (t : TryFiles) : List String :=
  t.candidates.flatMap (fun c => textProblems c.1) ++
    match t.fallback with
    | .uri value => textProblems value ++
      if value.contains .uri then ["a `try_files` fallback with the path, for a path that contains `?`"]
      else []
    | _ => []

def locationProblems (loc : LocationBlock) : List String :=
  if loc.isOpaque then []
  else
    (match loc.kind with
      | .pattern r nocase => patternProblems r nocase
      | _ => []) ++ loc.program.flatMap instrProblems ++ (loc.tryFiles.map tryFilesProblems).getD []

/-- Why a search has no answer. -/
def nginxReason (old new : List (List LocationBlock)) : String :=
  let found := [("V1", old), ("V2", new)].flatMap fun (version, servers) =>
    servers.zipIdx.flatMap fun (locs, index) => locs.flatMap fun loc =>
      (locationProblems loc).map fun text =>
        s!"{text} ({version}, server {index}, location `{loc.pathPrefix}`)"
  match found.eraseDups with
  | [] => "an automaton of the comparison is over the limit of its number of states, or a `rewrite` " ++
    "with a capture cuts a path that contains a newline"
  | problems => "a request reaches a construct that the checker does not cover: " ++
    " or ".intercalate (problems.take 3) ++ if problems.length > 3 then " or others" else ""

/-! ## 4. Answers -/

/-- Keys of a JSON object. -/
abbrev Entries := List (String × Json)

def unsupported (reason : String) : Entries :=
  [("status", toJson "unsupported"), ("reason", toJson reason)]

def equivalence (difference : Option Entries) : Entries :=
  match difference with
  | none => [("status", toJson "certified")]
  | some entries => [("status", toJson "counterexample"), ("failure", toJson "regression"),
      ("reason", toJson "V1 and V2 differ")] ++ entries

/-- The result of the checker, then each obligation on its own. -/
structure Evolution (α : Type) where
  /-- What the checker with the theorem returns: the first failure, or `none`. -/
  verdict    : Option (String × Option α)
  /-- The violation of each safety obligation, in order. -/
  safety     : List (Unit → Option α)
  /-- An input of the delta, and of the witness region, whose decision changes. -/
  witness    : Option α
  regression : Unit → Option α

/-- The violations that the verdict does not settle are computed: the checker tries the safety, then
    the effect, then the regressions, and stops at the first failure. -/
def Evolution.violations (e : Evolution α) : List (Option α) × Option α :=
  let safe := e.safety.map fun _ => none
  match e.verdict with
  | none => (safe, none)
  | some ("regression", cex) => (safe, cex)
  | some ("ineffective", _) => (safe, e.regression ())
  | some _ => (e.safety.map (· ()), e.regression ())

def Evolution.entries (e : Evolution α) (encode : α → Entries) : Entries :=
  let (safety, regression) := e.violations
  let shown (x : Option α) : Entries := (x.map encode).getD []
  let holds (violation : Option α) : Json :=
    Json.mkObj (("holds", toJson violation.isNone) :: shown violation)
  let obligations := ("obligations", Json.mkObj [
    ("safety", toJson (safety.map holds)),
    ("effectiveness", Json.mkObj (("holds", toJson e.witness.isSome) :: shown e.witness)),
    ("non_regression", holds regression)])
  let failed (failure reason : String) (cex : Option α) : Entries :=
    [("status", toJson "counterexample"), ("failure", toJson failure), ("reason", toJson reason)] ++
      shown cex ++ [obligations]
  match e.verdict, e.witness with
  | none, some _ => [("status", toJson "certified"), obligations]
  | none, none =>
    failed "ineffective" "the change has an effect in the delta, but none in the witness region" none
  | some ("safety", cex), _ => failed "safety" "V2 violates a safety obligation" cex
  | some ("ineffective", cex), _ => failed "ineffective" "no decision changes in the delta" cex
  | some (other, cex), _ => failed other "a decision changes outside the delta" cex

/-- The first rule, by version and chain, that is outside a fragment. -/
def outsideFragment (ok : Network.Rule → Bool) (old new : Ruleset) : String :=
  let found := [("V1", old), ("V2", new)].findSome? fun (version, rs) =>
    rs.chains.findSome? fun (name, rules) =>
      (rules.findIdx? fun r => !ok r).map fun i => s!"{version}, chain {name}, rule {i + 1}"
  found.getD "unknown rule"

/-- Whether the request is about an evolution. Checks the keys, given those of every request. -/
def isEvolution (j : Json) (common extra : List String) : Decode Bool := do
  match ← required j "mode" str with
  | "equiv" =>
    checkKeys "an `equiv` request" (["kind", "mode", "old", "new"] ++ common) j
    pure false
  | "evolution" =>
    checkKeys "an `evolution` request"
      (["kind", "mode", "old", "new", "delta", "safety", "witness_region"] ++ common ++ extra) j
    pure true
  | other => throw s!"unknown mode `{other}`"

/-- The part of a firewall request that does not depend on the rulesets being evaluated. -/
structure FirewallQuery where
  evolution : Bool
  valid     : FirewallSym.PacketSet
  witness   : FirewallSym.PacketSet
  delta     : FirewallSym.PacketSet
  spec      : SafetySpec
  /-- `firewall_stateful` evolutions: the persistent state may change in the delta. -/
  stateChanges : Bool := false
  /-- Evolutions with `compare: decisions`: the decisions only, without the persistent state. -/
  decisions : Bool := false

/-- The searches for a difference between the two versions that were asked before, by the kind of
    search (`true` for the full results, `false` for the decisions only, as with `compare: decisions`)
    and by their decoded region. A search does not depend on the safety obligations of a request, and
    a thunk runs once. -/
abbrev FirewallMemo := List (Bool × PacketSet × Thunk (Option Packet))

/-- How many searches are kept for a pair of rulesets. -/
def memoSize : Nat := 1024

/-- The search of `region`, of the kind `full`, from the memo when an equal region was searched
    before with the same kind. -/
def memoised (memo : FirewallMemo) (search : PacketSet → Option Packet) (full : Bool)
    (region : PacketSet) : Thunk (Option Packet) × FirewallMemo :=
  match memo.find? fun e => e.1 == full && FirewallStatefulSym.pktsBeq e.2.1 region with
  | some e => (e.2.2, memo)
  | none =>
    let found := Thunk.mk fun _ => search region
    (found, ((full, region, found) :: memo).take memoSize)

/-- The first failure, from the violation of the safety, the effect in the delta and the
    regression: what `checkDiffEvolution` and `checkStatefulEvolution` return (theorems below). -/
def evolutionVerdict (safety : Option Packet) (effect regression : Thunk (Option Packet)) :
    Option (String × Option Packet) :=
  match safety with
  | some cex => some ("safety", some cex)
  | none =>
    match effect.get with
    | none => some ("ineffective", none)
    | some _ =>
      match regression.get with
      | some cex => some ("regression", some cex)
      | none => none

theorem evolutionVerdict_stateful (p1 p2 : FirewallStatefulSym.StatefulPartition)
    (valid delta : PacketSet) (spec : SafetySpec) :
    evolutionVerdict (FirewallStatefulSym.checkStatefulSafety p2 valid spec)
        (Thunk.mk fun _ => FirewallStatefulSym.findStatefulDiff p1 p2 (SymSet.inter valid delta))
        (Thunk.mk fun _ => FirewallStatefulSym.findStatefulDiff p1 p2 (SymSet.diff valid delta)) =
      (FirewallStatefulSym.checkStatefulEvolution p1 p2 valid delta spec).map fun f =>
        match f with
        | .safetyViolation p => ("safety", some p)
        | .ineffective => ("ineffective", none)
        | .regression p => ("regression", some p) := by
  unfold evolutionVerdict FirewallStatefulSym.checkStatefulEvolution
  cases FirewallStatefulSym.checkStatefulSafety p2 valid spec with
  | some cex => rfl
  | none =>
    simp only [Thunk.get]
    cases FirewallStatefulSym.findStatefulDiff p1 p2 (SymSet.inter valid delta) with
    | none => rfl
    | some _ =>
      cases FirewallStatefulSym.findStatefulDiff p1 p2 (SymSet.diff valid delta) <;> rfl

theorem evolutionVerdict_full (p1 p2 : FirewallStatefulSym.StatefulPartition)
    (valid delta : PacketSet) (spec : SafetySpec) (stateChanges : Bool) :
    evolutionVerdict (FirewallStatefulSym.checkStatefulSafety p2 valid spec)
        (Thunk.mk fun _ => FirewallStatefulSym.findStatefulFullDiff true p1 p2 (SymSet.inter valid delta))
        (Thunk.mk fun _ => FirewallStatefulSym.stateRegression stateChanges p1 p2 valid delta) =
      (FirewallStatefulSym.checkStatefulFullEvolution p1 p2 valid delta spec stateChanges).map fun f =>
        match f with
        | .safetyViolation p => ("safety", some p)
        | .ineffective => ("ineffective", none)
        | .regression p => ("regression", some p) := by
  unfold evolutionVerdict FirewallStatefulSym.checkStatefulFullEvolution
  cases FirewallStatefulSym.checkStatefulSafety p2 valid spec with
  | some cex => rfl
  | none =>
    simp only [Thunk.get]
    cases FirewallStatefulSym.findStatefulFullDiff true p1 p2 (SymSet.inter valid delta) with
    | none => rfl
    | some _ =>
      cases FirewallStatefulSym.stateRegression stateChanges p1 p2 valid delta <;> rfl

theorem evolutionVerdict_stateless (p1 p2 : FirewallSym.Partition)
    (valid delta : PacketSet) (spec : SafetySpec) :
    evolutionVerdict ((FirewallSym.checkSafety p2 valid spec).map (·.toPacket))
        (Thunk.mk fun _ =>
          (FirewallSym.findDiff p1 p2 (SymSet.inter valid delta)).map (·.toPacket))
        (Thunk.mk fun _ =>
          (FirewallSym.findDiff p1 p2 (SymSet.diff valid delta)).map (·.toPacket)) =
      (FirewallSym.checkDiffEvolution p1 p2 valid delta spec).map fun f =>
        match f with
        | .safetyViolation p => ("safety", some p.toPacket)
        | .ineffective => ("ineffective", none)
        | .regression p => ("regression", some p.toPacket) := by
  unfold evolutionVerdict FirewallSym.checkDiffEvolution FirewallSym.checkEffectiveness
    FirewallSym.checkNonRegression
  cases FirewallSym.checkSafety p2 valid spec with
  | some cex => rfl
  | none =>
    simp only [Thunk.get, Option.map_none]
    cases FirewallSym.findDiff p1 p2 (SymSet.inter valid delta) with
    | none => rfl
    | some _ =>
      cases FirewallSym.findDiff p1 p2 (SymSet.diff valid delta) <;> rfl

/-- The evaluation of the two rulesets of a firewall request, or why there is none. -/
inductive FirewallParts where
  | unsupported (reason : String)
  | stateless (p1 p2 : FirewallSym.Partition)
  | stateful (p1 p2 : FirewallStatefulSym.StatefulPartition)

/-- Two rulesets and their evaluation: what the requests about the same rulesets share. -/
structure FirewallPrepared where
  main  : String
  old   : Ruleset
  new   : Ruleset
  tests : List Match
  /-- What `encode` shows of a packet and of a state, from `tests`. -/
  shown : Shown := Shown.of tests
  parts : FirewallParts

/-- The main chain and the two rulesets of a request, each decoded by `rs` (`ruleset`, or in serve mode
    `Session.rulesetOf`). -/
def firewallRulesetsBy (rs : Json → Decode Ruleset) (j : Json) : Decode (String × Ruleset × Ruleset) := do
  let main ← required j "main" str
  let old ← required j "old" rs
  let new ← required j "new" rs
  if (old.chains.lookup main).isNone then throw s!"old: no chain `{main}`"
  if (new.chains.lookup main).isNone then throw s!"new: no chain `{main}`"
  pure (main, old, new)

/-- `compare`: `decisions` for the decisions only, `full` for the decisions and the persistent state. -/
def compareKey (j : Json) : Decode Bool := do
  match ← str j with
  | "decisions" => pure true
  | "full" => pure false
  | other => throw s!"`compare` is `decisions` or `full`, not `{other}`"

def firewallQuery (j : Json) (evolution : Bool) : Decode FirewallQuery := do
  let valid ← optional j "valid" packetRegion SymSet.univ
  let witness ← optional j "witness_region" packetRegion SymSet.univ
  let delta ← if evolution then required j "delta" packetRegion else pure SymSet.empty
  let obligations ← if evolution then required j "safety" (listOf (obligation packetRegion action))
    else pure []
  let stateChanges ← if evolution then optional j "state_changes" bool false else pure false
  let decisions ← if evolution then optional j "compare" compareKey false else pure false
  pure { evolution, valid, witness, delta, stateChanges, decisions
         spec := obligations.map fun (r, allowed) => (r, fun a => allowed.contains a) }

/-- Evaluate both rulesets. This is the expensive part of a firewall request. -/
def prepareFirewall (main : String) (old new : Ruleset) (stateful : Bool) : FirewallPrepared :=
  let tests := testsOf old new
  let parts : FirewallParts :=
    -- Otherwise the decisions of the model would depend on the value of `depth`
    if !(Network.callsOk old.chains old.depth (old.chains.rules main) &&
        Network.callsOk new.chains new.depth (new.chains.rules main)) then
      .unsupported "a called chain is missing, or the calls are nested deeper than `depth`"
    else if stateful then
      let km := recentKeys tests
      if !(FirewallStatefulSym.isStatefulChains km old.chains &&
          FirewallStatefulSym.isStatefulChains km new.chains) then
        let place := outsideFragment (FirewallStatefulSym.isStatefulRule km) old new
        .unsupported s!"outside the stateful fragment (isStatefulChains): {place}"
      else
        -- `checkStatefulRulesetEquiv` and `checkStatefulRulesetEvolution` unfold to these calls
        .stateful
          (FirewallStatefulSym.symEvalStatefulRuleset old.chains old.depth main old.policy)
          (FirewallStatefulSym.symEvalStatefulRuleset new.chains new.depth main new.policy)
    else
      if !(FirewallSym.isStatelessChains old.chains &&
          FirewallSym.isStatelessChains new.chains) then
        let place := outsideFragment FirewallSym.isStatelessRule old new
        .unsupported s!"outside the stateless fragment (isStatelessChains): {place}"
      else
        -- `checkRulesetEquiv` and `checkRulesetEvolution` unfold to these calls
        .stateless
          (FirewallSym.symEvalRuleset old.chains old.depth main old.policy)
          (FirewallSym.symEvalRuleset new.chains new.depth main new.policy)
  { main, old, new, tests, parts }

/-- A packet of `region` that the two versions decide differently. -/
def FirewallPrepared.search (p : FirewallPrepared) (region : PacketSet) : Option Packet :=
  match p.parts with
  | .unsupported _ => none
  | .stateless p1 p2 => (FirewallSym.findDiff p1 p2 region).map (·.toPacket)
  | .stateful p1 p2 => FirewallStatefulSym.findStatefulDiff p1 p2 region

/-- A valid packet that the two versions decide differently: `checkEquiv` or `checkStatefulEquiv`. -/
def FirewallPrepared.difference (p : FirewallPrepared) : Option Packet :=
  match p.parts with
  | .unsupported _ => none
  | .stateless p1 p2 => (FirewallSym.checkEquiv p1 p2).map (·.toPacket)
  | .stateful p1 p2 => FirewallStatefulSym.checkStatefulEquiv p1 p2

/-- A packet of `valid` that violates an obligation of `spec` in V2. -/
def FirewallPrepared.violation (p : FirewallPrepared) (valid : PacketSet) (spec : SafetySpec) :
    Option Packet :=
  match p.parts with
  | .unsupported _ => none
  | .stateless _ p2 => (FirewallSym.checkSafety p2 valid spec).map (·.toPacket)
  | .stateful _ p2 => FirewallStatefulSym.checkStatefulSafety p2 valid spec

/-- A packet of `valid` that violates an obligation of `spec` in V1. -/
def FirewallPrepared.violation1 (p : FirewallPrepared) (valid : PacketSet) (spec : SafetySpec) :
    Option Packet :=
  match p.parts with
  | .unsupported _ => none
  | .stateless p1 _ => (FirewallSym.checkSafety p1 valid spec).map (·.toPacket)
  | .stateful p1 _ => FirewallStatefulSym.checkStatefulSafety p1 valid spec

/-- The persistent state that a version leaves after the packet: the mark of its connection, the
    buckets and the `recent` entries of the packet that the rules read. -/
def stateJson (shown : Shown) (p : Packet) (s : Network.Persistent) : Json :=
  let recent := shown.keys.lists.map fun (l, dst, mask) =>
    let address := p.recentKey dst mask
    let entry := s.recent l address
    Json.mkObj [("list", toJson l), ("address", toJson address), ("same_ttl", toJson entry.sameTtl),
      ("hits", toJson ((shown.stateWindows l).map fun w => [toJson w, toJson (entry.hits w)]))]
  Json.mkObj [("connmark", toJson s.connmark),
    ("tokens", toJson (shown.buckets.map fun b => [b, s.tokens b])),
    ("recent", toJson recent),
    ("sets", setsJson shown.keys p s.sets)]

/-- The persistent cells of the packet that the versions leave with other values. -/
def changedCellsOf (shown : Shown) (p : Packet) (a b : Network.Persistent) : List String :=
  (if a.connmark = b.connmark then [] else ["connmark"]) ++
  (shown.buckets.filterMap fun k =>
    if a.tokens k = b.tokens k then none else some s!"tokens {k}") ++
  (shown.keys.lists.filterMap fun (l, dst, mask) =>
    let address := p.recentKey dst mask
    let e1 := a.recent l address
    let e2 := b.recent l address
    if e1.sameTtl == e2.sameTtl && (shown.stateWindows l).all (fun w => e1.hits w == e2.hits w) then none
    else some s!"recent {l}") ++
  (shown.keys.sets.filterMap fun (n, dims) =>
    let key := p.setKey n dims
    if a.sets n key == b.sets n key then none else some s!"set {n}")

/-- `changedCellsOf`, from the tests of the rules. -/
def changedCells (tests : List Match) (p : Packet) (a b : Network.Persistent) : List String :=
  changedCellsOf (Shown.of tests) p a b

/-- A packet, and the decisions of both versions; for the stateful checker, also the persistent
    state that each version leaves, and the cells that differ. -/
def FirewallPrepared.encode (p : FirewallPrepared) (pk : Packet) : Entries :=
  let base (old new : Network.Action) := [
    ("packet", packetJson p.shown pk),
    ("old", toJson (actionName old)), ("new", toJson (actionName new))]
  match p.parts with
  | .stateful _ _ =>
    -- Their decisions are those of `evalRuleset` (`evalRulesetFull_fst`)
    let r1 := Network.evalRulesetFull p.old.chains p.old.depth p.main p.old.policy pk
    let r2 := Network.evalRulesetFull p.new.chains p.new.depth p.main p.new.policy pk
    base r1.1 r2.1 ++ [("old_state", stateJson p.shown pk r1.2),
      ("new_state", stateJson p.shown pk r2.2),
      ("state_differs", toJson (changedCellsOf p.shown pk r1.2 r2.2))]
  | _ =>
    base (Network.evalRuleset p.old.chains p.old.depth p.main p.old.policy pk)
      (Network.evalRuleset p.new.chains p.new.depth p.main p.new.policy pk)

/-- The regions of the three searches of an evolution. -/
def FirewallQuery.inDelta (q : FirewallQuery) : PacketSet := SymSet.inter q.valid q.delta
def FirewallQuery.inWitness (q : FirewallQuery) : PacketSet := SymSet.inter q.inDelta q.witness
def FirewallQuery.outside (q : FirewallQuery) : PacketSet := SymSet.diff q.valid q.delta

/-- A valid packet of `region` whose full result differs: the decision, or, for the stateful
    checker, the persistent state (`findStatefulFullDiff`). -/
def FirewallPrepared.searchFull (p : FirewallPrepared) (region : PacketSet) : Option Packet :=
  match p.parts with
  | .stateful p1 p2 => FirewallStatefulSym.findStatefulFullDiff true p1 p2 region
  | _ => p.search region

/-- The search of the memo of kind `full`: `searchFull`, or `search` for the decisions only. -/
def FirewallPrepared.searchBy (p : FirewallPrepared) (full : Bool) (region : PacketSet) :
    Option Packet :=
  if full then p.searchFull region else p.search region

/-- `search`, with the pieces searched in chunks at the same time. -/
def FirewallPrepared.searchPar (p : FirewallPrepared) (region : PacketSet) : Option Packet :=
  match p.parts with
  | .unsupported _ => none
  | .stateless p1 p2 => (FirewallSym.findDiff p1 p2 region).map (·.toPacket)
  | .stateful p1 p2 => FirewallStatefulSym.findStatefulDiffPar p1 p2 region

theorem FirewallPrepared.searchPar_eq (p : FirewallPrepared) (region : PacketSet) :
    p.searchPar region = p.search region := by
  unfold searchPar search
  cases p.parts with
  | unsupported => rfl
  | stateless => rfl
  | stateful p1 p2 => exact FirewallStatefulSym.findStatefulDiffPar_eq p1 p2 region

/-- `checkStatefulFullEquiv` for the stateful checker, `difference` otherwise. -/
def FirewallPrepared.differenceFull (p : FirewallPrepared) : Option Packet :=
  match p.parts with
  | .stateful p1 p2 => FirewallStatefulSym.checkStatefulFullEquiv p1 p2
  | _ => p.difference

/-- The regression of an evolution, from the search outside the delta: for the stateful checker,
    unless `stateChanges`, also a packet of the delta whose persistent state changes
    (`stateRegression`). -/
def FirewallPrepared.regressionFull (p : FirewallPrepared) (q : FirewallQuery)
    (outside : Thunk (Option Packet)) : Thunk (Option Packet) :=
  match p.parts with
  | .stateful p1 p2 =>
    Thunk.mk fun _ =>
      match outside.get with
      | some cex => some cex
      | none =>
        if q.stateChanges then none
        else FirewallStatefulSym.findStatefulFullDiff false p1 p2 q.inDelta
  | _ => outside

/-- The answer to an evolution, given the searches of the effect in the delta, of the effect in the
    witness region, and of a regression. `evolutionVerdict` is `checkDiffEvolution` or
    `checkStatefulEvolution` (`evolutionVerdict_stateless`, `evolutionVerdict_stateful`). -/
def FirewallPrepared.evolution (p : FirewallPrepared) (q : FirewallQuery)
    (effect shown regression : Thunk (Option Packet)) : Entries :=
  Evolution.entries {
    verdict := evolutionVerdict (p.violation q.valid q.spec) effect regression
    safety := q.spec.map fun o _ => p.violation q.valid [o]
    witness := shown.get
    regression := fun _ => regression.get } p.encode

/-- The answer to a query on decisions only (`compare: decisions`), without memo:
    `checkDiffEvolution` or `checkStatefulEvolution` (`evolutionVerdict_stateless`,
    `evolutionVerdict_stateful`). -/
def answerDecisions (prepared : FirewallPrepared) (q : FirewallQuery) : Entries :=
  match prepared.parts with
  | .unsupported reason => unsupported reason
  | _ =>
    if !q.evolution then equivalence (prepared.difference.map prepared.encode)
    else prepared.evolution q (Thunk.mk fun _ => prepared.search q.inDelta)
      (Thunk.mk fun _ => prepared.search q.inWitness) (Thunk.mk fun _ => prepared.search q.outside)

/-- Answer a query from the evaluation of the rulesets, and from the searches that are known: those
    on decisions only for `compare: decisions` (`answerDecisions`), those on full results otherwise. -/
def answerFirewall (prepared : FirewallPrepared) (q : FirewallQuery) (memo : FirewallMemo) :
    Entries × FirewallMemo :=
  match prepared.parts with
  | .unsupported reason => (unsupported reason, memo)
  | _ =>
    if q.decisions then
      if !q.evolution then (equivalence (prepared.difference.map prepared.encode), memo)
      else
      let m1 := memoised memo (prepared.searchBy false) false q.inDelta
      let m2 := memoised m1.2 (prepared.searchBy false) false q.inWitness
      let m3 := memoised m2.2 (prepared.searchBy false) false q.outside
      (prepared.evolution q m1.1 m2.1 m3.1, m3.2)
    else
    if !q.evolution then (equivalence (prepared.differenceFull.map prepared.encode), memo)
    else
    let m1 := memoised memo (prepared.searchBy true) true q.inDelta
    let m2 := memoised m1.2 (prepared.searchBy true) true q.inWitness
    let m3 := memoised m2.2 (prepared.searchBy true) true q.outside
    (prepared.evolution q m1.1 m2.1 (prepared.regressionFull q m3.1), m3.2)

/-! ### Firewall intents -/

open DiffProve.Intent (FwChange FwDelta FwIntent FwInvariant hookRegion unionAll overlaps)

/-- One obligation of an intent: its name, whether it holds, and the packet that shows it, if any. -/
structure Finding where
  name  : String
  ok    : Bool
  shown : Entries

def Finding.json (f : Finding) : Json :=
  Json.mkObj ([("name", toJson f.name), ("holds", toJson f.ok)] ++ f.shown)

def FirewallPrepared.show (p : FirewallPrepared) (x : Option Packet) : Entries :=
  (x.map p.encode).getD []

/-- The levels of parts that a search over many interfaces is cut into: the input interfaces that
    the rules of either version name without a wildcard, then, for the packets of none of them, the
    output interfaces. A search over the packets of one interface looks only at the pieces of the
    partitions that meet it, so that the parts cost much less than the whole. Any lists of regions
    would give the same answers (`CliSpec.mem_splitRegions`). -/
def ifaceLevels (tests : List Match) : List (List PacketSet) :=
  let ins := (tests.filterMap fun m => match m with | .inIface n false => some n | _ => none).eraseDups
  let outs := (tests.filterMap fun m => match m with | .outIface n false => some n | _ => none).eraseDups
  [ins.map (fun n => FirewallSym.compileMatch (.inIface n false)),
   outs.map (fun n => FirewallSym.compileMatch (.outIface n false))]

/-- `region`, cut by the regions of each level in turn: its part in each region of the first level,
    then the rest cut by the next level, and the last rest. Every packet of `region` is in one of
    them, and every packet of them is in `region` (`CliSpec.mem_splitRegions`). -/
def splitRegions : List (List PacketSet) → PacketSet → List PacketSet
  | [], r => [r]
  | ps :: rest, r => ps.map (SymSet.inter r) ++ splitRegions rest (SymSet.diff r (unionAll ps))

/-- `search` over the parts of `region` (`splitRegions`), the first answer, each part in its own
    task. -/
def splitSearch (search : PacketSet → Option Packet) (levels : List (List PacketSet))
    (region : PacketSet) : Option Packet :=
  FirewallStatefulSym.parFindSome search ((splitRegions levels region).map fun r => [r])

/-- `search`, over the parts of `region` for the interfaces of the rules (`ifaceLevels`). -/
def FirewallPrepared.searchSplit (p : FirewallPrepared) (region : PacketSet) : Option Packet :=
  splitSearch p.search (ifaceLevels p.tests) region

/-- With the stateful checker, whether no valid packet of `region` gets another decision or leaves
    another persistent state (`findStatefulFullDiff`), in one search over its parts, each also cut in
    chunks of pieces searched at the same time (`findStatefulFullDiffPar`): then the search
    for a regression and that for a change of the persistent state in `region` find nothing, and are
    not made (`CliSpec.quiet_sound`). `false` with the stateless checker. -/
def FirewallPrepared.quiet (p : FirewallPrepared) (region : PacketSet) : Bool :=
  match p.parts with
  | .stateful p1 p2 =>
    (splitSearch (fun r => FirewallStatefulSym.findStatefulFullDiffPar true p1 p2 r) (ifaceLevels p.tests)
      region).isNone
  | _ => false

/-- A valid packet of `region` that V1 (`ofV1`), or V2, does not give a decision of `allowed`. -/
def FirewallPrepared.decides (p : FirewallPrepared) (ofV1 : Bool) (region : PacketSet)
    (allowed : List Action) : Option Packet :=
  (if ofV1 then p.violation1 else p.violation) SymSet.univ [(region, fun a => allowed.contains a)]

def FirewallPrepared.decidesFinding (p : FirewallPrepared) (name : String) (ofV1 : Bool)
    (region : PacketSet) (allowed : List Action) : Finding :=
  let v := p.decides ofV1 region allowed
  { name, ok := v.isNone, shown := p.show v }

/-- Whether a version keeps some packets on the decision of the other one, for a partial change:
    then V1 has to decide `from`, and V2 `from` or `to`; else V2 `to`, and V1 `from` or `to`. -/
def keepsV1 (v1 v2 : Option Packet) : Bool := v1.isNone || v2.isSome

/-- The obligations of one change, among the packets of `valid`. -/
def FirewallPrepared.changeFindings (p : FirewallPrepared) (valid : PacketSet) (c : FwChange) :
    List Finding :=
  let r := SymSet.inter valid c.region
  let v1 := p.decides true r c.before
  let v2 := p.decides false r c.after
  let both := c.before ++ c.after
  -- Each with the decisions that it allows
  let (baseline, safety) : (Option Packet × List Action) × (Option Packet × List Action) :=
    if !c.isPartial then ((v1, c.before), (v2, c.after))
    else if keepsV1 v1 v2 then ((v1, c.before), (p.decides false r both, both))
    else ((p.decides true r both, both), (v2, c.after))
  let allowed (a : List Action) := ("allowed", toJson (a.map actionName))
  let effect := p.search r
  [{ name := "baseline", ok := baseline.1.isNone, shown := allowed baseline.2 :: p.show baseline.1 },
   { name := "safety", ok := safety.1.isNone, shown := allowed safety.2 :: p.show safety.1 },
   { name := "effectiveness", ok := effect.isSome
     shown := if effect.isSome then p.show effect
       else [("empty", toJson (p.decides false r []).isNone)] }]

def FirewallPrepared.changesFindings (p : FirewallPrepared) (main : String) (cs : List FwChange)
    (invariants : List FwInvariant) (quiet : Bool := false) : List Finding :=
  let valid := hookRegion main
  -- `quiet`: nothing changes outside the changes (`FirewallPrepared.quiet`)
  let regression := if quiet then none else p.searchSplit (SymSet.diff valid (unionAll (cs.map FwChange.region)))
  p.decidesFinding "overlap" false (SymSet.inter valid (overlaps cs)) [] ::
    (cs.flatMap (p.changeFindings valid) ++
    invariants.map (fun i => p.decidesFinding "invariant" false (SymSet.inter valid i.region) [i.mustBe]) ++
    [{ name := "non_regression", ok := regression.isNone, shown := p.show regression }])

/-- The obligations of a `delta`; `reference` is the evaluation of the reference version and of V2,
    if the delta has one. -/
def FirewallPrepared.deltaFindings (p : FirewallPrepared) (reference : Option FirewallPrepared)
    (main : String) (d : FwDelta) (invariants : List FwInvariant) : List Finding :=
  let expected : Finding := match reference with
    | none => p.decidesFinding "delta_safety" false d.region [d.expected]
    | some r =>
      let found := r.search d.region
      { name := "delta_safety", ok := found.isNone
        shown := ((found.map r.encode).map (("reference", toJson true) :: ·)).getD [] }
  let effect := p.search (SymSet.inter d.region (d.witness main))
  let regression := p.search (SymSet.compl d.region)
  expected ::
    (invariants.map (fun i => p.decidesFinding "invariant" false i.region [i.mustBe]) ++
    [{ name := "effectiveness", ok := effect.isSome, shown := p.show effect },
     { name := "non_regression", ok := regression.isNone, shown := p.show regression }])

/-- With the stateful checker, the obligation `state`: a valid packet of `region` whose persistent
    state differs (`findStatefulFullDiff`), if any. Without it, no obligation. -/
def FirewallPrepared.stateFindings (p : FirewallPrepared) (region : PacketSet) (quiet : Bool := false) :
    List Finding :=
  match p.parts with
  | .stateful p1 p2 =>
    -- `quiet`: no persistent state changes in the region (`FirewallPrepared.quiet`)
    let v := if quiet then none else splitSearch (fun r => FirewallStatefulSym.findStatefulFullDiff false p1 p2 r) (ifaceLevels p.tests) region
    [{ name := "state", ok := v.isNone, shown := p.show v }]
  | _ => []

def intentEntries (findings : List Finding) : Entries :=
  [("status", toJson (if findings.all (·.ok) then "certified" else "counterexample")),
   ("obligations", Json.arr (findings.map Finding.json).toArray)]

/-- The evaluation of the reference version and of V2. A reference with `limit` is only in the
    stateful fragment. -/
def referencePrepared (main : String) (ref new : Ruleset) (stateful : Bool) : FirewallPrepared :=
  let r := prepareFirewall main ref new stateful
  match r.parts with
  | .unsupported _ => if stateful then r else prepareFirewall main ref new true
  | _ => r

/-- The static fragment of the firewall checkers: a condition on the rules of the two rulesets,
    computed without any search. Every called chain exists and the calls are not nested deeper
    than `depth`, and every rule is in the fragment of the checker (`isStatelessChains`, or
    `isStatefulChains` with the keys of the `recent` lists and the flags of the ip sets of both
    rulesets). `prepareFirewall`
    answers `unsupported` exactly outside it (`CliSpec.prepareFirewall_reason_eq_none`). -/
def firewallFragment (main : String) (old new : Ruleset) (stateful : Bool) : Bool :=
  (Network.callsOk old.chains old.depth (old.chains.rules main) &&
    Network.callsOk new.chains new.depth (new.chains.rules main)) &&
  (if stateful then
    FirewallStatefulSym.isStatefulChains (recentKeys (testsOf old new)) old.chains &&
      FirewallStatefulSym.isStatefulChains (recentKeys (testsOf old new)) new.chains
   else FirewallSym.isStatelessChains old.chains && FirewallSym.isStatelessChains new.chains)

/-- The static fragment of a firewall intent: that of the two rulesets and, for a claim that
    compares V2 with a reference version, that of the reference version and V2, with the stateful
    checker when the stateless one does not apply (`referencePrepared`). -/
def firewallIntentFragment (stateful : Bool) (main : String) (old new : Ruleset) (i : Intent.FwIntent) :
    Bool :=
  firewallFragment main old new stateful &&
  match i with
  | .changes .. => true
  | .delta d _ =>
    match d.referenceVersion main old new with
    | none => true
    | some ref => firewallFragment main ref new stateful || (!stateful && firewallFragment main ref new true)

/-- Why the rulesets are outside the fragment of the checker, if they are. -/
def FirewallParts.reason : FirewallParts → Option String
  | .unsupported reason => some reason
  | _ => none

/-- The answer to an intent: `CliSpec.firewallIntent_complete`. -/
def answerIntent (p : FirewallPrepared) (stateful : Bool) (main : String) (old new : Ruleset)
    (i : FwIntent) (allowed : Bool) : Entries :=
  match p.parts.reason with
  | some reason => unsupported reason
  | none =>
    match i with
    | .changes cs invariants =>
      -- One search for both the regression and, with `state_changes: allowed`, the persistent state
      let quiet := p.quiet (SymSet.diff (hookRegion main) (unionAll (cs.map FwChange.region)))
      let state := p.stateFindings ((FwIntent.changes cs invariants).keptRegion main allowed) (quiet && allowed)
      intentEntries (p.changesFindings main cs invariants quiet ++ state)
    | .delta d invariants =>
      let state := p.stateFindings ((FwIntent.delta d invariants).keptRegion main allowed)
      match d.referenceVersion main old new with
      | none => intentEntries (p.deltaFindings none main d invariants ++ state)
      | some ref =>
        let r := referencePrepared main ref new stateful
        match r.parts.reason with
        | some reason => unsupported s!"the reference version: {reason}"
        | none => intentEntries (p.deltaFindings (some r) main d invariants ++ state)

/-! ### Firewall intents, on several threads

  The answer that `answer` gives to a firewall intent: that of `answerIntent`
  (`CliSpec.answerIntentPar_eq`), with its searches on several threads (`Task.spawn`). The
  obligations of the changes are searched at the same time, and so are the search for a regression
  and that for a change of the persistent state, each of them also cut in parts by interface
  (`splitSearch`), searched at the same time. -/

/-- `l.map f`, each element in its own task. -/
def parMap {α β : Type} (f : α → β) (l : List α) : List β :=
  (l.map fun x => Task.spawn fun _ => f x).map Task.get

theorem parMap_eq {α β : Type} (f : α → β) (l : List α) : parMap f l = l.map f := by
  unfold parMap
  rw [List.map_map]
  rfl

/-- `changesFindings`, with the changes, the overlap and the regression searched at the same time. -/
def FirewallPrepared.changesFindingsPar (p : FirewallPrepared) (main : String) (cs : List FwChange)
    (invariants : List FwInvariant) (quiet : Task Bool) : List Finding :=
  let valid := hookRegion main
  let regression := Task.spawn fun _ =>
    if quiet.get then none else p.searchSplit (SymSet.diff valid (unionAll (cs.map FwChange.region)))
  let overlap := Task.spawn fun _ => p.decidesFinding "overlap" false (SymSet.inter valid (overlaps cs)) []
  let changes := parMap (p.changeFindings valid) cs
  overlap.get ::
    ((changes.flatten ++
    invariants.map (fun i => p.decidesFinding "invariant" false (SymSet.inter valid i.region) [i.mustBe]) ++
    [{ name := "non_regression", ok := regression.get.isNone, shown := p.show regression.get }]))

/-- `stateFindings`, whose parts are searched at the same time (`splitSearch`). -/
def FirewallPrepared.stateFindingsPar (p : FirewallPrepared) (region : PacketSet) (quiet : Bool := false) :
    List Finding :=
  match p.parts with
  | .stateful p1 p2 =>
    let v := if quiet then none else splitSearch (fun r => FirewallStatefulSym.findStatefulFullDiff false p1 p2 r) (ifaceLevels p.tests) region
    [{ name := "state", ok := v.isNone, shown := p.show v }]
  | _ => []

/-- `answerIntent`, with its searches on several threads (`CliSpec.answerIntentPar_eq`). -/
def answerIntentPar (p : FirewallPrepared) (stateful : Bool) (main : String) (old new : Ruleset)
    (i : FwIntent) (allowed : Bool) : Entries :=
  match p.parts.reason with
  | some reason => unsupported reason
  | none =>
    match i with
    | .changes cs invariants =>
      let quiet := Task.spawn fun _ => p.quiet (SymSet.diff (hookRegion main) (unionAll (cs.map FwChange.region)))
      let state := Task.spawn fun _ =>
        p.stateFindingsPar ((FwIntent.changes cs invariants).keptRegion main allowed) (quiet.get && allowed)
      let found := p.changesFindingsPar main cs invariants quiet
      intentEntries (found ++ state.get)
    | .delta d invariants =>
      let state := p.stateFindingsPar ((FwIntent.delta d invariants).keptRegion main allowed)
      match d.referenceVersion main old new with
      | none => intentEntries (p.deltaFindings none main d invariants ++ state)
      | some ref =>
        let r := referencePrepared main ref new stateful
        match r.parts.reason with
        | some reason => unsupported s!"the reference version: {reason}"
        | none => intentEntries (p.deltaFindings (some r) main d invariants ++ state)

/-! ### Static fragment of the Nginx checker

  `Tree.static` is computed from a tree alone, following every branch: no `fail`, and pairwise
  compatible questions to the environment. The fragment asks it of the trees that the searches of
  the request explore, which are built from the locations, the regions and the obligations of the
  request only (`CliSpec.nginx_supported`). -/

/-- The tree whose exploration gives the outcomes of V2 for the safety obligations (`t2Boxes`). -/
def outcomesTree (t2 : Tree SymOutcome) : Tree (Option SymOutcome) :=
  (askCore sendable).bind fun s => if s then t2.bind fun o => .leaf (some o) else .leaf none

/-- The tree has neither `fail` nor question to the environment. -/
def plainTree {α : Type} (t : Tree α) : Bool :=
  match t.oracles with
  | some [] => true
  | _ => false

/-- The search of a difference between the two lists of servers is static. -/
def nginxEquivFragment (old new : List (List LocationBlock)) : Bool :=
  (onlyIn sendable (diffTree (serversTree 0 old) (serversTree 0 new))).static

/-- The searches of a violation of each obligation are static: the exploration of the outcomes of
    V2, and, for each outcome and each obligation, the test of the outcome. -/
def nginxSafetyFragment (t2 : Tree SymOutcome) (spec : OutcomeSpec) : Bool :=
  spec.isEmpty ||
    ((outcomesTree t2).static && (outcomesTree t2).leaves.all fun x =>
      match x with
      | none => true
      | some out => spec.all fun o =>
        plainTree (onlyIn o.1 (unsafeOut (fun out => o.2.contains out) (fileNames o.2) out)))

/-- **Static fragment, Nginx.** The searches of an Nginx request are static (`Tree.static`):
    computed from the locations, the regions and the obligations of the request, without any
    exploration. -/
def nginxFragment (evolution : Bool) (old new : List (List LocationBlock)) (delta : HttpReqSet)
    (spec : OutcomeSpec) (witness : Option HttpReqSet) : Bool :=
  nginxEquivFragment old new &&
  (!evolution ||
    (plainTree (onlyIn delta (.leaf true)) && plainTree (onlyIn (SymSet.compl delta) (.leaf true)) &&
      nginxSafetyFragment (serversTree 0 new) spec &&
      match witness with
      | none => true
      | some w => (onlyIn sendable (onlyIn (SymSet.inter delta w)
          ((serversTree 0 old).bind fun o1 => (serversTree 0 new).bind fun o2 => visiblyDiffer o1 o2))).static))

def answerNginx (prepared : NginxPrepared) (evolution : Bool) (delta : HttpReqSet)
    (spec : OutcomeSpec) (witness : Option HttpReqSet) : Entries :=
  let { old, new, t1, t2, .. } := prepared
  let encode (r : SymHttpRequest) : Entries := [
    ("request", requestJson r),
    ("old", outcomeJson (evalServers old r.toHttpRequest)),
    ("new", outcomeJson (evalServers new r.toHttpRequest))]
  if !evolution then
    -- `checkServersCached`: `nginx_complete` in `CliSpec.lean`
    match checkServersCached prepared with
    | .absent => equivalence none
    | .found r => equivalence (some (encode r))
    | .unsupported => unsupported (nginxReason old new)
  else
  -- `checkRegionsCached`: `nginx_complete` in `CliSpec.lean`
  let findings := searchRegionsCached prepared delta spec
  let found := match witness with
    | none => findings.effect
    | some r => look (onlyIn (SymSet.inter delta r)
        (t1.bind fun o1 => t2.bind fun o2 => visiblyDiffer o1 o2))
  if !isSettled found then unsupported (nginxReason old new)
  else
  let answer (verdict : Option (String × Option SymHttpRequest)) : Entries :=
    Evolution.entries {
      verdict
      safety := findings.safety.map fun search _ => foundIn search
      witness := foundIn found
      regression := fun _ => foundIn findings.regression } encode
  match findings.verdict with
  | .unsupported => unsupported (nginxReason old new)
  | .certified => answer none
  | .safetyViolation r => answer (some ("safety", some r))
  | .ineffective => answer (some ("ineffective", none))
  | .regression r => answer (some ("regression", some r))

/-! ### Nginx intents -/

open DiffProve.Intent (NgAnswer NgChange NgClaim NgDelta NgIntent NgInvariant)

/-- `t` is true for some request of `set` that a client can send. -/
def lookIn (set : HttpReqSet) (t : Tree Bool) : Tree.Search := look (onlyIn set t)

/-- The names of the static files that a list of outcomes allows, for a context and redirects. -/
def fileNamesOf (allowed : List NgAnswer) (ctx : Nat) (via : List Hop) : DFA :=
  allowed.foldr (fun a d => DFA.union (match a.kind with
    | .file dir => if a.fits ctx via then DFA.prefixPath dir else DFA.empty
    | _ => DFA.empty) d) DFA.empty

theorem fileNamesOf_spec (allowed : List NgAnswer) (path : String) (ctx : Nat) (via : List Hop) :
    Intent.coversAny allowed (.file path ctx via) = (fileNamesOf allowed ctx via).accepts path.toList := by
  induction allowed with
  | nil => simp [Intent.coversAny, fileNamesOf, DFA.empty, DFA.accepts_const]
  | cons a rest ih =>
    simp only [Intent.coversAny, List.any_cons, fileNamesOf, List.foldr_cons, DFA.accepts_union] at ih ⊢
    rw [← ih]
    congr 1
    unfold NgAnswer.covers
    simp only [Intent.outcomeCtx, Intent.outcomeVia]
    cases a.kind with
    | file dir =>
      dsimp only
      cases a.fits ctx via
      · simp [DFA.empty, DFA.accepts_const]
      · simp only [Bool.true_and, ↓reduceIte]
        exact Bool.eq_iff_iff.2 (DFA.accepts_prefixPath dir path.toList).symm
    | proxy u => simp [DFA.empty, DFA.accepts_const]
    | status c => simp [DFA.empty, DFA.accepts_const]

/-- The names of the static files that the outcomes allow, as `unsafeTree` needs them. -/
def fileSafety (allowed : List NgAnswer) : FileSafety (Intent.coversAny allowed) :=
  ⟨fileNamesOf allowed, fileNamesOf_spec allowed⟩

/-- The requests that `t` gives none of the outcomes. -/
def decidesTree (t : Tree SymOutcome) (allowed : List NgAnswer) : Tree Bool :=
  unsafeTree t (Intent.coversAny allowed) (some (fileSafety allowed))

def relabelSym (f g : Nat → Nat) : SymOutcome → SymOutcome
  | .proxyPass u c v => .proxyPass u (f c) (v.map (Intent.relabelHop f))
  | .status code c v => .status code (f c) (v.map (Intent.relabelHop f))
  | .file p c v => .file p (f c) (v.map (Intent.relabelHop f))
  | .unmodeled c v => .unmodeled (g c) (v.map (Intent.relabelHop f))

theorem relabelSym_denote (f g : Nat → Nat) (o : SymOutcome) (r : HttpRequest) :
    (relabelSym f g o).denote r = Intent.relabel f g (o.denote r) := by
  cases o <;> rfl

def relabelTree (f g : Nat → Nat) (t : Tree SymOutcome) : Tree SymOutcome :=
  t.bind fun o => .leaf (relabelSym f g o)

/-- The requests whose outcomes differ once the context ids are renamed by the tables. -/
def directivesTree (t1 t2 : Tree SymOutcome) (table1 table2 : List (Nat × Nat)) : Tree Bool :=
  diffTree (relabelTree (Intent.lookupCtx table1) (Intent.lookupCtx table1) t1)
    (relabelTree (Intent.lookupCtx table2) (Intent.lookupCtx table2) t2)

/-- The requests that do not go from `a` to `b`, and change by more than their directives. -/
def replaceTree (t1 t2 : Tree SymOutcome) (a b : NgAnswer) : Tree Bool :=
  t1.bind fun o1 => t2.bind fun o2 =>
    (unsafeOut (Intent.coversAny [a]) (some (fileSafety [a])) o1).bind fun u1 =>
    (unsafeOut (Intent.coversAny [b]) (some (fileSafety [b])) o2).bind fun u2 =>
      if !u1 && !u2 then .leaf false
      else differ (relabelSym (fun _ => 0) id o1) (relabelSym (fun _ => 0) id o2)

/-- A request, and its outcomes. -/
def NginxPrepared.show (P : NginxPrepared) (x : Option SymHttpRequest) : Entries :=
  match x with
  | none => []
  | some r => [("request", requestJson r), ("old", outcomeJson (evalServers P.old r.toHttpRequest)),
      ("new", outcomeJson (evalServers P.new r.toHttpRequest))]

/-- The search for a request of `set` to which V1 (`ofV1`), or V2, gives none of the outcomes. -/
def NginxPrepared.decides (P : NginxPrepared) (ofV1 : Bool) (set : HttpReqSet)
    (allowed : List NgAnswer) : Tree.Search :=
  lookIn set (decidesTree (if ofV1 then P.t1 else P.t2) allowed)

/-- The search for a request of `set` whose outcome changes. -/
def NginxPrepared.change (P : NginxPrepared) (set : HttpReqSet) : Tree.Search :=
  (searchRegionsCached P set []).effect

/-- A finding, and whether the searches that it comes from are settled. -/
abbrev Checked := Finding × Bool

/-- A claim that no request is found. -/
def noneFound (P : NginxPrepared) (name : String) (s : Tree.Search) (extra : Entries := []) : Checked :=
  ({ name, ok := (foundIn s).isNone, shown := extra ++ P.show (foundIn s) }, isSettled s)

def NginxPrepared.part (P : NginxPrepared) (name : String) (set : HttpReqSet)
    (allowed : List NgAnswer) : Checked :=
  noneFound P name (P.decides false set allowed)

/-- A claim about the outcomes of one search, for the report: whether it holds, which list of
    outcomes it is about, and the request found. -/
def NginxPrepared.claimJson (P : NginxPrepared) (list : String) (s : Tree.Search) : Json :=
  Json.mkObj ([("holds", toJson (foundIn s).isNone), ("allowed", toJson list)] ++ P.show (foundIn s))

/-- The claims of a partial change, in one finding: the three forms of `docs/nginx-intent.md`.
    `baseline` and `safety` are the claims of the form that the report shows. -/
def NginxPrepared.partialChange (P : NginxPrepared) (set : HttpReqSet) (before after : List NgAnswer) :
    Checked :=
  let v1 := P.decides true set before
  let v2 := P.decides false set after
  let v1b := P.decides true set (before ++ after)
  let v2b := P.decides false set (before ++ after)
  let rep : Option Tree.Search := (Intent.replacement before after).map fun (a, b) =>
    lookIn set (replaceTree P.t1 P.t2 a b)
  let repOk := match rep with
    | none => false
    | some s => (foundIn s).isNone
  let o1 := (foundIn v1).isNone
  let o2 := (foundIn v2).isNone
  let (first, second) :=
    if o1 && !o2 then (("from", v1), ("both", v2b))
    else if o2 && !o1 then (("both", v1b), ("to", v2))
    else (("from", v1), ("to", v2))
  ({ name := "partial"
     ok := (o1 && (foundIn v2b).isNone) || (o2 && (foundIn v1b).isNone) || repOk
     shown := [("baseline", P.claimJson first.1 first.2), ("safety", P.claimJson second.1 second.2),
       ("replacement", toJson (!o1 && !o2 && repOk))] },
   [v1, v2, v1b, v2b].all isSettled && (rep.map isSettled).getD true)

/-- The claims of one change, then its effect. -/
def NginxPrepared.changeChecks (P : NginxPrepared) (n : Nat) (c : NgChange) : List Checked :=
  let r := c.region n
  let claims := match c.claim with
    | .directives t1 t2 => [noneFound P "directives" (lookIn r (directivesTree P.t1 P.t2 t1 t2))]
    | .outcomes before after =>
      if c.isPartial then [P.partialChange r before after]
      else [noneFound P "baseline" (P.decides true r before) [("allowed", toJson "from")],
        noneFound P "safety" (P.decides false r after) [("allowed", toJson "to")]]
  let effect := P.change r
  claims ++ [({ name := "effectiveness", ok := (foundIn effect).isSome, shown := P.show (foundIn effect) },
    isSettled effect)]

/-- One finding for the parts of an invariant: the request shown is the first one found. -/
def NginxPrepared.invariant (P : NginxPrepared) (within : HttpReqSet → HttpReqSet) (i : NgInvariant) :
    Checked :=
  let found := i.parts.map fun p => P.decides false (within p.1) p.2
  ({ name := "invariant", ok := found.all fun s => (foundIn s).isNone
     shown := P.show (found.findSome? foundIn) }, found.all isSettled)

def NginxPrepared.intentChecks (P : NginxPrepared) : NgIntent → List Checked
  | .changes cs invariants =>
    let n := P.old.length
    let regression := P.change (SymSet.diff (Intent.possible n) (Intent.anyOf (cs.map (NgChange.region n))))
    cs.flatMap (P.changeChecks n) ++ invariants.map (P.invariant (SymSet.inter (Intent.possible n))) ++
      [noneFound P "non_regression" regression]
  | .delta d invariants =>
    let witness := lookIn (SymSet.inter d.region d.witnessRegion)
      (P.t1.bind fun o1 => P.t2.bind fun o2 => visiblyDiffer o1 o2)
    let regression := P.change (SymSet.compl d.region)
    (d.parts.map fun p => P.part "delta_safety" p.1 p.2) ++
      ((invariants.flatMap NgInvariant.parts).map fun p => P.part "invariant" p.1 p.2) ++
      [({ name := "effectiveness", ok := (foundIn witness).isSome, shown := P.show (foundIn witness) },
          isSettled witness),
       noneFound P "non_regression" regression]

/-- The answer to an Nginx intent: `CliSpec.nginxIntent_complete`. -/
def answerNginxIntent (P : NginxPrepared) (i : NgIntent) : Entries :=
  let checks := P.intentChecks i
  if checks.all (·.2) then intentEntries (checks.map (·.1)) else unsupported (nginxReason P.old P.new)

/-! ### Static fragment of the Nginx intents

  The same searches as `intentChecks`, each replaced by `Tree.static` of the tree that it explores:
  `lookIn set t` by `lookStatic set t`, and `change set`, a pass over the boxes of the difference
  when `nginxEquivFragment` holds, by `plainTree` of the region. -/

/-- The search `lookIn set t` is static. -/
def lookStatic (set : HttpReqSet) (t : Tree Bool) : Bool := (onlyIn sendable (onlyIn set t)).static

/-- The test of a region on the boxes of the difference asks nothing of the environment. -/
def regionPlain (set : HttpReqSet) : Bool := plainTree (onlyIn set (.leaf true))

/-- The search of `decides` is static. -/
def decidesStatic (t : Tree SymOutcome) (set : HttpReqSet) (allowed : List NgAnswer) : Bool :=
  lookStatic set (decidesTree t allowed)

/-- The searches of the claims of one change, then of its effect, are static. -/
def changeStatic (t1 t2 : Tree SymOutcome) (n : Nat) (c : NgChange) : Bool :=
  (match c.claim with
   | .directives tab1 tab2 => lookStatic (c.region n) (directivesTree t1 t2 tab1 tab2)
   | .outcomes before after =>
     if c.isPartial then
       decidesStatic t1 (c.region n) before && decidesStatic t2 (c.region n) after &&
         decidesStatic t1 (c.region n) (before ++ after) &&
         decidesStatic t2 (c.region n) (before ++ after) &&
         match Intent.replacement before after with
         | none => true
         | some (a, b) => lookStatic (c.region n) (replaceTree t1 t2 a b)
     else decidesStatic t1 (c.region n) before && decidesStatic t2 (c.region n) after) &&
  regionPlain (c.region n)

/-- The searches of the parts of an invariant are static. -/
def invariantStatic (t2 : Tree SymOutcome) (within : HttpReqSet → HttpReqSet) (i : NgInvariant) : Bool :=
  i.parts.all fun p => decidesStatic t2 (within p.1) p.2

/-- The searches of `intentChecks` are static. -/
def intentStatic (n : Nat) (t1 t2 : Tree SymOutcome) : NgIntent → Bool
  | .changes cs invariants =>
    cs.all (changeStatic t1 t2 n) &&
      invariants.all (invariantStatic t2 (SymSet.inter (Intent.possible n))) &&
      regionPlain (SymSet.diff (Intent.possible n) (Intent.anyOf (cs.map (NgChange.region n))))
  | .delta d invariants =>
    d.parts.all (fun p => decidesStatic t2 p.1 p.2) &&
      (invariants.flatMap NgInvariant.parts).all (fun p => decidesStatic t2 p.1 p.2) &&
      lookStatic (SymSet.inter d.region d.witnessRegion)
        (t1.bind fun o1 => t2.bind fun o2 => visiblyDiffer o1 o2) &&
      regionPlain (SymSet.compl d.region)

/-- **Static fragment, Nginx intents.** The search of a difference between the two lists of servers
    is static, and so are the searches of every claim of the intent: computed from the locations and
    the intent, without any exploration. -/
def nginxIntentFragment (old new : List (List LocationBlock)) (i : NgIntent) : Bool :=
  nginxEquivFragment old new && intentStatic old.length (serversTree 0 old) (serversTree 0 new) i

/-! ### Python -/

open DiffProve.Python (Val Ty CmpOp Expr Stmt Fn Prog)
open DiffProve.PyCheck (Endpoint Change Problem Status)

def int (j : Json) : Decode Int := j.getInt?

def pyTy (j : Json) : Decode Ty := do
  match ← str j with
  | "int" => pure .int
  | "bool" => pure .bool
  | "str" => pure .str
  | other => throw s!"unknown Python type `{other}`"

/-- `5`, `true`, `"text"`: the JSON type gives the Python type. -/
def pyVal (j : Json) : Decode Val :=
  match j with
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | _ => .int <$> int j

def valJson : Val → Json
  | .int n => toJson n
  | .bool b => toJson b
  | .str s => toJson s

def cmpOp (j : Json) : Decode CmpOp := do
  match ← str j with
  | "<" => pure .lt
  | "<=" => pure .le
  | ">" => pure .gt
  | ">=" => pure .ge
  | "==" => pure .eq
  | "!=" => pure .ne
  | other => throw s!"unknown comparison `{other}`"

/-- `["lit", v]`, `["var", x]`, `["neg", a]`, `["add", a, b]`, `["sub", a, b]`, `["mul", a, b]`,
    `["floordiv", a, k]`, `["mod", a, k]`, `["min", a, b]`, `["max", a, b]`, `["not", a]`,
    `["and", a, b]`, `["or", a, b]`, `["cmp", op, a, b]`, `["ite", c, t, e]`, `["call", j, [a, ...]]` -/
def pyExpr : Nat → Json → Decode Expr
  | 0, _ => throw "expression nested too deep"
  | fuel + 1, j => do
    let e := pyExpr fuel
    match ← tagged j with
    | ("lit", [v]) => .lit <$> pyVal v
    | ("var", [x]) => .var <$> str x
    | ("neg", [a]) => .neg <$> e a
    | ("add", [a, b]) => pure (.add (← e a) (← e b))
    | ("sub", [a, b]) => pure (.sub (← e a) (← e b))
    | ("mul", [a, b]) => pure (.mul (← e a) (← e b))
    | ("floordiv", [a, k]) => pure (.fdiv (← e a) (← int k))
    | ("mod", [a, k]) => pure (.fmod (← e a) (← int k))
    | ("min", [a, b]) => pure (.min (← e a) (← e b))
    | ("max", [a, b]) => pure (.max (← e a) (← e b))
    | ("not", [a]) => .not <$> e a
    | ("and", [a, b]) => pure (.and (← e a) (← e b))
    | ("or", [a, b]) => pure (.or (← e a) (← e b))
    | ("cmp", [op, a, b]) => pure (.cmp (← cmpOp op) (← e a) (← e b))
    | ("ite", [c, t, f]) => pure (.ite (← e c) (← e t) (← e f))
    | ("call", [fn, args]) => pure (.call (← nat fn) (← listOf e args))
    | (name, _) => throw s!"unknown expression `{name}`, or wrong number of arguments"

/-- `["return", e]`, `["assign", x, e, rest]`, `["if", c, then, else]` -/
def pyStmt : Nat → Json → Decode Stmt
  | 0, _ => throw "statement nested too deep"
  | fuel + 1, j => do
    let e := pyExpr maxNesting
    match ← tagged j with
    | ("return", [a]) => .ret <$> e a
    | ("assign", [x, a, rest]) => pure (.assign (← str x) (← e a) (← pyStmt fuel rest))
    | ("if", [c, t, f]) => pure (.cond (← e c) (← pyStmt fuel t) (← pyStmt fuel f))
    | (name, _) => throw s!"unknown statement `{name}`, or wrong number of arguments"

def pyParams (j : Json) : Decode (List (String × Ty)) :=
  listOf (fun p => do
    match (← p.getArr?).toList with
    | [x, ty] => pure (← str x, ← pyTy ty)
    | _ => throw "a parameter is a pair [name, type]") j

def pyFn (j : Json) : Decode Fn := do
  checkKeys "a function" ["name", "params", "ret", "body"] j
  pure { name := ← required j "name" str, params := ← required j "params" pyParams,
         ret := ← required j "ret" pyTy, body := ← required j "body" (pyStmt maxNesting) }

def pyProg (j : Json) : Decode Prog := listOf pyFn j

def pyEndpoint (j : Json) : Decode Endpoint := do
  pure { params := ← required j "params" pyParams, j1 := ← required j "old_index" nat,
         j2 := ← required j "new_index" nat }

def intPair (j : Json) : Decode (Int × Int) := do
  match (← j.getArr?).toList with
  | [lo, hi] => pure (← int lo, ← int hi)
  | _ => throw "expected a pair of integers"

def pyChange (j : Json) : Decode Change := do
  checkKeys "a changed endpoint"
    ["name", "params", "old_index", "new_index", "valid", "unchanged", "range", "baseline", "exact"] j
  let e := pyExpr maxNesting
  pure { ep := ← pyEndpoint j, valid := ← required j "valid" e, unchanged := ← required j "unchanged" e,
         range := ← optional j "range" (nullable intPair) none,
         baseline := ← optional j "baseline" (nullable intPair) none,
         exact := ← optional j "exact" (nullable e) none }

def statusJson : Status → Json
  | .proved => Json.mkObj [("status", "proved")]
  | .witness x => Json.mkObj [("status", "proved"), ("input", Json.arr (x.map valJson).toArray)]
  | .counterexample x => Json.mkObj [("status", "counterexample"), ("input", Json.arr (x.map valJson).toArray)]
  | .ineffective => Json.mkObj [("status", "ineffective")]
  | .unsupported r => Json.mkObj [("status", "unsupported"), ("reason", toJson r)]

/-- The names of the obligations of a changed endpoint, in the order of `PyCheck.checkChange`. -/
def changeObligations : List String := ["range", "exact", "baseline", "effectiveness", "non_regression"]

/-- `certified` is printed when `PyCheck.certifies` holds, `counterexample` when an obligation is
    refuted, and `unsupported` otherwise. Each obligation is decided once: `PyCheck.check` lists
    those of each changed endpoint, in the order of `changeObligations`, then one for each untouched
    endpoint. -/
def answerPython (P : Problem) (changes untouched : List String) : Entries :=
  let statuses := DiffProve.PyCheck.check P
  let labels := (P.changes.zip changes).flatMap (fun (_, name) => changeObligations.map (name, ·)) ++
    (P.untouched.zip untouched).map fun (_, name) => (name, "untouched")
  let entries := (labels.zip statuses).map fun ((name, ob), s) =>
    Json.mkObj [("endpoint", toJson name), ("obligation", toJson ob), ("result", statusJson s)]
  let obligations := ("obligations", Json.arr entries.toArray)
  if statuses.all Status.ok then [("status", toJson "certified"), obligations]
  else if statuses.any Status.refutes then [("status", toJson "counterexample"), obligations]
  else
    let reason := (statuses.findSome? fun | .unsupported r => some r | _ => none).getD "unsupported"
    [("status", toJson "unsupported"), ("reason", toJson reason), obligations]

/-! ## 5. Requests -/

/-- A decoded request: everything that its answer depends on. -/
inductive Request where
  | firewall (stateful : Bool) (main : String) (old new : Ruleset) (q : FirewallQuery)
  /-- An intent about the built-in chain `main` of two rulesets. -/
  | firewallIntent (stateful : Bool) (main : String) (old new : Ruleset) (i : Intent.FwIntent)
      (allowed : Bool)
  | nginx (evolution : Bool) (old new : List (List LocationBlock)) (delta : HttpReqSet)
      (spec : OutcomeSpec) (witness : Option HttpReqSet)
  /-- An intent about two lists of servers. -/
  | nginxIntent (old new : List (List LocationBlock)) (i : Intent.NgIntent)
  /-- A problem, with the names of its changed and untouched endpoints. -/
  | python (P : Problem) (changes untouched : List String)
  /-- The value of one function of a program on some arguments, for the differential tests of the
      embedding against CPython. -/
  | pythonEval (p : Prog) (index : Nat) (inputs : List (List Val))

def decodeFirewall (rs : Json → Decode Ruleset) (j : Json) (stateful : Bool) : Decode Request := do
  let evolution ← isEvolution j ["main"] ["valid", "state_changes", "compare"]
  let (main, old, new) ← firewallRulesetsBy rs j
  let q ← firewallQuery j evolution
  pure (.firewall stateful main old new q)

def decodeFirewallIntent (rs : Json → Decode Ruleset) (j : Json) : Decode Request := do
  checkKeys "a `firewall_intent` request" ["kind", "stateful", "main", "old", "new", "intent"] j
  let stateful ← optional j "stateful" bool false
  let (main, old, new) ← firewallRulesetsBy rs j
  let (i, allowed) ← required j "intent" (firewallIntent main old new)
  pure (.firewallIntent stateful main old new i allowed)

def decodeNginx (j : Json) : Decode Request := do
  let evolution ← isEvolution j [] []
  let old ← required j "old" (listOf (listOf location))
  let new ← required j "new" (listOf (listOf location))
  let delta ← if evolution then required j "delta" requestRegion else pure SymSet.empty
  let spec : OutcomeSpec ← if evolution then
      required j "safety" (listOf (obligation requestRegion outcome))
    else pure []
  let witness ← optional j "witness_region" (fun r => some <$> requestRegion r) none
  pure (.nginx evolution old new delta spec witness)

def decodeNginxIntent (j : Json) : Decode Request := do
  checkKeys "an `nginx_intent` request" ["kind", "old", "new", "intent"] j
  let old ← required j "old" (listOf (listOf location))
  let new ← required j "new" (listOf (listOf location))
  pure (.nginxIntent old new (← required j "intent" (nginxIntent old new)))

def decodePython (j : Json) : Decode Request := do
  checkKeys "a Python request" ["kind", "old", "new", "changes", "untouched"] j
  let P : Problem := {
    prog1 := ← required j "old" pyProg, prog2 := ← required j "new" pyProg,
    changes := ← required j "changes" (listOf pyChange),
    untouched := ← optional j "untouched" (listOf pyEndpoint) [] }
  let names (key : String) : List String :=
    match (j.getObjVal? key).toOption.bind (·.getArr?.toOption) with
    | some arr => arr.toList.map fun c => ((c.getObjValAs? String "name").toOption.getD "")
    | none => []
  pure (.python P (names "changes") (names "untouched"))

def decodePythonEval (j : Json) : Decode Request := do
  checkKeys "a Python evaluation" ["kind", "program", "index", "inputs"] j
  let p ← required j "program" pyProg
  let index ← required j "index" nat
  let inputs ← required j "inputs" (listOf (listOf pyVal))
  pure (.pythonEval p index inputs)

/-- A request, with its firewall rulesets decoded by `rs`. -/
def decodeBy (rs : Json → Decode Ruleset) (j : Json) : Decode Request := do
  match ← required j "kind" str with
  | "firewall" => decodeFirewall rs j false
  | "firewall_stateful" => decodeFirewall rs j true
  | "firewall_intent" => decodeFirewallIntent rs j
  | "nginx" => decodeNginx j
  | "nginx_intent" => decodeNginxIntent j
  | "python" => decodePython j
  | "python_eval" => decodePythonEval j
  | other => throw s!"unknown kind `{other}`"

/-- A request, with its rulesets in full. -/
def decode (j : Json) : Decode Request := decodeBy ruleset j

/-- The answer to a decoded request. Its status is related to the request by the theorems of
    `CliSpec.lean`. -/
def answer : Request → Entries
  | .firewall stateful main old new q => (answerFirewall (prepareFirewall main old new stateful) q []).1
  | .firewallIntent stateful main old new i allowed =>
    answerIntentPar (prepareFirewall main old new stateful) stateful main old new i allowed
  | .nginx evolution old new delta spec witness =>
    answerNginx (prepareNginx old new) evolution delta spec witness
  | .nginxIntent old new i => answerNginxIntent (prepareNginx old new) i
  | .python P changes untouched => answerPython P changes untouched
  | .pythonEval p index inputs =>
    -- `null` is an error
    let values := inputs.map fun args => ((p.call index args).map valJson).getD Json.null
    [("status", toJson "values"), ("values", Json.arr values.toArray)]

def run (j : Json) : Decode Entries := (decode j).map answer

/-- The static fragment of the request: `firewallFragment`, `firewallIntentFragment`,
    `nginxFragment` or `nginxIntentFragment`; `false` for the Python kinds. On it, the answer is never `unsupported`
    (`CliSpec.run_complete_fragment`). -/
def Request.fragment : Request → Bool
  | .firewall stateful main old new _ => firewallFragment main old new stateful
  | .firewallIntent stateful main old new i _ => firewallIntentFragment stateful main old new i
  | .nginx evolution old new delta spec witness => nginxFragment evolution old new delta spec witness
  | .nginxIntent old new i => nginxIntentFragment old new i
  | _ => false

/-! ## 6. Serve mode -/

/-- The evaluations kept by the serve mode, the most recent first. Each entry holds the decoded inputs
    that it was computed from, and the searches already made on it. The inputs of every request are
    decoded (from the request, or kept from a definition of the session, `Session`), and an entry is
    reused only when its decoded inputs are equal to them
    (`DecidableEq`), so an entry is always the evaluation of the inputs of the request
    (`ServeCache.Valid`, `lookupNginx_eq`, `lookupFirewall_fst`). -/
abbrev FirewallCache := List (Bool × FirewallPrepared × FirewallMemo)

abbrev NginxCache := List NginxPrepared

structure ServeCache where
  firewall : FirewallCache := []
  nginx    : NginxCache := []

/-- How many evaluations the serve mode keeps. -/
def cacheSize : Nat := 2

def nginxCacheSize : Nat := 4

/-- `decide (a = b)`, which does not compare the two rulesets when they are one value in memory, as a
    ruleset of a serve session that several requests name (`sameRuleset_eq`). -/
def sameRuleset (a b : Ruleset) : Bool :=
  withPtrEq a b (fun _ => decide (a = b)) decide_eq_true

theorem sameRuleset_eq (a b : Ruleset) : sameRuleset a b = decide (a = b) := rfl

/-- A cached firewall evaluation is for these inputs. -/
def FirewallPrepared.isFor (p : FirewallPrepared) (stateful : Bool) (s : Bool) (main : String)
    (old new : Ruleset) : Bool :=
  s == stateful && p.main == main && sameRuleset p.old old && sameRuleset p.new new

/-- A cached Nginx evaluation is for these inputs. -/
def NginxPrepared.isFor (p : NginxPrepared) (old new : List (List LocationBlock)) : Bool :=
  decide (p.old = old) && decide (p.new = new)

/-- The cached Nginx evaluation of `old` and `new`, or a new one. -/
def lookupNginx (cache : NginxCache) (old new : List (List LocationBlock)) : NginxPrepared :=
  (cache.find? (·.isFor old new)).getD (prepareNginx old new)

/-- The cached firewall evaluation of the inputs, with its searches, or a new one. -/
def lookupFirewall (cache : FirewallCache) (stateful : Bool) (main : String) (old new : Ruleset) :
    FirewallPrepared × FirewallMemo :=
  match cache.find? (fun (s, p, _) => p.isFor stateful s main old new) with
  | some (_, p, memo) => (p, memo)
  | none => (prepareFirewall main old new stateful, [])

/-- Every search of the memo is the search of its region in `p`. -/
def MemoValid (p : FirewallPrepared) (memo : FirewallMemo) : Prop :=
  ∀ e ∈ memo, e.2.2.get = p.searchBy e.1 e.2.1

/-- Every cached evaluation is the evaluation of the inputs that it stores, and every search kept
    with it is the search of its region in that evaluation. -/
def ServeCache.Valid (cache : ServeCache) : Prop :=
  (∀ p ∈ cache.nginx, p = prepareNginx p.old p.new) ∧
  (∀ e ∈ cache.firewall, e.2.1 = prepareFirewall e.2.1.main e.2.1.old e.2.1.new e.1 ∧
    MemoValid e.2.1 e.2.2)

theorem ServeCache.valid_empty : ServeCache.Valid {} := by
  constructor <;> intro _ h <;> cases h

theorem prepareNginx_old (old new : List (List LocationBlock)) : (prepareNginx old new).old = old := rfl
theorem prepareNginx_new (old new : List (List LocationBlock)) : (prepareNginx old new).new = new := rfl

theorem prepareFirewall_inputs (main : String) (old new : Ruleset) (stateful : Bool) :
    (prepareFirewall main old new stateful).main = main ∧ (prepareFirewall main old new stateful).old = old ∧
      (prepareFirewall main old new stateful).new = new := ⟨rfl, rfl, rfl⟩

/-- A lookup in a valid cache gives the evaluation of the inputs of the request. -/
theorem lookupNginx_eq {cache : NginxCache} (hv : ∀ p ∈ cache, p = prepareNginx p.old p.new)
    (old new : List (List LocationBlock)) : lookupNginx cache old new = prepareNginx old new := by
  unfold lookupNginx
  cases hf : cache.find? (·.isFor old new) with
  | none => rfl
  | some p =>
    have hmem := List.mem_of_find?_eq_some hf
    have hfor := List.find?_some hf
    simp only [NginxPrepared.isFor, Bool.and_eq_true, decide_eq_true_eq] at hfor
    simp only [Option.getD_some]
    rw [hv p hmem, hfor.1, hfor.2]

theorem lookupFirewall_fst {cache : FirewallCache}
    (hv : ∀ e ∈ cache, e.2.1 = prepareFirewall e.2.1.main e.2.1.old e.2.1.new e.1 ∧
      MemoValid e.2.1 e.2.2)
    (stateful : Bool) (main : String) (old new : Ruleset) :
    (lookupFirewall cache stateful main old new).1 = prepareFirewall main old new stateful := by
  unfold lookupFirewall
  cases hf : cache.find? (fun (s, p, _) => p.isFor stateful s main old new) with
  | none => rfl
  | some e =>
    obtain ⟨s, p, memo⟩ := e
    have hmem := List.mem_of_find?_eq_some hf
    have hfor := List.find?_some hf
    simp only [FirewallPrepared.isFor, sameRuleset_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfor
    obtain ⟨⟨⟨hs, hm⟩, ho⟩, hn⟩ := hfor
    have := (hv _ hmem).1
    simp only at this ⊢
    rw [this, hm, ho, hn, hs]

/-- As `answer`, with the evaluation of the firewall rulesets or Nginx servers of the request taken
    from the cache when a previous request had equal decoded inputs, and the new cache. -/
def answerCached (cache : ServeCache) : Request → Entries × ServeCache
  | .nginx evolution old new delta spec witness =>
    let prepared := lookupNginx cache.nginx old new
    let nginx := (prepared :: cache.nginx.filter (!·.isFor old new)).take nginxCacheSize
    (answerNginx prepared evolution delta spec witness, { cache with nginx })
  | .firewall stateful main old new q =>
    let found := lookupFirewall cache.firewall stateful main old new
    let answered := answerFirewall found.1 q found.2
    let firewall := ((stateful, found.1, answered.2) ::
      cache.firewall.filter (fun (s, p, _) => !p.isFor stateful s main old new)).take cacheSize
    (answered.1, { cache with firewall })
  | r => (answer r, cache)

/-- As `run`, with the cache of `answerCached`. -/
def runCached (cache : ServeCache) (j : Json) : Decode (Entries × ServeCache) :=
  (decode j).map (answerCached cache)

/-! ### Sessions

  A serve session also keeps the last rulesets that the client defined in it, with a request
  `{"kind": "define", "name": n, "ruleset": r}`. Each is kept with the JSON value `r` that the client
  sent and the ruleset decoded from it (`Session.Valid`). A later request of the session may give the
  name `n`, a string, in place of a ruleset: it stands for the value `r` (`Session.source`), and its
  answer is that of the request with `r` in its place (`CliSpec.runSession_fst`). A name that the
  session does not define is not a ruleset, and the request gets an error. -/

/-- The rulesets defined in a session, the most recent first: name, JSON value sent, decoded value. -/
abbrev Defined := List (String × Json × Ruleset)

/-- How many defined rulesets a session keeps. -/
def definedSize : Nat := 16

structure Session where
  cache   : ServeCache := {}
  defined : Defined := []

/-- The cache is valid, and every defined ruleset is the decoding of the value that the client sent. -/
def Session.Valid (s : Session) : Prop :=
  s.cache.Valid ∧ ∀ d ∈ s.defined, ruleset d.2.1 = .ok d.2.2

/-- The value that a ruleset of a request stands for: the value defined under its name if it is a name
    defined in the session, else itself. -/
def Session.source (s : Session) : Json → Json
  | .str n => match s.defined.find? (·.1 == n) with
    | some d => d.2.1
    | none => .str n
  | j => j

/-- The decoder of the rulesets of the requests of a session: a defined name gives its decoded value,
    without decoding it again; anything else is decoded by `ruleset`. -/
def Session.rulesetOf (s : Session) : Json → Decode Ruleset
  | .str n => match s.defined.find? (·.1 == n) with
    | some d => pure d.2.2
    | none => ruleset (.str n)
  | j => ruleset j

/-- Whether a request is a definition. -/
def isDefine (j : Json) : Bool :=
  match j.getObjValAs? String "kind" with
  | .ok "define" => true
  | _ => false

/-- The definition of a ruleset. -/
def define (s : Session) (j : Json) : Decode (Entries × Session) :=
  match checkKeys "a `define` request" ["kind", "name", "ruleset"] j, required j "name" str,
      required j "ruleset" pure with
  | .ok _, .ok name, .ok source =>
    match ruleset source with
    | .ok value => .ok ([("status", toJson "defined"), ("name", toJson name)],
        { s with defined := ((name, source, value) :: s.defined.filter (·.1 != name)).take definedSize })
    | .error e => .error s!"ruleset: {e}"
  | .error e, _, _ => .error e
  | _, .error e, _ => .error e
  | _, _, .error e => .error e

/-- As `runCached`, with the rulesets defined in the session: the answer to one line of a session. -/
def runSession (s : Session) (j : Json) : Decode (Entries × Session) :=
  if isDefine j then define s j
  else (decodeBy s.rulesetOf j).map fun r =>
    let answered := answerCached s.cache r
    (answered.1, { s with cache := answered.2 })

end DiffProve.Cli

/-- Answer one request for each line of the standard input, with one line each, until its end.
    A malformed request gets an `error` answer, and the next lines are still answered. -/
partial def serve (session : DiffProve.Cli.Session) : IO UInt32 := do
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  if line.isEmpty then return 0
  if line.trimAscii.isEmpty then return ← serve session
  let start ← IO.monoMsNow
  let failed (message : String) : DiffProve.Cli.Entries :=
    [("status", Lean.toJson "error"), ("reason", Lean.toJson message)]
  let (entries, session) : DiffProve.Cli.Entries × DiffProve.Cli.Session :=
    match Lean.Json.parse line >>= DiffProve.Cli.runSession session with
    | .ok (entries, session) => (if entries.isEmpty then failed "no answer" else entries, session)
    | .error message => (failed message, session)
  -- The length is read first, so that the time covers the whole evaluation
  let size := entries.length
  let elapsed := (← IO.monoMsNow) - start
  let stdout ← IO.getStdout
  if size > 0 then
    stdout.putStrLn (Lean.Json.mkObj (entries ++ [("elapsed_ms", Lean.toJson elapsed)])).compress
  stdout.flush
  serve session

/-- Exit code 0 for any answer to a well-formed request, 2 for a malformed one. With `--serve`,
    one request per line, and exit code 0 at the end of the input. With `--fragment`, the answer
    also has the key `fragment`: whether the decoded request is in its static fragment
    (`Request.fragment`), `null` if it does not decode. -/
def main (args : List String) : IO UInt32 := do
  if args == ["--serve"] then return ← serve {}
  let start ← IO.monoMsNow
  let input ← (← IO.getStdin).readToEnd
  let result := Lean.Json.parse input >>= DiffProve.Cli.run
  let (entries, code) : DiffProve.Cli.Entries × UInt32 := match result with
    | .ok entries => (entries, 0)
    | .error message => ([("status", Lean.toJson "error"), ("reason", Lean.toJson message)], 2)
  -- The length is read first, so that the time covers the whole evaluation
  if entries.isEmpty then return 2
  let elapsed := (← IO.monoMsNow) - start
  let fragment : DiffProve.Cli.Entries :=
    if args == ["--fragment"] then
      let decoded := (Lean.Json.parse input).toOption.bind fun j => (DiffProve.Cli.decode j).toOption
      [("fragment", Lean.toJson (decoded.map DiffProve.Cli.Request.fragment))]
    else []
  IO.println (Lean.Json.mkObj (entries ++ fragment ++ [("elapsed_ms", Lean.toJson elapsed)])).compress
  return code

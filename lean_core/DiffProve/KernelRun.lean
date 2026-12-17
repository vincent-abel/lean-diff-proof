/-
  DiffProve.KernelRun
  -------------------
  What the engine `kernel` of `lean-diff-proof verify` proves about a request that it gives to
  the checker evaluated by the Lean kernel (`symbolic.kernel_run`): the generated file holds the
  JSON request `req` as a Lean term, and one theorem, proved by `decide +kernel`, gives the status of
  `run req` and the verdicts of its obligations (`verdicts`). From it:
    - `run_sound_of`: `certified` gives `Holds req`, the meaning of the decoded request
      (`CliSpec.run_sound`, through `firewallIntent_complete` or `nginxIntent_complete`);
    - `run_refutes_of`: `counterexample` gives `¬ Holds req`.
  The values of the theorem come from an untrusted hint (the same checker, run by the interpreter of
  the elaborator): the kernel checks them, so a wrong hint is a failed proof, never a wrong verdict.

  When the answer is `counterexample`, each packet or request that the hint shows for a rejected
  obligation is checked by the kernel too: `FwCounterexample`, `NgCounterexample` and, for an Nginx
  intent with a `delta`, `NgDeltaCounterexample` say that it is valid (a client can send it), that it
  is in the region of the obligation, and that the versions decide it as the obligation forbids, for
  the intent decoded from `req`. They are proved by `fwCounterexample_of`, `ngCounterexample_of` and
  `ngDeltaCounterexample_of` from a boolean test evaluated by `decide +kernel`.
-/

import DiffProve.CliSpec

namespace DiffProve.Cli

open Lean (Json)
open DiffProve.Network

/-- The booleans of one obligation of an answer: `holds`, then `empty`, `replacement`, and the
    `holds` of the claims `baseline` and `safety` of a partial Nginx change; `none` when the
    obligation has no such field. -/
def obligationVerdicts (o : Json) : List (Option Bool) :=
  [(o.getObjValAs? Bool "holds").toOption, (o.getObjValAs? Bool "empty").toOption,
   (o.getObjValAs? Bool "replacement").toOption,
   ((o.getObjVal? "baseline").bind (·.getObjValAs? Bool "holds")).toOption,
   ((o.getObjVal? "safety").bind (·.getObjValAs? Bool "holds")).toOption]

/-- The booleans of each obligation of an answer, in their order. -/
def verdicts (entries : Entries) : List (List (Option Bool)) :=
  match entries.lookup "obligations" with
  | some (.arr items) => items.toList.map obligationVerdicts
  | _ => []

/-- The status and the verdicts of the answer to a request, if it is decoded. -/
def kernelAnswer (j : Json) : Option (Option String × List (List (Option Bool))) :=
  (run j).toOption.map fun e => (statusOf e, verdicts e)

theorem run_of_kernelAnswer {j : Json} {s : Option String} {v : List (List (Option Bool))}
    (h : kernelAnswer j = some (s, v)) : ∃ entries, run j = .ok entries ∧ statusOf entries = s := by
  unfold kernelAnswer at h
  cases hr : run j with
  | error e => rw [hr] at h; cases h
  | ok entries =>
    rw [hr] at h
    simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨entries, rfl, h.1⟩

/-- **Certified by the kernel.** The request holds. -/
theorem run_sound_of {j : Json} {v : List (List (Option Bool))}
    (h : kernelAnswer j = some (some "certified", v)) : Holds j := by
  obtain ⟨entries, hr, hs⟩ := run_of_kernelAnswer h
  exact run_sound hr hs

/-- **Refuted by the kernel.** The request does not hold. -/
theorem run_refutes_of {j : Json} {v : List (List (Option Bool))}
    (h : kernelAnswer j = some (some "counterexample", v)) : ¬ Holds j := by
  obtain ⟨entries, hr, hs⟩ := run_of_kernelAnswer h
  exact run_refutes hr hs

/-! ### Counterexamples of firewall intents -/

section Firewall

open DiffProve.Intent (FwChange FwInvariant FwIntent hookRegion unionAll Mem)

/-- The firewall intent with `changes` of a request, decoded: its chain, V1, V2, the changes, the
    invariants and `state_changes: allowed`. -/
def fwChanges (j : Json) :
    Option (String × Ruleset × Ruleset × List FwChange × List FwInvariant × Bool) :=
  match decode j with
  | .ok (.firewallIntent _ main old new (.changes cs invariants) allowed) =>
    some (main, old, new, cs, invariants, allowed)
  | _ => none

/-- An obligation of a firewall intent that one packet can break (changes and invariants are
    counted from 0). -/
inductive FwBreak where
  /-- V1 gives the packet, in the change `k`, no decision of `allowed`. -/
  | baseline (k : Nat) (allowed : List Action)
  /-- V2 gives the packet, in the change `k`, no decision of `allowed`. -/
  | safety (k : Nat) (allowed : List Action)
  /-- V2 gives the packet, in the region of the invariant `k`, another decision than it requires. -/
  | invariant (k : Nat)
  /-- The packet is outside the changes, and V1 and V2 decide it differently. -/
  | regression
  /-- The packet is where the persistent state must be kept, and V1 and V2 leave other states. -/
  | state

/-- The region of the obligation, as `Cli.FirewallPrepared.changesFindings` and `stateFindings`
    search it. -/
def FwBreak.region (main : String) (cs : List FwChange) (invariants : List FwInvariant)
    (allowed : Bool) : FwBreak → Option FirewallSym.PacketSet
  | .baseline k _ | .safety k _ => cs[k]?.map fun c => SymSet.inter (hookRegion main) c.region
  | .invariant k => invariants[k]?.map fun i => SymSet.inter (hookRegion main) i.region
  | .regression => some (SymSet.diff (hookRegion main) (unionAll (cs.map FwChange.region)))
  | .state => some ((FwIntent.changes cs invariants).keptRegion main allowed)

/-- What the versions do with the packet, which the obligation forbids. -/
def FwBreak.Shows (main : String) (old new : Ruleset) (invariants : List FwInvariant) (p : Packet) :
    FwBreak → Prop
  | .baseline _ allowed => old.eval main p ∉ allowed
  | .safety _ allowed => new.eval main p ∉ allowed
  | .invariant k => ∃ i ∈ invariants[k]?, new.eval main p ≠ i.mustBe
  | .regression => old.eval main p ≠ new.eval main p
  | .state => (old.evalFull main p).2 ≠ (new.evalFull main p).2

/-- **A firewall counterexample.** For the intent decoded from `j`, `p` is a valid packet of the
    region of the obligation `b`, and the versions decide it as `b` forbids. -/
def FwCounterexample (j : Json) (b : FwBreak) (p : Packet) : Prop :=
  match fwChanges j with
  | some (main, old, new, cs, invariants, allowed) =>
    ∃ region, b.region main cs invariants allowed = some region ∧
      ∃ hv : p.valid, Mem region p hv ∧ b.Shows main old new invariants p
  | none => False

/-- The test of `Shows`: for the persistent state, a cell that the rules read and that the
    versions leave with other values (`changedCells`). -/
def FwBreak.shows (main : String) (old new : Ruleset) (invariants : List FwInvariant) (p : Packet) :
    FwBreak → Bool
  | .baseline _ allowed => !allowed.contains (old.eval main p)
  | .safety _ allowed => !allowed.contains (new.eval main p)
  | .invariant k => (invariants[k]?).any fun i => new.eval main p != i.mustBe
  | .regression => old.eval main p != new.eval main p
  | .state => !(changedCells (testsOf old new) p (old.evalFull main p).2 (new.evalFull main p).2).isEmpty

theorem changedCells_ne {tests : List Match} {p : Packet} {a b : Persistent}
    (h : (changedCells tests p a b).isEmpty = false) : a ≠ b := by
  rintro rfl
  simp [changedCells, changedCellsOf] at h

theorem FwBreak.shows_spec {main : String} {old new : Ruleset} {invariants : List FwInvariant}
    {p : Packet} {b : FwBreak} (h : b.shows main old new invariants p = true) :
    b.Shows main old new invariants p := by
  cases b with
  | baseline k allowed => simpa [FwBreak.shows, FwBreak.Shows] using h
  | safety k allowed => simpa [FwBreak.shows, FwBreak.Shows] using h
  | invariant k =>
    simp only [FwBreak.shows, Option.any_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨i, hi, hne⟩ := h
    exact ⟨i, hi, hne⟩
  | regression => simpa [FwBreak.shows, FwBreak.Shows] using h
  | state =>
    simp only [FwBreak.shows, Bool.not_eq_true'] at h
    exact changedCells_ne h

/-- The test of `FwCounterexample`, but for the validity of the packet. -/
def fwCheck (j : Json) (b : FwBreak) (p : Packet) : Bool :=
  match fwChanges j with
  | some (main, old, new, cs, invariants, allowed) =>
    match b.region main cs invariants allowed with
    | some region =>
      if h : p.headerValid then
        SymSet.contains region (FirewallSym.StatelessPacket.ofPacket p h) &&
          b.shows main old new invariants p
      else false
    | none => false
  | none => false

theorem fwCounterexample_of {j : Json} {b : FwBreak} {p : Packet} (hv : p.valid)
    (h : fwCheck j b p = true) : FwCounterexample j b p := by
  unfold fwCheck at h
  unfold FwCounterexample
  split at h
  · next main old new cs invariants allowed _ =>
    split at h
    · next region hr =>
      simp only [hv.1, ↓reduceDIte, Bool.and_eq_true] at h
      exact ⟨region, hr, hv, (SymSet.contains_iff _ _).1 h.1, FwBreak.shows_spec h.2⟩
    · cases h
  · cases h

end Firewall

/-! ### Counterexamples of Nginx intents -/

section Nginx

open DiffProve.Http
open DiffProve.NginxSym (HttpReqSet RequestCore SymHttpRequest)
open DiffProve.Intent (NgChange NgClaim NgInvariant NgAnswer ReqMem coversAny possible anyOf relabel
  lookupCtx)

/-- The Nginx intent with `changes` of a request, decoded: V1, V2, the changes and the invariants. -/
def ngChanges (j : Json) :
    Option (List (List LocationBlock) × List (List LocationBlock) × List NgChange × List NgInvariant) :=
  match decode j with
  | .ok (.nginxIntent old new (.changes cs invariants)) => some (old, new, cs, invariants)
  | _ => none

/-- A list of outcomes of a change: `from`, `to`, or both. -/
inductive NgList where
  | before
  | after
  | both
  deriving DecidableEq, Repr

/-- The outcomes of the list, for a change of outcomes. -/
def NgList.of (c : NgChange) (l : NgList) : List NgAnswer :=
  match c.claim with
  | .outcomes v1 v2 =>
    match l with
    | .before => v1
    | .after => v2
    | .both => v1 ++ v2
  | .directives .. => []

/-- An obligation of an Nginx intent that one request can break (changes and invariants are
    counted from 0). -/
inductive NgBreak where
  /-- V1 (`ofV1`), or V2, gives the request of the change `k` no outcome of the list `l`. -/
  | decides (ofV1 : Bool) (k : Nat) (l : NgList)
  /-- V1 and V2 give the request of the change `k` other outcomes, once the context ids are
      renamed by the tables of the change (a change of directives only). -/
  | directives (k : Nat)
  /-- V2 gives the request, in a part of the invariant `k`, no outcome of that part. -/
  | invariant (k : Nat)
  /-- The request is outside the changes, and V1 and V2 give it other outcomes. -/
  | regression

/-- A request that a client can send, in a region, which `bad` holds of. -/
def NgIn (set : HttpReqSet) (bad : Prop) (r : HttpRequest) : Prop :=
  Sendable r ∧ ReqMem set r ∧ bad

/-- **An Nginx counterexample.** For the intent decoded from `j`, `s` is a request that a client
    can send, in the region of the obligation `b`, and the versions answer it as `b` forbids. -/
def NgCounterexample (j : Json) (b : NgBreak) (s : SymHttpRequest) : Prop :=
  match ngChanges j with
  | some (old, new, cs, invariants) =>
    let n := old.length
    let r := s.toHttpRequest
    match b with
    | .decides ofV1 k l => ∃ c ∈ cs[k]?,
      NgIn (c.region n) (coversAny (l.of c) (evalServers (if ofV1 then old else new) r) = false) r
    | .directives k => ∃ c ∈ cs[k]?, ∃ t1 t2, c.claim = .directives t1 t2 ∧
      NgIn (c.region n) (relabel (lookupCtx t1) (lookupCtx t1) (evalServers old r) ≠
        relabel (lookupCtx t2) (lookupCtx t2) (evalServers new r)) r
    | .invariant k => ∃ i ∈ invariants[k]?, ∃ part ∈ i.parts,
      NgIn (SymSet.inter (possible n) part.1) (coversAny part.2 (evalServers new r) = false) r
    | .regression =>
      NgIn (SymSet.diff (possible n) (anyOf (cs.map (NgChange.region n))))
        (evalServers old r ≠ evalServers new r) r
  | none => False

/-- Whether a request that a client can send is in a region. -/
def ngIn (set : HttpReqSet) (r : HttpRequest) : Bool :=
  SymSet.contains sendable (RequestCore.of r) && SymSet.contains set (RequestCore.of r)

theorem ngIn_spec {set : HttpReqSet} {r : HttpRequest} {bad : Prop} (h : ngIn set r = true)
    (hb : bad) : NgIn set bad r := by
  unfold ngIn at h
  rw [Bool.and_eq_true] at h
  exact ⟨(SymSet.contains_iff _ _).1 h.1, (SymSet.contains_iff _ _).1 h.2, hb⟩

/-- The test of `NgCounterexample`. -/
def ngCheck (j : Json) (b : NgBreak) (s : SymHttpRequest) : Bool :=
  match ngChanges j with
  | some (old, new, cs, invariants) =>
    let n := old.length
    let r := s.toHttpRequest
    match b with
    | .decides ofV1 k l => (cs[k]?).any fun c =>
      ngIn (c.region n) r && !coversAny (l.of c) (evalServers (if ofV1 then old else new) r)
    | .directives k => (cs[k]?).any fun c =>
      match c.claim with
      | .directives t1 t2 => ngIn (c.region n) r &&
        relabel (lookupCtx t1) (lookupCtx t1) (evalServers old r) !=
          relabel (lookupCtx t2) (lookupCtx t2) (evalServers new r)
      | _ => false
    | .invariant k => (invariants[k]?).any fun i => i.parts.any fun part =>
      ngIn (SymSet.inter (possible n) part.1) r && !coversAny part.2 (evalServers new r)
    | .regression =>
      ngIn (SymSet.diff (possible n) (anyOf (cs.map (NgChange.region n)))) r &&
        evalServers old r != evalServers new r
  | none => false

theorem ngCounterexample_of {j : Json} {b : NgBreak} {s : SymHttpRequest}
    (h : ngCheck j b s = true) : NgCounterexample j b s := by
  unfold ngCheck at h
  unfold NgCounterexample
  split at h
  · next old new cs invariants _ =>
    cases b with
    | decides ofV1 k l =>
      simp only [Option.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨c, hc, hin, hb⟩ := h
      exact ⟨c, hc, ngIn_spec hin hb⟩
    | directives k =>
      simp only [Option.any_eq_true] at h
      obtain ⟨c, hc, h⟩ := h
      split at h
      · next t1 t2 hclaim =>
        rw [Bool.and_eq_true, bne_iff_ne] at h
        exact ⟨c, hc, t1, t2, hclaim, ngIn_spec h.1 h.2⟩
      · cases h
    | invariant k =>
      simp only [Option.any_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨i, hi, part, hp, hin, hb⟩ := h
      exact ⟨i, hi, part, hp, ngIn_spec hin hb⟩
    | regression =>
      rw [Bool.and_eq_true, bne_iff_ne] at h
      exact ngIn_spec h.1 h.2
  · cases h

/-! ### Counterexamples of an intent with a `delta` -/

/-- V1, V2, the `delta` and the invariants of a request `nginx_intent` with a `delta`, decoded. -/
def ngDeltaIntent (j : Json) :
    Option (List (List LocationBlock) × List (List LocationBlock) × Intent.NgDelta × List NgInvariant) :=
  match decode j with
  | .ok (.nginxIntent old new (.delta d invariants)) => some (old, new, d, invariants)
  | _ => none

/-- An obligation of an Nginx intent with a `delta` that one request can break. -/
inductive NgDeltaBreak where
  /-- V2 gives the request, in the part `k` of the `delta` and of its invariants (`Intent.NgDelta.parts`
      then `NgInvariant.parts`), no outcome of that part. -/
  | part (k : Nat)
  /-- The request is outside the `delta`, and V1 and V2 give it other outcomes. -/
  | regression
  deriving DecidableEq, Repr

/-- **An Nginx counterexample of a `delta`.** For the intent decoded from `j`, `s` is a request that a
    client can send, in the region of the obligation `b`, and the versions answer it as `b` forbids. -/
def NgDeltaCounterexample (j : Json) (b : NgDeltaBreak) (s : SymHttpRequest) : Prop :=
  match ngDeltaIntent j with
  | some (old, new, d, invariants) =>
    let r := s.toHttpRequest
    match b with
    | .part k => ∃ p ∈ (d.parts ++ invariants.flatMap NgInvariant.parts)[k]?,
      NgIn p.1 (coversAny p.2 (evalServers new r) = false) r
    | .regression => NgIn (SymSet.compl d.region) (evalServers old r ≠ evalServers new r) r
  | none => False

/-- The test of `NgDeltaCounterexample`. -/
def ngDeltaCheck (j : Json) (b : NgDeltaBreak) (s : SymHttpRequest) : Bool :=
  match ngDeltaIntent j with
  | some (old, new, d, invariants) =>
    let r := s.toHttpRequest
    match b with
    | .part k => ((d.parts ++ invariants.flatMap NgInvariant.parts)[k]?).any fun p =>
      ngIn p.1 r && !coversAny p.2 (evalServers new r)
    | .regression => ngIn (SymSet.compl d.region) r && evalServers old r != evalServers new r
  | none => false

theorem ngDeltaCounterexample_of {j : Json} {b : NgDeltaBreak} {s : SymHttpRequest}
    (h : ngDeltaCheck j b s = true) : NgDeltaCounterexample j b s := by
  unfold ngDeltaCheck at h
  unfold NgDeltaCounterexample
  split at h
  · cases b with
    | part k =>
      simp only [Option.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨p, hp, hin, hb⟩ := h
      exact ⟨p, hp, ngIn_spec hin hb⟩
    | regression =>
      rw [Bool.and_eq_true, bne_iff_ne] at h
      exact ngIn_spec h.1 h.2
  · cases h

end Nginx

end DiffProve.Cli

/-
  DiffProve.CliSpec
  -----------------
  What `diffprove-check` prints, as theorems about `Cli.run` and `Cli.runCached`.

  `Holds j` is the contract that the JSON request `j` denotes, defined by decoding it
  (`Request.Holds`). The status printed for `j` is related to it by:
    - `run_sound`: `certified` implies `Holds j`;
    - `run_refutes`: `counterexample` implies `¬ Holds j`;
    - `run_complete`: unless the status is `unsupported`, it is `certified` exactly when `Holds j`.
  In serve mode, `runCached_fst` shows that the answers are those of `run`, from any valid cache,
  and `runCached_valid` that the new cache is valid.

  Contents:
    1. Status of an answer
    2. Contracts of the requests
    3. Firewall, and firewall intents (3b)
    4. Nginx, and Nginx intents (4b)
    5. Python, and the theorems on `run`
    6. Serve mode
-/

import DiffProve.Cli

namespace DiffProve.Cli

open Lean (Json toJson)
open DiffProve
open DiffProve.Http
open DiffProve.NginxSym
open DiffProve.Network (Packet Action)
open DiffProve.FirewallSym (PacketSet SafetySpec)

set_option autoImplicit false

/-! ## 1. Status of an answer -/

/-- The text of the key `status` of an answer. -/
def statusOf (entries : Entries) : Option String :=
  (entries.lookup "status").bind fun j => j.getStr?.toOption

theorem statusOf_cons (s : String) (rest : Entries) :
    statusOf (("status", toJson s) :: rest) = some s := by
  simp [statusOf, List.lookup, toJson, Json.getStr?, Except.toOption]
  rfl

theorem statusOf_unsupported (reason : String) :
    statusOf (unsupported reason) = some "unsupported" := statusOf_cons _ _

theorem statusOf_equivalence (d : Option Entries) :
    statusOf (equivalence d) = some (if d.isNone then "certified" else "counterexample") := by
  cases d <;> exact statusOf_cons _ _

theorem statusOf_entries {α : Type} (e : Evolution α) (encode : α → Entries) :
    statusOf (e.entries encode) =
      some (if e.verdict.isNone && e.witness.isSome then "certified" else "counterexample") := by
  unfold Evolution.entries
  split
  split <;> simp_all [statusOf_cons, List.cons_append]

/-! ## 2. Contracts of the requests -/

/-- Some valid packet of `region` gets another result (a decision, or a decision and a persistent
    state) from `f1` and `f2`. -/
def DiffersIn {β : Type} (f1 f2 : Packet → β) (region : PacketSet) : Prop :=
  ∃ p : Packet, ∃ hv : p.valid, SymSet.mem region (FirewallSym.StatelessPacket.ofPacket p hv.1) ∧
    f1 p ≠ f2 p

/-- The contract of a `firewall_stateful` evolution, on decisions and persistent states: the safety
    obligations, an effect in the delta, the same result outside it, and, unless `state_changes`,
    the same persistent state in the delta. -/
def StatefulContract (f1 f2 : Packet → Action × Network.Persistent) (q : FirewallQuery) : Prop :=
  CertifiedEvolution (FirewallStatefulSym.mkFullContract f1 f2 q.valid q.delta q.spec) ∧
    (q.stateChanges = false → FirewallStatefulSym.StateKept f1 f2 q.valid q.delta)

/- Two outcomes differ by more than context ids and redirects, and neither is `unmodeled`: the
   meaning of `visiblyDiffer`, `Intent.VisiblyDiffer`. -/
open DiffProve.Intent (VisiblyDiffer)

/-- The contract that a request denotes.
    - Firewall equivalence: every valid packet gets the same decision from both rulesets; with the
      stateful checker, the same decision and the same persistent state (`evalRulesetFull`).
      An evolution with `compare: decisions` is about the decisions only, with either checker.
    - Stateful firewall evolution: `StatefulContract`, on decisions and persistent states, and a valid
      packet of the delta and of the witness region whose result changes.
    - Firewall evolution: `CertifiedEvolution` of `FirewallSym.mkContract` for the decoded `valid`,
      `delta` and safety obligations, and a valid packet of the delta and of the witness region
      (all packets when the request has none) whose decision changes.
    - Nginx equivalence: every request that a client can send gets the same outcome.
    - Nginx evolution: `CertifiedEvolution` of `regionContract`, and, when the request has a witness
      region, a request of the delta and of that region whose outcomes visibly differ.
    - Firewall intent: `Intent.FwIntent.Holds`, the meaning of the intent (`Intent.lean`), and with
      the stateful checker, the same persistent state for the packets of `Intent.FwIntent.keptRegion`
      (all the packets of the intent, or with `state_changes: allowed`, those outside its regions).
    - Nginx intent: `Intent.NgIntent.Holds`, for the requests that a client can send.
    - Python: `PyCheck.Certified`.
    - `python_eval` asks for values, and certifies nothing. -/
def Request.Holds : Request → Prop
  | .firewall stateful main old new q =>
    if stateful && !q.decisions then
      let f1 := Network.evalRulesetFull old.chains old.depth main old.policy
      let f2 := Network.evalRulesetFull new.chains new.depth main new.policy
      if q.evolution then
        StatefulContract f1 f2 q ∧ DiffersIn f1 f2 q.inWitness
      else ∀ p : Packet, p.valid → f1 p = f2 p
    else
    let f1 := Network.evalRuleset old.chains old.depth main old.policy
    let f2 := Network.evalRuleset new.chains new.depth main new.policy
    if q.evolution then
      CertifiedEvolution (FirewallSym.mkContract f1 f2 q.valid q.delta q.spec) ∧
        DiffersIn f1 f2 q.inWitness
    else ∀ p : Packet, p.valid → f1 p = f2 p
  | .nginx evolution old new delta spec witness =>
    if evolution then
      CertifiedEvolution (regionContract old new delta spec) ∧
        ∀ w, witness = some w → ∃ r, Sendable r ∧
          SymSet.mem (SymSet.inter delta w) (RequestCore.of r) ∧
          VisiblyDiffer (evalServers old r) (evalServers new r)
    else ∀ r, Sendable r → evalServers old r = evalServers new r
  | .firewallIntent stateful main old new i allowed =>
    i.Holds main old new ∧ (stateful = true → Intent.StateKept main old new (i.keptRegion main allowed))
  | .nginxIntent old new i => i.Holds Sendable old new
  | .python P _ _ => PyCheck.Certified P
  | .pythonEval .. => False

/-- The contract that the JSON request `j` denotes: its decoding succeeds, and the contract of the
    decoded request holds. -/
def Holds (j : Json) : Prop := ∃ r, decode j = .ok r ∧ r.Holds

/-! ## 3. Firewall -/

/-- What the answers to a firewall request use about the evaluation of its rulesets, for the
    decision functions `f1` and `f2`. -/
structure FirewallSound (P : FirewallPrepared) (f1 f2 : Packet → Action) : Prop where
  supported : ∀ reason, P.parts ≠ .unsupported reason
  search_some : ∀ region pk, P.search region = some pk →
    ∃ hv : pk.valid, SymSet.mem region (FirewallSym.StatelessPacket.ofPacket pk hv.1) ∧ f1 pk ≠ f2 pk
  search_none : ∀ region, P.search region = none → ¬ DiffersIn f1 f2 region
  difference : P.difference = P.search SymSet.univ
  violation_some : ∀ valid spec pk, P.violation valid spec = some pk →
    ∃ hv : pk.valid, SymSet.mem valid (FirewallSym.StatelessPacket.ofPacket pk hv.1) ∧
      ∃ o ∈ spec, SymSet.mem o.1 (FirewallSym.StatelessPacket.ofPacket pk hv.1) ∧ o.2 (f2 pk) = false
  violation_none : ∀ valid spec, P.violation valid spec = none → ∀ p (hv : p.valid),
    SymSet.mem valid (FirewallSym.StatelessPacket.ofPacket p hv.1) → ∀ o ∈ spec,
      SymSet.mem o.1 (FirewallSym.StatelessPacket.ofPacket p hv.1) → o.2 (f2 p) = true
  violation1_some : ∀ valid spec pk, P.violation1 valid spec = some pk →
    ∃ hv : pk.valid, SymSet.mem valid (FirewallSym.StatelessPacket.ofPacket pk hv.1) ∧
      ∃ o ∈ spec, SymSet.mem o.1 (FirewallSym.StatelessPacket.ofPacket pk hv.1) ∧ o.2 (f1 pk) = false
  violation1_none : ∀ valid spec, P.violation1 valid spec = none → ∀ p (hv : p.valid),
    SymSet.mem valid (FirewallSym.StatelessPacket.ofPacket p hv.1) → ∀ o ∈ spec,
      SymSet.mem o.1 (FirewallSym.StatelessPacket.ofPacket p hv.1) → o.2 (f1 p) = true
  verdict : ∀ valid delta spec,
    evolutionVerdict (P.violation valid spec)
      (Thunk.mk fun _ => P.search (SymSet.inter valid delta))
      (Thunk.mk fun _ => P.search (SymSet.diff valid delta)) = none ↔
    CertifiedEvolution (FirewallSym.mkContract f1 f2 valid delta spec)

theorem FirewallSound.search_isSome {P : FirewallPrepared} {f1 f2 : Packet → Action}
    (h : FirewallSound P f1 f2) (region : PacketSet) :
    (P.search region).isSome ↔ DiffersIn f1 f2 region := by
  cases hs : P.search region with
  | none => simpa using h.search_none region hs
  | some pk =>
    obtain ⟨hv, hm, hne⟩ := h.search_some region pk hs
    simpa using ⟨pk, hv, hm, hne⟩

theorem firewallSound_stateless {P : FirewallPrepared} {p1 p2 : FirewallSym.Partition}
    {f1 f2 : Packet → Action} (hp : P.parts = .stateless p1 p2)
    (h1 : FirewallSym.Partition.Correct p1 f1) (h2 : FirewallSym.Partition.Correct p2 f2) :
    FirewallSound P f1 f2 where
  supported := by intro r; rw [hp]; exact fun h => by cases h
  search_some := by
    intro region pk hs
    simp only [FirewallPrepared.search, hp, Option.map_eq_some_iff] at hs
    obtain ⟨sp, hsp, rfl⟩ := hs
    obtain ⟨hm, hne⟩ := FirewallSym.findDiff_some h1 h2 region hsp
    exact ⟨sp.toPacket_valid, by rwa [FirewallSym.StatelessPacket.ofPacket_toPacket], hne⟩
  search_none := by
    intro region hs ⟨p, hv, hm, hne⟩
    simp only [FirewallPrepared.search, hp, Option.map_eq_none_iff] at hs
    exact hne ((FirewallSym.findDiff_none_iff h1 h2 region).1 hs p hv.1 hm)
  difference := by simp only [FirewallPrepared.difference, FirewallPrepared.search, hp]; rfl
  violation_some := by
    intro valid spec pk hs
    simp only [FirewallPrepared.violation, hp, Option.map_eq_some_iff] at hs
    obtain ⟨sp, hsp, rfl⟩ := hs
    obtain ⟨hv, hval, o, ho, hm, hbad⟩ := FirewallSym.checkSafety_some h2 valid spec hsp
    refine ⟨hv, ?_, o, ho, ?_, hbad⟩
    · rwa [FirewallSym.StatelessPacket.ofPacket_toPacket]
    · rwa [FirewallSym.StatelessPacket.ofPacket_toPacket]
  violation_none := by
    intro valid spec hs p hv
    simp only [FirewallPrepared.violation, hp, Option.map_eq_none_iff] at hs
    exact (FirewallSym.checkSafety_none_iff h2 valid spec).1 hs p hv.1
  violation1_some := by
    intro valid spec pk hs
    simp only [FirewallPrepared.violation1, hp, Option.map_eq_some_iff] at hs
    obtain ⟨sp, hsp, rfl⟩ := hs
    obtain ⟨hv, hval, o, ho, hm, hbad⟩ := FirewallSym.checkSafety_some h1 valid spec hsp
    refine ⟨hv, ?_, o, ho, ?_, hbad⟩
    · rwa [FirewallSym.StatelessPacket.ofPacket_toPacket]
    · rwa [FirewallSym.StatelessPacket.ofPacket_toPacket]
  violation1_none := by
    intro valid spec hs p hv
    simp only [FirewallPrepared.violation1, hp, Option.map_eq_none_iff] at hs
    exact (FirewallSym.checkSafety_none_iff h1 valid spec).1 hs p hv.1
  verdict := by
    intro valid delta spec
    simp only [FirewallPrepared.violation, FirewallPrepared.search, hp]
    rw [evolutionVerdict_stateless, Option.map_eq_none_iff]
    exact FirewallSym.checkDiffEvolution_none_iff h1 h2 valid delta spec

theorem firewallSound_stateful {P : FirewallPrepared} {p1 p2 : FirewallStatefulSym.StatefulPartition}
    {km : FirewallStatefulSym.RecentKeyMap} {f1 f2 : Packet → Action} (hp : P.parts = .stateful p1 p2)
    (h1 : FirewallStatefulSym.StatefulPartition.Correct km p1 f1)
    (h2 : FirewallStatefulSym.StatefulPartition.Correct km p2 f2) :
    FirewallSound P f1 f2 where
  supported := by intro r; rw [hp]; exact fun h => by cases h
  search_some := by
    intro region pk hs
    simp only [FirewallPrepared.search, hp] at hs
    obtain ⟨hv, ⟨_, hm⟩, hne⟩ := FirewallStatefulSym.findStatefulDiff_some h1 h2 region hs
    exact ⟨hv, hm, hne⟩
  search_none := by
    intro region hs ⟨p, hv, hm, hne⟩
    simp only [FirewallPrepared.search, hp] at hs
    exact hne ((FirewallStatefulSym.findStatefulDiff_none_iff h1 h2 region).1 hs p hv hm)
  difference := by simp only [FirewallPrepared.difference, FirewallPrepared.search, hp]; rfl
  violation_some := by
    intro valid spec pk hs
    simp only [FirewallPrepared.violation, hp] at hs
    obtain ⟨hv, _, hval, o, ho, hm, hbad⟩ := FirewallStatefulSym.checkStatefulSafety_some h2 valid spec hs
    exact ⟨hv, hval, o, ho, hm, hbad⟩
  violation_none := by
    intro valid spec hs p hv
    simp only [FirewallPrepared.violation, hp] at hs
    exact (FirewallStatefulSym.checkStatefulSafety_none_iff h2 valid spec).1 hs p hv
  violation1_some := by
    intro valid spec pk hs
    simp only [FirewallPrepared.violation1, hp] at hs
    obtain ⟨hv, _, hval, o, ho, hm, hbad⟩ := FirewallStatefulSym.checkStatefulSafety_some h1 valid spec hs
    exact ⟨hv, hval, o, ho, hm, hbad⟩
  violation1_none := by
    intro valid spec hs p hv
    simp only [FirewallPrepared.violation1, hp] at hs
    exact (FirewallStatefulSym.checkStatefulSafety_none_iff h1 valid spec).1 hs p hv
  verdict := by
    intro valid delta spec
    simp only [FirewallPrepared.violation, FirewallPrepared.search, hp]
    rw [evolutionVerdict_stateful, Option.map_eq_none_iff]
    exact FirewallStatefulSym.checkStatefulEvolution_none_iff h1 h2 valid delta spec

/-- The evaluation of two rulesets is either `unsupported`, or sound for their decision functions. -/
theorem prepareFirewall_sound (main : String) (old new : Ruleset) (stateful : Bool) :
    (∃ reason, (prepareFirewall main old new stateful).parts = .unsupported reason) ∨
    FirewallSound (prepareFirewall main old new stateful)
      (Network.evalRuleset old.chains old.depth main old.policy)
      (Network.evalRuleset new.chains new.depth main new.policy) := by
  unfold prepareFirewall
  dsimp only
  split
  · exact .inl ⟨_, rfl⟩
  · split
    · split
      · exact .inl ⟨_, rfl⟩
      · next h =>
        simp only [Bool.not_eq_true', Bool.and_eq_true, Bool.eq_false_iff, ne_eq,
          Classical.not_not] at h
        exact .inr (firewallSound_stateful rfl
          (FirewallStatefulSym.symEvalStatefulRuleset_correct _ _ _ _ _ h.1)
          (FirewallStatefulSym.symEvalStatefulRuleset_correct _ _ _ _ _ h.2))
    · split
      · exact .inl ⟨_, rfl⟩
      · next h =>
        simp only [Bool.not_eq_true', Bool.and_eq_true, Bool.eq_false_iff, ne_eq,
          Classical.not_not] at h
        exact .inr (firewallSound_stateless rfl
          (FirewallSym.symEvalRuleset_correct _ _ _ _ h.1)
          (FirewallSym.symEvalRuleset_correct _ _ _ _ h.2))

/-- A memoised search is the search of its region, of its kind. -/
theorem memoised_spec {P : FirewallPrepared} {memo : FirewallMemo} (hm : MemoValid P memo)
    (full : Bool) (region : PacketSet) :
    (memoised memo (P.searchBy full) full region).1 = Thunk.mk (fun _ => P.searchBy full region) ∧
      MemoValid P (memoised memo (P.searchBy full) full region).2 := by
  unfold memoised
  split
  · next e he =>
    have hb := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    have heq := FirewallStatefulSym.eq_of_pktsBeq hb.2
    refine ⟨Thunk.ext ?_, hm⟩
    rw [hm e (List.mem_of_find?_eq_some he), heq, hb.1]
    rfl
  · refine ⟨rfl, fun e he => ?_⟩
    rcases List.mem_cons.1 (List.mem_of_mem_take he) with rfl | h
    · rfl
    · exact hm e h

theorem MemoValid.nil (P : FirewallPrepared) : MemoValid P [] := fun _ h => by cases h

/-- The answer to a firewall request, without memo. -/
def answerFirewallSpec (P : FirewallPrepared) (q : FirewallQuery) : Entries :=
  if q.decisions then answerDecisions P q else
  match P.parts with
  | .unsupported reason => unsupported reason
  | _ =>
    if !q.evolution then equivalence (P.differenceFull.map P.encode)
    else P.evolution q (Thunk.mk fun _ => P.searchFull q.inDelta)
      (Thunk.mk fun _ => P.searchFull q.inWitness)
      (P.regressionFull q (Thunk.mk fun _ => P.searchFull q.outside))

/-- With a valid memo, `answerFirewall` gives the answer without memo, and a valid memo. -/
theorem answerFirewall_spec {P : FirewallPrepared} {memo : FirewallMemo} (hm : MemoValid P memo)
    (q : FirewallQuery) :
    (answerFirewall P q memo).1 = answerFirewallSpec P q ∧ MemoValid P (answerFirewall P q memo).2 := by
  unfold answerFirewall answerFirewallSpec answerDecisions
  cases hd : q.decisions
  case true =>
    obtain ⟨e1, v1⟩ := memoised_spec hm false q.inDelta
    obtain ⟨e2, v2⟩ := memoised_spec v1 false q.inWitness
    obtain ⟨e3, v3⟩ := memoised_spec v2 false q.outside
    simp only [↓reduceIte]
    cases P.parts with
    | unsupported => exact ⟨rfl, hm⟩
    | stateless | stateful =>
      cases q.evolution
      · exact ⟨rfl, hm⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by rw [e1, e2, e3]; rfl, v3⟩
  case false =>
    obtain ⟨e1, v1⟩ := memoised_spec hm true q.inDelta
    obtain ⟨e2, v2⟩ := memoised_spec v1 true q.inWitness
    obtain ⟨e3, v3⟩ := memoised_spec v2 true q.outside
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases P.parts with
    | unsupported => exact ⟨rfl, hm⟩
    | stateless | stateful =>
      cases q.evolution
      · exact ⟨rfl, hm⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by rw [e1, e2, e3]; rfl, v3⟩

theorem answer_firewall (stateful : Bool) (main : String) (old new : Ruleset) (q : FirewallQuery) :
    answer (.firewall stateful main old new q) =
      answerFirewallSpec (prepareFirewall main old new stateful) q :=
  (answerFirewall_spec (MemoValid.nil _) q).1

/-- What the answers to a plain firewall request use: the searches on full results, for the result
    functions `f1` and `f2`, and the contract `C` of an evolution. -/
structure AnswerSound {β : Type} (P : FirewallPrepared) (f1 f2 : Packet → β)
    (C : FirewallQuery → Prop) : Prop where
  supported : ∀ reason, P.parts ≠ .unsupported reason
  search_some : ∀ region pk, P.searchFull region = some pk →
    ∃ hv : pk.valid, SymSet.mem region (FirewallSym.StatelessPacket.ofPacket pk hv.1) ∧ f1 pk ≠ f2 pk
  search_none : ∀ region, P.searchFull region = none → ¬ DiffersIn f1 f2 region
  difference : P.differenceFull = P.searchFull SymSet.univ
  verdict : ∀ q : FirewallQuery,
    evolutionVerdict (P.violation q.valid q.spec) (Thunk.mk fun _ => P.searchFull q.inDelta)
      (P.regressionFull q (Thunk.mk fun _ => P.searchFull q.outside)) = none ↔ C q

theorem AnswerSound.search_isSome {β : Type} {P : FirewallPrepared} {f1 f2 : Packet → β}
    {C : FirewallQuery → Prop} (h : AnswerSound P f1 f2 C) (region : PacketSet) :
    (P.searchFull region).isSome ↔ DiffersIn f1 f2 region := by
  cases hs : P.searchFull region with
  | none => simpa using h.search_none region hs
  | some pk =>
    obtain ⟨hv, hm, hne⟩ := h.search_some region pk hs
    simpa using ⟨pk, hv, hm, hne⟩

/-- Without the stateful checker, the answers are those of the decisions. -/
theorem answerSound_stateless {P : FirewallPrepared} {p1 p2 : FirewallSym.Partition}
    {f1 f2 : Packet → Action} (hp : P.parts = .stateless p1 p2) (h : FirewallSound P f1 f2) :
    AnswerSound P f1 f2 fun q => CertifiedEvolution (FirewallSym.mkContract f1 f2 q.valid q.delta q.spec) := by
  have hs : ∀ r, P.searchFull r = P.search r := fun r => by
    simp only [FirewallPrepared.searchFull, hp]
  have hd : P.differenceFull = P.difference := by simp only [FirewallPrepared.differenceFull, hp]
  have hreg : ∀ q t, P.regressionFull q t = t := fun q t => by
    simp only [FirewallPrepared.regressionFull, hp]
  exact {
    supported := h.supported
    search_some := fun r pk hr => h.search_some r pk ((hs r) ▸ hr)
    search_none := fun r hr => h.search_none r ((hs r) ▸ hr)
    difference := by rw [hd, hs]; exact h.difference
    verdict := fun q => by
      rw [hreg, hs, hs]
      exact h.verdict q.valid q.delta q.spec }

/-- With the stateful checker, the answers are those of the decisions and persistent states. -/
theorem answerSound_stateful {P : FirewallPrepared} {p1 p2 : FirewallStatefulSym.StatefulPartition}
    {km : FirewallStatefulSym.RecentKeyMap} {f1 f2 : Packet → Action × Network.Persistent}
    (hp : P.parts = .stateful p1 p2)
    (h1 : FirewallStatefulSym.StatefulPartition.FullCorrect km p1 f1)
    (h2 : FirewallStatefulSym.StatefulPartition.FullCorrect km p2 f2) :
    AnswerSound P f1 f2 (StatefulContract f1 f2) where
  supported := by intro r; rw [hp]; exact fun h => by cases h
  search_some := by
    intro region pk hs
    simp only [FirewallPrepared.searchFull, hp] at hs
    obtain ⟨hv, ⟨_, hm⟩, hne⟩ := FirewallStatefulSym.findStatefulFullDiff_some h1 h2 true region hs
    exact ⟨hv, hm, fun heq => hne ((FirewallStatefulSym.fullAgree_true _ _).2 heq)⟩
  search_none := by
    intro region hs ⟨p, hv, hm, hne⟩
    simp only [FirewallPrepared.searchFull, hp] at hs
    exact hne ((FirewallStatefulSym.fullAgree_true _ _).1
      ((FirewallStatefulSym.findStatefulFullDiff_none_iff h1 h2 true region).1 hs p hv hm))
  difference := by
    simp only [FirewallPrepared.differenceFull, FirewallPrepared.searchFull, hp]; rfl
  verdict := by
    intro q
    have hreg : P.regressionFull q (Thunk.mk fun _ => P.searchFull q.outside) =
        Thunk.mk fun _ => FirewallStatefulSym.stateRegression q.stateChanges p1 p2 q.valid q.delta := by
      simp only [FirewallPrepared.regressionFull, FirewallPrepared.searchFull, hp]
      apply Thunk.ext
      simp only [Thunk.get, FirewallStatefulSym.stateRegression, FirewallQuery.outside,
        FirewallQuery.inDelta]
      cases FirewallStatefulSym.findStatefulFullDiff true p1 p2 (SymSet.diff q.valid q.delta) <;> rfl
    rw [hreg]
    simp only [FirewallPrepared.violation, FirewallPrepared.searchFull, hp, FirewallQuery.inDelta]
    rw [evolutionVerdict_full, Option.map_eq_none_iff]
    exact FirewallStatefulSym.checkStatefulFullEvolution_none_iff h1 h2 q.valid q.delta q.spec
      q.stateChanges

/-- The evaluation of two rulesets is either `unsupported`, or sound for the answers to plain
    firewall requests: on full results with the stateful checker, on decisions without. -/
theorem prepareFirewall_answerSound (main : String) (old new : Ruleset) (stateful : Bool) :
    (∃ reason, (prepareFirewall main old new stateful).parts = .unsupported reason) ∨
    (if stateful then
      AnswerSound (prepareFirewall main old new stateful)
        (Network.evalRulesetFull old.chains old.depth main old.policy)
        (Network.evalRulesetFull new.chains new.depth main new.policy)
        (StatefulContract (Network.evalRulesetFull old.chains old.depth main old.policy)
          (Network.evalRulesetFull new.chains new.depth main new.policy))
    else
      AnswerSound (prepareFirewall main old new stateful)
        (Network.evalRuleset old.chains old.depth main old.policy)
        (Network.evalRuleset new.chains new.depth main new.policy)
        fun q => CertifiedEvolution (FirewallSym.mkContract
          (Network.evalRuleset old.chains old.depth main old.policy)
          (Network.evalRuleset new.chains new.depth main new.policy) q.valid q.delta q.spec)) := by
  cases stateful with
  | true =>
    simp only [↓reduceIte]
    unfold prepareFirewall
    dsimp only
    split
    · exact .inl ⟨_, rfl⟩
    · simp only [↓reduceIte]
      split
      · exact .inl ⟨_, rfl⟩
      · next h =>
        simp only [Bool.not_eq_true', Bool.and_eq_true, Bool.eq_false_iff, ne_eq,
          Classical.not_not] at h
        exact .inr (answerSound_stateful rfl
          (FirewallStatefulSym.symEvalStatefulRuleset_fullCorrect _ _ _ _ _ h.1)
          (FirewallStatefulSym.symEvalStatefulRuleset_fullCorrect _ _ _ _ _ h.2))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold prepareFirewall
    dsimp only
    split
    · exact .inl ⟨_, rfl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact .inl ⟨_, rfl⟩
      · next h =>
        simp only [Bool.not_eq_true', Bool.and_eq_true, Bool.eq_false_iff, ne_eq,
          Classical.not_not] at h
        exact .inr (answerSound_stateless rfl (firewallSound_stateless rfl
          (FirewallSym.symEvalRuleset_correct _ _ _ _ h.1)
          (FirewallSym.symEvalRuleset_correct _ _ _ _ h.2)))

/-- The status of the answer to a plain firewall request is `certified` exactly when the contract
    holds, for any sound evaluation. -/
theorem answerSound_complete {β : Type} {P : FirewallPrepared} {f1 f2 : Packet → β}
    {C : FirewallQuery → Prop} (h : AnswerSound P f1 f2 C) (q : FirewallQuery) (hd : q.decisions = false) :
    statusOf (answerFirewallSpec P q) = some "certified" ↔
      (if q.evolution then C q ∧ DiffersIn f1 f2 q.inWitness
       else ∀ p : Packet, p.valid → f1 p = f2 p) := by
  have hspec : answerFirewallSpec P q =
      if !q.evolution then equivalence (P.differenceFull.map P.encode)
      else P.evolution q (Thunk.mk fun _ => P.searchFull q.inDelta)
        (Thunk.mk fun _ => P.searchFull q.inWitness)
        (P.regressionFull q (Thunk.mk fun _ => P.searchFull q.outside)) := by
    unfold answerFirewallSpec
    rw [if_neg (by simp [hd])]
    split
    · next reason hp => exact absurd hp (h.supported reason)
    · rfl
  rw [hspec]
  cases hq : q.evolution
  · simp only [Bool.not_false, statusOf_equivalence, Option.isNone_map, h.difference,
      Bool.false_eq_true, ↓reduceIte]
    have := h.search_isSome SymSet.univ
    constructor
    · intro hc p hv
      refine Classical.byContradiction fun hne => ?_
      have hd : DiffersIn f1 f2 SymSet.univ := ⟨p, hv, SymSet.mem_univ _, hne⟩
      rw [← this] at hd
      cases hsr : P.searchFull SymSet.univ with
      | none => rw [hsr] at hd; cases hd
      | some _ => simp [hsr] at hc
    · intro hall
      cases hsr : P.searchFull SymSet.univ with
      | none => rfl
      | some pk =>
        obtain ⟨hv, _, hne⟩ := h.search_some _ _ hsr
        exact absurd (hall pk hv) hne
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, FirewallPrepared.evolution,
      statusOf_entries]
    rw [← h.search_isSome, ← h.verdict q]
    generalize evolutionVerdict _ _ _ = v
    simp only [Thunk.get]
    cases P.searchFull q.inWitness <;> cases v <;> simp

/-- The answer on decisions only (`compare: decisions`) is `certified` exactly when the contract on
    decisions holds, for any sound evaluation. -/
theorem answerDecisions_complete {P : FirewallPrepared} {f1 f2 : Packet → Action}
    (h : FirewallSound P f1 f2) (q : FirewallQuery) :
    statusOf (answerDecisions P q) = some "certified" ↔
      (if q.evolution then
        CertifiedEvolution (FirewallSym.mkContract f1 f2 q.valid q.delta q.spec) ∧
          DiffersIn f1 f2 q.inWitness
       else ∀ p : Packet, p.valid → f1 p = f2 p) := by
  have hspec : answerDecisions P q =
      if !q.evolution then equivalence (P.difference.map P.encode)
      else P.evolution q (Thunk.mk fun _ => P.search q.inDelta) (Thunk.mk fun _ => P.search q.inWitness)
        (Thunk.mk fun _ => P.search q.outside) := by
    unfold answerDecisions
    split
    · next reason hp => exact absurd hp (h.supported reason)
    · rfl
  rw [hspec]
  cases hq : q.evolution
  · simp only [Bool.not_false, statusOf_equivalence, Option.isNone_map, h.difference,
      Bool.false_eq_true, ↓reduceIte]
    have := h.search_isSome SymSet.univ
    constructor
    · intro hc p hv
      refine Classical.byContradiction fun hne => ?_
      have hd : DiffersIn f1 f2 SymSet.univ := ⟨p, hv, SymSet.mem_univ _, hne⟩
      rw [← this] at hd
      cases hsr : P.search SymSet.univ with
      | none => rw [hsr] at hd; cases hd
      | some _ => simp [hsr] at hc
    · intro hall
      cases hsr : P.search SymSet.univ with
      | none => rfl
      | some pk =>
        obtain ⟨hv, _, hne⟩ := h.search_some _ _ hsr
        exact absurd (hall pk hv) hne
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, FirewallPrepared.evolution,
      statusOf_entries]
    rw [← h.search_isSome, FirewallQuery.inDelta, FirewallQuery.outside]
    rw [← h.verdict q.valid q.delta q.spec]
    simp only [Thunk.get]
    generalize evolutionVerdict _ _ _ = v
    cases P.search q.inWitness <;> cases v <;> simp

theorem firewall_complete (stateful : Bool) (main : String) (old new : Ruleset) (q : FirewallQuery)
    (hs : statusOf (answer (.firewall stateful main old new q)) ≠ some "unsupported") :
    statusOf (answer (.firewall stateful main old new q)) = some "certified" ↔
      (Request.firewall stateful main old new q).Holds := by
  rw [answer_firewall] at hs ⊢
  unfold Request.Holds
  cases hd : q.decisions with
  | true =>
    have hspec : answerFirewallSpec (prepareFirewall main old new stateful) q =
        answerDecisions (prepareFirewall main old new stateful) q := by
      unfold answerFirewallSpec; rw [if_pos hd]
    rw [hspec] at hs ⊢
    rcases prepareFirewall_sound main old new stateful with ⟨reason, hp⟩ | h
    · unfold answerDecisions at hs
      rw [hp] at hs
      exact absurd (statusOf_unsupported reason) hs
    simp only [hd, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact answerDecisions_complete h q
  | false =>
  rcases prepareFirewall_answerSound main old new stateful with ⟨reason, hp⟩ | h
  · unfold answerFirewallSpec at hs
    rw [hp, if_neg (by simp [hd])] at hs
    exact absurd (statusOf_unsupported reason) hs
  cases stateful with
  | true =>
    simp only [hd, Bool.not_false, Bool.and_self, ↓reduceIte] at h ⊢
    exact answerSound_complete h q hd
  | false =>
    simp only [hd, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at h ⊢
    exact answerSound_complete h q hd

/-- The packet printed with a firewall equivalence that fails is a valid packet decided differently
    by the two versions. -/
theorem firewall_difference_witness {P : FirewallPrepared} {f1 f2 : Packet → Action}
    (h : FirewallSound P f1 f2) {pk : Packet} (hd : P.difference = some pk) :
    pk.valid ∧ f1 pk ≠ f2 pk := by
  rw [h.difference] at hd
  obtain ⟨hv, _, hne⟩ := h.search_some _ _ hd
  exact ⟨hv, hne⟩

/-- The packet printed with a firewall evolution that fails (the packet of its verdict, which
    `Evolution.entries` prints) violates an obligation of V2 in `valid`, or is a valid packet
    outside the delta whose decision changes. -/
theorem firewall_counterexample_witness {P : FirewallPrepared} {f1 f2 : Packet → Action}
    (h : FirewallSound P f1 f2) (q : FirewallQuery) {failure : String} {pk : Packet}
    (hv : evolutionVerdict (P.violation q.valid q.spec) (Thunk.mk fun _ => P.search q.inDelta)
      (Thunk.mk fun _ => P.search q.outside) = some (failure, some pk)) :
    ∃ hp : pk.valid,
      (failure = "safety" ∧ SymSet.mem q.valid (FirewallSym.StatelessPacket.ofPacket pk hp.1) ∧
        ∃ o ∈ q.spec, SymSet.mem o.1 (FirewallSym.StatelessPacket.ofPacket pk hp.1) ∧
          o.2 (f2 pk) = false) ∨
      (failure = "regression" ∧ SymSet.mem q.outside (FirewallSym.StatelessPacket.ofPacket pk hp.1) ∧
        f1 pk ≠ f2 pk) := by
  unfold evolutionVerdict at hv
  cases hs : P.violation q.valid q.spec with
  | some cex =>
    rw [hs] at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    obtain ⟨hp, hval, o, ho, hm, hbad⟩ := h.violation_some _ _ _ hs
    exact ⟨hp, .inl ⟨rfl, hval, o, ho, hm, hbad⟩⟩
  | none =>
    rw [hs] at hv
    simp only [Thunk.get] at hv
    cases he : P.search q.inDelta with
    | none => rw [he] at hv; cases hv
    | some _ =>
      rw [he] at hv
      cases hr : P.search q.outside with
      | none => rw [hr] at hv; cases hv
      | some cex =>
        rw [hr] at hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        obtain ⟨hp, hm, hne⟩ := h.search_some _ _ hr
        exact ⟨hp, .inr ⟨rfl, hm, hne⟩⟩

/-! ## 3b. Firewall intents -/

section Intents

open DiffProve.Intent (FwChange FwDelta FwIntent FwInvariant hookRegion unionAll overlaps Decides)

theorem differsIn_iff (f1 f2 : Packet → Action) (region : PacketSet) :
    Intent.DiffersIn f1 f2 region ↔ DiffersIn f1 f2 region := Iff.rfl

theorem decides_mono {f : Packet → Action} {region : PacketSet} {a b : List Action}
    (h : Decides f region a) (hab : ∀ x ∈ a, x ∈ b) : Decides f region b :=
  fun p hv hm => hab _ (h p hv hm)

/-- A search of the checker for a decision outside `allowed` finds nothing exactly when the
    version decides as allowed. -/
theorem FirewallSound.decides_iff {P : FirewallPrepared} {f1 f2 : Packet → Action}
    (h : FirewallSound P f1 f2) (ofV1 : Bool) (region : PacketSet) (allowed : List Action) :
    (P.decides ofV1 region allowed).isNone = true ↔ Decides (if ofV1 then f1 else f2) region allowed := by
  have key : ∀ (f : Packet → Action) (v : Option Packet),
      (∀ pk, v = some pk → ∃ hv : pk.valid, SymSet.mem (SymSet.univ : PacketSet)
        (FirewallSym.StatelessPacket.ofPacket pk hv.1) ∧
        ∃ o ∈ [(region, fun a => allowed.contains a)],
          SymSet.mem o.1 (FirewallSym.StatelessPacket.ofPacket pk hv.1) ∧ o.2 (f pk) = false) →
      (v = none → ∀ p (hv : p.valid), SymSet.mem (SymSet.univ : PacketSet)
        (FirewallSym.StatelessPacket.ofPacket p hv.1) →
        ∀ o ∈ [(region, fun a => allowed.contains a)],
          SymSet.mem o.1 (FirewallSym.StatelessPacket.ofPacket p hv.1) → o.2 (f p) = true) →
      (v.isNone = true ↔ Decides f region allowed) := by
    intro f v hsome hnone
    cases hv : v with
    | none =>
      simp only [Option.isNone_none, true_iff]
      intro p hp hm
      have := hnone hv p hp (SymSet.mem_univ _) _ List.mem_cons_self hm
      simpa using this
    | some pk =>
      simp only [Option.isNone_some, Bool.false_eq_true, false_iff]
      intro hall
      obtain ⟨hp, _, o, ho, hm, hbad⟩ := hsome pk hv
      rw [List.mem_singleton] at ho
      subst ho
      have := hall pk hp hm
      simp_all
  cases ofV1
  · exact key f2 _ (h.violation_some _ _) (h.violation_none _ _)
  · exact key f1 _ (h.violation1_some _ _) (h.violation1_none _ _)

theorem FirewallSound.search_isNone {P : FirewallPrepared} {f1 f2 : Packet → Action}
    (h : FirewallSound P f1 f2) (region : PacketSet) :
    (P.search region).isNone = true ↔ ¬ Intent.DiffersIn f1 f2 region := by
  rw [differsIn_iff, ← h.search_isSome]
  cases P.search region <;> simp

theorem statusOf_intentEntries (findings : List Finding) :
    statusOf (intentEntries findings) =
      some (if findings.all (·.ok) then "certified" else "counterexample") := by
  unfold intentEntries
  split <;> exact statusOf_cons _ _

theorem decidesFinding_ok (P : FirewallPrepared) (name : String) (ofV1 : Bool) (region : PacketSet)
    (allowed : List Action) :
    (P.decidesFinding name ofV1 region allowed).ok = (P.decides ofV1 region allowed).isNone := rfl

theorem all_iff {α : Type} {l : List α} {p : α → Bool} {P : α → Prop} (h : ∀ a, p a = true ↔ P a) :
    l.all p = true ↔ ∀ a ∈ l, P a := by
  rw [List.all_eq_true]
  exact forall_congr' fun a => imp_congr_right fun _ => h a

theorem FirewallSound.decides1 {P : FirewallPrepared} {f1 f2 : Packet → Action}
    (h : FirewallSound P f1 f2) (region : PacketSet) (allowed : List Action) :
    (P.decides true region allowed).isNone = true ↔ Decides f1 region allowed :=
  h.decides_iff true region allowed

theorem FirewallSound.decides2 {P : FirewallPrepared} {f1 f2 : Packet → Action}
    (h : FirewallSound P f1 f2) (region : PacketSet) (allowed : List Action) :
    (P.decides false region allowed).isNone = true ↔ Decides f2 region allowed :=
  h.decides_iff false region allowed

theorem FirewallSound.search_isSome' {P : FirewallPrepared} {f1 f2 : Packet → Action}
    (h : FirewallSound P f1 f2) (region : PacketSet) :
    (P.search region).isSome = true ↔ Intent.DiffersIn f1 f2 region := h.search_isSome region

theorem isSome_eq_true_iff_not {x : Option Packet} : x.isSome = true ↔ ¬ x.isNone = true := by
  cases x <;> simp

/-- Every packet of a region is in one of its parts, and every packet of a part is in the region. -/
theorem mem_splitRegions : ∀ (levels : List (List PacketSet)) (r : PacketSet)
    (x : FirewallSym.StatelessPacket),
    SymSet.mem r x ↔ ∃ s ∈ splitRegions levels r, SymSet.mem s x
  | [], r, x => by simp [splitRegions]
  | ps :: rest, r, x => by
    simp only [splitRegions, List.mem_append, List.mem_map]
    constructor
    · intro hr
      by_cases hu : SymSet.mem (unionAll ps) x
      · obtain ⟨q, hq, hx⟩ := (Intent.mem_unionAll ps x).1 hu
        exact ⟨SymSet.inter r q, .inl ⟨q, hq, rfl⟩, (SymSet.mem_inter _ _ _).2 ⟨hr, hx⟩⟩
      · obtain ⟨s, hs, hx⟩ := (mem_splitRegions rest _ x).1 ((SymSet.mem_diff _ _ _).2 ⟨hr, hu⟩)
        exact ⟨s, .inr hs, hx⟩
    · rintro ⟨s, ⟨q, _, rfl⟩ | hs, hx⟩
      · exact ((SymSet.mem_inter _ _ _).1 hx).1
      · exact ((SymSet.mem_diff _ _ _).1 ((mem_splitRegions rest _ x).2 ⟨s, hs, hx⟩)).1

theorem splitSearch_eq (search : PacketSet → Option Packet) (levels : List (List PacketSet))
    (region : PacketSet) :
    splitSearch search levels region = (splitRegions levels region).findSome? search := by
  unfold splitSearch
  rw [FirewallStatefulSym.parFindSome_eq]
  congr 1
  induction splitRegions levels region with
  | nil => rfl
  | cons r l ih => simp [ih]

/-- A search that finds nothing exactly when every valid packet of its region has the property
    `Q` finds nothing in the parts of a region exactly when every valid packet of the region has it. -/
theorem splitSearch_eq_none {search : PacketSet → Option Packet} {Q : Packet → Prop}
    (hs : ∀ s, search s = none ↔
      ∀ p (hv : p.valid), SymSet.mem s (FirewallSym.StatelessPacket.ofPacket p hv.1) → Q p)
    (levels : List (List PacketSet)) (region : PacketSet) :
    splitSearch search levels region = none ↔
      ∀ p (hv : p.valid), SymSet.mem region (FirewallSym.StatelessPacket.ofPacket p hv.1) → Q p := by
  rw [splitSearch_eq, List.findSome?_eq_none_iff]
  constructor
  · intro h p hv hm
    obtain ⟨s, hsl, hx⟩ := (mem_splitRegions levels region _).1 hm
    exact (hs s).1 (h s hsl) p hv hx
  · intro h s hsl
    exact (hs s).2 fun p hv hx => h p hv ((mem_splitRegions levels region _).2 ⟨s, hsl, hx⟩)

theorem FirewallSound.searchSplit_isNone {P : FirewallPrepared} {f1 f2 : Packet → Action}
    (h : FirewallSound P f1 f2) (region : PacketSet) :
    (P.searchSplit region).isNone = true ↔ ¬ Intent.DiffersIn f1 f2 region := by
  have hs : ∀ s, P.search s = none ↔
      ∀ p (hv : p.valid), SymSet.mem s (FirewallSym.StatelessPacket.ofPacket p hv.1) → f1 p = f2 p := by
    intro s
    rw [← Option.isNone_iff_eq_none, h.search_isNone]
    unfold Intent.DiffersIn Intent.Mem
    constructor
    · intro hn p hv hm
      exact Classical.byContradiction fun hne => hn ⟨p, hv, hm, hne⟩
    · rintro hall ⟨p, hv, hm, hne⟩
      exact hne (hall p hv hm)
  unfold FirewallPrepared.searchSplit
  rw [Option.isNone_iff_eq_none, splitSearch_eq_none hs]
  unfold Intent.DiffersIn Intent.Mem
  constructor
  · rintro hall ⟨p, hv, hm, hne⟩
    exact hne (hall p hv hm)
  · intro hn p hv hm
    exact Classical.byContradiction fun hne => hn ⟨p, hv, hm, hne⟩

/-- The obligations of one change hold exactly when the change does. -/
theorem changeFindings_all {P : FirewallPrepared} {f1 f2 : Packet → Action}
    (h : FirewallSound P f1 f2) (valid : PacketSet) (c : FwChange) :
    (P.changeFindings valid c).all (·.ok) = true ↔ c.Holds f1 f2 valid := by
  unfold FirewallPrepared.changeFindings FwChange.Holds
  dsimp only
  cases hp : c.isPartial
  · simp only [Bool.not_false, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, h.decides1, h.decides2, h.search_isSome', Bool.false_eq_true, and_assoc]
  · have sub2 : ∀ x ∈ c.after, x ∈ c.before ++ c.after := fun x hx => List.mem_append_right _ hx
    by_cases hk : keepsV1 (P.decides true (SymSet.inter valid c.region) c.before)
        (P.decides false (SymSet.inter valid c.region) c.after) = true
    · simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, h.decides1, h.decides2, h.search_isSome']
      unfold keepsV1 at hk
      rw [Bool.or_eq_true, h.decides1, isSome_eq_true_iff_not, h.decides2] at hk
      constructor
      · rintro ⟨hb, hs, he⟩
        exact ⟨.inl ⟨hb, hs⟩, he⟩
      · rintro ⟨hb | ⟨hs, hb⟩, he⟩
        · exact ⟨hb.1, hb.2, he⟩
        · rcases hk with hk | hk
          · exact ⟨hk, decides_mono hs sub2, he⟩
          · exact absurd hs hk
    · simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, h.decides1, h.decides2, h.search_isSome']
      unfold keepsV1 at hk
      rw [Bool.or_eq_true, h.decides1, isSome_eq_true_iff_not, h.decides2] at hk
      have n1 : ¬ Decides f1 (SymSet.inter valid c.region) c.before := fun h' => hk (.inl h')
      have y2 : Decides f2 (SymSet.inter valid c.region) c.after :=
        Classical.byContradiction fun h' => hk (.inr h')
      constructor
      · rintro ⟨hb, _, he⟩
        exact ⟨.inr ⟨y2, hb⟩, he⟩
      · rintro ⟨⟨hb, _⟩ | ⟨_, hb⟩, he⟩
        · exact absurd hb n1
        · exact ⟨hb, y2, he⟩

/-- The obligations of the changes, when the search for a regression is skipped only if no valid
    packet outside the changes gets another decision (`quiet`). -/
theorem changesFindings_all_of {P : FirewallPrepared} {main : String} {old new : Ruleset}
    (h : FirewallSound P (old.eval main) (new.eval main)) (cs : List FwChange)
    (invariants : List FwInvariant) (quiet : Bool)
    (hq : quiet = true → ¬ Intent.DiffersIn (old.eval main) (new.eval main)
      (SymSet.diff (hookRegion main) (unionAll (cs.map FwChange.region)))) :
    (P.changesFindings main cs invariants quiet).all (·.ok) = true ↔
      (FwIntent.changes cs invariants).Holds main old new := by
  have hr : (if quiet = true then none
      else P.searchSplit (SymSet.diff (hookRegion main) (unionAll (cs.map FwChange.region)))).isNone =
        true ↔ ¬ Intent.DiffersIn (old.eval main) (new.eval main)
          (SymSet.diff (hookRegion main) (unionAll (cs.map FwChange.region))) := by
    cases quiet
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact h.searchSplit_isNone _
    · simp only [↓reduceIte, Option.isNone_none]
      exact iff_of_true trivial (hq rfl)
  unfold FirewallPrepared.changesFindings FwIntent.Holds
  dsimp only
  rw [List.all_cons, List.all_append, List.all_append, List.all_flatMap, List.all_map, List.all_cons,
    List.all_nil, Bool.and_true]
  simp only [Bool.and_eq_true, decidesFinding_ok, h.decides2, hr]
  rw [all_iff (changeFindings_all h _), all_iff (fun i => by
    simp only [Function.comp, decidesFinding_ok]; exact h.decides2 _ _)]
  simp only [and_assoc]

theorem changesFindings_all {P : FirewallPrepared} {main : String} {old new : Ruleset}
    (h : FirewallSound P (old.eval main) (new.eval main)) (cs : List FwChange)
    (invariants : List FwInvariant) :
    (P.changesFindings main cs invariants).all (·.ok) = true ↔
      (FwIntent.changes cs invariants).Holds main old new :=
  changesFindings_all_of h cs invariants false (fun h => absurd h Bool.false_ne_true)

/-- The evaluation of a reference version is unsupported, or sound. -/
theorem referencePrepared_sound (main : String) (ref new : Ruleset) (stateful : Bool) :
    (∃ reason, (referencePrepared main ref new stateful).parts = .unsupported reason) ∨
    FirewallSound (referencePrepared main ref new stateful) (ref.eval main) (new.eval main) := by
  unfold referencePrepared
  dsimp only
  split
  · split
    · next reason hr _ => exact .inl ⟨reason, hr⟩
    · exact prepareFirewall_sound main ref new true
  · next hn =>
    rcases prepareFirewall_sound main ref new stateful with ⟨reason, hr⟩ | hs
    · exact absurd hr (hn reason)
    · exact .inr hs

theorem FirewallSound.reason {P : FirewallPrepared} {f1 f2 : Packet → Action}
    (h : FirewallSound P f1 f2) : P.parts.reason = none := by
  have := h.supported
  revert this
  cases P.parts <;> simp [FirewallParts.reason]

theorem deltaFindings_all {P : FirewallPrepared} {main : String} {old new : Ruleset}
    (h : FirewallSound P (old.eval main) (new.eval main)) (reference : Option FirewallPrepared)
    (d : FwDelta) (invariants : List FwInvariant)
    (hr : match d.referenceVersion main old new, reference with
      | none, none => True
      | some ref, some R => FirewallSound R (ref.eval main) (new.eval main)
      | _, _ => False) :
    (P.deltaFindings reference main d invariants).all (·.ok) = true ↔
      (FwIntent.delta d invariants).Holds main old new := by
  unfold FirewallPrepared.deltaFindings FwIntent.Holds
  dsimp only
  rw [List.all_cons, List.all_append, List.all_map, List.all_cons, List.all_cons, List.all_nil,
    Bool.and_true]
  simp only [Bool.and_eq_true]
  rw [all_iff (fun i => by
    simp only [Function.comp, decidesFinding_ok]; exact h.decides2 _ _), h.search_isSome',
    h.search_isNone, Intent.expectedHolds_iff]
  refine and_congr ?_ Iff.rfl
  revert hr
  cases d.referenceVersion main old new <;> cases reference <;> intro hr
  · exact h.decides2 _ _
  · exact hr.elim
  · exact hr.elim
  · exact hr.search_isNone _

/-- The obligation `state` holds exactly when, with the stateful checker, every valid packet of
    the region leaves the same persistent state in both versions; its search is skipped only if this
    holds (`quiet`). Without the stateful checker there is no such obligation. -/
theorem stateFindings_all_of (main : String) (old new : Ruleset) (stateful : Bool) (region : PacketSet)
    (hs : (prepareFirewall main old new stateful).parts.reason = none) (quiet : Bool)
    (hq : quiet = true → Intent.StateKept main old new region) :
    ((prepareFirewall main old new stateful).stateFindings region quiet).all (·.ok) = true ↔
      (stateful = true → Intent.StateKept main old new region) := by
  cases stateful with
  | false =>
    have hne : ∀ p1 p2, (prepareFirewall main old new false).parts ≠ .stateful p1 p2 := by
      intro p1 p2
      unfold prepareFirewall
      dsimp only
      split
      · exact fun h => by cases h
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> exact fun h => by cases h
    simp only [FirewallPrepared.stateFindings, Bool.false_eq_true, false_implies, iff_true]
    first
    | rfl
    | split
      · next h => exact absurd h (hne _ _)
      · rfl
  | true =>
    simp only [forall_const]
    revert hs
    unfold FirewallPrepared.stateFindings prepareFirewall
    dsimp only
    split
    · simp [FirewallParts.reason]
    · simp only [↓reduceIte]
      split
      · simp [FirewallParts.reason]
      · next h =>
        intro _
        simp only [Bool.not_eq_true', Bool.and_eq_true, Bool.eq_false_iff, ne_eq,
          Classical.not_not] at h
        have h1 := FirewallStatefulSym.symEvalStatefulRuleset_fullCorrect _ old.chains old.depth main
          old.policy h.1
        have h2 := FirewallStatefulSym.symEvalStatefulRuleset_fullCorrect _ new.chains new.depth main
          new.policy h.2
        have hfa : ∀ x y : Action × Network.Persistent, FirewallStatefulSym.FullAgree false x y ↔
            x.2 = y.2 :=
          fun x y => ⟨fun h => h.2, fun h => ⟨fun h' => absurd h' Bool.false_ne_true, h⟩⟩
        have hn := splitSearch_eq_none (fun s => by
          have := FirewallStatefulSym.findStatefulFullDiff_none_iff h1 h2 false s
          simp only [hfa] at this
          exact this) (ifaceLevels (testsOf old new)) region
        cases quiet
        · simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true,
            Option.isNone_iff_eq_none, hn]
          rfl
        · simp only [↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, Option.isNone_none]
          exact iff_of_true trivial (hq rfl)

theorem stateFindings_all (main : String) (old new : Ruleset) (stateful : Bool) (region : PacketSet)
    (hs : (prepareFirewall main old new stateful).parts.reason = none) :
    ((prepareFirewall main old new stateful).stateFindings region).all (·.ok) = true ↔
      (stateful = true → Intent.StateKept main old new region) :=
  stateFindings_all_of main old new stateful region hs false (fun h => absurd h Bool.false_ne_true)

/-- When the combined search finds nothing in `region`, no valid packet of it gets another decision
    or leaves another persistent state. -/
theorem quiet_sound (main : String) (old new : Ruleset) (stateful : Bool) (region : PacketSet)
    (hq : (prepareFirewall main old new stateful).quiet region = true) :
    ¬ Intent.DiffersIn (old.eval main) (new.eval main) region ∧ Intent.StateKept main old new region := by
  unfold FirewallPrepared.quiet at hq
  split at hq
  · next p1 p2 hp =>
    unfold prepareFirewall at hp
    dsimp only at hp
    split at hp
    · cases hp
    · split at hp
      · split at hp
        · cases hp
        · next h =>
          injection hp with e1 e2
          subst e1 e2
          simp only [Bool.not_eq_true', Bool.and_eq_true, Bool.eq_false_iff, ne_eq,
            Classical.not_not] at h
          have h1 := FirewallStatefulSym.symEvalStatefulRuleset_fullCorrect _ old.chains old.depth
            main old.policy h.1
          have h2 := FirewallStatefulSym.symEvalStatefulRuleset_fullCorrect _ new.chains new.depth
            main new.policy h.2
          have hn := splitSearch_eq_none (fun s => by
            have := FirewallStatefulSym.findStatefulFullDiff_none_iff h1 h2 true s
            simp only [FirewallStatefulSym.fullAgree_true] at this
            rw [← FirewallStatefulSym.findStatefulFullDiffPar_eq] at this
            exact this) (ifaceLevels (testsOf old new)) region
          rw [Option.isNone_iff_eq_none] at hq
          replace hq := hn.1 hq
          refine ⟨?_, fun p hv hm => congrArg Prod.snd (hq p hv hm)⟩
          rintro ⟨p, hv, hm, hne⟩
          exact hne (congrArg Prod.fst (hq p hv hm))
      · split at hp <;> cases hp
  · cases hq

/-! ### The intent answered on several threads -/

theorem changesFindingsPar_eq (P : FirewallPrepared) (main : String) (cs : List FwChange)
    (invariants : List FwInvariant) (quiet : Task Bool) :
    P.changesFindingsPar main cs invariants quiet = P.changesFindings main cs invariants quiet.get := by
  unfold FirewallPrepared.changesFindingsPar FirewallPrepared.changesFindings
  simp only [parMap_eq, List.flatMap_def]
  rfl

theorem stateFindingsPar_eq (P : FirewallPrepared) (region : PacketSet) (quiet : Bool) :
    P.stateFindingsPar region quiet = P.stateFindings region quiet := by
  unfold FirewallPrepared.stateFindingsPar FirewallPrepared.stateFindings
  rfl

/-- `answer` decides a firewall intent with `answerIntentPar`, on several threads: its answer is that
    of `answerIntent`. -/
theorem answerIntentPar_eq (stateful : Bool) (main : String) (old new : Ruleset) (i : FwIntent)
    (allowed : Bool) :
    answerIntentPar (prepareFirewall main old new stateful) stateful main old new i allowed =
      answerIntent (prepareFirewall main old new stateful) stateful main old new i allowed := by
  unfold answerIntentPar answerIntent
  split
  · rfl
  · cases i with
    | changes cs invariants => simp only [changesFindingsPar_eq, stateFindingsPar_eq]; rfl
    | delta d invariants => simp only [stateFindingsPar_eq]

/-- **Intents.** Unless the answer is `unsupported`, the checker certifies an intent exactly when
    it holds: the translation of the intent to searches of the checker is exact. -/
theorem firewallIntent_complete (stateful : Bool) (main : String) (old new : Ruleset) (i : FwIntent)
    (allowed : Bool)
    (hs : statusOf (answer (.firewallIntent stateful main old new i allowed)) ≠ some "unsupported") :
    statusOf (answer (.firewallIntent stateful main old new i allowed)) = some "certified" ↔
      (Request.firewallIntent stateful main old new i allowed).Holds := by
  have hans : answer (.firewallIntent stateful main old new i allowed) =
      answerIntent (prepareFirewall main old new stateful) stateful main old new i allowed :=
    answerIntentPar_eq stateful main old new i allowed
  rw [hans] at hs ⊢
  show _ ↔ i.Holds main old new ∧
    (stateful = true → Intent.StateKept main old new (i.keptRegion main allowed))
  unfold answerIntent at hs ⊢
  rcases prepareFirewall_sound main old new stateful with ⟨reason, hp⟩ | h
  · simp only [hp, FirewallParts.reason] at hs
    exact absurd (statusOf_unsupported reason) hs
  rw [h.reason] at hs ⊢
  cases i with
  | changes cs invariants =>
    have hq := quiet_sound main old new stateful
      (SymSet.diff (hookRegion main) (unionAll (cs.map FwChange.region)))
    have hst := stateFindings_all_of main old new stateful
      ((FwIntent.changes cs invariants).keptRegion main allowed) h.reason
      ((prepareFirewall main old new stateful).quiet
        (SymSet.diff (hookRegion main) (unionAll (cs.map FwChange.region))) && allowed) (fun e => by
        rw [Bool.and_eq_true] at e
        obtain ⟨e1, e2⟩ := e
        subst e2
        exact (hq e1).2)
    have := changesFindings_all_of h cs invariants ((prepareFirewall main old new stateful).quiet
      (SymSet.diff (hookRegion main) (unionAll (cs.map FwChange.region)))) (fun e => (hq e).1)
    clear hq
    simp only [statusOf_intentEntries] at hs ⊢
    rw [List.all_append] at *
    split <;> simp_all
  | delta d invariants =>
    have hst := stateFindings_all main old new stateful
      ((FwIntent.delta d invariants).keptRegion main allowed) h.reason
    dsimp only at hs ⊢
    revert hs
    cases href : d.referenceVersion main old new with
    | none =>
      intro _
      simp only [statusOf_intentEntries]
      have := deltaFindings_all h none d invariants (by rw [href]; trivial)
      rw [List.all_append]
      split <;> simp_all
    | some ref =>
      dsimp only
      rcases referencePrepared_sound main ref new stateful with ⟨reason, hr⟩ | hR
      · simp only [hr, FirewallParts.reason]
        intro hs
        exact absurd (statusOf_unsupported _) hs
      · rw [hR.reason]
        intro _
        simp only [statusOf_intentEntries]
        have := deltaFindings_all h (some (referencePrepared main ref new stateful)) d invariants
          (by rw [href]; exact hR)
        rw [List.all_append]
        split <;> simp_all

end Intents

/-! ## 4. Nginx -/

theorem visiblyDiffer_holds (o1 o2 : SymOutcome) (r : HttpRequest) :
    (visiblyDiffer o1 o2).Holds r fun b => b = true ↔ VisiblyDiffer (o1.denote r) (o2.denote r) := by
  cases o1 <;> cases o2 <;>
    first
    | exact Tree.Holds.leaf (by simp [VisiblyDiffer, SymOutcome.denote])
    | exact (sameValue_holds _ _ r).bind fun same hs => Tree.Holds.leaf (by
        subst hs; simp [VisiblyDiffer, SymOutcome.denote])

/-- The tree of the search for a witness of an Nginx evolution. -/
theorem visibleTree_holds (old new : List (List LocationBlock)) (r : HttpRequest) :
    ((serversTree 0 old).bind fun o1 => (serversTree 0 new).bind fun o2 => visiblyDiffer o1 o2).Holds r
      fun b => b = true ↔ VisiblyDiffer (evalServers old r) (evalServers new r) :=
  (serversTree_computes old r).bind fun o1 h1 => (serversTree_computes new r).bind fun o2 h2 => by
    rw [← h1, ← h2]
    exact visiblyDiffer_holds o1 o2 r

theorem Findings.verdict_unsupported_of {f : Findings} (h : f.supported = false) :
    f.verdict = .unsupported := by
  simp [Findings.verdict, h]

theorem Findings.effect_of_certified {f : Findings} (h : f.verdict = .certified) :
    (foundIn f.effect).isSome = true := by
  unfold Findings.verdict at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · next s hs => rw [hs]; rfl
  · cases h

/-- The status of the answer to an Nginx evolution. -/
theorem statusOf_answerNginx_evolution (P : NginxPrepared) (delta : HttpReqSet) (spec : OutcomeSpec)
    (witness : Option HttpReqSet) :
    statusOf (answerNginx P true delta spec witness) =
      let findings := searchRegionsCached P delta spec
      let found := match witness with
        | none => findings.effect
        | some r => look (onlyIn (SymSet.inter delta r)
            (P.t1.bind fun o1 => P.t2.bind fun o2 => visiblyDiffer o1 o2))
      if !isSettled found then some "unsupported"
      else
        match findings.verdict with
        | .unsupported => some "unsupported"
        | .certified => some (if (foundIn found).isSome then "certified" else "counterexample")
        | _ => some "counterexample" := by
  obtain ⟨old, new, t1, t2, d, b⟩ := P
  unfold answerNginx
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases witness <;> dsimp only <;> split <;>
    first
    | exact statusOf_unsupported _
    | split <;> simp_all [statusOf_unsupported, statusOf_entries]

theorem not_certified_of_verdict {old new : List (List LocationBlock)} {delta : HttpReqSet}
    {spec : OutcomeSpec} {v : EvolutionResult} (hv : checkRegionsCached old new delta spec = v)
    (hu : v ≠ .unsupported) (hc : v ≠ .certified) :
    ¬ CertifiedEvolution (regionContract old new delta spec) := fun h => by
  have hs : regionsCachedSupported old new delta spec = true := by
    cases hh : regionsCachedSupported old new delta spec
    · exact absurd (hv ▸ Findings.verdict_unsupported_of hh) hu
    · rfl
  exact hc (hv ▸ (checkRegionsCached_certified_iff hs).2 h)

theorem witness_found_iff (old new : List (List LocationBlock)) (delta w : HttpReqSet)
    (hset : isSettled (look (onlyIn (SymSet.inter delta w) ((prepareNginx old new).t1.bind fun o1 =>
      (prepareNginx old new).t2.bind fun o2 => visiblyDiffer o1 o2))) = true) :
    (foundIn (look (onlyIn (SymSet.inter delta w) ((prepareNginx old new).t1.bind fun o1 =>
      (prepareNginx old new).t2.bind fun o2 => visiblyDiffer o1 o2)))).isSome = true ↔
    ∃ r, Sendable r ∧ SymSet.mem (SymSet.inter delta w) (RequestCore.of r) ∧
      VisiblyDiffer (evalServers old r) (evalServers new r) := by
  cases hl : look (onlyIn (SymSet.inter delta w) ((prepareNginx old new).t1.bind fun o1 =>
      (prepareNginx old new).t2.bind fun o2 => visiblyDiffer o1 o2)) with
  | unsupported => rw [hl] at hset; cases hset
  | absent =>
    simp only [foundIn, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro r hr hm hvis
    exact look_absent hl hr (onlyIn_holds _ (visibleTree_holds old new r)) ⟨hm, hvis⟩
  | found s =>
    simp only [foundIn, Option.isSome_some, true_iff]
    exact ⟨_, look_found hl (onlyIn_holds _ (visibleTree_holds old new _))⟩

theorem nginx_complete (evolution : Bool) (old new : List (List LocationBlock)) (delta : HttpReqSet)
    (spec : OutcomeSpec) (witness : Option HttpReqSet)
    (hs : statusOf (answer (.nginx evolution old new delta spec witness)) ≠ some "unsupported") :
    statusOf (answer (.nginx evolution old new delta spec witness)) = some "certified" ↔
      (Request.nginx evolution old new delta spec witness).Holds := by
  unfold answer at hs ⊢
  unfold Request.Holds
  cases evolution
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold answerNginx at hs ⊢
    simp only [Bool.not_false, ↓reduceIte] at hs ⊢
    cases hc : checkServersCached (prepareNginx old new) with
    | unsupported => rw [hc] at hs; exact absurd (statusOf_unsupported _) hs
    | absent =>
      have hset : isSettled (checkServersCached (prepareNginx old new)) = true := by rw [hc]; rfl
      simp only [statusOf_equivalence, Option.isNone_none, ↓reduceIte, true_iff]
      exact (checkServersCached_absent_iff hset).1 hc
    | found s =>
      simp only [statusOf_equivalence, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hv, hne⟩ := checkServersCached_found hc
      exact ⟨fun h => by simp at h, fun hall => absurd (hall _ hv) hne⟩
  · simp only [↓reduceIte]
    rw [statusOf_answerNginx_evolution] at hs ⊢
    have hver : (searchRegionsCached (prepareNginx old new) delta spec).verdict =
      checkRegionsCached old new delta spec := rfl
    cases witness with
    | none =>
      dsimp only at hs ⊢
      split at hs
      · exact absurd rfl hs
      · next hset =>
        simp only [hset, Bool.false_eq_true, ↓reduceIte]
        cases hv : (searchRegionsCached (prepareNginx old new) delta spec).verdict with
        | unsupported => rw [hv] at hs; exact absurd rfl hs
        | certified =>
          rw [Findings.effect_of_certified hv]
          simp only [↓reduceIte, true_iff]
          exact ⟨checkRegionsCached_certified (hver ▸ hv), fun _ h => by cases h⟩
        | safetyViolation | ineffective | regression =>
          simp only [Option.some.injEq]
          exact ⟨fun h => by simp at h,
            fun h => absurd h.1 (not_certified_of_verdict (hver ▸ hv) (by simp) (by simp))⟩
    | some w =>
      dsimp only at hs ⊢
      split at hs
      · exact absurd rfl hs
      · next hset =>
        simp only [hset, Bool.false_eq_true, ↓reduceIte]
        have hw := witness_found_iff old new delta w (by simpa using hset)
        cases hv : (searchRegionsCached (prepareNginx old new) delta spec).verdict with
        | unsupported => rw [hv] at hs; exact absurd rfl hs
        | certified =>
          have hc := checkRegionsCached_certified (hver ▸ hv)
          simp only [Option.some.injEq]
          constructor
          · intro h
            refine ⟨hc, fun w' hw' => ?_⟩
            cases hw'
            refine hw.1 ?_
            revert h
            split <;> simp_all
          · intro h
            rw [hw.2 (h.2 w rfl)]
            rfl
        | safetyViolation | ineffective | regression =>
          simp only [Option.some.injEq]
          exact ⟨fun h => by simp at h,
            fun h => absurd h.1 (not_certified_of_verdict (hver ▸ hv) (by simp) (by simp))⟩

/-! ## 4b. Nginx intents -/

section NginxIntents

open DiffProve.Intent (NgAnswer NgChange NgClaim NgDelta NgIntent NgInvariant NgDecides NgDiffersIn
  ReqMem Replaces)

theorem all_iff_settled {α : Type} {l : List α} {ok st : α → Bool} {P : α → Prop}
    (h : ∀ a, st a = true → (ok a = true ↔ P a)) (hs : l.all st = true) :
    l.all ok = true ↔ ∀ a ∈ l, P a := by
  rw [List.all_eq_true] at hs ⊢
  exact ⟨fun h1 a ha => (h a (hs a ha)).1 (h1 a ha), fun h1 a ha => (h a (hs a ha)).2 (h1 a ha)⟩

/-- A settled search in `set` finds nothing exactly when no request of `set` that a client can send
    makes the tree true. -/
theorem lookIn_none_iff {set : HttpReqSet} {t : Tree Bool} {Bad : HttpRequest → Prop}
    (ht : ∀ r, t.Holds r fun b => b = true ↔ Bad r) (hs : isSettled (lookIn set t) = true) :
    (foundIn (lookIn set t)).isNone = true ↔ ∀ r, Sendable r → ReqMem set r → ¬ Bad r := by
  cases h : lookIn set t with
  | unsupported => rw [h] at hs; cases hs
  | absent =>
    simp only [foundIn, Option.isNone_none, true_iff]
    intro r hr hm hb
    exact look_absent (t := onlyIn set t) h hr (onlyIn_holds set (ht r)) ⟨hm, hb⟩
  | found s =>
    simp only [foundIn, Option.isNone_some, Bool.false_eq_true, false_iff]
    intro hall
    obtain ⟨hv, hm, hb⟩ := look_found (t := onlyIn set t) h (onlyIn_holds set (ht _))
    exact hall _ hv hm hb

theorem decidesTree_holds {t : Tree SymOutcome} {f : HttpRequest → HttpOutcome} (h : Computes t f)
    (allowed : List NgAnswer) (r : HttpRequest) :
    (decidesTree t allowed).Holds r fun b => b = true ↔ Intent.coversAny allowed (f r) = false :=
  (unsafeTree_holds h _ _ r).imp fun b hb => by rw [hb, Bool.not_eq_true']

theorem decides_iff (old new : List (List LocationBlock)) (ofV1 : Bool) (set : HttpReqSet)
    (allowed : List NgAnswer)
    (hs : isSettled ((prepareNginx old new).decides ofV1 set allowed) = true) :
    (foundIn ((prepareNginx old new).decides ofV1 set allowed)).isNone = true ↔
      NgDecides Sendable (if ofV1 then evalServers old else evalServers new) set allowed := by
  have hc : Computes (if ofV1 then (prepareNginx old new).t1 else (prepareNginx old new).t2)
      (if ofV1 then evalServers old else evalServers new) := by
    cases ofV1 <;> exact serversTree_computes _
  refine (lookIn_none_iff (fun r => decidesTree_holds hc allowed r) hs).trans ?_
  unfold NgDecides
  simp only [Bool.not_eq_false]

theorem change_iff' (old new : List (List LocationBlock)) (set : HttpReqSet)
    (hs : isSettled ((prepareNginx old new).change set) = true) :
    (foundIn ((prepareNginx old new).change set)).isSome = true ↔
      NgDiffersIn Sendable (evalServers old) (evalServers new) set := by
  unfold NginxPrepared.change at hs ⊢
  cases h : (searchRegionsCached (prepareNginx old new) set []).effect with
  | unsupported => rw [h] at hs; cases hs
  | absent =>
    simp only [foundIn, Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨r, hv, hm, hne⟩
    exact hne (cached_effect_absent h hv hm)
  | found s =>
    simp only [foundIn, Option.isSome_some, true_iff]
    obtain ⟨hv, hm, hne⟩ := cached_effect_found h
    exact ⟨_, hv, hm, hne⟩

theorem change_none_iff (old new : List (List LocationBlock)) (set : HttpReqSet)
    (hs : isSettled ((prepareNginx old new).change set) = true) :
    (foundIn ((prepareNginx old new).change set)).isNone = true ↔
      ¬ NgDiffersIn Sendable (evalServers old) (evalServers new) set := by
  rw [← change_iff' old new set hs]
  cases foundIn ((prepareNginx old new).change set) <;> simp

theorem relabelTree_computes {t : Tree SymOutcome} {F : HttpRequest → HttpOutcome} (h : Computes t F)
    (f g : Nat → Nat) : Computes (relabelTree f g t) (fun r => Intent.relabel f g (F r)) :=
  fun r => (h r).bind fun o ho => Tree.Holds.leaf (by rw [relabelSym_denote, ho])

theorem replaceTree_holds (old new : List (List LocationBlock)) (a b : NgAnswer) (r : HttpRequest) :
    (replaceTree (serversTree 0 old) (serversTree 0 new) a b).Holds r fun x => x = true ↔
      ¬ ((a.covers (evalServers old r) && b.covers (evalServers new r)) = true ∨
        Intent.erase (evalServers old r) = Intent.erase (evalServers new r)) := by
  refine (serversTree_computes old r).bind fun o1 h1 => (serversTree_computes new r).bind
    fun o2 h2 => (unsafeOut_holds _ _ o1 r).bind fun u1 hu1 => (unsafeOut_holds _ _ o2 r).bind
    fun u2 hu2 => ?_
  subst hu1 hu2
  rw [← h1, ← h2]
  simp only [Intent.coversAny, List.any_cons, List.any_nil, Bool.or_false, Bool.not_not]
  refine Tree.Holds.ite (fun hc => Tree.Holds.leaf ?_) (fun hc => ?_)
  · exact ⟨fun h => (by cases h), fun h => absurd (Or.inl hc) h⟩
  · refine (differ_holds _ _ r).imp fun x hx => ?_
    rw [hx, relabelSym_denote, relabelSym_denote]
    have hc' : (a.covers (o1.denote r) && b.covers (o2.denote r)) = false := Bool.eq_false_iff.2 hc
    rw [hc']
    simp [Intent.erase]

theorem partial_iff (old new : List (List LocationBlock)) (set : HttpReqSet) (before after : List NgAnswer)
    (hs : ((prepareNginx old new).partialChange set before after).2 = true) :
    ((prepareNginx old new).partialChange set before after).1.ok = true ↔
      (NgDecides Sendable (evalServers old) set before ∧
          NgDecides Sendable (evalServers new) set (before ++ after)) ∨
        (NgDecides Sendable (evalServers new) set after ∧
          NgDecides Sendable (evalServers old) set (before ++ after)) ∨
        Replaces Sendable (evalServers old) (evalServers new) set (Intent.replacement before after) := by
  unfold NginxPrepared.partialChange at hs ⊢
  dsimp only at hs ⊢
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hs
  obtain ⟨⟨s1, s2, s1b, s2b⟩, sr⟩ := hs
  have d1 := decides_iff old new true set before s1
  have d2 := decides_iff old new false set after s2
  have d1b := decides_iff old new true set (before ++ after) s1b
  have d2b := decides_iff old new false set (before ++ after) s2b
  simp only [↓reduceIte, Bool.false_eq_true] at d1 d2 d1b d2b
  simp only [Bool.or_eq_true, Bool.and_eq_true, d1, d2, d1b, d2b, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  revert sr
  cases hr : Intent.replacement before after with
  | none => intro _; simp [Replaces]
  | some ab =>
    obtain ⟨a, b⟩ := ab
    intro sr
    simp only [Option.map_some, Option.getD_some] at sr ⊢
    refine (lookIn_none_iff (fun r => replaceTree_holds old new a b r) sr).trans ?_
    simp only [Replaces, Classical.not_not]

theorem directives_iff (old new : List (List LocationBlock)) (set : HttpReqSet) (t1 t2 : List (Nat × Nat))
    (hs : isSettled (lookIn set (directivesTree (prepareNginx old new).t1 (prepareNginx old new).t2 t1 t2)) = true) :
    (foundIn (lookIn set (directivesTree (prepareNginx old new).t1 (prepareNginx old new).t2 t1 t2))).isNone = true ↔
      ∀ x, Sendable x → ReqMem set x →
        Intent.relabel (Intent.lookupCtx t1) (Intent.lookupCtx t1) (evalServers old x) =
          Intent.relabel (Intent.lookupCtx t2) (Intent.lookupCtx t2) (evalServers new x) := by
  refine (lookIn_none_iff (fun r => diffTree_holds (relabelTree_computes (serversTree_computes old) _ _)
    (relabelTree_computes (serversTree_computes new) _ _) r) hs).trans ?_
  simp only [Classical.not_not]

theorem changeChecks_iff (old new : List (List LocationBlock)) (n : Nat) (c : NgChange)
    (hs : ((prepareNginx old new).changeChecks n c).all (·.2) = true) :
    ((prepareNginx old new).changeChecks n c).all (·.1.ok) = true ↔
      c.Holds Sendable n (evalServers old) (evalServers new) := by
  obtain ⟨header, excepts, claim, isPartial⟩ := c
  unfold NginxPrepared.changeChecks at hs ⊢
  unfold NgChange.Holds
  dsimp only at hs ⊢
  rw [List.all_append] at hs ⊢
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hs ⊢
  have he := change_iff' old new _ hs.2
  rw [he]
  refine and_congr ?_ Iff.rfl
  have hs1 := hs.1
  cases claim with
  | directives t1 t2 =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, noneFound] at hs1 ⊢
    exact directives_iff old new _ t1 t2 hs1
  | outcomes before after =>
    dsimp only at hs1 ⊢
    cases isPartial
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, noneFound] at hs1 ⊢
      have d1 := decides_iff old new true _ before hs1.1
      have d2 := decides_iff old new false _ after hs1.2
      simp only [↓reduceIte, Bool.false_eq_true] at d1 d2
      rw [d1, d2]
    · simp only [↓reduceIte, List.all_cons, List.all_nil, Bool.and_true] at hs1 ⊢
      exact partial_iff old new _ before after hs1

theorem invariant_iff (old new : List (List LocationBlock)) (within : HttpReqSet → HttpReqSet)
    (i : NgInvariant) (hs : ((prepareNginx old new).invariant within i).2 = true) :
    ((prepareNginx old new).invariant within i).1.ok = true ↔
      ∀ p ∈ i.parts, NgDecides Sendable (evalServers new) (within p.1) p.2 := by
  unfold NginxPrepared.invariant at hs ⊢
  dsimp only at hs ⊢
  rw [List.all_map] at hs ⊢
  refine all_iff_settled (fun p hp => ?_) hs
  have := decides_iff old new false (within p.1) p.2 hp
  simpa using this

theorem noneFound_ok (P : NginxPrepared) (name : String) (s : Tree.Search) (extra : Entries) :
    (noneFound P name s extra).1.ok = (foundIn s).isNone := rfl

theorem noneFound_settled (P : NginxPrepared) (name : String) (s : Tree.Search) (extra : Entries) :
    (noneFound P name s extra).2 = isSettled s := rfl

theorem intentChecks_iff (old new : List (List LocationBlock)) (i : NgIntent)
    (hs : ((prepareNginx old new).intentChecks i).all (·.2) = true) :
    ((prepareNginx old new).intentChecks i).all (·.1.ok) = true ↔ i.Holds Sendable old new := by
  cases i with
  | changes cs invariants =>
    unfold NginxPrepared.intentChecks at hs ⊢
    unfold NgIntent.Holds
    dsimp only at hs ⊢
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      List.all_flatMap, List.all_map, Function.comp_def, noneFound_ok, noneFound_settled] at hs ⊢
    have hc := hs.1.1
    have hi := hs.1.2
    have hr := hs.2
    rw [all_iff_settled (fun c hc' => changeChecks_iff old new _ c hc') hc,
      all_iff_settled (fun i hi' => invariant_iff old new _ i hi') hi,
      change_none_iff old new _ hr, prepareNginx_old]
    exact and_assoc
  | delta d invariants =>
    unfold NginxPrepared.intentChecks at hs ⊢
    unfold NgIntent.Holds
    dsimp only at hs ⊢
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      List.all_map, Function.comp_def, NginxPrepared.part, noneFound_ok, noneFound_settled] at hs ⊢
    have hp := hs.1.1
    have hi := hs.1.2
    have hw := hs.2.1
    have hr := hs.2.2
    have dec : ∀ p : HttpReqSet × List NgAnswer,
        isSettled ((prepareNginx old new).decides false p.1 p.2) = true →
        ((foundIn ((prepareNginx old new).decides false p.1 p.2)).isNone = true ↔
          NgDecides Sendable (evalServers new) p.1 p.2) := fun p h => by
      have := decides_iff old new false p.1 p.2 h
      simpa using this
    rw [all_iff_settled dec hp, all_iff_settled dec hi, List.forall_mem_append,
      change_none_iff old new _ hr]
    simp only [lookIn] at hw ⊢
    rw [witness_found_iff old new _ _ hw]
    simp only [and_assoc]
    rfl

/-- **Nginx intents.** Unless the answer is `unsupported`, the checker certifies an intent exactly
    when it holds, for every request that a client can send: the translation of the intent to
    searches of the checker is exact. -/
theorem nginxIntent_complete (old new : List (List LocationBlock)) (i : NgIntent)
    (hs : statusOf (answer (.nginxIntent old new i)) ≠ some "unsupported") :
    statusOf (answer (.nginxIntent old new i)) = some "certified" ↔
      (Request.nginxIntent old new i).Holds := by
  have hans : answer (.nginxIntent old new i) = answerNginxIntent (prepareNginx old new) i := rfl
  rw [hans] at hs ⊢
  show _ ↔ i.Holds Sendable old new
  unfold answerNginxIntent at hs ⊢
  dsimp only at hs ⊢
  by_cases hset : ((prepareNginx old new).intentChecks i).all (·.2) = true
  · simp only [hset, ↓reduceIte]
    rw [statusOf_intentEntries, List.all_map]
    have := intentChecks_iff old new i hset
    simp only [Function.comp_def] at this ⊢
    split <;> simp_all
  · rw [Bool.not_eq_true] at hset
    simp only [hset, Bool.false_eq_true, ↓reduceIte, statusOf_unsupported] at hs
    exact absurd rfl hs

end NginxIntents

/-! ## 5. Python, and the theorems on `run` -/

theorem python_complete (P : PyCheck.Problem) (changes untouched : List String)
    (hs : statusOf (answer (.python P changes untouched)) ≠ some "unsupported") :
    statusOf (answer (.python P changes untouched)) = some "certified" ↔
      (Request.python P changes untouched).Holds := by
  unfold answer answerPython Request.Holds at *
  dsimp only at hs ⊢
  split
  · next hall =>
    simp only [statusOf_cons, true_iff]
    exact PyCheck.check_certified hall
  · split
    · next _ hany =>
      simp only [statusOf_cons, Option.some.injEq]
      obtain ⟨st, hmem, hr⟩ := List.any_eq_true.1 hany
      exact ⟨fun h => by simp at h, fun hc => absurd hc (PyCheck.check_refuted hmem hr)⟩
    · next hall hany =>
      simp only [hall, hany, Bool.false_eq_true, ↓reduceIte, statusOf_cons] at hs
      exact absurd rfl hs

/-- Unless the answer is `unsupported`, it is `certified` exactly when the decoded request holds. -/
theorem answer_complete (r : Request) (hs : statusOf (answer r) ≠ some "unsupported") :
    statusOf (answer r) = some "certified" ↔ r.Holds := by
  cases r with
  | firewall stateful main old new q => exact firewall_complete stateful main old new q hs
  | firewallIntent stateful main old new i allowed =>
    exact firewallIntent_complete stateful main old new i allowed hs
  | nginx evolution old new delta spec witness =>
    exact nginx_complete evolution old new delta spec witness hs
  | nginxIntent old new i => exact nginxIntent_complete old new i hs
  | python P changes untouched => exact python_complete P changes untouched hs
  | pythonEval p index inputs =>
    unfold answer Request.Holds
    rw [statusOf_cons]
    simp

theorem answer_sound {r : Request} (h : statusOf (answer r) = some "certified") : r.Holds :=
  (answer_complete r (by rw [h]; simp)).1 h

theorem answer_refutes {r : Request} (h : statusOf (answer r) = some "counterexample") :
    ¬ r.Holds := fun hr => by
  have := (answer_complete r (by rw [h]; simp)).2 hr
  rw [h] at this
  simp at this

theorem run_ok {j : Json} {entries : Entries} (h : run j = .ok entries) :
    ∃ r, decode j = .ok r ∧ answer r = entries := by
  unfold run at h
  cases hd : decode j with
  | error e => rw [hd] at h; cases h
  | ok r =>
    rw [hd] at h
    cases h
    exact ⟨r, rfl, rfl⟩

theorem holds_iff {j : Json} {r : Request} (hd : decode j = .ok r) : Holds j ↔ r.Holds := by
  constructor
  · rintro ⟨r', hd', hr⟩
    rw [hd] at hd'
    cases hd'
    exact hr
  · exact fun hr => ⟨r, hd, hr⟩

/-- **Soundness.** When `diffprove-check` prints `certified`, the request holds. -/
theorem run_sound {j : Json} {entries : Entries} (h : run j = .ok entries)
    (hc : statusOf entries = some "certified") : Holds j := by
  obtain ⟨r, hd, rfl⟩ := run_ok h
  exact (holds_iff hd).2 (answer_sound hc)

/-- **Refutation.** When `diffprove-check` prints `counterexample`, the request does not hold. -/
theorem run_refutes {j : Json} {entries : Entries} (h : run j = .ok entries)
    (hc : statusOf entries = some "counterexample") : ¬ Holds j := by
  obtain ⟨r, hd, rfl⟩ := run_ok h
  rw [holds_iff hd]
  exact answer_refutes hc

/-- **Completeness.** Unless `diffprove-check` prints `unsupported`, it prints `certified` exactly
    when the request holds. -/
theorem run_complete {j : Json} {entries : Entries} (h : run j = .ok entries)
    (hs : statusOf entries ≠ some "unsupported") :
    statusOf entries = some "certified" ↔ Holds j := by
  obtain ⟨r, hd, rfl⟩ := run_ok h
  rw [holds_iff hd]
  exact answer_complete r hs

/-! ## 6. Serve mode -/

theorem lookupFirewall_memo {cache : FirewallCache}
    (hv : ∀ e ∈ cache, e.2.1 = prepareFirewall e.2.1.main e.2.1.old e.2.1.new e.1 ∧
      MemoValid e.2.1 e.2.2)
    (stateful : Bool) (main : String) (old new : Ruleset) :
    MemoValid (lookupFirewall cache stateful main old new).1
      (lookupFirewall cache stateful main old new).2 := by
  unfold lookupFirewall
  cases hf : cache.find? (fun (s, p, _) => p.isFor stateful s main old new) with
  | none => exact MemoValid.nil _
  | some e =>
    obtain ⟨s, p, memo⟩ := e
    exact (hv _ (List.mem_of_find?_eq_some hf)).2

/-- From a valid cache, the serve mode gives the answer of a single run. -/
theorem answerCached_fst {cache : ServeCache} (hv : cache.Valid) (r : Request) :
    (answerCached cache r).1 = answer r := by
  cases r with
  | nginx evolution old new delta spec witness =>
    show answerNginx (lookupNginx cache.nginx old new) evolution delta spec witness = _
    rw [lookupNginx_eq hv.1]
    rfl
  | firewall stateful main old new q =>
    show (answerFirewall (lookupFirewall cache.firewall stateful main old new).1 q
      (lookupFirewall cache.firewall stateful main old new).2).1 = _
    rw [(answerFirewall_spec (lookupFirewall_memo hv.2 stateful main old new) q).1,
      lookupFirewall_fst hv.2, answer_firewall]
  | firewallIntent | nginxIntent | python | pythonEval => rfl

/-- The serve mode keeps a valid cache. -/
theorem answerCached_valid {cache : ServeCache} (hv : cache.Valid) (r : Request) :
    (answerCached cache r).2.Valid := by
  cases r with
  | nginx evolution old new delta spec witness =>
    refine ⟨fun p hp => ?_, hv.2⟩
    rcases List.mem_cons.1 (List.mem_of_mem_take hp) with rfl | hp
    · rw [lookupNginx_eq hv.1]
      rfl
    · exact hv.1 p ((List.mem_filter.1 hp).1)
  | firewall stateful main old new q =>
    refine ⟨hv.1, fun e he => ?_⟩
    rcases List.mem_cons.1 (List.mem_of_mem_take he) with rfl | he
    · have hfst := lookupFirewall_fst hv.2 stateful main old new
      have hmemo := lookupFirewall_memo hv.2 stateful main old new
      refine ⟨?_, ?_⟩
      · show (lookupFirewall cache.firewall stateful main old new).1 = prepareFirewall
          (lookupFirewall cache.firewall stateful main old new).1.main
          (lookupFirewall cache.firewall stateful main old new).1.old
          (lookupFirewall cache.firewall stateful main old new).1.new stateful
        rw [hfst]
        rfl
      · exact (answerFirewall_spec hmemo q).2
    · exact hv.2 e ((List.mem_filter.1 he).1)
  | firewallIntent | nginxIntent | python | pythonEval => exact hv

/-- **Serve mode.** From a valid cache, `runCached` answers as `run`. -/
theorem runCached_fst {cache : ServeCache} (hv : cache.Valid) (j : Json) :
    (runCached cache j).map (·.1) = run j := by
  unfold runCached run
  cases decode j with
  | error e => rfl
  | ok r =>
    show Except.ok (answerCached cache r).1 = Except.ok (answer r)
    rw [answerCached_fst hv]

/-- **Serve mode.** `runCached` keeps the cache valid. -/
theorem runCached_valid {cache cache' : ServeCache} (hv : cache.Valid) {j : Json} {entries : Entries}
    (h : runCached cache j = .ok (entries, cache')) : cache'.Valid := by
  unfold runCached at h
  cases hd : decode j with
  | error e => rw [hd] at h; cases h
  | ok r =>
    rw [hd] at h
    have h' : answerCached cache r = (entries, cache') := Except.ok.inj h
    have := answerCached_valid hv r
    rw [h'] at this
    exact this

/-- A defined name stands for the value that the client sent for it: the decoder of a session decodes
    that value. -/
theorem Session.rulesetOf_eq {s : Session} (hv : ∀ d ∈ s.defined, ruleset d.2.1 = .ok d.2.2) (j : Json) :
    s.rulesetOf j = ruleset (s.source j) := by
  cases j with
  | str n =>
    simp only [Session.rulesetOf, Session.source]
    cases hf : s.defined.find? (·.1 == n) with
    | none => rfl
    | some d => exact (hv d (List.mem_of_find?_eq_some hf)).symm
  | _ => rfl

/-- Without a defined name, a request of a session is decoded as a single run decodes it. -/
theorem decodeBy_ruleset : decodeBy ruleset = decode := rfl

theorem Session.valid_empty : Session.Valid {} :=
  ⟨ServeCache.valid_empty, fun _ h => by cases h⟩

/-- A definition keeps the session valid: the new ruleset is the decoding of the value sent. -/
theorem define_valid {s s' : Session} (hv : s.Valid) {j : Json} {entries : Entries}
    (h : define s j = .ok (entries, s')) : s'.Valid := by
  unfold define at h
  split at h
  · rename_i source _
    split at h
    · rename_i value hr
      cases h
      refine ⟨hv.1, fun d hd => ?_⟩
      rcases List.mem_cons.1 (List.mem_of_mem_take hd) with rfl | hd
      · exact hr
      · exact hv.2 d (List.mem_filter.1 hd).1
    · cases h
  all_goals cases h

/-- **Serve mode, sessions.** From a valid session, the answer to a request (not a definition) is the
    answer of a single run to the request with each defined name replaced by the value that the client
    sent for it in the session. -/
theorem runSession_fst {s : Session} (hv : s.Valid) {j : Json} (hk : isDefine j = false) :
    (runSession s j).map (·.1) = (decodeBy (fun v => ruleset (s.source v)) j).map answer := by
  have he : s.rulesetOf = fun v => ruleset (s.source v) := funext (Session.rulesetOf_eq hv.2)
  unfold runSession
  rw [if_neg (by simp [hk]), ← he]
  cases decodeBy s.rulesetOf j with
  | error e => rfl
  | ok r =>
    show Except.ok (answerCached s.cache r).1 = Except.ok (answer r)
    rw [answerCached_fst hv.1]

/-- **Serve mode, sessions.** `runSession` keeps the session valid. -/
theorem runSession_valid {s s' : Session} (hv : s.Valid) {j : Json} {entries : Entries}
    (h : runSession s j = .ok (entries, s')) : s'.Valid := by
  unfold runSession at h
  split at h
  · exact define_valid hv h
  · cases hd : decodeBy s.rulesetOf j with
    | error e => rw [hd] at h; cases h
    | ok r =>
      rw [hd] at h
      have h' : ((answerCached s.cache r).1, { s with cache := (answerCached s.cache r).2 }) =
          (entries, s') := Except.ok.inj h
      cases h'
      exact ⟨answerCached_valid hv.1 r, hv.2⟩

/-! ## 7. Static fragments

  `run_complete` holds unless the answer is `unsupported`. For the firewall and Nginx requests, the
  predicates below give a fragment on which the answer is never `unsupported`, computed from the
  inputs (rules, locations, regions) without any search: on it, completeness is unconditional. -/

theorem FirewallParts.reason_eq_none {p : FirewallParts} :
    p.reason = none ↔ ∀ r, p ≠ .unsupported r := by
  cases p <;> simp [FirewallParts.reason]

/-- `prepareFirewall` evaluates the rulesets exactly in the static fragment. -/
theorem prepareFirewall_reason_eq_none (main : String) (old new : Ruleset) (stateful : Bool) :
    (prepareFirewall main old new stateful).parts.reason = none ↔
      firewallFragment main old new stateful = true := by
  unfold prepareFirewall firewallFragment
  dsimp only
  cases stateful <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
  · split
    · next h =>
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h
      rcases h with h | h <;> simp_all [FirewallParts.reason]
    · split
      · next h' h =>
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h
        rcases h with h | h <;> simp_all [FirewallParts.reason]
      · next h' h => simp_all [FirewallParts.reason]

theorem statusOf_ne_of_parts {P : FirewallPrepared} (hp : P.parts.reason = none) (q : FirewallQuery) :
    statusOf (answerFirewallSpec P q) ≠ some "unsupported" := by
  unfold answerFirewallSpec answerDecisions
  rw [FirewallParts.reason_eq_none] at hp
  cases hparts : P.parts with
  | unsupported r => exact absurd hparts (hp r)
  | stateless | stateful =>
    simp only []
    split <;> split <;>
      simp [statusOf_equivalence, FirewallPrepared.evolution, statusOf_entries] <;> split <;> simp

/-- **Static fragment, firewall.** In the static fragment of the two rulesets, the answer to a
    firewall request is never `unsupported`. -/
theorem firewall_supported (stateful : Bool) (main : String) (old new : Ruleset) (q : FirewallQuery)
    (hf : firewallFragment main old new stateful = true) :
    statusOf (answer (.firewall stateful main old new q)) ≠ some "unsupported" := by
  rw [answer_firewall]
  exact statusOf_ne_of_parts ((prepareFirewall_reason_eq_none main old new stateful).2 hf) q

/-- **Static fragment, firewall.** Completeness of the stateless and stateful checkers, for both
    equivalences and evolutions, on the static fragment. -/
theorem firewall_complete_static (stateful : Bool) (main : String) (old new : Ruleset)
    (q : FirewallQuery) (hf : firewallFragment main old new stateful = true) :
    statusOf (answer (.firewall stateful main old new q)) = some "certified" ↔
      (Request.firewall stateful main old new q).Holds :=
  firewall_complete stateful main old new q (firewall_supported stateful main old new q hf)

/-- The reference version is evaluated exactly in its static fragment. -/
theorem referencePrepared_reason_eq_none (main : String) (ref new : Ruleset) (stateful : Bool) :
    (referencePrepared main ref new stateful).parts.reason = none ↔
      (firewallFragment main ref new stateful || (!stateful && firewallFragment main ref new true)) =
        true := by
  have h1 := prepareFirewall_reason_eq_none main ref new stateful
  have h2 := prepareFirewall_reason_eq_none main ref new true
  unfold referencePrepared
  dsimp only
  split
  · next r hr =>
    have hf : firewallFragment main ref new stateful = false := by
      rw [hr] at h1
      simpa [FirewallParts.reason] using h1
    cases stateful
    · simpa [hf] using h2
    · simp [hr, FirewallParts.reason, hf]
  · next hr =>
    have hn : (prepareFirewall main ref new stateful).parts.reason = none :=
      FirewallParts.reason_eq_none.2 hr
    simp [hn, h1.1 hn]

theorem statusOf_intentEntries_ne (findings : List Finding) :
    statusOf (intentEntries findings) ≠ some "unsupported" := by
  rw [statusOf_intentEntries]
  split <;> simp

/-- **Static fragment, firewall intents.** In the static fragment of the intent, its answer is never
    `unsupported`. -/
theorem firewallIntent_supported (stateful : Bool) (main : String) (old new : Ruleset)
    (i : Intent.FwIntent) (allowed : Bool) (hf : firewallIntentFragment stateful main old new i = true) :
    statusOf (answer (.firewallIntent stateful main old new i allowed)) ≠ some "unsupported" := by
  have hans : answer (.firewallIntent stateful main old new i allowed) =
      answerIntent (prepareFirewall main old new stateful) stateful main old new i allowed :=
    answerIntentPar_eq stateful main old new i allowed
  rw [hans]
  unfold firewallIntentFragment at hf
  rw [Bool.and_eq_true] at hf
  obtain ⟨h0, hi⟩ := hf
  have hp := (prepareFirewall_reason_eq_none main old new stateful).2 h0
  unfold answerIntent
  rw [hp]
  dsimp only
  cases i with
  | changes cs inv => exact statusOf_intentEntries_ne _
  | delta d inv =>
    dsimp only at hi ⊢
    revert hi
    cases d.referenceVersion main old new with
    | none => intro _; exact statusOf_intentEntries_ne _
    | some ref =>
      intro hi
      dsimp only
      rw [(referencePrepared_reason_eq_none main ref new stateful).2 hi]
      exact statusOf_intentEntries_ne _

/-- **Static fragment, firewall intents.** Completeness on the static fragment of the intent. -/
theorem firewallIntent_complete_static (stateful : Bool) (main : String) (old new : Ruleset)
    (i : Intent.FwIntent) (allowed : Bool) (hf : firewallIntentFragment stateful main old new i = true) :
    statusOf (answer (.firewallIntent stateful main old new i allowed)) = some "certified" ↔
      (Request.firewallIntent stateful main old new i allowed).Holds :=
  firewallIntent_complete stateful main old new i allowed
    (firewallIntent_supported stateful main old new i allowed hf)

theorem plainTree_oracles {α : Type} {t : Tree α} (h : plainTree t = true) : t.oracles = some [] := by
  unfold plainTree at h
  split at h
  · next heq => exact heq
  · cases h

theorem prepareNginx_diffBoxes {old new : List (List LocationBlock)}
    (h : nginxEquivFragment old new = true) : ∃ boxes, (prepareNginx old new).diffBoxes = some boxes := by
  obtain ⟨ns, _, he⟩ := Tree.explore_some_of_static h
  obtain ⟨out, ho, _⟩ := he Box.univ (Box.univ_namesIn ns)
  refine ⟨out.filterMap fun p => if p.2 then some p.1 else none, ?_⟩
  show Option.map _ ((onlyIn sendable (diffTree (serversTree 0 old) (serversTree 0 new))).explore Box.univ) = _
  rw [ho]
  rfl

theorem searchBoxesAux_settled {t : Tree Bool} (h : t.oracles = some []) :
    ∀ boxes : List Box, isSettled (searchBoxesAux t boxes) = true
  | [] => rfl
  | b :: rest => by
    obtain ⟨out, ho⟩ := Tree.explore_some_of_plain h b
    unfold searchBoxesAux
    rw [ho]
    dsimp only
    split
    · rfl
    · exact searchBoxesAux_settled h rest

theorem searchViolationBoxesAux_settled (o : HttpReqSet × List HttpOutcome) :
    ∀ boxes : List (Box × SymOutcome),
      (∀ p ∈ boxes, plainTree (onlyIn o.1 (unsafeOut (fun out => o.2.contains out) (fileNames o.2) p.2)) =
        true) →
      isSettled (searchViolationBoxesAux o (fun out => o.2.contains out) (fileNames o.2) boxes) = true
  | [], _ => rfl
  | (b, out) :: rest, h => by
    have ih := searchViolationBoxesAux_settled o rest fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨ps, hps⟩ := Tree.explore_some_of_plain (plainTree_oracles (h _ List.mem_cons_self)) b
    unfold searchViolationBoxesAux
    split
    · exact ih
    · rw [hps]
      dsimp only
      split
      · rfl
      · exact ih

theorem searchRegionsCached_safety (P : NginxPrepared) (delta : HttpReqSet) (spec : OutcomeSpec) :
    (searchRegionsCached P delta spec).safety = spec.map fun o => match P.t2Boxes.get with
      | some boxes => searchViolationBoxes boxes o
      | none => look (violationTree P.t2 o) := by
  unfold searchRegionsCached
  cases P.diffBoxes <;> rfl

theorem safety_settled {old new : List (List LocationBlock)} (delta : HttpReqSet) (spec : OutcomeSpec)
    (hf : nginxSafetyFragment (serversTree 0 new) spec = true) :
    (searchRegionsCached (prepareNginx old new) delta spec).safety.all isSettled = true := by
  rw [searchRegionsCached_safety]
  unfold nginxSafetyFragment at hf
  rw [Bool.or_eq_true, Bool.and_eq_true] at hf
  rcases hf with he | ⟨hs, hl⟩
  · rw [List.isEmpty_iff] at he
    subst he
    rfl
  obtain ⟨ns, _, hex⟩ := Tree.explore_some_of_static hs
  obtain ⟨out, ho, _⟩ := hex Box.univ (Box.univ_namesIn ns)
  have ht2 : (prepareNginx old new).t2Boxes.get = some (out.filterMap fun p => p.2.map fun o => (p.1, o)) := by
    show Option.map _ ((outcomesTree (serversTree 0 new)).explore Box.univ) = _
    rw [ho]
    rfl
  rw [List.all_map, List.all_eq_true]
  intro o hoin
  simp only [Function.comp, ht2]
  refine searchViolationBoxesAux_settled o _ fun p hp => ?_
  obtain ⟨q, hq, hqp⟩ := List.mem_filterMap.1 hp
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hqp
  have hleaf := Tree.explore_leaves _ _ _ ho q hq
  rw [hx] at hleaf
  have := List.all_eq_true.1 hl _ hleaf
  exact List.all_eq_true.1 this o hoin

theorem look_settled_of_static {t : Tree Bool} (h : (onlyIn sendable t).static = true) :
    isSettled (look t) = true := by
  have := Tree.find_ne_of_static h
  unfold look
  cases hf : (onlyIn sendable t).find with
  | unsupported => exact absurd hf this
  | absent => rfl
  | found _ => rfl

theorem Findings.verdict_ne {f : Findings} (h : f.supported = true) : f.verdict ≠ .unsupported := by
  unfold Findings.verdict
  rw [if_pos h]
  split
  · exact fun h => by cases h
  · split
    · exact fun h => by cases h
    · split <;> exact fun h => by cases h

/-- **Static fragment, Nginx.** In the static fragment of an Nginx request, its answer is never
    `unsupported`. -/
theorem nginx_supported (evolution : Bool) (old new : List (List LocationBlock)) (delta : HttpReqSet)
    (spec : OutcomeSpec) (witness : Option HttpReqSet)
    (hf : nginxFragment evolution old new delta spec witness = true) :
    statusOf (answer (.nginx evolution old new delta spec witness)) ≠ some "unsupported" := by
  unfold nginxFragment at hf
  rw [Bool.and_eq_true, Bool.or_eq_true] at hf
  obtain ⟨he, hrest⟩ := hf
  obtain ⟨boxes, hb⟩ := prepareNginx_diffBoxes he
  unfold answer
  cases evolution with
  | false =>
    unfold answerNginx
    simp only [Bool.not_false, ↓reduceIte]
    have hc : checkServersCached (prepareNginx old new) ≠ .unsupported := by
      unfold checkServersCached
      rw [hb]
      dsimp only
      split <;> exact fun h => by cases h
    cases h : checkServersCached (prepareNginx old new) with
    | unsupported => exact absurd h hc
    | absent => simp [statusOf_equivalence]
    | found _ => simp [statusOf_equivalence]
  | true =>
    rcases hrest with h | h
    · cases h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hd1, hd2⟩, hs⟩, hw⟩ := h
    have heff : (searchRegionsCached (prepareNginx old new) delta spec).effect =
        searchBoxes boxes delta := by
      unfold searchRegionsCached; rw [hb]
    have hreg : (searchRegionsCached (prepareNginx old new) delta spec).regression =
        searchBoxes boxes (SymSet.compl delta) := by
      unfold searchRegionsCached; rw [hb]
    have hse : isSettled (searchRegionsCached (prepareNginx old new) delta spec).effect = true := by
      rw [heff]; exact searchBoxesAux_settled (plainTree_oracles hd1) boxes
    have hsr : isSettled (searchRegionsCached (prepareNginx old new) delta spec).regression = true := by
      rw [hreg]; exact searchBoxesAux_settled (plainTree_oracles hd2) boxes
    have hsup : (searchRegionsCached (prepareNginx old new) delta spec).supported = true := by
      unfold Findings.supported
      rw [safety_settled delta spec hs, hse, hsr]
      rfl
    have hv := Findings.verdict_ne hsup
    have fin : ∀ found : Tree.Search, isSettled found = true →
        (if !isSettled found then some "unsupported" else
          match (searchRegionsCached (prepareNginx old new) delta spec).verdict with
          | .unsupported => some "unsupported"
          | .certified => some (if (foundIn found).isSome then "certified" else "counterexample")
          | _ => some "counterexample") ≠ some "unsupported" := by
      intro found hfo
      rw [hfo]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · next h => exact absurd h hv
      · split <;> simp
      · simp
    rw [statusOf_answerNginx_evolution]
    cases witness with
    | none => exact fin _ hse
    | some w => exact fin _ (look_settled_of_static hw)

/-- **Static fragment, Nginx.** Completeness of the Nginx checker, for equivalences and evolutions,
    on the static fragment. -/
theorem nginx_complete_static (evolution : Bool) (old new : List (List LocationBlock))
    (delta : HttpReqSet) (spec : OutcomeSpec) (witness : Option HttpReqSet)
    (hf : nginxFragment evolution old new delta spec witness = true) :
    statusOf (answer (.nginx evolution old new delta spec witness)) = some "certified" ↔
      (Request.nginx evolution old new delta spec witness).Holds :=
  nginx_complete evolution old new delta spec witness
    (nginx_supported evolution old new delta spec witness hf)

theorem lookIn_settled {set : HttpReqSet} {t : Tree Bool} (h : lookStatic set t = true) :
    isSettled (lookIn set t) = true :=
  look_settled_of_static h

theorem change_settled {old new : List (List LocationBlock)} {boxes : List Box}
    (hb : (prepareNginx old new).diffBoxes = some boxes) {set : HttpReqSet} (h : regionPlain set = true) :
    isSettled ((prepareNginx old new).change set) = true := by
  have he : (prepareNginx old new).change set = searchBoxes boxes set := by
    unfold NginxPrepared.change searchRegionsCached
    rw [hb]
  rw [he]
  exact searchBoxesAux_settled (plainTree_oracles h) boxes

theorem decides_settled_old {old new : List (List LocationBlock)} {set : HttpReqSet}
    {allowed : List Intent.NgAnswer} (h : decidesStatic (serversTree 0 old) set allowed = true) :
    isSettled ((prepareNginx old new).decides true set allowed) = true :=
  lookIn_settled h

theorem decides_settled_new {old new : List (List LocationBlock)} {set : HttpReqSet}
    {allowed : List Intent.NgAnswer} (h : decidesStatic (serversTree 0 new) set allowed = true) :
    isSettled ((prepareNginx old new).decides false set allowed) = true :=
  lookIn_settled h

theorem changeChecks_settled {old new : List (List LocationBlock)} {boxes : List Box}
    (hb : (prepareNginx old new).diffBoxes = some boxes) (n : Nat) (c : Intent.NgChange)
    (h : changeStatic (serversTree 0 old) (serversTree 0 new) n c = true) :
    ((prepareNginx old new).changeChecks n c).all (·.2) = true := by
  unfold changeStatic at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, hr⟩ := h
  unfold NginxPrepared.changeChecks
  dsimp only
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨?_, by simp [change_settled hb hr]⟩
  cases hcl : c.claim with
  | directives t1 t2 =>
    rw [hcl] at hc
    simp only [List.all_cons, List.all_nil, Bool.and_true, noneFound]
    exact lookIn_settled hc
  | outcomes before after =>
    rw [hcl] at hc
    dsimp only at hc ⊢
    split
    · next hp =>
      rw [if_pos hp] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      simp only [List.all_cons, List.all_nil, Bool.and_true, NginxPrepared.partialChange]
      simp only [decides_settled_old h1, decides_settled_new h2, decides_settled_old h3,
        decides_settled_new h4, Bool.true_and]
      revert h5
      cases Intent.replacement before after with
      | none => intro _; rfl
      | some ab => intro h5; exact lookIn_settled h5
    · next hp =>
      rw [if_neg hp] at hc
      simp only [Bool.and_eq_true] at hc
      simp only [List.all_cons, List.all_nil, Bool.and_true, noneFound,
        decides_settled_old hc.1, decides_settled_new hc.2, Bool.true_and]

theorem intentChecks_settled {old new : List (List LocationBlock)} {boxes : List Box}
    (hb : (prepareNginx old new).diffBoxes = some boxes) (i : Intent.NgIntent)
    (h : intentStatic old.length (serversTree 0 old) (serversTree 0 new) i = true) :
    ((prepareNginx old new).intentChecks i).all (·.2) = true := by
  cases i with
  | changes cs invariants =>
    unfold intentStatic at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hcs, hinv⟩, hreg⟩ := h
    unfold NginxPrepared.intentChecks
    simp only [List.all_append, List.all_flatMap, List.all_map, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, Function.comp_def]
    refine ⟨⟨List.all_eq_true.2 fun c hc => changeChecks_settled hb _ c (List.all_eq_true.1 hcs c hc),
      List.all_eq_true.2 fun inv hinvm => ?_⟩, change_settled hb hreg⟩
    have hi := List.all_eq_true.1 hinv inv hinvm
    unfold invariantStatic at hi
    unfold NginxPrepared.invariant
    simp only [List.all_map, List.all_eq_true, Function.comp_def]
    exact fun p hp => decides_settled_new (List.all_eq_true.1 hi p hp)
  | delta d invariants =>
    unfold intentStatic at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hd, hinv⟩, hw⟩, hreg⟩ := h
    unfold NginxPrepared.intentChecks
    simp only [List.all_append, List.all_map, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, Function.comp_def]
    refine ⟨⟨List.all_eq_true.2 fun p hp => decides_settled_new (List.all_eq_true.1 hd p hp),
      List.all_eq_true.2 fun p hp => decides_settled_new (List.all_eq_true.1 hinv p hp)⟩,
      lookIn_settled hw, change_settled hb hreg⟩

/-- **Static fragment, Nginx intents.** In the static fragment of an Nginx intent, its answer is
    never `unsupported`. -/
theorem nginxIntent_supported (old new : List (List LocationBlock)) (i : Intent.NgIntent)
    (hf : nginxIntentFragment old new i = true) :
    statusOf (answer (.nginxIntent old new i)) ≠ some "unsupported" := by
  unfold nginxIntentFragment at hf
  rw [Bool.and_eq_true] at hf
  obtain ⟨boxes, hb⟩ := prepareNginx_diffBoxes hf.1
  have hans : answer (.nginxIntent old new i) = answerNginxIntent (prepareNginx old new) i := rfl
  rw [hans]
  unfold answerNginxIntent
  dsimp only
  rw [if_pos (intentChecks_settled hb i hf.2)]
  exact statusOf_intentEntries_ne _

/-- **Static fragment, Nginx intents.** Completeness of the Nginx intents on the static fragment. -/
theorem nginxIntent_complete_static (old new : List (List LocationBlock)) (i : Intent.NgIntent)
    (hf : nginxIntentFragment old new i = true) :
    statusOf (answer (.nginxIntent old new i)) = some "certified" ↔
      (Request.nginxIntent old new i).Holds :=
  nginxIntent_complete old new i (nginxIntent_supported old new i hf)

/-- **Static fragment.** In the static fragment of a request (`Request.fragment`), its answer is
    never `unsupported`. -/
theorem answer_supported_of_fragment (r : Request) (h : r.fragment = true) :
    statusOf (answer r) ≠ some "unsupported" := by
  cases r with
  | firewall stateful main old new q => exact firewall_supported stateful main old new q h
  | firewallIntent stateful main old new i allowed =>
    exact firewallIntent_supported stateful main old new i allowed h
  | nginx evolution old new delta spec witness =>
    exact nginx_supported evolution old new delta spec witness h
  | nginxIntent old new i => exact nginxIntent_supported old new i h
  | python | pythonEval => cases h

/-- **Static fragment.** On the static fragment, the checker certifies a request exactly when it
    holds. -/
theorem answer_complete_fragment (r : Request) (h : r.fragment = true) :
    statusOf (answer r) = some "certified" ↔ r.Holds :=
  answer_complete r (answer_supported_of_fragment r h)

/-- **Completeness on the static fragment.** When the decoded request is in its static fragment,
    `diffprove-check` prints `certified` exactly when the request holds, and `counterexample`
    otherwise: the hypothesis of `run_complete` follows from `Request.fragment`. -/
theorem run_complete_fragment {j : Json} {entries : Entries} {r : Request} (h : run j = .ok entries)
    (hd : decode j = .ok r) (hf : r.fragment = true) :
    (statusOf entries = some "certified" ↔ Holds j) ∧ statusOf entries ≠ some "unsupported" := by
  obtain ⟨r', hd', rfl⟩ := run_ok h
  rw [hd] at hd'
  cases hd'
  exact ⟨run_complete h (answer_supported_of_fragment r hf), answer_supported_of_fragment r hf⟩

end DiffProve.Cli

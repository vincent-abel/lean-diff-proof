/-
  DiffProve.FirewallStatefulSym
  -----------------------------
  Verified stateful symbolic firewall evaluator and differential checker built on
  `DiffProve.FirewallSym`, `DiffProve.SymSet`, `DiffProve.Core`, and `DiffProve.Network`.

  Extends `DiffProve.FirewallSym` with exact symbolic domains and state updates for:
    1. `MarkSym`: 32-bit `mark` and `connmark` with bit-level joint constraints and affine
       updates (`MARK`, `CONNMARK`, `--save-mark`, `--restore-mark`, and negated matches)
    2. `TokenSym`: `limit` / `hashlimit` token buckets (`NatSet` initial bounds + consumption
       counters, exact across multiple evaluations and jumps)
    3. `RecentSym`: `recent` hit counters (`--set`, `--rcheck`, `--update`, `--remove`,
       `--seconds`, `--hitcount`, `--rttl`) with exact window-monotonicity satisfiability and
       monotone witness construction (`RecentEntry.valid`)
    4. `AttrSym`: packet/connection/socket attributes (`owner` uid/gid/socket coupling,
       `connlimit` `connsFrom`/`connsTo`, `length`, `ttl`, `tos`, `pktType`, `addrtype`,
       `ctReply` direction coupling, the SNAT and DNAT bits of `ctStatus` that `--ctstate` reads,
       `natOf`, etc.)
    5. Stateful symbolic execution (`symEvalStatefulRules`, `symEvalStatefulCalled`,
       `symEvalStatefulChain`, `symEvalStatefulRuleset`) with proved soundness & coverage
       against `DiffProve.Network.evalChain` / `evalRuleset`
    6. Executable `checkStatefulEquiv` / `checkStatefulEvolution` with proved soundness &
       completeness (`checkStatefulEquiv_none_iff`, `checkStatefulEvolution_none_iff`) and
       concrete valid counterexample extraction (`Packet.valid`)
    7. The full result, decision and persistent state (`Network.evalRulesetFull`):
       `checkStatefulFullEquiv` / `checkStatefulFullEvolution`, sound and complete
       (`checkStatefulRulesetFullEquiv_none_iff`, `checkStatefulRulesetFullEvolution_none_iff`)
-/

import DiffProve.SymSet
import DiffProve.Core
import DiffProve.Network
import DiffProve.FirewallSym

namespace DiffProve.FirewallStatefulSym

open DiffProve
open DiffProve.Network
open DiffProve.FirewallSym

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k', v') :: tl, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == k') with
    | true =>
      simp only [hk, Option.some.injEq] at h
      have heq : k = k' := beq_iff_eq.1 hk
      subst heq; subst h; exact List.mem_cons_self
    | false =>
      simp only [hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

private theorem testBit_one_shiftLeft (i j : Nat) :
    (1 <<< i).testBit j = decide (i = j) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private theorem and_lt_two_pow_left {a : Nat} (ha : a < 2 ^ 32) (b : Nat) :
    a &&& b < 2 ^ 32 := by
  rw [Nat.and_comm]; exact Nat.and_lt_two_pow b ha

/-! ## 1. 32-bit bitwise symbolic state for `mark` and `connmark` -/

/-- For one bit position, a 4-bit truth table over initial `(m0, c0) : Bool × Bool`. -/
abbrev BitTable := Bool → Bool → Bool

/-- Symbolic state for 32-bit `mark` and `connmark`:
    - `allowed i m0 c0` says whether initial bit pair `(m0, c0)` at bit `i` is consistent
      with all path constraints so far;
    - `curMark i m0 c0` and `curConn i m0 c0` give the current bit `i` of `s.mark` and
      `s.connmark` as functions of the initial bit `i` of `(p.mark, p.connmark)`. -/
structure MarkSym where
  allowed : Fin 32 → BitTable
  curMark : Fin 32 → BitTable
  curConn : Fin 32 → BitTable

namespace MarkSym

def init : MarkSym where
  allowed := fun _ _ _ => true
  curMark := fun _ m0 _ => m0
  curConn := fun _ _ c0 => c0

def empty : MarkSym where
  allowed := fun _ _ _ => false
  curMark := fun _ m0 _ => m0
  curConn := fun _ _ c0 => c0

/-- Membership of initial `(m0, c0)` in `ms`'s path constraints. -/
def mem (ms : MarkSym) (m0 c0 : Nat) : Prop :=
  m0 < 4294967296 ∧ c0 < 4294967296 ∧
  ∀ i : Fin 32, ms.allowed i (m0.testBit i.val) (c0.testBit i.val) = true

/-- Reconstruct a 32-bit `Nat` from its bits `0..31`. -/
def ofBits (f : Fin 32 → Bool) : Nat :=
  (List.finRange 32).foldl (fun acc i => if f i then acc ||| (1 <<< i.val) else acc) 0

private theorem ofBits_go_lt (f : Fin 32 → Bool) :
    ∀ (l : List (Fin 32)) (acc : Nat), acc < 2 ^ 32 →
      l.foldl (fun a i => if f i then a ||| (1 <<< i.val) else a) acc < 2 ^ 32
  | [], acc, hacc => hacc
  | i :: rest, acc, hacc => by
    simp only [List.foldl_cons]
    apply ofBits_go_lt
    split
    · have hi : 1 <<< i.val < 2 ^ 32 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) i.isLt
      exact Nat.or_lt_two_pow hacc hi
    · exact hacc

theorem ofBits_lt (f : Fin 32 → Bool) : ofBits f < 4294967296 :=
  ofBits_go_lt f (List.finRange 32) 0 (by decide)

private theorem testBit_ofBits_go (f : Fin 32 → Bool) :
    ∀ (l : List (Fin 32)) (acc : Nat) (j : Fin 32),
      (l.foldl (fun a i => if f i then a ||| (1 <<< i.val) else a) acc).testBit j.val =
        (acc.testBit j.val || (decide (j ∈ l) && f j))
  | [], acc, j => by simp
  | i :: rest, acc, j => by
    simp only [List.foldl_cons]
    rw [testBit_ofBits_go f rest]
    by_cases hji : j = i
    · subst hji
      cases hfj : f j <;> simp [Nat.testBit_or, testBit_one_shiftLeft]
    · have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
      by_cases hfi : f i
      · simp only [hfi, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false hne,
                   Bool.or_false, List.mem_cons, hji, false_or]
      · simp [hfi, hji]

theorem testBit_ofBits (f : Fin 32 → Bool) (j : Fin 32) :
    (ofBits f).testBit j.val = f j := by
  unfold ofBits
  rw [testBit_ofBits_go]
  simp [List.mem_finRange]

/-- Evaluate the current `mark` value from initial `(m0, c0)`. -/
def evalMark (ms : MarkSym) (m0 c0 : Nat) : Nat :=
  ofBits fun i => ms.curMark i (m0.testBit i.val) (c0.testBit i.val)

/-- Evaluate the current `connmark` value from initial `(m0, c0)`. -/
def evalConn (ms : MarkSym) (m0 c0 : Nat) : Nat :=
  ofBits fun i => ms.curConn i (m0.testBit i.val) (c0.testBit i.val)

theorem evalMark_lt (ms : MarkSym) (m0 c0 : Nat) : ms.evalMark m0 c0 < 4294967296 :=
  ofBits_lt _

theorem evalConn_lt (ms : MarkSym) (m0 c0 : Nat) : ms.evalConn m0 c0 < 4294967296 :=
  ofBits_lt _

theorem testBit_evalMark (ms : MarkSym) (m0 c0 : Nat) (i : Fin 32) :
    (ms.evalMark m0 c0).testBit i.val = ms.curMark i (m0.testBit i.val) (c0.testBit i.val) :=
  testBit_ofBits _ i

theorem testBit_evalConn (ms : MarkSym) (m0 c0 : Nat) (i : Fin 32) :
    (ms.evalConn m0 c0).testBit i.val = ms.curConn i (m0.testBit i.val) (c0.testBit i.val) :=
  testBit_ofBits _ i

theorem nat_eq_of_lt_2_32 {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296)
    (h : ∀ i : Fin 32, a.testBit i.val = b.testBit i.val) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 32
  · exact h ⟨i, hi⟩
  · have h32 : 32 ≤ i := by omega
    have hpow : 4294967296 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) h32
    have h1 : a < 2 ^ i := Nat.lt_of_lt_of_le ha hpow
    have h2 : b < 2 ^ i := Nat.lt_of_lt_of_le hb hpow
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem evalMark_init (m0 c0 : Nat) (hm : m0 < 4294967296) :
    init.evalMark m0 c0 = m0 :=
  nat_eq_of_lt_2_32 (evalMark_lt _ _ _) hm fun i => by simp [testBit_evalMark, init]

theorem evalConn_init (m0 c0 : Nat) (hc : c0 < 4294967296) :
    init.evalConn m0 c0 = c0 :=
  nat_eq_of_lt_2_32 (evalConn_lt _ _ _) hc fun i => by simp [testBit_evalConn, init]

/-- Intersect the initial constraints of two `MarkSym` values. -/
def interInit (a b : MarkSym) : MarkSym where
  allowed := fun i m0 c0 => a.allowed i m0 c0 && b.allowed i m0 c0
  curMark := a.curMark
  curConn := a.curConn

theorem mem_interInit (a b : MarkSym) (m0 c0 : Nat) :
    (interInit a b).mem m0 c0 ↔ a.mem m0 c0 ∧ b.mem m0 c0 := by
  simp only [mem, interInit, Bool.and_eq_true]
  constructor
  · rintro ⟨hm, hc, h⟩
    exact ⟨⟨hm, hc, fun i => (h i).1⟩, ⟨hm, hc, fun i => (h i).2⟩⟩
  · rintro ⟨⟨hm, hc, ha⟩, ⟨_, _, hb⟩⟩
    exact ⟨hm, hc, fun i => ⟨ha i, hb i⟩⟩

/-- A function of `Fin 32 → BitTable` read from a table. It is a structure so that the compiler keeps
    the table, computed once, in the closure instead of computing it again at every read. -/
structure Tabulated where
  read : Fin 32 → BitTable

/-- The same function, read from a table computed once. A function built by `interInit` calls the
    functions of every earlier intersection each time it is read, so its cost grows with the path;
    the table does not. -/
@[noinline] def tabulate (f : Fin 32 → BitTable) : Tabulated :=
  let arr : Array (Bool × Bool × Bool × Bool) :=
    Array.ofFn fun i : Fin 32 => (f i false false, f i false true, f i true false, f i true true)
  ⟨fun i a b =>
    let e := arr.getD i.val (false, false, false, false)
    match a, b with
    | false, false => e.1
    | false, true => e.2.1
    | true, false => e.2.2.1
    | true, true => e.2.2.2⟩

theorem tabulate_eq (f : Fin 32 → BitTable) : (tabulate f).read = f := by
  funext i a b
  have h : (Array.ofFn fun j : Fin 32 => (f j false false, f j false true, f j true false, f j true true)).getD
      i.val (false, false, false, false) = (f i false false, f i false true, f i true false, f i true true) := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, i.isLt]
  cases a <;> cases b <;> simp [tabulate, h]

/-- `ms` with its three functions tabulated: the same value, cheaper to read. -/
def compact (ms : MarkSym) : MarkSym where
  allowed := (tabulate ms.allowed).read
  curMark := (tabulate ms.curMark).read
  curConn := (tabulate ms.curConn).read

theorem compact_eq (ms : MarkSym) : ms.compact = ms := by
  cases ms
  simp [compact, tabulate_eq]

/-- Pick a satisfying bit pair `(m0, c0)` at bit `i`, if any exists. -/
def chooseBit (t : BitTable) : Option (Bool × Bool) :=
  if t false false then some (false, false)
  else if t false true then some (false, true)
  else if t true false then some (true, false)
  else if t true true then some (true, true)
  else none

theorem chooseBit_some {t : BitTable} {b1 b2 : Bool} (h : chooseBit t = some (b1, b2)) :
    t b1 b2 = true := by
  unfold chooseBit at h
  split at h
  · cases h; assumption
  · split at h
    · cases h; assumption
    · split at h
      · cases h; assumption
      · split at h
        · cases h; assumption
        · cases h

theorem chooseBit_none_iff (t : BitTable) :
    chooseBit t = none ↔ ∀ b1 b2, t b1 b2 = false := by
  unfold chooseBit
  constructor
  · intro h b1 b2
    cases b1 <;> cases b2
    · cases h0 : t false false <;> simp [h0] at h ⊢
    · cases h0 : t false false <;> cases h1 : t false true <;> simp [h0, h1] at h ⊢
    · cases h0 : t false false <;> cases h1 : t false true <;>
      cases h2 : t true false <;> simp [h0, h1, h2] at h ⊢
    · cases h0 : t false false <;> cases h1 : t false true <;>
      cases h2 : t true false <;> cases h3 : t true true <;> simp [h0, h1, h2, h3] at h ⊢
  · intro h
    simp [h false false, h false true, h true false, h true true]

def isEmpty (ms : MarkSym) : Bool :=
  (List.finRange 32).any fun i => (chooseBit (ms.allowed i)).isNone

def choose (ms : MarkSym) : Option (Nat × Nat) :=
  if ms.isEmpty then none
  else
    let m0 := ofBits fun i => match chooseBit (ms.allowed i) with | some p => p.1 | none => false
    let c0 := ofBits fun i => match chooseBit (ms.allowed i) with | some p => p.2 | none => false
    some (m0, c0)

theorem isEmpty_iff (ms : MarkSym) : ms.isEmpty = true ↔ ∀ m0 c0, ¬ ms.mem m0 c0 := by
  unfold isEmpty
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩ m0 c0 ⟨_, _, hall⟩
    have hnone : chooseBit (ms.allowed i) = none := by
      cases h : chooseBit (ms.allowed i) with
      | none => rfl
      | some _ => simp [h] at hi
    have hfalse := (chooseBit_none_iff _).1 hnone (m0.testBit i.val) (c0.testBit i.val)
    rw [hall i] at hfalse; cases hfalse
  · intro hno
    exact Decidable.byContradiction fun hnot => by
      have hall : ∀ i : Fin 32, ∃ p, chooseBit (ms.allowed i) = some p := by
        intro i
        cases h : chooseBit (ms.allowed i) with
        | some p => exact ⟨p, rfl⟩
        | none =>
          exfalso
          exact hnot ⟨i, List.mem_finRange i, by simp [h]⟩
      let m0 := ofBits fun i => match chooseBit (ms.allowed i) with | some p => p.1 | none => false
      let c0 := ofBits fun i => match chooseBit (ms.allowed i) with | some p => p.2 | none => false
      refine hno m0 c0 ⟨ofBits_lt _, ofBits_lt _, fun i => ?_⟩
      obtain ⟨⟨b1, b2⟩, hb⟩ := hall i
      rw [testBit_ofBits, testBit_ofBits, hb]
      exact chooseBit_some hb

theorem choose_mem (ms : MarkSym) (m0 c0 : Nat) (h : ms.choose = some (m0, c0)) :
    ms.mem m0 c0 := by
  unfold choose at h
  cases he : ms.isEmpty with
  | true => simp [he] at h
  | false =>
    simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨ofBits_lt _, ofBits_lt _, fun i => ?_⟩
    rw [testBit_ofBits, testBit_ofBits]
    cases hb : chooseBit (ms.allowed i) with
    | some p => exact chooseBit_some hb
    | none =>
      exfalso
      have : ms.isEmpty = true := by
        unfold isEmpty
        rw [List.any_eq_true]
        exact ⟨i, List.mem_finRange i, by simp [hb]⟩
      rw [this] at he; cases he

theorem choose_none_iff (ms : MarkSym) : ms.choose = none ↔ ms.isEmpty = true := by
  unfold choose
  cases ms.isEmpty <;> simp

/-- Apply a 32-bit `Update` to `MarkSym` given whether `p.tracked` is true. -/
def applyUpdate (tracked : Bool) (u : Update) (ms : MarkSym) : MarkSym :=
  match u with
  | .mark keep value =>
    { ms with curMark := fun i m0 c0 => xor (ms.curMark i m0 c0 && keep.testBit i.val) (value.testBit i.val) }
  | .connmark keep value =>
    if tracked then
      { ms with curConn := fun i m0 c0 => xor (ms.curConn i m0 c0 && keep.testBit i.val) (value.testBit i.val) }
    else ms
  | .saveMark keep mask =>
    if tracked then
      { ms with
        curConn := fun i m0 c0 =>
          xor (ms.curConn i m0 c0 && keep.testBit i.val) (ms.curMark i m0 c0 && mask.testBit i.val) }
    else ms
  | .restoreMark keep mask =>
    if tracked then
      { ms with
        curMark := fun i m0 c0 =>
          xor (ms.curMark i m0 c0 && keep.testBit i.val) (ms.curConn i m0 c0 && mask.testBit i.val) }
    else ms
  | .bump _ _ | .setMember _ _ _ => ms

theorem mem_applyUpdate (tracked : Bool) (u : Update) (ms : MarkSym) (m0 c0 : Nat) :
    (ms.applyUpdate tracked u).mem m0 c0 ↔ ms.mem m0 c0 := by
  cases u <;> cases tracked <;> simp [applyUpdate, mem]

def isSupportedUpdate : Update → Bool
  | .mark keep value        => decide (keep < 4294967296 ∧ value < 4294967296)
  | .connmark keep value    => decide (keep < 4294967296 ∧ value < 4294967296)
  | .saveMark keep mask     => decide (keep < 4294967296 ∧ mask < 4294967296)
  | .restoreMark keep mask  => decide (keep < 4294967296 ∧ mask < 4294967296)
  | .bump _ _               => false
  | .setMember _ _ _        => false

theorem applyUpdate_correct (tracked : Bool) (u : Update) (hu : isSupportedUpdate u = true)
    (ms : MarkSym) (p : Packet) (htr : p.tracked = tracked) (m0 c0 : Nat) (s : State)
    (hm : s.mark = ms.evalMark m0 c0) (hc : s.connmark = ms.evalConn m0 c0) :
    (u.apply p s).mark = (ms.applyUpdate tracked u).evalMark m0 c0 ∧
    (u.apply p s).connmark = (ms.applyUpdate tracked u).evalConn m0 c0 := by
  cases u with
  | bump _ _ | setMember _ _ _ => simp [isSupportedUpdate] at hu
  | mark keep value =>
    simp only [isSupportedUpdate, decide_eq_true_eq] at hu
    have hk : keep < 2 ^ 32 := hu.1
    have hv : value < 2 ^ 32 := hu.2
    refine ⟨?_, hc⟩
    simp only [Update.apply, hm]
    refine nat_eq_of_lt_2_32 (Nat.xor_lt_two_pow (Nat.and_lt_two_pow _ hk) hv) (evalMark_lt _ _ _) fun i => ?_
    simp [Nat.testBit_xor, Nat.testBit_and, testBit_evalMark, applyUpdate]
  | connmark keep value =>
    simp only [isSupportedUpdate, decide_eq_true_eq] at hu
    have hk : keep < 2 ^ 32 := hu.1
    have hv : value < 2 ^ 32 := hu.2
    cases tracked
    · simp [Update.apply, applyUpdate, htr, hm, hc]
    · refine ⟨hm, ?_⟩
      simp only [Update.apply, htr, ↓reduceIte, hc]
      refine nat_eq_of_lt_2_32 (Nat.xor_lt_two_pow (Nat.and_lt_two_pow _ hk) hv) (evalConn_lt _ _ _) fun i => ?_
      simp [Nat.testBit_xor, Nat.testBit_and, testBit_evalConn, applyUpdate]
  | saveMark keep mask =>
    simp only [isSupportedUpdate, decide_eq_true_eq] at hu
    have hk : keep < 2 ^ 32 := hu.1
    have hmk : mask < 2 ^ 32 := hu.2
    cases tracked
    · simp [Update.apply, applyUpdate, htr, hm, hc]
    · refine ⟨hm, ?_⟩
      simp only [Update.apply, htr, ↓reduceIte, hm, hc]
      refine nat_eq_of_lt_2_32
        (Nat.xor_lt_two_pow (Nat.and_lt_two_pow _ hk) (Nat.and_lt_two_pow _ hmk))
        (evalConn_lt _ _ _) fun i => ?_
      simp [Nat.testBit_xor, Nat.testBit_and, testBit_evalMark, testBit_evalConn, applyUpdate]
  | restoreMark keep mask =>
    simp only [isSupportedUpdate, decide_eq_true_eq] at hu
    have hk : keep < 2 ^ 32 := hu.1
    have hmk : mask < 2 ^ 32 := hu.2
    cases tracked
    · simp [Update.apply, applyUpdate, htr, hm, hc]
    · refine ⟨?_, hc⟩
      simp only [Update.apply, htr, ↓reduceIte, hm, hc]
      refine nat_eq_of_lt_2_32
        (Nat.xor_lt_two_pow (Nat.and_lt_two_pow _ hk) (Nat.and_lt_two_pow _ hmk))
        (evalMark_lt _ _ _) fun i => ?_
      simp [Nat.testBit_xor, Nat.testBit_and, testBit_evalMark, testBit_evalConn, applyUpdate]

/-- Constrain `cur` (either `ms.curMark` or `ms.curConn`) so `(cur &&& mask) = value`. -/
def constrainEq (isConn : Bool) (mask value : Nat) (ms : MarkSym) : MarkSym :=
  if value < 4294967296 then
    let cur := if isConn then ms.curConn else ms.curMark
    { ms with allowed := fun i m0 c0 =>
        ms.allowed i m0 c0 && ((cur i m0 c0 && mask.testBit i.val) == value.testBit i.val) }
  else empty

/-- Constrain `cur` so `(cur &&& mask) ≠ value`, returning a list of branches (one per bit
    where a mismatch can occur). -/
def constrainNe (isConn : Bool) (mask value : Nat) (ms : MarkSym) : List MarkSym :=
  if value < 4294967296 then
    let cur := if isConn then ms.curConn else ms.curMark
    (List.finRange 32).filterMap fun j =>
      let ms' : MarkSym :=
        { ms with allowed := fun i m0 c0 =>
            if i = j then
              ms.allowed i m0 c0 && !((cur i m0 c0 && mask.testBit i.val) == value.testBit i.val)
            else ms.allowed i m0 c0 }
      if ms'.isEmpty then none else some ms'
  else [ms]

theorem evalMark_constrainEq (isConn : Bool) (mask value : Nat) (ms : MarkSym) (m0 c0 : Nat)
    (hv : value < 4294967296) :
    (ms.constrainEq isConn mask value).evalMark m0 c0 = ms.evalMark m0 c0 := by
  simp [constrainEq, hv, evalMark]

theorem evalConn_constrainEq (isConn : Bool) (mask value : Nat) (ms : MarkSym) (m0 c0 : Nat)
    (hv : value < 4294967296) :
    (ms.constrainEq isConn mask value).evalConn m0 c0 = ms.evalConn m0 c0 := by
  simp [constrainEq, hv, evalConn]

theorem eval_constrainNe {isConn : Bool} {mask value : Nat} {ms ms' : MarkSym}
    (h : ms' ∈ ms.constrainNe isConn mask value) (m0 c0 : Nat) :
    ms'.evalMark m0 c0 = ms.evalMark m0 c0 ∧ ms'.evalConn m0 c0 = ms.evalConn m0 c0 := by
  unfold constrainNe at h
  split at h
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.1 h
    dsimp only at hj
    cases he : (MarkSym.mk
      (fun i m0 c0 => if i = j then ms.allowed i m0 c0 && !(((if isConn then ms.curConn else ms.curMark) i m0 c0 && mask.testBit i.val) == value.testBit i.val) else ms.allowed i m0 c0)
      ms.curMark ms.curConn).isEmpty with
    | true => simp [he] at hj
    | false => simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hj; subst hj; exact ⟨rfl, rfl⟩
  · simp only [List.mem_singleton] at h; subst h; exact ⟨rfl, rfl⟩

theorem mem_constrainEq (isConn : Bool) (mask value : Nat) (ms : MarkSym) (m0 c0 : Nat) :
    (ms.constrainEq isConn mask value).mem m0 c0 ↔
      ms.mem m0 c0 ∧
      ((if isConn then ms.evalConn m0 c0 else ms.evalMark m0 c0) &&& mask = value) := by
  let x := if isConn then ms.evalConn m0 c0 else ms.evalMark m0 c0
  have hxlt : x < 4294967296 := by cases isConn <;> simp [x, evalMark_lt, evalConn_lt]
  have hxbit : ∀ i : Fin 32, x.testBit i.val =
      (if isConn then ms.curConn else ms.curMark) i (m0.testBit i.val) (c0.testBit i.val) := by
    intro i; cases isConn <;> simp [x, testBit_evalMark, testBit_evalConn]
  have hand_lt : x &&& mask < 4294967296 := and_lt_two_pow_left hxlt mask
  unfold constrainEq
  by_cases hv : value < 4294967296
  · simp only [hv, ↓reduceIte, mem, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hm, hc, hall⟩
      refine ⟨⟨hm, hc, fun i => (hall i).1⟩, ?_⟩
      refine nat_eq_of_lt_2_32 hand_lt hv fun i => ?_
      rw [Nat.testBit_and, hxbit i]
      exact (hall i).2
    · rintro ⟨⟨hm, hc, hall⟩, heq⟩
      refine ⟨hm, hc, fun i => ⟨hall i, ?_⟩⟩
      have hbit := congrArg (fun n => n.testBit i.val) heq
      rw [Nat.testBit_and] at hbit
      have hx := hxbit i
      dsimp only [x] at hx
      rw [hx] at hbit
      exact hbit
  · simp only [hv, ↓reduceIte, mem, empty]
    constructor
    · rintro ⟨_, _, h⟩; have := h ⟨0, by decide⟩; cases this
    · rintro ⟨_, heq⟩; exact absurd (heq ▸ hand_lt) hv

theorem mem_constrainNe (isConn : Bool) (mask value : Nat) (ms : MarkSym) (m0 c0 : Nat) :
    (∃ ms' ∈ ms.constrainNe isConn mask value, ms'.mem m0 c0) ↔
      ms.mem m0 c0 ∧
      ((if isConn then ms.evalConn m0 c0 else ms.evalMark m0 c0) &&& mask ≠ value) := by
  let x := if isConn then ms.evalConn m0 c0 else ms.evalMark m0 c0
  have hxlt : x < 4294967296 := by cases isConn <;> simp [x, evalMark_lt, evalConn_lt]
  have hxbit : ∀ i : Fin 32, x.testBit i.val =
      (if isConn then ms.curConn else ms.curMark) i (m0.testBit i.val) (c0.testBit i.val) := by
    intro i; cases isConn <;> simp [x, testBit_evalMark, testBit_evalConn]
  have hand_lt : x &&& mask < 4294967296 := and_lt_two_pow_left hxlt mask
  unfold constrainNe
  by_cases hv : value < 4294967296
  · simp only [hv, ↓reduceIte]
    constructor
    · rintro ⟨ms', hmem, hms'⟩
      obtain ⟨j, _, hj⟩ := List.mem_filterMap.1 hmem
      cases he : (MarkSym.mk
        (fun i m0 c0 => if i = j then ms.allowed i m0 c0 && !(((if isConn then ms.curConn else ms.curMark) i m0 c0 && mask.testBit i.val) == value.testBit i.val) else ms.allowed i m0 c0)
        ms.curMark ms.curConn).isEmpty with
      | true => simp [he] at hj
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hj
        subst hj
        obtain ⟨hm, hc, hall⟩ := hms'
        refine ⟨⟨hm, hc, fun i => ?_⟩, fun heq => ?_⟩
        · have hi := hall i
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, Bool.and_eq_true] at hi; exact hi.1
          · simp only [hij, ↓reduceIte] at hi; exact hi
        · have hj' := hall j
          simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hj'
          have := congrArg (fun n => n.testBit j.val) heq
          rw [Nat.testBit_and, hxbit j] at this
          exact hj'.2 this
    · rintro ⟨⟨hm, hc, hall⟩, hne⟩
      have hex : ∃ j : Fin 32,
          ((if isConn then ms.curConn else ms.curMark) j (m0.testBit j.val) (c0.testBit j.val) &&
            mask.testBit j.val) ≠ value.testBit j.val := by
        exact Decidable.byContradiction fun hno => hne (nat_eq_of_lt_2_32 hand_lt hv fun j => by
          rw [Nat.testBit_and, hxbit j]
          exact Decidable.byContradiction fun hnj => hno ⟨j, hnj⟩)
      obtain ⟨j, hjne⟩ := hex
      let ms' : MarkSym :=
        { ms with allowed := fun i m0' c0' =>
            if i = j then
              ms.allowed i m0' c0' &&
                !(((if isConn then ms.curConn else ms.curMark) i m0' c0' && mask.testBit i.val) ==
                  value.testBit i.val)
            else ms.allowed i m0' c0' }
      have hms' : ms'.mem m0 c0 := by
        refine ⟨hm, hc, fun i => ?_⟩
        by_cases hij : i = j
        · subst hij
          simp [ms', hall i, beq_false_of_ne hjne]
        · simp [ms', hij, hall i]
      have hneEmpty : ms'.isEmpty = false := by
        cases h : ms'.isEmpty with
        | false => rfl
        | true => exact absurd hms' ((isEmpty_iff ms').1 h m0 c0)
      refine ⟨ms', List.mem_filterMap.2 ⟨j, List.mem_finRange j, ?_⟩, hms'⟩
      simp [ms', hneEmpty]
  · simp only [hv, ↓reduceIte, List.mem_singleton, exists_eq_left]
    exact ⟨fun h => ⟨h, fun heq => hv (heq ▸ hand_lt)⟩, fun h => h.1⟩

end MarkSym

/-! ## 2. Token buckets (`limit` / `hashlimit`) -/

/-- Symbolic state of token buckets: maps bucket ID to `(initialAllowedSet, consumedSoFar)`. -/
structure TokenSym where
  buckets : List (Nat × (NatSet × Nat))
  deriving DecidableEq

namespace TokenSym

def init : TokenSym := ⟨[]⟩

def lookup (ts : TokenSym) (b : Nat) : NatSet × Nat :=
  match ts.buckets.lookup b with
  | some p => p
  | none => (NatSet.univ, 0)

def setBucket (ts : TokenSym) (b : Nat) (entry : NatSet × Nat) : TokenSym :=
  ⟨(b, entry) :: ts.buckets.filter (fun p => p.1 != b)⟩

theorem lookup_setBucket_same (ts : TokenSym) (b : Nat) (e : NatSet × Nat) :
    (ts.setBucket b e).lookup b = e := by
  simp [lookup, setBucket, List.lookup]

private theorem lookup_filter_ne {α : Type} (l : List (Nat × α)) (b b' : Nat) (hne : b' ≠ b) :
    (l.filter fun p => p.1 != b).lookup b' = l.lookup b' := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h1 : hd.1 = b
    · have h2 : (b' == hd.1) = false := beq_false_of_ne (h1 ▸ hne)
      have hf : (hd.1 != b) = false := by simp [h1]
      simp [List.filter, hf, List.lookup, h2, ih]
    · have hne' : (hd.1 != b) = true := bne_iff_ne.2 h1
      simp only [List.filter, hne', List.lookup]
      split
      · rfl
      · exact ih

theorem lookup_setBucket_ne (ts : TokenSym) (b b' : Nat) (e : NatSet × Nat) (hne : b' ≠ b) :
    (ts.setBucket b e).lookup b' = ts.lookup b' := by
  have hbeq : (b' == b) = false := beq_false_of_ne hne
  simp only [lookup, setBucket, List.lookup, hbeq, lookup_filter_ne _ _ _ hne]

def mem (ts : TokenSym) (toks : Nat → Nat) : Prop :=
  ∀ b, (ts.lookup b).1.mem (toks b)

def evalTokens (ts : TokenSym) (toks : Nat → Nat) (b : Nat) : Nat :=
  toks b - (ts.lookup b).2

theorem evalTokens_init (toks : Nat → Nat) : init.evalTokens toks = toks := by
  funext b; simp [evalTokens, lookup, init]

def isEmpty (ts : TokenSym) : Bool :=
  ts.buckets.any fun p => (ts.lookup p.1).1.isEmpty

def choose (ts : TokenSym) : Option (Nat → Nat) :=
  if ts.isEmpty then none
  else some fun b => (ts.lookup b).1.choose.getD 0

private theorem lookup_isEmpty_of_not_mem (ts : TokenSym) (b : Nat)
    (h : ¬ ∃ p ∈ ts.buckets, p.1 = b) : (ts.lookup b).1 = NatSet.univ := by
  have hnone : ts.buckets.lookup b = none := by
    cases hl : ts.buckets.lookup b with
    | none => rfl
    | some v => exact absurd ⟨(b, v), mem_of_lookup_eq_some hl, rfl⟩ h
  simp [lookup, hnone]

theorem isEmpty_iff (ts : TokenSym) : ts.isEmpty = true ↔ ∀ toks, ¬ ts.mem toks := by
  unfold isEmpty
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, _, hemp⟩ toks htoks
    exact (NatSet.isEmpty_iff _).1 hemp (toks p.1) (htoks p.1)
  · intro hno
    exact Decidable.byContradiction fun hnot => by
      let toks : Nat → Nat := fun b => (ts.lookup b).1.choose.getD 0
      refine hno toks fun b => ?_
      have hne : (ts.lookup b).1.isEmpty = false := by
        by_cases hmem : ∃ p ∈ ts.buckets, p.1 = b
        · obtain ⟨p, hp, rfl⟩ := hmem
          cases he : (ts.lookup p.1).1.isEmpty with
          | false => rfl
          | true => exact absurd ⟨p, hp, he⟩ hnot
        · rw [lookup_isEmpty_of_not_mem ts b hmem]; rfl
      cases hc : (ts.lookup b).1.choose with
      | none => rw [(NatSet.choose_none_iff _).1 hc] at hne; cases hne
      | some v => simpa [toks, hc] using NatSet.choose_mem _ v hc

theorem choose_mem (ts : TokenSym) (toks : Nat → Nat) (h : ts.choose = some toks) :
    ts.mem toks := by
  unfold choose at h
  cases he : ts.isEmpty with
  | true => simp [he] at h
  | false =>
    simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    intro b
    have hne : (ts.lookup b).1.isEmpty = false := by
      by_cases hmem : ∃ p ∈ ts.buckets, p.1 = b
      · obtain ⟨p, hp, rfl⟩ := hmem
        cases hb : (ts.lookup p.1).1.isEmpty with
        | false => rfl
        | true =>
          have : ts.isEmpty = true := List.any_eq_true.2 ⟨p, hp, hb⟩
          rw [this] at he; cases he
      · rw [lookup_isEmpty_of_not_mem ts b hmem]; rfl
    cases hc : (ts.lookup b).1.choose with
    | none => rw [(NatSet.choose_none_iff _).1 hc] at hne; cases hne
    | some v => simpa [hc] using NatSet.choose_mem _ v hc

theorem choose_none_iff (ts : TokenSym) : ts.choose = none ↔ ts.isEmpty = true := by
  unfold choose
  cases ts.isEmpty <;> simp

/-- Intersect initial constraints of two `TokenSym` values. -/
def interInit (a b : TokenSym) : TokenSym :=
  let keys := (a.buckets.map Prod.fst) ++ (b.buckets.map Prod.fst)
  ⟨keys.map fun k => (k, ((a.lookup k).1.inter (b.lookup k).1, (a.lookup k).2))⟩

private theorem lookup_map_keys {α : Type} (keys : List Nat) (f : Nat → α) (k : Nat) :
    (keys.map fun x => (x, f x)).lookup k = if k ∈ keys then some (f k) else none := by
  induction keys with
  | nil => simp [List.lookup]
  | cons x xs ih =>
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases h : k = x
    · subst h; simp
    · simp [beq_false_of_ne h, h, ih]

theorem mem_interInit (a b : TokenSym) (toks : Nat → Nat) :
    (interInit a b).mem toks ↔ a.mem toks ∧ b.mem toks := by
  have hL : ∀ k, ((interInit a b).lookup k).1 =
      if k ∈ (a.buckets.map Prod.fst) ++ (b.buckets.map Prod.fst) then
        (a.lookup k).1.inter (b.lookup k).1
      else NatSet.univ := by
    intro k
    unfold interInit lookup
    rw [lookup_map_keys]
    by_cases hk : k ∈ (a.buckets.map Prod.fst) ++ (b.buckets.map Prod.fst) <;> simp [hk]
  unfold mem
  simp only [hL, List.mem_append, List.mem_map]
  constructor
  · intro hall
    constructor
    · intro k
      have hk := hall k
      by_cases ha : ∃ x ∈ a.buckets, x.1 = k
      · simp only [ha, true_or, ↓reduceIte, NatSet.mem_inter] at hk; exact hk.1
      · rw [lookup_isEmpty_of_not_mem a k ha]; exact NatSet.mem_univ _
    · intro k
      have hk := hall k
      by_cases hb : ∃ x ∈ b.buckets, x.1 = k
      · simp only [hb, or_true, ↓reduceIte, NatSet.mem_inter] at hk; exact hk.2
      · rw [lookup_isEmpty_of_not_mem b k hb]; exact NatSet.mem_univ _
  · rintro ⟨ha, hb⟩ k
    split
    · exact (NatSet.mem_inter _ _ _).2 ⟨ha k, hb k⟩
    · exact NatSet.mem_univ _

/-- Step a `limit b` condition: constrain initial tokens for `holds`, and consume 1 token. -/
def stepLimit (b : Nat) (holds : Bool) (ts : TokenSym) : TokenSym :=
  let (s, k) := ts.lookup b
  let s' := if holds then s.inter (NatSet.atLeast (k + 1)) else s.inter (NatSet.range 0 k)
  ts.setBucket b (s', k + 1)

theorem mem_stepLimit (b : Nat) (holds : Bool) (ts : TokenSym) (toks : Nat → Nat) :
    (ts.stepLimit b holds).mem toks ↔
      ts.mem toks ∧ decide (0 < ts.evalTokens toks b) = holds := by
  unfold stepLimit
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = b
      · subst hi
        have hb := h i
        rw [lookup_setBucket_same] at hb
        cases holds <;> exact ((NatSet.mem_inter _ _ _).1 hb).1
      · have hi' := h i
        rwa [lookup_setBucket_ne _ _ _ _ hi] at hi'
    · have hb := h b
      rw [lookup_setBucket_same] at hb
      unfold evalTokens
      cases holds
      · have hle := (NatSet.mem_range 0 _ _).1 ((NatSet.mem_inter _ _ _).1 hb).2
        simp only [decide_eq_false_iff_not]; omega
      · have hge := (NatSet.mem_atLeast _ _).1 ((NatSet.mem_inter _ _ _).1 hb).2
        simp only [decide_eq_true_eq]; omega
  · rintro ⟨hmem, hholds⟩ i
    by_cases hi : i = b
    · subst hi
      rw [lookup_setBucket_same]
      unfold evalTokens at hholds
      cases holds
      · simp only [decide_eq_false_iff_not] at hholds
        exact (NatSet.mem_inter _ _ _).2 ⟨hmem i, (NatSet.mem_range 0 _ _).2 ⟨Nat.zero_le _, by omega⟩⟩
      · simp only [decide_eq_true_eq] at hholds
        exact (NatSet.mem_inter _ _ _).2 ⟨hmem i, (NatSet.mem_atLeast _ _).2 (by omega)⟩
    · rw [lookup_setBucket_ne _ _ _ _ hi]
      exact hmem i

theorem evalTokens_stepLimit (b : Nat) (holds : Bool) (ts : TokenSym) (toks : Nat → Nat) :
    (ts.stepLimit b holds).evalTokens toks =
      fun i => if i = b then ts.evalTokens toks i - 1 else ts.evalTokens toks i := by
  funext i
  unfold stepLimit evalTokens
  by_cases hi : i = b
  · subst hi
    rw [lookup_setBucket_same]
    simp [Nat.sub_sub]
  · rw [lookup_setBucket_ne _ _ _ _ hi]
    simp [hi]

end TokenSym

/-! ## 3. `recent` hit counters with exact window monotonicity -/

/-- Total order on `Option Nat` windows: `some 0 < some 1 < ... < none`. -/
def winLe : Option Nat → Option Nat → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

def winLeBool : Option Nat → Option Nat → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => decide (a ≤ b)

theorem winLeBool_iff (w1 w2 : Option Nat) : winLeBool w1 w2 = true ↔ winLe w1 w2 := by
  cases w1 <;> cases w2 <;> simp [winLeBool, winLe]

theorem winLe_refl (w : Option Nat) : winLe w w := by
  cases w <;> simp [winLe]

theorem winLe_trans {w1 w2 w3 : Option Nat} (h1 : winLe w1 w2) (h2 : winLe w2 w3) :
    winLe w1 w3 := by
  cases w1 <;> cases w2 <;> cases w3 <;> simp [winLe] at h1 h2 ⊢ <;> omega

theorem recentEntry_valid_iff (e : RecentEntry) :
    e.valid ↔ ∀ w1 w2, winLe w1 w2 → e.hits w1 ≤ e.hits w2 := by
  unfold RecentEntry.valid
  constructor
  · rintro ⟨h1, h2⟩ w1 w2 hle
    cases w1 <;> cases w2
    · exact Nat.le_refl _
    · exact hle.elim
    · exact h2 _
    · exact h1 _ _ hle
  · intro h
    exact ⟨fun a b hab => h (some a) (some b) hab, fun w => h (some w) none trivial⟩

/-- How the current `RecentEntry` relates to the initial entry `e0`. -/
inductive RecentTrack where
  | fromInit (added : Nat) (touched : Bool)
  | cleared  (added : Nat) (touched : Bool)
  deriving DecidableEq, Repr

/-- Symbolic state for one `recent` list: lower/upper bounds on initial monotone `e0.hits`,
    allowed values for initial `e0.sameTtl`, and the transformation `track` to the current entry. -/
structure RecentListSym where
  lowers     : List (Option Nat × Nat)
  uppers     : List (Option Nat × Nat)
  allowFalse : Bool
  allowTrue  : Bool
  track      : RecentTrack
  deriving DecidableEq, Repr

namespace RecentListSym

def init : RecentListSym where
  lowers     := []
  uppers     := []
  allowFalse := true
  allowTrue  := true
  track      := .fromInit 0 false

def empty : RecentListSym where
  lowers     := []
  uppers     := []
  allowFalse := false
  allowTrue  := false
  track      := .fromInit 0 false

def mem (r : RecentListSym) (e0 : RecentEntry) : Prop :=
  e0.valid ∧
  (∀ p ∈ r.lowers, p.2 ≤ e0.hits p.1) ∧
  (∀ p ∈ r.uppers, e0.hits p.1 ≤ p.2) ∧
  (if e0.sameTtl then r.allowTrue else r.allowFalse) = true

def evalEntry (r : RecentListSym) (e0 : RecentEntry) : RecentEntry :=
  match r.track with
  | .fromInit k t => { hits := fun w => e0.hits w + k, sameTtl := t || e0.sameTtl }
  | .cleared k t  => { hits := fun _ => k, sameTtl := t }

theorem evalEntry_init (e0 : RecentEntry) : init.evalEntry e0 = e0 := by
  cases e0; simp [init, evalEntry]

/-- Minimal monotone hit function satisfying all lower bounds in `L`. -/
def witnessHits (L : List (Option Nat × Nat)) (w : Option Nat) : Nat :=
  L.foldl (fun acc p => if winLeBool p.1 w then max acc p.2 else acc) 0

private theorem witnessHits_go_le (L : List (Option Nat × Nat)) (w : Option Nat) (acc : Nat) :
    acc ≤ L.foldl (fun a p => if winLeBool p.1 w then max a p.2 else a) acc := by
  induction L generalizing acc with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    simp only [List.foldl_cons]
    split
    · exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
    · exact ih _

private theorem witnessHits_go_mem (L : List (Option Nat × Nat)) (w : Option Nat)
    (acc : Nat) {p : Option Nat × Nat} (hp : p ∈ L) (hle : winLe p.1 w) :
    p.2 ≤ L.foldl (fun a q => if winLeBool q.1 w then max a q.2 else a) acc := by
  induction L generalizing acc with
  | nil => cases hp
  | cons q rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hp with rfl | hp'
    · have hbt : winLeBool p.1 w = true := (winLeBool_iff _ _).2 hle
      simp only [hbt, ↓reduceIte]
      exact Nat.le_trans (Nat.le_max_right _ _) (witnessHits_go_le _ _ _)
    · exact ih _ hp'

private theorem witnessHits_go_mono (L : List (Option Nat × Nat)) {w1 w2 : Option Nat}
    (hw : winLe w1 w2) :
    ∀ {a1 a2 : Nat}, a1 ≤ a2 →
      L.foldl (fun a p => if winLeBool p.1 w1 then max a p.2 else a) a1 ≤
      L.foldl (fun a p => if winLeBool p.1 w2 then max a p.2 else a) a2 := by
  induction L with
  | nil => intro a1 a2 h; exact h
  | cons p rest ih =>
    intro a1 a2 h
    simp only [List.foldl_cons]
    apply ih
    by_cases h1 : winLeBool p.1 w1 = true
    · have h2 : winLeBool p.1 w2 = true :=
        (winLeBool_iff _ _).2 (winLe_trans ((winLeBool_iff _ _).1 h1) hw)
      simp only [h1, h2, ↓reduceIte]
      omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : winLeBool p.1 w2 = true
      · simp only [h2, ↓reduceIte]; exact Nat.le_trans h (Nat.le_max_left a2 p.2)
      · simp only [h2, ↓reduceIte]; exact h

private theorem witnessHits_go_upper (L : List (Option Nat × Nat)) (w : Option Nat) (hi : Nat)
    (hL : ∀ p ∈ L, winLe p.1 w → p.2 ≤ hi) :
    ∀ (acc : Nat), acc ≤ hi →
      L.foldl (fun a p => if winLeBool p.1 w then max a p.2 else a) acc ≤ hi := by
  induction L with
  | nil => intro acc h; exact h
  | cons p rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    split
    · next ht =>
      have hp := hL p List.mem_cons_self ((winLeBool_iff _ _).1 ht)
      omega
    · exact hacc

theorem witnessHits_valid (L : List (Option Nat × Nat)) :
    RecentEntry.valid { hits := witnessHits L, sameTtl := false } := by
  rw [recentEntry_valid_iff]
  intro w1 w2 hw
  exact witnessHits_go_mono L hw (Nat.le_refl 0)

theorem witnessHits_ge (L : List (Option Nat × Nat)) {p : Option Nat × Nat} (hp : p ∈ L) :
    p.2 ≤ witnessHits L p.1 :=
  witnessHits_go_mem L p.1 0 hp (winLe_refl p.1)

theorem witnessHits_le (L : List (Option Nat × Nat)) (w : Option Nat) (hi : Nat)
    (h : ∀ p ∈ L, winLe p.1 w → p.2 ≤ hi) :
    witnessHits L w ≤ hi :=
  witnessHits_go_upper L w hi h 0 (Nat.zero_le _)

def isEmpty (r : RecentListSym) : Bool :=
  (!r.allowFalse && !r.allowTrue) ||
  r.lowers.any fun p => r.uppers.any fun q => winLeBool p.1 q.1 && decide (q.2 < p.2)

def choose (r : RecentListSym) : Option RecentEntry :=
  if r.isEmpty then none
  else some { hits := witnessHits r.lowers, sameTtl := !r.allowFalse }

theorem isEmpty_iff (r : RecentListSym) : r.isEmpty = true ↔ ∀ e0, ¬ r.mem e0 := by
  unfold isEmpty
  rw [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨hf, ht⟩ | ⟨p, hp, hq⟩) e0 ⟨_, hL, hU, httl⟩
    · simp only [Bool.not_eq_true'] at hf ht
      cases e0.sameTtl <;> simp [hf, ht] at httl
    · obtain ⟨q, hqm, hcond⟩ := List.any_eq_true.1 hq
      simp only [Bool.and_eq_true, winLeBool_iff, decide_eq_true_eq] at hcond
      have h1 := hL p hp
      have h2 := (recentEntry_valid_iff e0).1 (by assumption) p.1 q.1 hcond.1
      have h3 := hU q hqm
      omega
  · intro hno
    exact Decidable.byContradiction fun hnot => by
      have httlOk : r.allowFalse = true ∨ r.allowTrue = true := by
        cases hf : r.allowFalse <;> cases ht : r.allowTrue
        · exact absurd (Or.inl ⟨by simp [hf], by simp [ht]⟩) hnot
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
      have hbounds : ∀ p ∈ r.lowers, ∀ q ∈ r.uppers, winLe p.1 q.1 → p.2 ≤ q.2 := by
        intro p hp q hq hw
        exact Decidable.byContradiction fun hlt => by
          apply hnot
          refine Or.inr ⟨p, hp, List.any_eq_true.2 ⟨q, hq, ?_⟩⟩
          simp only [Bool.and_eq_true, winLeBool_iff, decide_eq_true_eq]
          exact ⟨hw, by omega⟩
      let e0 : RecentEntry := { hits := witnessHits r.lowers, sameTtl := !r.allowFalse }
      refine hno e0 ⟨?_, ?_, ?_, ?_⟩
      · exact witnessHits_valid r.lowers
      · intro p hp; exact witnessHits_ge r.lowers hp
      · intro q hq; exact witnessHits_le r.lowers q.1 q.2 fun p hp hw => hbounds p hp q hq hw
      · cases hf : r.allowFalse
        · rcases httlOk with h | h
          · rw [hf] at h; cases h
          · simp [e0, hf, h]
        · simp [e0, hf]

theorem choose_mem (r : RecentListSym) (e0 : RecentEntry) (h : r.choose = some e0) :
    r.mem e0 := by
  unfold choose at h
  cases he : r.isEmpty with
  | true => simp [he] at h
  | false =>
    simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hnot : ¬ (r.isEmpty = true) := by simp [he]
    unfold isEmpty at hnot
    rw [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hnot
    have httlOk : r.allowFalse = true ∨ r.allowTrue = true := by
      cases hf : r.allowFalse <;> cases ht : r.allowTrue
      · exact absurd (Or.inl ⟨by simp [hf], by simp [ht]⟩) hnot
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    have hbounds : ∀ p ∈ r.lowers, ∀ q ∈ r.uppers, winLe p.1 q.1 → p.2 ≤ q.2 := by
      intro p hp q hq hw
      exact Decidable.byContradiction fun hlt => by
        apply hnot
        refine Or.inr ⟨p, hp, List.any_eq_true.2 ⟨q, hq, ?_⟩⟩
        simp only [Bool.and_eq_true, winLeBool_iff, decide_eq_true_eq]
        exact ⟨hw, by omega⟩
    refine ⟨witnessHits_valid r.lowers,
      fun p hp => witnessHits_ge r.lowers hp,
      fun q hq => witnessHits_le r.lowers q.1 q.2 fun p hp hw => hbounds p hp q hq hw, ?_⟩
    cases hf : r.allowFalse
    · rcases httlOk with h' | h'
      · rw [hf] at h'; cases h'
      · simp [hf, h']
    · simp [hf]

theorem choose_none_iff (r : RecentListSym) : r.choose = none ↔ r.isEmpty = true := by
  unfold choose
  cases r.isEmpty <;> simp

def interInit (a b : RecentListSym) : RecentListSym where
  lowers     := a.lowers ++ b.lowers
  uppers     := a.uppers ++ b.uppers
  allowFalse := a.allowFalse && b.allowFalse
  allowTrue  := a.allowTrue && b.allowTrue
  track      := a.track

theorem mem_interInit (a b : RecentListSym) (e0 : RecentEntry) :
    (interInit a b).mem e0 ↔ a.mem e0 ∧ b.mem e0 := by
  unfold mem interInit
  constructor
  · rintro ⟨hv, hL, hU, ht⟩
    refine ⟨⟨hv, fun p hp => hL p (List.mem_append.2 (Or.inl hp)),
                 fun p hp => hU p (List.mem_append.2 (Or.inl hp)), ?_⟩,
            ⟨hv, fun p hp => hL p (List.mem_append.2 (Or.inr hp)),
                 fun p hp => hU p (List.mem_append.2 (Or.inr hp)), ?_⟩⟩
    · cases hs : e0.sameTtl <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht ⊢
      · exact ht.1
      · exact ht.1
    · cases hs : e0.sameTtl <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht ⊢
      · exact ht.2
      · exact ht.2
  · rintro ⟨⟨hv, hLa, hUa, hta⟩, ⟨_, hLb, hUb, htb⟩⟩
    refine ⟨hv, ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_append.1 hp with hp | hp
      · exact hLa p hp
      · exact hLb p hp
    · intro p hp; rcases List.mem_append.1 hp with hp | hp
      · exact hUa p hp
      · exact hUb p hp
    · cases hs : e0.sameTtl <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hta htb ⊢ <;> simp [hta, htb]

/-- Constrain `(evalEntry r e0).hits w ≥ count`. -/
def reqHitsGe (w : Option Nat) (count : Nat) (r : RecentListSym) : RecentListSym :=
  match r.track with
  | .fromInit k _ =>
    if count ≤ k then r else { r with lowers := (w, count - k) :: r.lowers }
  | .cleared k _ =>
    if count ≤ k then r else empty

/-- Constrain `(evalEntry r e0).hits w < count`. -/
def reqHitsLt (w : Option Nat) (count : Nat) (r : RecentListSym) : RecentListSym :=
  match r.track with
  | .fromInit k _ =>
    if count ≤ k then empty else { r with uppers := (w, count - k - 1) :: r.uppers }
  | .cleared k _ =>
    if count ≤ k then empty else r

/-- Constrain `(evalEntry r e0).sameTtl = want`. -/
def reqSameTtl (want : Bool) (r : RecentListSym) : RecentListSym :=
  match r.track with
  | .fromInit _ false =>
    if want then { r with allowFalse := false } else { r with allowTrue := false }
  | .fromInit _ true =>
    if want then r else empty
  | .cleared _ t =>
    if t == want then r else empty

def touch (r : RecentListSym) : RecentListSym :=
  match r.track with
  | .fromInit k _ => { r with track := .fromInit (k + 1) true }
  | .cleared k _  => { r with track := .cleared (k + 1) true }

def reset (r : RecentListSym) : RecentListSym :=
  { r with track := .cleared 0 false }

theorem mem_empty (e0 : RecentEntry) : ¬ empty.mem e0 := by
  rintro ⟨_, _, _, ht⟩; cases e0.sameTtl <;> simp [empty] at ht

theorem mem_reqHitsGe (w : Option Nat) (count : Nat) (r : RecentListSym) (e0 : RecentEntry) :
    (r.reqHitsGe w count).mem e0 ↔ r.mem e0 ∧ count ≤ (r.evalEntry e0).hits w := by
  unfold reqHitsGe evalEntry
  cases htr : r.track with
  | fromInit k t =>
    by_cases hck : count ≤ k
    · simp only [hck, ↓reduceIte]; exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
    · simp only [hck, ↓reduceIte, mem, List.mem_cons]
      constructor
      · rintro ⟨hv, hL, hU, ht⟩
        have hhead : count - k ≤ e0.hits w := hL (w, count - k) (Or.inl rfl)
        exact ⟨⟨hv, fun p hp => hL p (Or.inr hp), hU, ht⟩, by omega⟩
      · rintro ⟨⟨hv, hL, hU, ht⟩, hle⟩
        refine ⟨hv, fun p hp => ?_, hU, ht⟩
        rcases hp with rfl | hp'
        · dsimp only; omega
        · exact hL p hp'
  | cleared k t =>
    dsimp only
    by_cases hck : count ≤ k
    · rw [if_pos hck]; exact ⟨fun h => ⟨h, hck⟩, fun h => h.1⟩
    · rw [if_neg hck]; exact ⟨fun h => (mem_empty e0 h).elim, fun h => absurd h.2 hck⟩

theorem mem_reqHitsLt (w : Option Nat) (count : Nat) (r : RecentListSym) (e0 : RecentEntry) :
    (r.reqHitsLt w count).mem e0 ↔ r.mem e0 ∧ ¬ (count ≤ (r.evalEntry e0).hits w) := by
  unfold reqHitsLt evalEntry
  cases htr : r.track with
  | fromInit k t =>
    dsimp only
    by_cases hck : count ≤ k
    · rw [if_pos hck]; exact ⟨fun h => (mem_empty e0 h).elim, fun h => by omega⟩
    · rw [if_neg hck]
      simp only [mem, List.mem_cons]
      constructor
      · rintro ⟨hv, hL, hU, ht⟩
        have hhead : e0.hits w ≤ count - k - 1 := hU (w, count - k - 1) (Or.inl rfl)
        exact ⟨⟨hv, hL, fun p hp => hU p (Or.inr hp), ht⟩, by omega⟩
      · rintro ⟨⟨hv, hL, hU, ht⟩, hlt⟩
        refine ⟨hv, hL, fun p hp => ?_, ht⟩
        rcases hp with rfl | hp'
        · dsimp only; omega
        · exact hU p hp'
  | cleared k t =>
    dsimp only
    by_cases hck : count ≤ k
    · rw [if_pos hck]; exact ⟨fun h => (mem_empty e0 h).elim, fun h => absurd hck h.2⟩
    · rw [if_neg hck]; exact ⟨fun h => ⟨h, hck⟩, fun h => h.1⟩

theorem mem_reqSameTtl (want : Bool) (r : RecentListSym) (e0 : RecentEntry) :
    (r.reqSameTtl want).mem e0 ↔ r.mem e0 ∧ (r.evalEntry e0).sameTtl = want := by
  unfold reqSameTtl evalEntry
  cases htr : r.track with
  | fromInit k t =>
    cases t
    · cases want
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, mem]
        cases hs : e0.sameTtl <;> simp [hs]
      · simp only [↓reduceIte, Bool.false_or, mem]
        cases hs : e0.sameTtl <;> simp [hs]
    · cases want
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_or]
        exact ⟨fun h => (mem_empty e0 h).elim, fun h => by cases h.2⟩
      · simp only [↓reduceIte, Bool.true_or]
        exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | cleared k t =>
    dsimp only
    by_cases htw : t == want
    · rw [if_pos htw]
      have heq : t = want := beq_iff_eq.1 htw
      exact ⟨fun h => ⟨h, heq⟩, fun h => h.1⟩
    · rw [if_neg htw]
      exact ⟨fun h => (mem_empty e0 h).elim, fun h => absurd (beq_iff_eq.2 h.2) htw⟩

theorem evalEntry_reqHitsGe (w : Option Nat) (count : Nat) (r : RecentListSym) (e0 : RecentEntry)
    (h : (r.reqHitsGe w count).mem e0) :
    (r.reqHitsGe w count).evalEntry e0 = r.evalEntry e0 := by
  unfold reqHitsGe at h ⊢
  cases htr : r.track with
  | fromInit k t =>
    simp only [htr] at h ⊢; split <;> simp [evalEntry, htr]
  | cleared k t =>
    simp only [htr] at h ⊢
    split at h
    · next hck => simp [hck]
    · exact (mem_empty e0 h).elim

theorem evalEntry_reqHitsLt (w : Option Nat) (count : Nat) (r : RecentListSym) (e0 : RecentEntry)
    (h : (r.reqHitsLt w count).mem e0) :
    (r.reqHitsLt w count).evalEntry e0 = r.evalEntry e0 := by
  unfold reqHitsLt at h ⊢
  cases htr : r.track with
  | fromInit k t =>
    simp only [htr] at h ⊢
    split at h
    · exact (mem_empty e0 h).elim
    · next hck => simp [hck, evalEntry, htr]
  | cleared k t =>
    simp only [htr] at h ⊢
    split at h
    · exact (mem_empty e0 h).elim
    · next hck => simp [hck]

theorem evalEntry_reqSameTtl (want : Bool) (r : RecentListSym) (e0 : RecentEntry)
    (h : (r.reqSameTtl want).mem e0) :
    (r.reqSameTtl want).evalEntry e0 = r.evalEntry e0 := by
  unfold reqSameTtl at h ⊢
  cases htr : r.track with
  | fromInit k t =>
    cases t <;> cases want <;> simp [htr] at h ⊢
    · simp [evalEntry, htr]
    · simp [evalEntry, htr]
    · exact (mem_empty e0 h).elim
  | cleared k t =>
    simp only [htr] at h ⊢
    split at h
    · next htw => simp [htw]
    · exact (mem_empty e0 h).elim

theorem evalEntry_touch (r : RecentListSym) (e0 : RecentEntry) :
    r.touch.evalEntry e0 = (r.evalEntry e0).touch := by
  cases htr : r.track <;> simp [touch, evalEntry, RecentEntry.touch, htr, Nat.add_assoc]

theorem evalEntry_reset (r : RecentListSym) (e0 : RecentEntry) :
    r.reset.evalEntry e0 = {} := by
  simp [reset, evalEntry]

theorem mem_touch (r : RecentListSym) (e0 : RecentEntry) :
    r.touch.mem e0 ↔ r.mem e0 := by
  cases htr : r.track <;> simp [touch, mem, htr]

theorem mem_reset (r : RecentListSym) (e0 : RecentEntry) :
    r.reset.mem e0 ↔ r.mem e0 := by
  simp [reset, mem]

/-- Split `r` into `(trueBranches, falseBranches)` for the predicate
    `count ≤ cur.hits w ∧ (!ttl ∨ cur.sameTtl)`. -/
def splitCheck (w : Option Nat) (count : Nat) (ttl : Bool) (r : RecentListSym) :
    List RecentListSym × List RecentListSym :=
  let t1 := r.reqHitsGe w count
  let t := if ttl then t1.reqSameTtl true else t1
  let f1 := r.reqHitsLt w count
  let f2 := if ttl then [t1.reqSameTtl false] else []
  let ts := if t.isEmpty then [] else [t]
  let fs := (f1 :: f2).filter fun x => !x.isEmpty
  (ts, fs)

theorem splitCheck_correct (w : Option Nat) (count : Nat) (ttl : Bool) (r : RecentListSym)
    (e0 : RecentEntry) :
    (∀ r' ∈ (r.splitCheck w count ttl).1, r'.mem e0 →
      r.mem e0 ∧ r'.evalEntry e0 = r.evalEntry e0 ∧
      (decide (count ≤ (r.evalEntry e0).hits w) && (!ttl || (r.evalEntry e0).sameTtl)) = true) ∧
    (∀ r' ∈ (r.splitCheck w count ttl).2, r'.mem e0 →
      r.mem e0 ∧ r'.evalEntry e0 = r.evalEntry e0 ∧
      (decide (count ≤ (r.evalEntry e0).hits w) && (!ttl || (r.evalEntry e0).sameTtl)) = false) ∧
    (r.mem e0 →
      (∃ r' ∈ (r.splitCheck w count ttl).1, r'.mem e0) ∨
      (∃ r' ∈ (r.splitCheck w count ttl).2, r'.mem e0)) := by
  unfold splitCheck
  refine ⟨?_, ?_, ?_⟩
  · intro r' hr' hm'
    dsimp only at hr'
    cases he : (if ttl = true then (r.reqHitsGe w count).reqSameTtl true else r.reqHitsGe w count).isEmpty with
    | true => simp [he] at hr'
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hr'; subst hr'
      cases ttl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm' ⊢
        obtain ⟨hm, hge⟩ := (mem_reqHitsGe w count r e0).1 hm'
        exact ⟨hm, evalEntry_reqHitsGe w count r e0 hm', by simp [hge]⟩
      · simp only [↓reduceIte] at hm' ⊢
        obtain ⟨hm1, httl⟩ := (mem_reqSameTtl true _ e0).1 hm'
        obtain ⟨hm, hge⟩ := (mem_reqHitsGe w count r e0).1 hm1
        have he1 := evalEntry_reqHitsGe w count r e0 hm1
        have he2 := evalEntry_reqSameTtl true _ e0 hm'
        rw [he1] at httl he2
        exact ⟨hm, he2, by simp [hge, httl]⟩
  · intro r' hr' hm'
    simp only [List.mem_filter, List.mem_cons] at hr'
    rcases hr'.1 with rfl | hrest
    · obtain ⟨hm, hlt⟩ := (mem_reqHitsLt w count r e0).1 hm'
      exact ⟨hm, evalEntry_reqHitsLt w count r e0 hm', by simp [hlt]⟩
    · cases ttl
      · simp at hrest
      · simp only [↓reduceIte, List.mem_singleton] at hrest; subst hrest
        obtain ⟨hm1, httl⟩ := (mem_reqSameTtl false _ e0).1 hm'
        obtain ⟨hm, hge⟩ := (mem_reqHitsGe w count r e0).1 hm1
        have he1 := evalEntry_reqHitsGe w count r e0 hm1
        have he2 := evalEntry_reqSameTtl false _ e0 hm'
        rw [he1] at httl he2
        exact ⟨hm, he2, by simp [httl]⟩
  · intro hm
    by_cases hge : count ≤ (r.evalEntry e0).hits w
    · have hm1 : (r.reqHitsGe w count).mem e0 := (mem_reqHitsGe w count r e0).2 ⟨hm, hge⟩
      have he1 := evalEntry_reqHitsGe w count r e0 hm1
      cases ttl
      · left
        have hne : (r.reqHitsGe w count).isEmpty = false := by
          cases h : (r.reqHitsGe w count).isEmpty with
          | false => rfl
          | true => exact absurd hm1 ((isEmpty_iff _).1 h e0)
        refine ⟨r.reqHitsGe w count, ?_, hm1⟩
        simp [hne]
      · cases hs : (r.evalEntry e0).sameTtl
        · right
          have hm2 : ((r.reqHitsGe w count).reqSameTtl false).mem e0 :=
            (mem_reqSameTtl false _ e0).2 ⟨hm1, by rw [he1]; exact hs⟩
          have hne : ((r.reqHitsGe w count).reqSameTtl false).isEmpty = false := by
            cases h : ((r.reqHitsGe w count).reqSameTtl false).isEmpty with
            | false => rfl
            | true => exact absurd hm2 ((isEmpty_iff _).1 h e0)
          refine ⟨(r.reqHitsGe w count).reqSameTtl false, ?_, hm2⟩
          simp [hne]
        · left
          have hm2 : ((r.reqHitsGe w count).reqSameTtl true).mem e0 :=
            (mem_reqSameTtl true _ e0).2 ⟨hm1, by rw [he1]; exact hs⟩
          have hne : ((r.reqHitsGe w count).reqSameTtl true).isEmpty = false := by
            cases h : ((r.reqHitsGe w count).reqSameTtl true).isEmpty with
            | false => rfl
            | true => exact absurd hm2 ((isEmpty_iff _).1 h e0)
          refine ⟨(r.reqHitsGe w count).reqSameTtl true, ?_, hm2⟩
          simp [hne]
    · right
      have hm1 : (r.reqHitsLt w count).mem e0 := (mem_reqHitsLt w count r e0).2 ⟨hm, hge⟩
      have hne : (r.reqHitsLt w count).isEmpty = false := by
        cases h : (r.reqHitsLt w count).isEmpty with
        | false => rfl
        | true => exact absurd hm1 ((isEmpty_iff _).1 h e0)
      refine ⟨r.reqHitsLt w count, ?_, hm1⟩
      simp [hne]

end RecentListSym

/-- Key configuration: `(dst, mask)` for each `recent` list, and the flags of each ip set
    (`Match.inSet`). Each symbolic domain follows the entry of the packet at this key. -/
structure RecentKeyMap where
  lists : List (Nat × (Bool × Nat)) := []
  sets  : List (Nat × List Bool) := []

/-- A list of `recent` keys alone. -/
instance : Coe (List (Nat × (Bool × Nat))) RecentKeyMap := ⟨fun lists => { lists }⟩

def RecentKeyMap.keyOf (km : RecentKeyMap) (l : Nat) : Bool × Nat :=
  (km.lists.lookup l).getD (false, 4294967295)

def RecentKeyMap.setDims (km : RecentKeyMap) (n : Nat) : List Bool :=
  (km.sets.lookup n).getD []

/-- Symbolic state across all `recent` lists. -/
structure RecentSym where
  lists : List (Nat × RecentListSym)
  deriving DecidableEq, Repr

namespace RecentSym

def init : RecentSym := ⟨[]⟩

def lookup (rs : RecentSym) (l : Nat) : RecentListSym :=
  (rs.lists.lookup l).getD RecentListSym.init

def setList (rs : RecentSym) (l : Nat) (r : RecentListSym) : RecentSym :=
  ⟨(l, r) :: rs.lists.filter (fun p => p.1 != l)⟩

private theorem lookup_filter_ne {α : Type} (l : List (Nat × α)) (k k' : Nat) (hne : k' ≠ k) :
    (l.filter fun p => p.1 != k).lookup k' = l.lookup k' := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h1 : hd.1 = k
    · have h2 : (k' == hd.1) = false := beq_false_of_ne (h1 ▸ hne)
      have hf : (hd.1 != k) = false := by simp [h1]
      simp [List.filter, hf, List.lookup, h2, ih]
    · have hne' : (hd.1 != k) = true := bne_iff_ne.2 h1
      simp only [List.filter, hne', List.lookup]
      split
      · rfl
      · exact ih

theorem lookup_setList_same (rs : RecentSym) (l : Nat) (r : RecentListSym) :
    (rs.setList l r).lookup l = r := by
  simp [lookup, setList, List.lookup]

theorem lookup_setList_ne (rs : RecentSym) (l l' : Nat) (r : RecentListSym) (hne : l' ≠ l) :
    (rs.setList l r).lookup l' = rs.lookup l' := by
  have hbeq : (l' == l) = false := beq_false_of_ne hne
  simp only [lookup, setList, List.lookup, hbeq, lookup_filter_ne _ _ _ hne]

def mem (km : RecentKeyMap) (rs : RecentSym) (p : Packet) : Prop :=
  ∀ l, (rs.lookup l).mem (p.recent l (p.recentKey (km.keyOf l).1 (km.keyOf l).2))

/-- Current `State.recent` produced by `rs` from `p.recent`. -/
def evalRecent (km : RecentKeyMap) (rs : RecentSym) (p : Packet) (l a : Nat) : RecentEntry :=
  if a = p.recentKey (km.keyOf l).1 (km.keyOf l).2 then
    (rs.lookup l).evalEntry (p.recent l a)
  else
    p.recent l a

theorem evalRecent_init (km : RecentKeyMap) (p : Packet) :
    init.evalRecent km p = p.recent := by
  funext l a
  unfold evalRecent lookup init
  simp only [List.lookup, Option.getD_none, RecentListSym.evalEntry_init]
  split <;> rfl

def isEmpty (rs : RecentSym) : Bool :=
  rs.lists.any fun p => (rs.lookup p.1).isEmpty

def choose (rs : RecentSym) : Option (Nat → Nat → RecentEntry) :=
  if rs.isEmpty then none
  else some fun l _ => (rs.lookup l).choose.getD {}

private theorem lookup_init_of_not_mem (rs : RecentSym) (l : Nat)
    (h : ¬ ∃ p ∈ rs.lists, p.1 = l) : rs.lookup l = RecentListSym.init := by
  have hnone : rs.lists.lookup l = none := by
    cases hl : rs.lists.lookup l with
    | none => rfl
    | some v => exact absurd ⟨(l, v), mem_of_lookup_eq_some hl, rfl⟩ h
  simp [lookup, hnone]

theorem choose_valid (rs : RecentSym) (rec : Nat → Nat → RecentEntry)
    (h : rs.choose = some rec) :
    (∀ l a, (rec l a).valid) ∧ (∀ l a, (rs.lookup l).mem (rec l a)) := by
  unfold choose at h
  cases he : rs.isEmpty with
  | true => simp [he] at h
  | false =>
    simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hmem : ∀ l, (rs.lookup l).mem ((rs.lookup l).choose.getD {}) := by
      intro l
      have hne : (rs.lookup l).isEmpty = false := by
        by_cases hm : ∃ p ∈ rs.lists, p.1 = l
        · obtain ⟨p, hp, rfl⟩ := hm
          cases hb : (rs.lookup p.1).isEmpty with
          | false => rfl
          | true =>
            have : rs.isEmpty = true := List.any_eq_true.2 ⟨p, hp, hb⟩
            rw [this] at he; cases he
        · rw [lookup_init_of_not_mem rs l hm]; rfl
      cases hc : (rs.lookup l).choose with
      | none => rw [(RecentListSym.choose_none_iff _).1 hc] at hne; cases hne
      | some e => simpa [hc] using RecentListSym.choose_mem _ e hc
    exact ⟨fun l _ => (hmem l).1, fun l _ => hmem l⟩

theorem isEmpty_of_none (rs : RecentSym) (h : rs.choose = none) :
    ∀ km p, ¬ rs.mem km p := by
  unfold choose at h
  cases he : rs.isEmpty with
  | false => simp [he] at h
  | true =>
    obtain ⟨p, _, hemp⟩ := List.any_eq_true.1 he
    intro km pkt hmem
    exact (RecentListSym.isEmpty_iff _).1 hemp _ (hmem p.1)

def interInit (a b : RecentSym) : RecentSym :=
  let keys := (a.lists.map Prod.fst) ++ (b.lists.map Prod.fst)
  ⟨keys.map fun k => (k, (a.lookup k).interInit (b.lookup k))⟩

private theorem lookup_map_keys {α : Type} (keys : List Nat) (f : Nat → α) (k : Nat) :
    (keys.map fun x => (x, f x)).lookup k = if k ∈ keys then some (f k) else none := by
  induction keys with
  | nil => simp [List.lookup]
  | cons x xs ih =>
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases h : k = x
    · subst h; simp
    · simp [beq_false_of_ne h, h, ih]

theorem mem_interInit (km : RecentKeyMap) (a b : RecentSym) (p : Packet) (hv : ∀ l addr, (p.recent l addr).valid) :
    (interInit a b).mem km p ↔ a.mem km p ∧ b.mem km p := by
  have hL : ∀ l, (interInit a b).lookup l =
      if l ∈ (a.lists.map Prod.fst) ++ (b.lists.map Prod.fst) then
        (a.lookup l).interInit (b.lookup l)
      else RecentListSym.init := by
    intro l
    unfold interInit lookup
    rw [lookup_map_keys]
    by_cases hl : l ∈ (a.lists.map Prod.fst) ++ (b.lists.map Prod.fst) <;> simp [hl]
  have hInitMem : ∀ l, RecentListSym.init.mem (p.recent l (p.recentKey (km.keyOf l).1 (km.keyOf l).2)) := by
    intro l
    refine ⟨hv l _, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
    cases (p.recent l _).sameTtl <;> rfl
  unfold mem
  simp only [hL, List.mem_append, List.mem_map]
  constructor
  · intro hall
    constructor
    · intro l
      have hl := hall l
      by_cases ha : ∃ x ∈ a.lists, x.1 = l
      · simp only [ha, true_or, ↓reduceIte, RecentListSym.mem_interInit] at hl
        exact hl.1
      · rw [lookup_init_of_not_mem a l ha]; exact hInitMem l
    · intro l
      have hl := hall l
      by_cases hb : ∃ x ∈ b.lists, x.1 = l
      · simp only [hb, or_true, ↓reduceIte, RecentListSym.mem_interInit] at hl
        exact hl.2
      · rw [lookup_init_of_not_mem b l hb]; exact hInitMem l
  · rintro ⟨ha, hb⟩ l
    split
    · exact (RecentListSym.mem_interInit _ _ _).2 ⟨ha l, hb l⟩
    · exact hInitMem l

end RecentSym

/-! ## 3b. Ip sets -/

/-- What a branch knows of one ip set at the element of the packet: which initial memberships are
    possible, and the membership now, `none` while no SET target changed it. The initial value
    `none` stands for flags fewer than the dimensions of the set (`Packet.setDimsOk`): the test
    then fails and SET targets change nothing. -/
structure SetBitSym where
  initTrue  : Bool := true
  initFalse : Bool := true
  initShort : Bool := true
  cur       : Option Bool := none
  deriving DecidableEq, Repr

namespace SetBitSym

def mem (e : SetBitSym) : Option Bool → Prop
  | some b => (if b then e.initTrue else e.initFalse) = true
  | none => e.initShort = true

def eval (e : SetBitSym) : Option Bool → Bool
  | some b => e.cur.getD b
  | none => false

def isEmpty (e : SetBitSym) : Bool := !e.initTrue && !e.initFalse && !e.initShort

theorem isEmpty_iff (e : SetBitSym) : e.isEmpty = true ↔ ∀ b, ¬ e.mem b := by
  rcases e with ⟨t, f, sh, c⟩
  constructor
  · intro h b
    simp only [isEmpty, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨ht, hf⟩, hs⟩ := h
    rcases b with _ | b
    · simp [mem, hs]
    · cases b <;> simp [mem, ht, hf]
  · intro h
    have h1 := h (some true)
    have h2 := h (some false)
    have h3 := h none
    simp only [mem, ↓reduceIte, Bool.not_eq_true, Bool.false_eq_true] at h1 h2 h3
    simp [isEmpty, h1, h2, h3]

/-- Keep the initial memberships for which the membership now is `want`. -/
def require (want : Bool) (e : SetBitSym) : SetBitSym :=
  let e' : SetBitSym := match e.cur with
    | some v => if v = want then e else { e with initTrue := false, initFalse := false }
    | none => if want then { e with initFalse := false } else { e with initTrue := false }
  { e' with initShort := e.initShort && !want }

theorem mem_require (want : Bool) (e : SetBitSym) (b : Option Bool) :
    (e.require want).mem b ↔ e.mem b ∧ e.eval b = want := by
  rcases e with ⟨t, f, sh, c⟩
  rcases b with _ | b
  · cases want <;> cases c <;> simp [require, mem, eval]
    all_goals (rename_i v; cases v <;> simp)
  · cases c <;> cases want <;> cases b <;> simp [require, mem, eval]
    all_goals (rename_i v; cases v <;> simp)

theorem eval_require (want : Bool) (e : SetBitSym) (b : Option Bool) :
    (e.require want).eval b = e.eval b := by
  rcases e with ⟨t, f, sh, c⟩
  rcases b with _ | b
  · rfl
  · cases c <;> cases want <;> simp only [require, eval] <;> split <;> rfl

/-- A SET target writes `v` at the element of the packet. -/
def write (v : Bool) (e : SetBitSym) : SetBitSym := { e with cur := some v }

theorem mem_write (v : Bool) (e : SetBitSym) (b : Option Bool) : (e.write v).mem b ↔ e.mem b := by
  rcases b with _ | b <;> exact Iff.rfl

theorem eval_write (v : Bool) (e : SetBitSym) (b : Bool) : (e.write v).eval (some b) = v := rfl

def interInit (a b : SetBitSym) : SetBitSym where
  initTrue  := a.initTrue && b.initTrue
  initFalse := a.initFalse && b.initFalse
  initShort := a.initShort && b.initShort
  cur       := a.cur

theorem mem_interInit (a b : SetBitSym) (x : Option Bool) :
    (interInit a b).mem x ↔ a.mem x ∧ b.mem x := by
  rcases x with _ | x
  · simp [interInit, mem]
  · cases x <;> simp [interInit, mem]

end SetBitSym

/-- Symbolic state of the ip sets, at the element of the packet in each set. -/
structure SetSym where
  sets : List (Nat × SetBitSym)
  deriving DecidableEq, Repr

namespace SetSym

def init : SetSym := ⟨[]⟩

def lookup (ss : SetSym) (n : Nat) : SetBitSym := (ss.sets.lookup n).getD {}

def setEntry (ss : SetSym) (n : Nat) (e : SetBitSym) : SetSym :=
  ⟨(n, e) :: ss.sets.filter (fun q => q.1 != n)⟩

private theorem lookup_filter_ne {α : Type} (l : List (Nat × α)) (k k' : Nat) (hne : k' ≠ k) :
    (l.filter fun p => p.1 != k).lookup k' = l.lookup k' := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h1 : hd.1 = k
    · have h2 : (k' == hd.1) = false := beq_false_of_ne (h1 ▸ hne)
      have hf : (hd.1 != k) = false := by simp [h1]
      simp [List.filter, hf, List.lookup, h2, ih]
    · have hne' : (hd.1 != k) = true := bne_iff_ne.2 h1
      simp only [List.filter, hne', List.lookup]
      split
      · rfl
      · exact ih

theorem lookup_setEntry_same (ss : SetSym) (n : Nat) (e : SetBitSym) :
    (ss.setEntry n e).lookup n = e := by
  simp [lookup, setEntry, List.lookup]

theorem lookup_setEntry_ne (ss : SetSym) (n n' : Nat) (e : SetBitSym) (hne : n' ≠ n) :
    (ss.setEntry n e).lookup n' = ss.lookup n' := by
  have hbeq : (n' == n) = false := beq_false_of_ne hne
  simp only [lookup, setEntry, List.lookup, hbeq, lookup_filter_ne _ _ _ hne]

/-- The membership of the element of the packet in each set, before the traversal; `none` when
    the flags are fewer than the dimensions of the set. -/
def initBit (km : RecentKeyMap) (p : Packet) (n : Nat) : Option Bool :=
  if p.setDimsOk n (km.setDims n) then some (p.sets n (p.setKey n (km.setDims n))) else none

def mem (km : RecentKeyMap) (ss : SetSym) (p : Packet) : Prop :=
  ∀ n, (ss.lookup n).mem (initBit km p n)

/-- Current `State.sets` produced by `ss` from `p.sets`. -/
def evalSets (km : RecentKeyMap) (ss : SetSym) (p : Packet) (n : Nat) (k : List Nat) : Bool :=
  if p.setDimsOk n (km.setDims n) = true ∧ k = p.setKey n (km.setDims n) then
    (ss.lookup n).eval (some (p.sets n k))
  else p.sets n k

theorem evalSets_init (km : RecentKeyMap) (p : Packet) : init.evalSets km p = p.sets := by
  funext n k
  unfold evalSets
  split <;> rfl

theorem mem_init (km : RecentKeyMap) (p : Packet) : init.mem km p := by
  intro n
  rcases initBit km p n with _ | b
  · rfl
  · cases b <;> rfl

theorem mem_setEntry (km : RecentKeyMap) (ss : SetSym) (n : Nat) (e : SetBitSym) (p : Packet) :
    (ss.setEntry n e).mem km p ↔ e.mem (initBit km p n) ∧ ∀ n', n' ≠ n → (ss.lookup n').mem (initBit km p n') := by
  unfold mem
  constructor
  · intro h
    refine ⟨by have := h n; rwa [lookup_setEntry_same] at this, fun n' hne => ?_⟩
    have := h n'; rwa [lookup_setEntry_ne _ _ _ _ hne] at this
  · rintro ⟨hn, hrest⟩ n'
    by_cases h : n' = n
    · subst h; rwa [lookup_setEntry_same]
    · rw [lookup_setEntry_ne _ _ _ _ h]; exact hrest n' h

theorem evalSets_setEntry (km : RecentKeyMap) (ss : SetSym) (n : Nat) (e : SetBitSym) (p : Packet)
    (he : ∀ b, e.eval b = (ss.lookup n).eval b) :
    (ss.setEntry n e).evalSets km p = ss.evalSets km p := by
  funext n' k
  unfold evalSets
  by_cases h : n' = n
  · subst h; rw [lookup_setEntry_same, he]
  · rw [lookup_setEntry_ne _ _ _ _ h]

def isEmpty (ss : SetSym) : Bool := ss.sets.any fun q => (ss.lookup q.1).isEmpty

theorem not_mem_of_isEmpty {ss : SetSym} (h : ss.isEmpty = true) (km : RecentKeyMap) (p : Packet) :
    ¬ ss.mem km p := by
  obtain ⟨q, _, hemp⟩ := List.any_eq_true.1 h
  intro hmem
  exact (SetBitSym.isEmpty_iff _).1 hemp _ (hmem q.1)

private theorem lookup_default_of_not_mem (ss : SetSym) (n : Nat)
    (h : ¬ ∃ q ∈ ss.sets, q.1 = n) : ss.lookup n = {} := by
  have hnone : ss.sets.lookup n = none := by
    cases hl : ss.sets.lookup n with
    | none => rfl
    | some v => exact absurd ⟨(n, v), mem_of_lookup_eq_some hl, rfl⟩ h
  simp [lookup, hnone]

theorem lookup_not_isEmpty {ss : SetSym} (h : ss.isEmpty = false) (n : Nat) :
    (ss.lookup n).isEmpty = false := by
  by_cases hm : ∃ q ∈ ss.sets, q.1 = n
  · obtain ⟨q, hq, rfl⟩ := hm
    cases hb : (ss.lookup q.1).isEmpty with
    | false => rfl
    | true =>
      have : ss.isEmpty = true := List.any_eq_true.2 ⟨q, hq, hb⟩
      rw [this] at h; cases h
  · rw [lookup_default_of_not_mem ss n hm]; rfl

/-- The contents of the sets of a witness: each set holds every element, or none. -/
def choose (ss : SetSym) : Option (Nat → List Nat → Bool) :=
  if ss.isEmpty then none else some fun n _ => (ss.lookup n).initTrue

/-- The kinds of the dimensions of each set of a witness: one address, or, when the branch needs
    fewer flags than dimensions, 7 dimensions (more than any number of flags counts). -/
def choosePorts (ss : SetSym) (n : Nat) : List Bool :=
  if (ss.lookup n).initTrue || (ss.lookup n).initFalse then [false] else List.replicate 7 false

theorem choose_mem (km : RecentKeyMap) (ss : SetSym) (f : Nat → List Nat → Bool)
    (h : ss.choose = some f) (p : Packet) (hp : p.sets = f) (hports : p.setPorts = ss.choosePorts) :
    ss.mem km p := by
  unfold choose at h
  cases he : ss.isEmpty with
  | true => simp [he] at h
  | false =>
    simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    intro n
    have hne := lookup_not_isEmpty he n
    simp only [SetBitSym.isEmpty, Bool.and_eq_false_iff, Bool.not_eq_false'] at hne
    unfold initBit Packet.setDimsOk
    rw [hp, hports]
    unfold choosePorts
    have h1 : ∀ d : Nat, 1 ≤ min (max d 1) 6 := fun d => by omega
    have h7 : ∀ d : Nat, ¬ 7 ≤ min (max d 1) 6 := fun d => by omega
    cases ht : (ss.lookup n).initTrue <;> cases hf : (ss.lookup n).initFalse <;>
      simp only [ht, hf] at hne <;> simp [SetBitSym.mem, ht, hf, h1, h7] <;> simpa using hne

theorem isEmpty_of_none (ss : SetSym) (h : ss.choose = none) : ∀ km p, ¬ ss.mem km p := by
  unfold choose at h
  cases he : ss.isEmpty with
  | false => simp [he] at h
  | true => exact fun km p => not_mem_of_isEmpty he km p

def interInit (a b : SetSym) : SetSym :=
  let keys := (a.sets.map Prod.fst) ++ (b.sets.map Prod.fst)
  ⟨keys.map fun k => (k, (a.lookup k).interInit (b.lookup k))⟩

private theorem lookup_map_keys {α : Type} (keys : List Nat) (f : Nat → α) (k : Nat) :
    (keys.map fun x => (x, f x)).lookup k = if k ∈ keys then some (f k) else none := by
  induction keys with
  | nil => simp [List.lookup]
  | cons x xs ih =>
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases h : k = x
    · subst h; simp
    · simp [beq_false_of_ne h, h, ih]

theorem mem_interInit (km : RecentKeyMap) (a b : SetSym) (p : Packet) :
    (interInit a b).mem km p ↔ a.mem km p ∧ b.mem km p := by
  have hL : ∀ n, (interInit a b).lookup n =
      if n ∈ (a.sets.map Prod.fst) ++ (b.sets.map Prod.fst) then
        (a.lookup n).interInit (b.lookup n)
      else {} := by
    intro n
    unfold interInit lookup
    rw [lookup_map_keys]
    by_cases hn : n ∈ (a.sets.map Prod.fst) ++ (b.sets.map Prod.fst) <;> simp [hn]
  have hInitMem : ∀ n, ({} : SetBitSym).mem (initBit km p n) := fun n => by
    rcases initBit km p n with _ | b
    · rfl
    · cases b <;> rfl
  unfold mem
  simp only [hL, List.mem_append, List.mem_map]
  constructor
  · intro hall
    constructor
    · intro n
      have hn := hall n
      by_cases ha : ∃ x ∈ a.sets, x.1 = n
      · simp only [ha, true_or, ↓reduceIte, SetBitSym.mem_interInit] at hn
        exact hn.1
      · rw [lookup_default_of_not_mem a n ha]; exact hInitMem n
    · intro n
      have hn := hall n
      by_cases hb : ∃ x ∈ b.sets, x.1 = n
      · simp only [hb, or_true, ↓reduceIte, SetBitSym.mem_interInit] at hn
        exact hn.2
      · rw [lookup_default_of_not_mem b n hb]; exact hInitMem n
  · rintro ⟨ha, hb⟩ n
    split
    · exact (SetBitSym.mem_interInit _ _ _).2 ⟨ha n, hb n⟩
    · exact hInitMem n

end SetSym

/-! ## 4. Packet/connection/socket attributes (`owner`, `connlimit`, `length`, `ttl`, `tos`, ...) -/

def fieldBound (f : Field) : Option Nat := Field.bounds.lookup f

def fieldInitSet (f : Field) : NatSet :=
  match fieldBound f with
  | some b => NatSet.range 0 b
  | none => NatSet.univ

/-- Bits 4 and 5 of the status of the connection (`IPS_SRC_NAT`, `IPS_DST_NAT`), which
    `--ctstate SNAT` and `--ctstate DNAT` read (`Match.statesOrStatus`), as a number below 4. -/
def natOf (status : Nat) : Nat := status / 16 % 4

/-- Symbolic constraints on `p.attr : Field → Nat`: an interval set for each field, and the values
    of `natOf` of `ctStatus` that remain. -/
structure AttrSym where
  fields : List (Field × NatSet)
  nat    : List Nat := [0, 1, 2, 3]
  deriving DecidableEq, Repr

namespace AttrSym

def init : AttrSym := ⟨[], [0, 1, 2, 3]⟩

def lookup (as : AttrSym) (f : Field) : NatSet :=
  match as.fields.lookup f with
  | some s => s.inter (fieldInitSet f)
  | none => fieldInitSet f

def setField (as : AttrSym) (f : Field) (s : NatSet) : AttrSym :=
  ⟨(f, s) :: as.fields.filter (fun p => p.1 != f), as.nat⟩

private theorem lookup_filter_ne (l : List (Field × NatSet)) (f f' : Field) (hne : f' ≠ f) :
    (l.filter fun p => p.1 != f).lookup f' = l.lookup f' := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h1 : hd.1 = f
    · have h2 : (f' == hd.1) = false := beq_false_of_ne (h1 ▸ hne)
      have hf : (hd.1 != f) = false := by simp [h1]
      simp [List.filter, hf, List.lookup, h2, ih]
    · have hne' : (hd.1 != f) = true := bne_iff_ne.2 h1
      simp only [List.filter, hne', List.lookup]
      split
      · rfl
      · exact ih

theorem lookup_setField_same (as : AttrSym) (f : Field) (s : NatSet) :
    (as.setField f s).lookup f = s.inter (fieldInitSet f) := by
  simp [lookup, setField, List.lookup]

theorem lookup_setField_ne (as : AttrSym) (f f' : Field) (s : NatSet) (hne : f' ≠ f) :
    (as.setField f s).lookup f' = as.lookup f' := by
  have hbeq : (f' == f) = false := beq_false_of_ne hne
  simp only [lookup, setField, List.lookup, hbeq, lookup_filter_ne _ _ _ hne]

def restrict (as : AttrSym) (f : Field) (s : NatSet) : AttrSym :=
  as.setField f ((as.lookup f).inter s)

/-- The constraints of the interval sets. -/
def memFields (as : AttrSym) (a : Field → Nat) : Prop :=
  ∀ f, (as.lookup f).mem (a f)

def mem (as : AttrSym) (a : Field → Nat) : Prop :=
  as.memFields a ∧ natOf (a .ctStatus) ∈ as.nat

/-- Keep the values of `natOf` of `ctStatus` that are in `ks`. -/
def restrictNat (as : AttrSym) (ks : List Nat) : AttrSym :=
  { as with nat := as.nat.filter fun k => ks.contains k }

theorem mem_restrictNat (as : AttrSym) (ks : List Nat) (a : Field → Nat) :
    (as.restrictNat ks).mem a ↔ as.mem a ∧ natOf (a .ctStatus) ∈ ks := by
  unfold restrictNat mem memFields lookup
  simp only [List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem lookup_mem_init (as : AttrSym) (f : Field) (v : Nat) (h : (as.lookup f).mem v) :
    (fieldInitSet f).mem v := by
  unfold lookup at h
  cases hl : as.fields.lookup f with
  | none => simp only [hl] at h; exact h
  | some s => simp only [hl] at h; exact ((NatSet.mem_inter _ _ _).1 h).2

theorem fieldBound_of_mem : ∀ b ∈ Field.bounds, fieldBound b.1 = some b.2 := by decide

theorem lookup_le_bound (as : AttrSym) (b : Field × Nat) (hb : b ∈ Field.bounds)
    (v : Nat) (hm : (as.lookup b.1).mem v) : v ≤ b.2 := by
  have hi := lookup_mem_init as b.1 v hm
  unfold fieldInitSet at hi
  rw [fieldBound_of_mem b hb] at hi
  exact ((NatSet.mem_range 0 b.2 v).1 hi).2

theorem memFields_restrict (as : AttrSym) (f : Field) (s : NatSet) (a : Field → Nat) :
    (as.restrict f s).memFields a ↔ as.memFields a ∧ s.mem (a f) := by
  unfold restrict memFields
  constructor
  · intro h
    refine ⟨fun f' => ?_, ?_⟩
    · by_cases hf : f' = f
      · subst hf
        have := h f'; rw [lookup_setField_same] at this
        exact ((NatSet.mem_inter _ _ _).1 ((NatSet.mem_inter _ _ _).1 this).1).1
      · have := h f'; rwa [lookup_setField_ne _ _ _ _ hf] at this
    · have := h f; rw [lookup_setField_same] at this
      exact ((NatSet.mem_inter _ _ _).1 ((NatSet.mem_inter _ _ _).1 this).1).2
  · rintro ⟨hm, hs⟩ f'
    by_cases hf : f' = f
    · subst hf
      rw [lookup_setField_same]
      exact (NatSet.mem_inter _ _ _).2 ⟨(NatSet.mem_inter _ _ _).2 ⟨hm f', hs⟩,
        lookup_mem_init as f' (a f') (hm f')⟩
    · rw [lookup_setField_ne _ _ _ _ hf]; exact hm f'

theorem mem_restrict (as : AttrSym) (f : Field) (s : NatSet) (a : Field → Nat) :
    (as.restrict f s).mem a ↔ as.mem a ∧ s.mem (a f) := by
  unfold mem
  rw [memFields_restrict]
  have : (as.restrict f s).nat = as.nat := rfl
  rw [this]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

private theorem lookup_init_of_not_mem (as : AttrSym) (f : Field)
    (h : ¬ ∃ p ∈ as.fields, p.1 = f) : as.lookup f = fieldInitSet f := by
  have hnone : as.fields.lookup f = none := by
    cases hl : as.fields.lookup f with
    | none => rfl
    | some v => exact absurd ⟨(f, v), mem_of_lookup_eq_some hl, rfl⟩ h
  simp [lookup, hnone]

theorem mem_fieldInitSet_of_bounds {a : Field → Nat}
    (hb : ∀ b ∈ Field.bounds, a b.1 ≤ b.2) (f : Field) :
    (fieldInitSet f).mem (a f) := by
  unfold fieldInitSet fieldBound
  cases hl : Field.bounds.lookup f with
  | none => exact NatSet.mem_univ _
  | some bd =>
    have hmem := mem_of_lookup_eq_some hl
    exact (NatSet.mem_range 0 bd _).2 ⟨Nat.zero_le _, hb (f, bd) hmem⟩

theorem fieldInitSet_nonempty (f : Field) : (fieldInitSet f).isEmpty = false := by
  unfold fieldInitSet
  cases fieldBound f with
  | none => rfl
  | some bd =>
    cases h : (NatSet.range 0 bd).isEmpty with
    | false => rfl
    | true =>
      exact absurd ((NatSet.mem_range 0 bd 0).2 ⟨Nat.zero_le _, Nat.zero_le _⟩) ((NatSet.isEmpty_iff _).1 h 0)

def interInit (a b : AttrSym) : AttrSym :=
  let keys := (a.fields.map Prod.fst) ++ (b.fields.map Prod.fst)
  ⟨keys.map fun k => (k, (a.lookup k).inter (b.lookup k)), a.nat.filter fun k => b.nat.contains k⟩

private theorem lookup_map_keys (keys : List Field) (f : Field → NatSet) (k : Field) :
    (keys.map fun x => (x, f x)).lookup k = if k ∈ keys then some (f k) else none := by
  induction keys with
  | nil => simp [List.lookup]
  | cons x xs ih =>
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases h : k = x
    · subst h; simp
    · simp [beq_false_of_ne h, h, ih]

theorem memFields_interInit (a b : AttrSym) (attr : Field → Nat)
    (hb : ∀ p ∈ Field.bounds, attr p.1 ≤ p.2) :
    (interInit a b).memFields attr ↔ a.memFields attr ∧ b.memFields attr := by
  have hL : ∀ k, (interInit a b).lookup k =
      if k ∈ (a.fields.map Prod.fst) ++ (b.fields.map Prod.fst) then
        ((a.lookup k).inter (b.lookup k)).inter (fieldInitSet k)
      else fieldInitSet k := by
    intro k
    unfold interInit lookup
    rw [lookup_map_keys]
    by_cases hk : k ∈ (a.fields.map Prod.fst) ++ (b.fields.map Prod.fst) <;> simp [hk]
  unfold memFields
  simp only [hL, List.mem_append, List.mem_map]
  constructor
  · intro hall
    constructor
    · intro k
      have hk := hall k
      by_cases ha : ∃ x ∈ a.fields, x.1 = k
      · simp only [ha, true_or, ↓reduceIte, NatSet.mem_inter] at hk; exact hk.1.1
      · rw [lookup_init_of_not_mem a k ha]; exact mem_fieldInitSet_of_bounds hb k
    · intro k
      have hk := hall k
      by_cases hb' : ∃ x ∈ b.fields, x.1 = k
      · simp only [hb', or_true, ↓reduceIte, NatSet.mem_inter] at hk; exact hk.1.2
      · rw [lookup_init_of_not_mem b k hb']; exact mem_fieldInitSet_of_bounds hb k
  · rintro ⟨ha, hb'⟩ k
    split
    · exact (NatSet.mem_inter _ _ _).2 ⟨(NatSet.mem_inter _ _ _).2 ⟨ha k, hb' k⟩,
        mem_fieldInitSet_of_bounds hb k⟩
    · exact mem_fieldInitSet_of_bounds hb k

theorem mem_interInit (a b : AttrSym) (attr : Field → Nat)
    (hb : ∀ p ∈ Field.bounds, attr p.1 ≤ p.2) :
    (interInit a b).mem attr ↔ a.mem attr ∧ b.mem attr := by
  unfold mem
  rw [memFields_interInit a b attr hb]
  have : (interInit a b).nat = a.nat.filter fun k => b.nat.contains k := rfl
  rw [this, List.mem_filter, List.contains_iff_mem]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩, fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩

/-- Choose a valid `(uid, gid, socket)` triple satisfying the `owner` coupling laws. -/
def chooseOwner (as : AttrSym) : Option (Nat × Nat × Nat) :=
  let u := as.lookup .uid
  let g := as.lookup .gid
  let s := as.lookup .socket
  if u.contains 4294967296 && g.contains 4294967296 then
    match s.choose with
    | some sv => some (4294967296, 4294967296, sv)
    | none => none
  else
    let u' := u.diff (NatSet.singleton 4294967296)
    let g' := g.diff (NatSet.singleton 4294967296)
    if s.contains 1 then
      match u'.choose, g'.choose with
      | some uv, some gv => some (uv, gv, 1)
      | _, _ => none
    else none

theorem chooseOwner_some {as : AttrSym} {uv gv sv : Nat}
    (h : as.chooseOwner = some (uv, gv, sv)) :
    (as.lookup .uid).mem uv ∧ (as.lookup .gid).mem gv ∧ (as.lookup .socket).mem sv ∧
    (uv = 4294967296 ↔ gv = 4294967296) ∧ (uv ≠ 4294967296 → sv = 1) := by
  unfold chooseOwner at h
  dsimp only at h
  split at h
  · next hno =>
    simp only [Bool.and_eq_true, NatSet.contains_iff] at hno
    cases hs : (as.lookup .socket).choose with
    | none => simp [hs] at h
    | some s0 =>
      simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hno.1, hno.2, NatSet.choose_mem _ _ hs, Iff.rfl, fun hne => absurd rfl hne⟩
  · split at h
    · next hs1 =>
      rw [NatSet.contains_iff] at hs1
      cases hu : ((as.lookup .uid).diff (NatSet.singleton 4294967296)).choose with
      | none => simp [hu] at h
      | some u0 =>
        cases hg : ((as.lookup .gid).diff (NatSet.singleton 4294967296)).choose with
        | none => simp [hu, hg] at h
        | some g0 =>
          simp only [hu, hg, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hu' := (NatSet.mem_diff _ _ _).1 (NatSet.choose_mem _ _ hu)
          have hg' := (NatSet.mem_diff _ _ _).1 (NatSet.choose_mem _ _ hg)
          rw [NatSet.mem_singleton] at hu' hg'
          exact ⟨hu'.1, hg'.1, hs1, ⟨fun h1 => absurd h1 hu'.2, fun h2 => absurd h2 hg'.2⟩, fun _ => rfl⟩
    · cases h

theorem chooseOwner_none {as : AttrSym} (h : as.chooseOwner = none) (a : Field → Nat)
    (hmem : as.memFields a)
    (h1 : a .uid = 4294967296 ↔ a .gid = 4294967296)
    (h2 : a .uid ≠ 4294967296 → a .socket = 1) : False := by
  unfold chooseOwner at h
  by_cases hu : a .uid = 4294967296
  · have hg : a .gid = 4294967296 := h1.1 hu
    have hcond : ((as.lookup .uid).contains 4294967296 && (as.lookup .gid).contains 4294967296) = true := by
      simp only [Bool.and_eq_true, NatSet.contains_iff]
      exact ⟨hu ▸ hmem .uid, hg ▸ hmem .gid⟩
    simp only [hcond, ↓reduceIte] at h
    cases hs : (as.lookup .socket).choose with
    | some _ => simp [hs] at h
    | none => exact (NatSet.isEmpty_iff _).1 ((NatSet.choose_none_iff _).1 hs) (a .socket) (hmem .socket)
  · have hg : a .gid ≠ 4294967296 := fun heq => hu (h1.2 heq)
    have hs : a .socket = 1 := h2 hu
    dsimp only at h
    split at h
    · cases hsc : (as.lookup .socket).choose with
      | some _ => simp [hsc] at h
      | none => exact (NatSet.isEmpty_iff _).1 ((NatSet.choose_none_iff _).1 hsc) (a .socket) (hmem .socket)
    · have hs1 : (as.lookup .socket).contains 1 = true := (NatSet.contains_iff _ _).2 (hs ▸ hmem .socket)
      simp only [hs1, ↓reduceIte] at h
      cases huc : ((as.lookup .uid).diff (NatSet.singleton 4294967296)).choose with
      | none =>
        exact (NatSet.isEmpty_iff _).1 ((NatSet.choose_none_iff _).1 huc) (a .uid)
          ((NatSet.mem_diff _ _ _).2 ⟨hmem .uid, by rwa [NatSet.mem_singleton]⟩)
      | some _ =>
        cases hgc : ((as.lookup .gid).diff (NatSet.singleton 4294967296)).choose with
        | some _ => simp [huc, hgc] at h
        | none =>
          exact (NatSet.isEmpty_iff _).1 ((NatSet.choose_none_iff _).1 hgc) (a .gid)
            ((NatSet.mem_diff _ _ _).2 ⟨hmem .gid, by rwa [NatSet.mem_singleton]⟩)

/-- Whether every individual field constraint in `as` is nonempty. -/
def fieldsValid (as : AttrSym) : Bool :=
  as.fields.all fun p => !(as.lookup p.1).isEmpty

/-- A number of `s` whose `natOf` is in `ks`. In each interval of `s`, the first 64 numbers
    give every value of `natOf` that the interval has (`chooseStatus_none`). -/
def chooseStatus (s : NatSet) (ks : List Nat) : Option Nat :=
  (s.intervals.flatMap fun i => (List.range 64).map (i.lo + ·)).find? fun x =>
    s.contains x && ks.contains (natOf x)

theorem chooseStatus_some {s : NatSet} {ks : List Nat} {x : Nat} (h : chooseStatus s ks = some x) :
    s.mem x ∧ natOf x ∈ ks := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, NatSet.contains_iff, List.contains_iff_mem] at this
  exact this

theorem chooseStatus_none {s : NatSet} {ks : List Nat} (h : chooseStatus s ks = none) (x : Nat)
    (hx : s.mem x) : natOf x ∉ ks := by
  intro hk
  have hc := (NatSet.contains_iff s x).2 hx
  unfold NatSet.contains Interval.containsL at hc
  obtain ⟨i, hi, hix⟩ := List.any_eq_true.1 hc
  unfold Interval.contains at hix
  rw [Bool.and_eq_true, decide_eq_true_eq] at hix
  let y := i.lo + (x - i.lo) % 64
  have hyx : y ≤ x := by omega
  have hiy : i.contains y = true := by
    unfold Interval.contains
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have := hix.2
    cases hh : i.hi with
    | none => rfl
    | some t =>
      rw [hh] at this
      simp only [DiffProve.belowTop, decide_eq_true_eq] at this ⊢
      omega
  have hy : s.contains y = true := by
    unfold NatSet.contains Interval.containsL
    exact List.any_eq_true.2 ⟨i, hi, hiy⟩
  have hny : natOf y = natOf x := by
    unfold natOf
    omega
  have hmem : y ∈ s.intervals.flatMap fun i => (List.range 64).map (i.lo + ·) :=
    List.mem_flatMap.2 ⟨i, hi, List.mem_map.2 ⟨(x - i.lo) % 64, List.mem_range.2 (Nat.mod_lt _ (by decide)), rfl⟩⟩
  have := List.find?_eq_none.1 h y hmem
  rw [hy, hny, List.contains_iff_mem.2 hk] at this
  exact this rfl

/-- Choose a complete `Field → Nat` function given a chosen `ctReply` value (0 or 1). -/
def chooseWithCtReply (as : AttrSym) (ctVal : Nat) : Option (Field → Nat) :=
  if !as.fieldsValid || !(as.lookup .ctReply).contains ctVal then none
  else
    match as.chooseOwner, chooseStatus (as.lookup .ctStatus) as.nat with
    | some (uv, gv, sv), some st =>
      some fun f =>
        if f = .uid then uv
        else if f = .gid then gv
        else if f = .socket then sv
        else if f = .ctReply then ctVal
        else if f = .ctStatus then st
        else (as.lookup f).choose.getD 0
    | _, _ => none

theorem chooseWithCtReply_some {as : AttrSym} {ctVal : Nat} {a : Field → Nat}
    (h : as.chooseWithCtReply ctVal = some a) :
    as.mem a ∧ a .ctReply = ctVal ∧
    (∀ b ∈ Field.bounds, a b.1 ≤ b.2) ∧
    (a .uid = 4294967296 ↔ a .gid = 4294967296) ∧
    (a .uid ≠ 4294967296 → a .socket = 1) := by
  unfold chooseWithCtReply at h
  cases hfv : as.fieldsValid with
  | false => simp [hfv] at h
  | true =>
    cases hct : (as.lookup .ctReply).contains ctVal with
    | false => simp [hfv, hct] at h
    | true =>
      simp only [hfv, hct, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      cases ho : as.chooseOwner with
      | none => simp [ho] at h
      | some t =>
        obtain ⟨uv, gv, sv⟩ := t
        cases hst : chooseStatus (as.lookup .ctStatus) as.nat with
        | none => simp [ho, hst] at h
        | some st =>
        simp only [ho, hst, Option.some.injEq] at h
        subst h
        obtain ⟨hu, hg, hs, hown1, hown2⟩ := chooseOwner_some ho
        obtain ⟨hstm, hstk⟩ := chooseStatus_some hst
        have hmem : as.memFields (fun f =>
            if f = .uid then uv else if f = .gid then gv else if f = .socket then sv
            else if f = .ctReply then ctVal else if f = .ctStatus then st
            else (as.lookup f).choose.getD 0) := by
          intro f
          by_cases h1 : f = .uid
          · subst h1; simpa using hu
          · by_cases h2 : f = .gid
            · subst h2; simpa using hg
            · by_cases h3 : f = .socket
              · subst h3; simpa using hs
              · by_cases h4 : f = .ctReply
                · subst h4; simpa using (NatSet.contains_iff _ _).1 hct
                · by_cases h5 : f = .ctStatus
                  · subst h5; simpa using hstm
                  · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
                    have hne : (as.lookup f).isEmpty = false := by
                      by_cases hmf : ∃ p ∈ as.fields, p.1 = f
                      · obtain ⟨p, hp, rfl⟩ := hmf
                        have := List.all_eq_true.1 hfv p hp
                        simpa using this
                      · rw [lookup_init_of_not_mem as f hmf]; exact fieldInitSet_nonempty f
                    cases hc : (as.lookup f).choose with
                    | none => rw [(NatSet.choose_none_iff _).1 hc] at hne; cases hne
                    | some v => simpa [hc] using NatSet.choose_mem _ v hc
        exact ⟨⟨hmem, by simpa using hstk⟩, rfl, fun b hb => lookup_le_bound as b hb _ (hmem b.1),
          hown1, hown2⟩

theorem chooseWithCtReply_none {as : AttrSym} {ctVal : Nat}
    (h : as.chooseWithCtReply ctVal = none) (a : Field → Nat)
    (hmem : as.mem a) (hct : a .ctReply = ctVal)
    (h1 : a .uid = 4294967296 ↔ a .gid = 4294967296)
    (h2 : a .uid ≠ 4294967296 → a .socket = 1) : False := by
  unfold chooseWithCtReply at h
  have hfv : as.fieldsValid = true := by
    unfold fieldsValid
    rw [List.all_eq_true]
    intro p _
    cases he : (as.lookup p.1).isEmpty with
    | false => rfl
    | true => exact absurd (hmem.1 p.1) ((NatSet.isEmpty_iff _).1 he (a p.1))
  have hctc : (as.lookup .ctReply).contains ctVal = true :=
    (NatSet.contains_iff _ _).2 (hct ▸ hmem.1 .ctReply)
  simp only [hfv, hctc, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
  cases ho : as.chooseOwner with
  | none => exact chooseOwner_none ho a hmem.1 h1 h2
  | some t =>
    cases hst : chooseStatus (as.lookup .ctStatus) as.nat with
    | none => exact chooseStatus_none hst (a .ctStatus) (hmem.1 .ctStatus) hmem.2
    | some _ => obtain ⟨_, _, _⟩ := t; simp [ho, hst] at h

end AttrSym

/-! ## 5. Stateful symbolic branch and condition/rule/chain execution -/

/-- A symbolic branch over the full stateful packet + kernel environment space. -/
structure SymBranch where
  pkts   : PacketSet
  marks  : MarkSym
  tokens : TokenSym
  recent : RecentSym
  attrs  : AttrSym
  sets   : SetSym := SetSym.init

namespace SymBranch

def univ : SymBranch where
  pkts   := SymSet.univ
  marks  := MarkSym.init
  tokens := TokenSym.init
  recent := RecentSym.init
  attrs  := AttrSym.init
  sets   := SetSym.init

def mem (km : RecentKeyMap) (b : SymBranch) (p : Packet) : Prop :=
  ∃ hp : p.headerValid,
    SymSet.mem b.pkts (StatelessPacket.ofPacket p hp) ∧
    b.marks.mem p.mark p.connmark ∧
    b.tokens.mem p.tokens ∧
    b.recent.mem km p ∧
    b.attrs.mem p.attr ∧ b.sets.mem km p

/-- The concrete `State` at this point in the traversal for initial packet `p`. -/
def evalState (km : RecentKeyMap) (b : SymBranch) (p : Packet) : State where
  mark     := b.marks.evalMark p.mark p.connmark
  connmark := b.marks.evalConn p.mark p.connmark
  tokens   := b.tokens.evalTokens p.tokens
  recent   := b.recent.evalRecent km p
  version  := fun _ => 0
  sets     := b.sets.evalSets km p

theorem evalState_univ (km : RecentKeyMap) (p : Packet) (hv : p.valid) :
    univ.evalState km p = p.initial := by
  unfold evalState univ Packet.initial
  simp only [MarkSym.evalMark_init p.mark p.connmark hv.2.1.1.1,
             MarkSym.evalConn_init p.mark p.connmark hv.2.1.1.2,
             TokenSym.evalTokens_init, RecentSym.evalRecent_init, SetSym.evalSets_init]

theorem mem_univ (km : RecentKeyMap) (p : Packet) (hv : p.valid) :
    univ.mem km p := by
  refine ⟨hv.1, SymSet.mem_univ _, ⟨hv.2.1.1.1, hv.2.1.1.2, fun _ => rfl⟩,
          fun _ => NatSet.mem_univ _, ?_,
          ⟨fun f => AttrSym.mem_fieldInitSet_of_bounds hv.2.1.2.1 f, by
            show natOf _ ∈ [0, 1, 2, 3]
            have : natOf (p.attr .ctStatus) < 4 := Nat.mod_lt _ (by decide)
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            omega⟩, SetSym.mem_init km p⟩
  intro l
  simp only [RecentSym.lookup, RecentSym.init, List.lookup, Option.getD_none,
             RecentListSym.mem, RecentListSym.init]
  refine ⟨hv.2.2 l _, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
  cases (p.recent l _).sameTtl <;> rfl

/-- Intersect the initial packet+environment constraints of two branches. -/
def interInit (b1 b2 : SymBranch) : SymBranch where
  pkts   := SymSet.inter b1.pkts b2.pkts
  marks  := (MarkSym.interInit b1.marks b2.marks).compact
  tokens := TokenSym.interInit b1.tokens b2.tokens
  recent := RecentSym.interInit b1.recent b2.recent
  attrs  := AttrSym.interInit b1.attrs b2.attrs
  sets   := SetSym.interInit b1.sets b2.sets

theorem mem_interInit (km : RecentKeyMap) (b1 b2 : SymBranch) (p : Packet) (hv : p.valid) :
    (interInit b1 b2).mem km p ↔ b1.mem km p ∧ b2.mem km p := by
  unfold mem interInit
  simp only [MarkSym.compact_eq]
  constructor
  · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
    obtain ⟨hp1, hp2⟩ := (SymSet.mem_inter _ _ _).1 hpkt
    obtain ⟨hm1, hm2⟩ := (MarkSym.mem_interInit _ _ _ _).1 hmk
    obtain ⟨ht1, ht2⟩ := (TokenSym.mem_interInit _ _ _).1 htk
    obtain ⟨hr1, hr2⟩ := (RecentSym.mem_interInit km _ _ p hv.2.2).1 hrc
    obtain ⟨ha1, ha2⟩ := (AttrSym.mem_interInit _ _ _ hv.2.1.2.1).1 hat
    obtain ⟨hs1, hs2⟩ := (SetSym.mem_interInit km _ _ p).1 hst
    exact ⟨⟨hp, hp1, hm1, ht1, hr1, ha1, hs1⟩, ⟨hp, hp2, hm2, ht2, hr2, ha2, hs2⟩⟩
  · rintro ⟨⟨hp, hp1, hm1, ht1, hr1, ha1, hs1⟩, ⟨_, hp2, hm2, ht2, hr2, ha2, hs2⟩⟩
    exact ⟨hp,
      (SymSet.mem_inter _ _ _).2 ⟨hp1, hp2⟩,
      (MarkSym.mem_interInit _ _ _ _).2 ⟨hm1, hm2⟩,
      (TokenSym.mem_interInit _ _ _).2 ⟨ht1, ht2⟩,
      (RecentSym.mem_interInit km _ _ p hv.2.2).2 ⟨hr1, hr2⟩,
      (AttrSym.mem_interInit _ _ _ hv.2.1.2.1).2 ⟨ha1, ha2⟩,
      (SetSym.mem_interInit km _ _ p).2 ⟨hs1, hs2⟩⟩

/-- Packet set of non-`new` connections (needed when `ctReply = 1`). -/
def nonNewPkts : PacketSet :=
  PacketSet.box (connState := EnumSet.ofList [.established, .related, .invalid, .untracked])

/-- Packet set of tracked connections (`new`, `established`, `related`). -/
def trackedPkts : PacketSet :=
  PacketSet.box (connState := EnumSet.ofList [.new, .established, .related])

/-- Packet set of untracked connections (`invalid`, `untracked`). -/
def untrackedPkts : PacketSet :=
  PacketSet.box (connState := EnumSet.ofList [.invalid, .untracked])

theorem mem_nonNewPkts (sp : StatelessPacket) :
    SymSet.mem nonNewPkts sp ↔ sp.connState ≠ .new := by
  unfold nonNewPkts
  rw [PacketSet.mem_box]
  simp only [BoundedSet.mem_univ, FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ, EnumSet.mem_univ, EnumSet.mem_ofList,
             true_and, and_true]
  cases sp.connState <;> decide

theorem mem_trackedPkts (sp : StatelessPacket) :
    SymSet.mem trackedPkts sp ↔ sp.toPacket.tracked = true := by
  unfold trackedPkts
  rw [PacketSet.mem_box]
  simp only [BoundedSet.mem_univ, FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ, EnumSet.mem_univ, EnumSet.mem_ofList,
             true_and, and_true, Packet.tracked, StatelessPacket.toPacket]
  rcases sp with ⟨_, _, _, _, _, _, _, cs, _, _, _, _, _⟩
  cases cs <;> simp

theorem mem_untrackedPkts (sp : StatelessPacket) :
    SymSet.mem untrackedPkts sp ↔ sp.toPacket.tracked = false := by
  unfold untrackedPkts
  rw [PacketSet.mem_box]
  simp only [BoundedSet.mem_univ, FinCofin.mem_univ, BoundedPrefixSet.mem_univ', LitSet.mem_univ, EnumSet.mem_univ, EnumSet.mem_ofList,
             true_and, and_true, Packet.tracked, StatelessPacket.toPacket]
  rcases sp with ⟨_, _, _, _, _, _, _, cs, _, _, _, _, _⟩
  cases cs <;> simp

/-- Extract a concrete, provably `Packet.valid` witness from `b`, respecting `ctReply` coupling
    (`connState = .new → attr .ctReply = 0`) and `owner` coupling. -/
def choose (b : SymBranch) : Option Packet :=
  match b.marks.choose, b.tokens.choose, b.recent.choose, b.sets.choose with
  | some (m0, c0), some toks, some rec, some sts =>
    match SymSet.choose b.pkts, b.attrs.chooseWithCtReply 0 with
    | some sp, some attr =>
      some { sp.toPacket with mark := m0, connmark := c0, tokens := toks, recent := rec, attr := attr, sets := sts, setPorts := b.sets.choosePorts }
    | _, _ =>
      match SymSet.choose (SymSet.inter b.pkts nonNewPkts), b.attrs.chooseWithCtReply 1 with
      | some sp, some attr =>
        some { sp.toPacket with mark := m0, connmark := c0, tokens := toks, recent := rec, attr := attr, sets := sts, setPorts := b.sets.choosePorts }
      | _, _ => none
  | _, _, _, _ => none

def isEmpty (b : SymBranch) : Bool := SymSet.isEmpty b.pkts || b.choose.isNone

theorem choose_mem (km : RecentKeyMap) (b : SymBranch) (p : Packet) (h : b.choose = some p) :
    p.valid ∧ b.mem km p := by
  unfold choose at h
  cases hm : b.marks.choose with
  | none => simp [hm] at h
  | some mc =>
    obtain ⟨m0, c0⟩ := mc
    cases ht : b.tokens.choose with
    | none => simp [hm, ht] at h
    | some toks =>
      cases hr : b.recent.choose with
      | none => simp [hm, ht, hr] at h
      | some rec =>
      cases hs : b.sets.choose with
      | none => simp [hm, ht, hr, hs] at h
      | some sts =>
        simp only [hm, ht, hr, hs] at h
        have hmk := MarkSym.choose_mem _ _ _ hm
        have htk := TokenSym.choose_mem _ _ ht
        obtain ⟨hrecValid, hrecMem⟩ := RecentSym.choose_valid _ _ hr
        cases hp0 : SymSet.choose b.pkts with
        | some sp =>
          cases ha0 : b.attrs.chooseWithCtReply 0 with
          | some attr =>
            simp only [hp0, ha0, Option.some.injEq] at h
            subst h
            obtain ⟨hatMem, hatCt, hatBds, hatO1, hatO2⟩ := AttrSym.chooseWithCtReply_some ha0
            have hsp := SymSet.choose_mem _ _ hp0
            have hhv : ({ sp.toPacket with mark := m0, connmark := c0, tokens := toks, recent := rec, attr := attr, sets := sts, setPorts := b.sets.choosePorts } : Packet).headerValid := sp.toPacket_headerValid
            have hvalid : ({ sp.toPacket with mark := m0, connmark := c0, tokens := toks, recent := rec, attr := attr, sets := sts, setPorts := b.sets.choosePorts } : Packet).valid :=
              ⟨hhv, ⟨⟨hmk.1, hmk.2.1⟩, hatBds, hatO1, hatO2, fun _ => hatCt⟩, hrecValid⟩
            refine ⟨hvalid, hhv, ?_, hmk, htk, fun l => hrecMem l _, hatMem,
              SetSym.choose_mem km _ _ hs _ rfl rfl⟩
            have hof : StatelessPacket.ofPacket
                { sp.toPacket with mark := m0, connmark := c0, tokens := toks, recent := rec, attr := attr, sets := sts, setPorts := b.sets.choosePorts } hhv = sp := by cases sp; rfl
            rwa [hof]
          | none =>
            simp only [hp0, ha0] at h
            cases hp1 : SymSet.choose (SymSet.inter b.pkts nonNewPkts) with
            | none => simp [hp1] at h
            | some sp1 =>
              cases ha1 : b.attrs.chooseWithCtReply 1 with
              | none => simp [hp1, ha1] at h
              | some attr =>
                simp only [hp1, ha1, Option.some.injEq] at h
                subst h
                obtain ⟨hatMem, _, hatBds, hatO1, hatO2⟩ := AttrSym.chooseWithCtReply_some ha1
                obtain ⟨hsp1, hnn⟩ := (SymSet.mem_inter _ _ _).1 (SymSet.choose_mem _ _ hp1)
                have hneNew : sp1.connState ≠ .new := (mem_nonNewPkts sp1).1 hnn
                have hhv : ({ sp1.toPacket with mark := m0, connmark := c0, tokens := toks, recent := rec, attr := attr, sets := sts, setPorts := b.sets.choosePorts } : Packet).headerValid := sp1.toPacket_headerValid
                have hvalid : ({ sp1.toPacket with mark := m0, connmark := c0, tokens := toks, recent := rec, attr := attr, sets := sts, setPorts := b.sets.choosePorts } : Packet).valid :=
                  ⟨hhv, ⟨⟨hmk.1, hmk.2.1⟩, hatBds, hatO1, hatO2, fun hnew => absurd hnew hneNew⟩, hrecValid⟩
                refine ⟨hvalid, hhv, ?_, hmk, htk, fun l => hrecMem l _, hatMem,
                  SetSym.choose_mem km _ _ hs _ rfl rfl⟩
                have hof : StatelessPacket.ofPacket
                    { sp1.toPacket with mark := m0, connmark := c0, tokens := toks, recent := rec, attr := attr, sets := sts, setPorts := b.sets.choosePorts } hhv = sp1 := by cases sp1; rfl
                rwa [hof]
        | none =>
          simp only [hp0] at h
          cases hp1 : SymSet.choose (SymSet.inter b.pkts nonNewPkts) with
          | none => simp [hp1] at h
          | some sp1 =>
            have hsp1 := ((SymSet.mem_inter _ _ _).1 (SymSet.choose_mem _ _ hp1)).1
            exact absurd hsp1 ((SymSet.isEmpty_iff _).1 ((SymSet.choose_none_iff _).1 hp0) sp1)

theorem choose_none_iff (km : RecentKeyMap) (b : SymBranch) :
    b.choose = none ↔ ∀ p : Packet, p.valid → ¬ b.mem km p := by
  constructor
  · intro hnone p hv ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
    unfold choose at hnone
    cases hm : b.marks.choose with
    | none => exact (MarkSym.isEmpty_iff _).1 ((MarkSym.choose_none_iff _).1 hm) _ _ hmk
    | some mc =>
      cases ht : b.tokens.choose with
      | none => exact (TokenSym.isEmpty_iff _).1 ((TokenSym.choose_none_iff _).1 ht) _ htk
      | some toks =>
        cases hr : b.recent.choose with
        | none => exact RecentSym.isEmpty_of_none _ hr km p hrc
        | some rec =>
        cases hs : b.sets.choose with
        | none => exact SetSym.isEmpty_of_none _ hs km p hst
        | some sts =>
          simp only [hm, ht, hr, hs] at hnone
          have hctLe : p.attr .ctReply ≤ 1 := hv.2.1.2.1 (.ctReply, 1) (by decide)
          cases hp0 : SymSet.choose b.pkts with
          | none => exact (SymSet.isEmpty_iff _).1 ((SymSet.choose_none_iff _).1 hp0) _ hpkt
          | some _ =>
            cases ha0 : b.attrs.chooseWithCtReply 0 with
            | some _ => simp [hp0, ha0] at hnone
            | none =>
              simp only [hp0, ha0] at hnone
              by_cases hct0 : p.attr .ctReply = 0
              · exact AttrSym.chooseWithCtReply_none ha0 p.attr hat hct0 hv.2.1.2.2.1 hv.2.1.2.2.2.1
              · have hct1 : p.attr .ctReply = 1 := by omega
                have hneNew : p.connState ≠ .new := fun hnew => hct0 (hv.2.1.2.2.2.2 hnew)
                have hnn : SymSet.mem nonNewPkts (StatelessPacket.ofPacket p hp) :=
                  (mem_nonNewPkts _).2 hneNew
                cases hp1 : SymSet.choose (SymSet.inter b.pkts nonNewPkts) with
                | none =>
                  exact (SymSet.isEmpty_iff _).1 ((SymSet.choose_none_iff _).1 hp1) _
                    ((SymSet.mem_inter _ _ _).2 ⟨hpkt, hnn⟩)
                | some _ =>
                  cases ha1 : b.attrs.chooseWithCtReply 1 with
                  | some _ => simp [hp1, ha1] at hnone
                  | none =>
                    exact AttrSym.chooseWithCtReply_none ha1 p.attr hat hct1 hv.2.1.2.2.1 hv.2.1.2.2.2.1
  · intro hno
    cases h : b.choose with
    | none => rfl
    | some p =>
      obtain ⟨hv, hm⟩ := choose_mem km b p h
      exact absurd hm (hno p hv)

end SymBranch

/-! ### Supported stateful fragment -/

/-- Build a `NatSet` over `0..bound` for bitwise attribute predicates on small bounded fields. -/
def natSetOfPredBounded (bound : Nat) (pred : Nat → Bool) : NatSet :=
  NatSet.ofRanges (((List.range (bound + 1)).filter pred).map fun v => (v, v))

theorem mem_natSetOfPredBounded (bound : Nat) (pred : Nat → Bool) (n : Nat) (hn : n ≤ bound) :
    (natSetOfPredBounded bound pred).mem n ↔ pred n = true := by
  unfold natSetOfPredBounded
  rw [NatSet.mem_ofRanges]
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨_, ⟨v, ⟨_, hpred⟩, rfl⟩, h1, h2⟩
    have : n = v := by omega
    rw [this]; exact hpred
  · intro hpred
    exact ⟨(n, n), ⟨n, ⟨by omega, hpred⟩, rfl⟩, Nat.le_refl n, Nat.le_refl n⟩

/-- Whether a `Match` is supported by the stateful symbolic evaluator under `km`. -/
def isStatefulMatch (km : RecentKeyMap) : Match → Bool
  | .mark _ _ => true
  | .connmark _ _ => true
  | .limit _ => true
  | .recent _ l dst mask _ _ _ => decide (km.keyOf l = (dst, mask))
  | .inSet n dims => decide (km.setDims n = dims)
  | .attrIn _ _ => true
  | .attrBits f _ _ => match fieldBound f with | some bd => decide (bd ≤ 255) | none => false
  | .attrAnyBit f _ => match fieldBound f with | some bd => decide (bd ≤ 255) | none => false
  | .statesOrStatus _ bits => [0, 16, 32, 48].contains bits
  | m => isStatelessMatch m

def isStatefulCond (km : RecentKeyMap) (c : Cond) : Bool := isStatefulMatch km c.test

/-- The values of `natOf` for which a status has one of the bits (16 for SNAT, 32 for DNAT). -/
def natHolds (bits : Nat) : List Nat := [0, 1, 2, 3].filter fun k => !decide (k * 16 &&& bits = 0)

/-- The values of `natOf` for which a status has none of the bits. -/
def natFails (bits : Nat) : List Nat := [0, 1, 2, 3].filter fun k => decide (k * 16 &&& bits = 0)

private theorem and_low_bits : ∀ bits ∈ [0, 16, 32, 48], ∀ y < 64,
    (y &&& bits = 0 ↔ (y / 16 * 16) &&& bits = 0) := by decide

theorem and_bits_iff (bits x : Nat) (hb : [0, 16, 32, 48].contains bits = true) :
    x &&& bits = 0 ↔ natOf x * 16 &&& bits = 0 := by
  have hbm : bits ∈ [0, 16, 32, 48] := List.contains_iff_mem.1 hb
  have hlt : bits < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm; omega
  have hmod : x &&& bits = (x % 64) &&& bits := by
    have h1 : (x &&& bits) % 2 ^ 6 = (x % 2 ^ 6) &&& (bits % 2 ^ 6) := Nat.and_mod_two_pow
    have h2 : x &&& bits < 64 := Nat.lt_of_le_of_lt Nat.and_le_right hlt
    rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (show bits < 2 ^ 6 from hlt)] at h1
    exact h1
  have hn : natOf x * 16 = x % 64 / 16 * 16 := by unfold natOf; omega
  rw [hmod, hn]
  exact and_low_bits bits hbm (x % 64) (Nat.mod_lt _ (by decide))

/-- A status has one of the SNAT and DNAT bits of `bits` exactly when its `natOf` is in
    `natHolds bits`. -/
theorem natHolds_iff (bits x : Nat) (hb : [0, 16, 32, 48].contains bits = true) :
    (!decide (x &&& bits = 0)) = true ↔ natOf x ∈ natHolds bits := by
  have h4 : natOf x < 4 := Nat.mod_lt _ (by decide)
  have hk := and_bits_iff bits x hb
  unfold natHolds
  simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true',
    decide_eq_false_iff_not]
  rw [hk]
  exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

theorem natFails_iff (bits x : Nat) (hb : [0, 16, 32, 48].contains bits = true) :
    (!decide (x &&& bits = 0)) = false ↔ natOf x ∈ natFails bits := by
  have h4 : natOf x < 4 := Nat.mod_lt _ (by decide)
  have hk := and_bits_iff bits x hb
  unfold natFails
  simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_false',
    decide_eq_true_eq]
  rw [hk]
  exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

def isStatefulTarget (km : RecentKeyMap) : Target → Bool
  | .update (.setMember n dims _) => decide (km.setDims n = dims)
  | .update u => MarkSym.isSupportedUpdate u
  | _ => true

def isStatefulRule (km : RecentKeyMap) (r : Rule) : Bool :=
  r.conds.all (isStatefulCond km) && isStatefulTarget km r.target

def isStatefulRules (km : RecentKeyMap) (rs : List Rule) : Bool :=
  rs.all (isStatefulRule km)

def isStatefulChains (km : RecentKeyMap) (cs : Chains) : Bool :=
  cs.all fun c => isStatefulRules km c.2

/-! ### Symbolic execution of conditions, updates, and rules -/


def filterNonEmpty (bs : List SymBranch) : List SymBranch :=
  bs.filter fun b => !b.isEmpty

theorem mem_filterNonEmpty (km : RecentKeyMap) (bs : List SymBranch) (p : Packet) (hv : p.valid) :
    (∃ b ∈ filterNonEmpty bs, b.mem km p) ↔ ∃ b ∈ bs, b.mem km p := by
  unfold filterNonEmpty
  simp only [List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨b, ⟨hb, _⟩, hmem⟩; exact ⟨b, hb, hmem⟩
  · rintro ⟨b, hb, hmem⟩
    refine ⟨b, ⟨hb, ?_⟩, hmem⟩
    cases he : b.isEmpty with
    | false => rfl
    | true =>
      unfold SymBranch.isEmpty at he
      cases hpe : SymSet.isEmpty b.pkts with
      | true => exact absurd hmem.2.1 ((SymSet.isEmpty_iff _).1 hpe _)
      | false =>
        have hnone : b.choose = none := by
          cases hc : b.choose with
          | none => rfl
          | some _ => simp [hpe, hc] at he
        exact absurd hmem ((SymBranch.choose_none_iff km b).1 hnone p hv)

/-- Unfiltered split of a branch `b` on a single `Cond`. -/
def evalCondSymRaw (c : Cond) (b : SymBranch) : List SymBranch × List SymBranch :=
  match c.test with
  | .mark mask value =>
    let eqB := [{ b with marks := b.marks.constrainEq false mask value }]
    let neB := (b.marks.constrainNe false mask value).map fun ms => { b with marks := ms }
    if c.negated then (neB, eqB) else (eqB, neB)
  | .connmark mask value =>
    let eqB := [{ b with marks := b.marks.constrainEq true mask value }]
    let neB := (b.marks.constrainNe true mask value).map fun ms => { b with marks := ms }
    if c.negated then (neB, eqB) else (eqB, neB)
  | .limit bucket =>
    let tB := [{ b with tokens := b.tokens.stepLimit bucket true }]
    let fB := [{ b with tokens := b.tokens.stepLimit bucket false }]
    if c.negated then (fB, tB) else (tB, fB)
  | .recent op l _ _ window count ttl =>
    let r := b.recent.lookup l
    match op with
    | .set =>
      let b' := { b with recent := b.recent.setList l r.touch }
      if c.negated then ([], [b']) else ([b'], [])
    | .check =>
      let (ts, fs) := r.splitCheck window count ttl
      let tB := ts.map fun r' => { b with recent := b.recent.setList l r' }
      let fB := fs.map fun r' => { b with recent := b.recent.setList l r' }
      if c.negated then (fB, tB) else (tB, fB)
    | .update =>
      let (ts, fs) := r.splitCheck window count ttl
      let (holdR, notHoldR) := if c.negated then (fs, ts) else (ts, fs)
      let holdB := holdR.flatMap fun r' =>
        let (hasE, noE) := r'.splitCheck none 1 ttl
        (hasE.map fun r'' => { b with recent := b.recent.setList l r''.touch }) ++
        (noE.map fun r'' => { b with recent := b.recent.setList l r'' })
      let notHoldB := notHoldR.map fun r' => { b with recent := b.recent.setList l r' }
      (holdB, notHoldB)
    | .remove =>
      let (ts, fs) := r.splitCheck window count ttl
      let (holdR, notHoldR) := if c.negated then (fs, ts) else (ts, fs)
      let applyRemove (rs : List RecentListSym) : List SymBranch :=
        rs.flatMap fun r' =>
          let (hasE, noE) := r'.splitCheck none 1 ttl
          (hasE.map fun r'' => { b with recent := b.recent.setList l r''.reset }) ++
          (noE.map fun r'' => { b with recent := b.recent.setList l r'' })
      (applyRemove holdR, applyRemove notHoldR)
  | .inSet n _ =>
    let e := b.sets.lookup n
    let tB := [{ b with sets := b.sets.setEntry n (e.require true) }]
    let fB := [{ b with sets := b.sets.setEntry n (e.require false) }]
    if c.negated then (fB, tB) else (tB, fB)
  | .attrIn f rs =>
    let s := NatSet.ofRanges (rs.map fun r => (r.lo, r.hi))
    let tB := [{ b with attrs := b.attrs.restrict f s }]
    let fB := [{ b with attrs := b.attrs.restrict f s.compl }]
    if c.negated then (fB, tB) else (tB, fB)
  | .attrBits f mask value =>
    let s := match fieldBound f with
      | some bd => natSetOfPredBounded bd (fun v => decide (v &&& mask = value))
      | none => NatSet.empty
    let tB := [{ b with attrs := b.attrs.restrict f s }]
    let fB := [{ b with attrs := b.attrs.restrict f s.compl }]
    if c.negated then (fB, tB) else (tB, fB)
  | .attrAnyBit f mask =>
    let s := match fieldBound f with
      | some bd => natSetOfPredBounded bd (fun v => !decide (v &&& mask = 0))
      | none => NatSet.empty
    let tB := [{ b with attrs := b.attrs.restrict f s }]
    let fB := [{ b with attrs := b.attrs.restrict f s.compl }]
    if c.negated then (fB, tB) else (tB, fB)
  | .statesOrStatus ss bits =>
    -- In the state, or tracked with one of the status bits (`natHolds`)
    let g := compileMatch (.states ss)
    let rest := SymSet.diff b.pkts g
    let tB := [{ b with pkts := SymSet.inter b.pkts g },
      { b with pkts := SymSet.inter rest SymBranch.trackedPkts, attrs := b.attrs.restrictNat (natHolds bits) }]
    let fB := [{ b with pkts := SymSet.inter rest SymBranch.untrackedPkts },
      { b with pkts := SymSet.inter rest SymBranch.trackedPkts,
               attrs := b.attrs.restrictNat (natFails bits) }]
    if c.negated then (fB, tB) else (tB, fB)
  | m =>
    let g := compileMatch m
    let tB := [{ b with pkts := SymSet.inter b.pkts g }]
    let fB := [{ b with pkts := SymSet.diff b.pkts g }]
    if c.negated then (fB, tB) else (tB, fB)

/-- Split a branch `b` on a single `Cond`, pruning empty branches. -/
def evalCondSym (c : Cond) (b : SymBranch) : List SymBranch × List SymBranch :=
  let (rawT, rawF) := evalCondSymRaw c b
  (filterNonEmpty rawT, filterNonEmpty rawF)

/-- Apply a symbolic `Update` to a branch `b`, splitting on `tracked` when required. -/
def applyUpdateSym (u : Update) (b : SymBranch) : List SymBranch :=
  match u with
  | .mark _ _ => filterNonEmpty [{ b with marks := b.marks.applyUpdate true u }]
  | .connmark _ _ | .saveMark _ _ | .restoreMark _ _ =>
    filterNonEmpty [
      { b with pkts := SymSet.inter b.pkts SymBranch.trackedPkts,
               marks := b.marks.applyUpdate true u },
      { b with pkts := SymSet.inter b.pkts SymBranch.untrackedPkts,
               marks := b.marks.applyUpdate false u }
    ]
  | .bump _ _ => [b]
  | .setMember n _ add => [{ b with sets := b.sets.setEntry n ((b.sets.lookup n).write add) }]

/-- Evaluate a list of conditions on a list of branches, short-circuiting on the first false
    condition (matching `condsHold` and `condsAfter`). -/
def evalCondsSym : List Cond → List SymBranch → List SymBranch × List SymBranch
  | [], bs => (bs, [])
  | c :: rest, bs =>
    let pairs := bs.map (evalCondSym c)
    let ts := pairs.flatMap Prod.fst
    let fs := pairs.flatMap Prod.snd
    let (ts', fs') := evalCondsSym rest ts
    (ts', fs ++ fs')

/-- Like `evalCondsSym`, but when every condition only looks at the packet header the guard is
    compiled once: one matched and one unmatched branch per input branch, instead of one unmatched
    branch per condition. -/
def evalCondsSymFast (cs : List Cond) (bs : List SymBranch) : List SymBranch × List SymBranch :=
  if cs.all isStatelessCond then
    let g := cs.foldl (fun a c => SymSet.inter a (compileCond c)) SymSet.univ
    (filterNonEmpty (bs.map fun b => { b with pkts := SymSet.inter b.pkts g }),
     filterNonEmpty (bs.map fun b => { b with pkts := SymSet.diff b.pkts g }))
  else evalCondsSym cs bs

/-- Stateful symbolic partition: a list of `(SymBranch, Action)` pairs. -/
abbrev StatefulPartition := List (SymBranch × Action)

/-- Intermediate result of symbolically executing stateful rules. -/
structure SymStatefulResult where
  decided     : StatefulPartition
  fallthrough : List SymBranch

/-! ### Header-only segments, delegated to the stateless evaluator

A run of consecutive rules that only read the packet header (and only jump into chains that do
the same) changes no state. Such a segment is evaluated once per distinct packet set with
`FirewallSym.symEvalRules`, and the result is copied onto every branch that has this packet set. -/

section PacketSetEq

private abbrev PC1 := CubeSet (BoundedSet 256) (BoundedSet 256)
private abbrev PC2 := CubeSet (EnumSet (Fin 64)) PC1
private abbrev PC3 := CubeSet (EnumSet ConnState) PC2
private abbrev PC4 := CubeSet (BoundedSet 65536) PC3
private abbrev PC5 := CubeSet (BoundedSet 256) PC4
private abbrev PC6 := CubeSet (BoundedSet 4294967296) PC5

-- Instance search does not reach all the nested levels in one go, so it is done level by level.
private instance : DecidableEq PC3 := inferInstance
private instance : DecidableEq PC4 := inferInstance
private instance : DecidableEq PC5 := inferInstance
private instance : DecidableEq PC6 := inferInstance
private instance : DecidableEq DstCube := inferInstance
private instance : DecidableEq (CubeSet (FinCofin (Option Nat)) LitSet) := inferInstance
private instance : DecidableEq (CubeSet (BoundedSet 65536) (CubeSet (FinCofin (Option Nat)) LitSet)) :=
  inferInstance
private instance : DecidableEq SrcCube := inferInstance
private instance : DecidableEq PacketCube := inferInstance

/-- Syntactic equality of packet sets (same cubes in the same order). -/
instance instDecidableEqPacketSet : DecidableEq PacketSet := fun a b =>
  decidable_of_iff (a.tuples = b.tuples) (by cases a; cases b; simp)

end PacketSetEq

/-- A rule that may be part of a header-only segment: it reads only the header, it changes no
    state, it has no `goto`, and it only jumps into a chain that `okCall` accepts. -/
def isSegRule (okCall : ChainName → Bool) (r : Rule) : Bool :=
  isStatelessRule r &&
    match r.target with
    | .jump c => okCall c
    | .goto _ => false
    | _ => true

/-- A rule that accepts every packet. Put after a segment, it tells the packets that reach the
    end of the segment from those that left the chain (`return`) on the way. -/
def segSentinel : Rule := { conds := [], target := .accept }

/-- The same rule with `return` replaced by a verdict: what falls through a segment changed this
    way has reached the end of the segment. -/
def retToAccept (r : Rule) : Rule :=
  match r.target with
  | .return => { r with target := .accept }
  | _ => r

/-- Add `b` to the group that has its packet set, or start a new group. -/
def insertByPkts (b : SymBranch) :
    List (PacketSet × List SymBranch) → List (PacketSet × List SymBranch)
  | [] => [(b.pkts, [b])]
  | g :: gs => if g.1 = b.pkts then (g.1, b :: g.2) :: gs else g :: insertByPkts b gs

/-- Group branches by (syntactically) equal packet set. -/
def groupByPkts (bs : List SymBranch) : List (PacketSet × List SymBranch) :=
  bs.foldr insertByPkts []

/-! ### Merging branches that differ only by their packet set -/

/-- Pointwise equality of two bit-table families. -/
def tableEq (f g : Fin 32 → BitTable) : Bool :=
  (List.finRange 32).all fun i =>
    f i false false == g i false false && f i false true == g i false true &&
    f i true false == g i true false && f i true true == g i true true

theorem tableEq_eq {f g : Fin 32 → BitTable} (h : tableEq f g = true) : f = g := by
  funext i a b
  have hi := List.all_eq_true.1 h i (List.mem_finRange i)
  simp only [Bool.and_eq_true, beq_iff_eq] at hi
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hi
  cases a <;> cases b <;> assumption

/-- Whether two branches have the same constraints and state apart from the packet set. The
    cheap comparisons come first. -/
def SymBranch.sameEnv (a b : SymBranch) : Bool :=
  decide (a.tokens = b.tokens) && decide (a.recent = b.recent) && decide (a.attrs = b.attrs) &&
  decide (a.sets = b.sets) && tableEq a.marks.allowed b.marks.allowed && tableEq a.marks.curMark b.marks.curMark &&
  tableEq a.marks.curConn b.marks.curConn

theorem SymBranch.sameEnv_eq {a b : SymBranch} (h : a.sameEnv b = true) :
    b = { a with pkts := b.pkts } := by
  simp only [SymBranch.sameEnv, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ht, hr⟩, ha⟩, hs⟩, h1⟩, h2⟩, h3⟩ := h
  have hm : a.marks = b.marks := by
    cases hma : a.marks; cases hmb : b.marks
    rw [hma, hmb] at h1 h2 h3
    have e1 := tableEq_eq h1
    have e2 := tableEq_eq h2
    have e3 := tableEq_eq h3
    dsimp only at e1 e2 e3
    rw [e1, e2, e3]
  cases b
  simp_all

/-- Add `b` to the branch that has its constraints and state (union of the packet sets), or keep
    it as a new branch. -/
def insertByEnv (b : SymBranch) : List SymBranch → List SymBranch
  | [] => [b]
  | g :: gs =>
    if g.sameEnv b then { g with pkts := SymSet.union g.pkts b.pkts } :: gs
    else g :: insertByEnv b gs

/-- Merge the branches that differ only by their packet set. -/
def mergeSameEnv (bs : List SymBranch) : List SymBranch :=
  bs.foldr insertByEnv []

/-- The three outcomes of a header-only segment: a verdict, leaving the chain without a verdict,
    or reaching the end of the segment. -/
structure SegLift where
  decided : StatefulPartition
  exits   : List SymBranch
  cont    : List SymBranch

/-- Whether the rule leaves the chain without a verdict. -/
def isRetRule (r : Rule) : Bool :=
  match r.target with
  | .return => true
  | _ => false

/-- The three stateless evaluations of a header-only segment on `dom`: the segment (verdicts), the
    segment followed by `segSentinel` (what falls through has left the chain), and the segment with
    `retToAccept` (what falls through has reached its end). Without a `return` rule, no packet
    leaves the chain on the way, and one evaluation gives the three answers. -/
def segRuns (scall : ChainName → PacketSet → SymResult) (seg : List Rule) (dom : PacketSet) :
    SymResult × SymResult × SymResult :=
  let ra := symEvalRules scall seg dom
  if seg.any isRetRule then
    (ra, symEvalRules scall (seg ++ [segSentinel]) dom, symEvalRules scall (seg.map retToAccept) dom)
  else (ra, { decided := [], fallthrough := SymSet.empty }, ra)

/-- Run the stateless evaluators (`run`, see `segRuns`) once per distinct packet set of `bs`, and
    copy each piece of the result onto the branches that have this packet set. -/
def liftSeg (run : PacketSet → SymResult × SymResult × SymResult) (bs : List SymBranch) :
    SegLift :=
  let rs := (groupByPkts bs).map fun g =>
    let t := run g.1
    (t.1.decided, t.2.1.fallthrough, t.2.2.fallthrough, g.2)
  { decided := rs.flatMap fun x =>
      x.1.flatMap fun piece => x.2.2.2.map fun b => ({ b with pkts := piece.1 }, piece.2)
    exits := rs.flatMap fun x =>
      if SymSet.isEmpty x.2.1 then [] else x.2.2.2.map fun b => { b with pkts := x.2.1 }
    cont := rs.flatMap fun x =>
      if SymSet.isEmpty x.2.2.1 then [] else x.2.2.2.map fun b => { b with pkts := x.2.2.1 } }

def symEvalStatefulRules (okCall : ChainName → Bool) (scall : ChainName → PacketSet → SymResult)
    (call : ChainName → List SymBranch → SymStatefulResult)
    (rules : List Rule) (branches : List SymBranch) : SymStatefulResult :=
  if branches.isEmpty then { decided := [], fallthrough := [] }
  else
    match rules with
    | [] => { decided := [], fallthrough := branches }
    | r :: rest =>
      let branches := mergeSameEnv branches
      if isSegRule okCall r then
        let seg := r :: rest.takeWhile (isSegRule okCall)
        let lifted := liftSeg (segRuns scall seg) branches
        let res := symEvalStatefulRules okCall scall call (rest.dropWhile (isSegRule okCall))
          lifted.cont
        { decided := lifted.decided ++ res.decided
          fallthrough := lifted.exits ++ res.fallthrough }
      else
      let (matched, unmatched) := evalCondsSymFast r.conds branches
      match r.target with
      | .accept =>
        let res := symEvalStatefulRules okCall scall call rest unmatched
        { decided := matched.map (fun b => (b, .accept)) ++ res.decided
          fallthrough := res.fallthrough }
      | .drop =>
        let res := symEvalStatefulRules okCall scall call rest unmatched
        { decided := matched.map (fun b => (b, .drop)) ++ res.decided
          fallthrough := res.fallthrough }
      | .reject =>
        let res := symEvalStatefulRules okCall scall call rest unmatched
        { decided := matched.map (fun b => (b, .reject)) ++ res.decided
          fallthrough := res.fallthrough }
      | .continue =>
        symEvalStatefulRules okCall scall call rest (matched ++ unmatched)
      | .update u =>
        let updated := matched.flatMap (applyUpdateSym u)
        symEvalStatefulRules okCall scall call rest (updated ++ unmatched)
      | .return =>
        let res := symEvalStatefulRules okCall scall call rest unmatched
        { decided := res.decided
          fallthrough := matched ++ res.fallthrough }
      | .jump name =>
        let sub := call name matched
        let res := symEvalStatefulRules okCall scall call rest (sub.fallthrough ++ unmatched)
        { decided := sub.decided ++ res.decided
          fallthrough := res.fallthrough }
      | .goto name =>
        let sub := call name matched
        let res := symEvalStatefulRules okCall scall call rest unmatched
        { decided := sub.decided ++ res.decided
          fallthrough := sub.fallthrough ++ res.fallthrough }
termination_by rules.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Nat.lt_succ_of_le (List.dropWhile_sublist _).length_le
    | omega

/-! ### Pure chains: header-only chains that only call header-only chains -/

/-- Whether a jump or goto target is in `S` (any other target passes). -/
def targetIn (S : List ChainName) : Target → Bool
  | .jump c => S.contains c
  | .goto c => S.contains c
  | _ => true

/-- A rule of a pure chain: stateless, and it only calls chains of `S`. -/
def isPureRule (S : List ChainName) (r : Rule) : Bool :=
  isStatelessRule r && targetIn S r.target

/-- The chains of `chains` whose name is in `S`. -/
def pureSub (chains : Chains) (S : List ChainName) : Chains :=
  chains.filter fun c => S.contains c.1

/-- `S` is closed: every chain named in `S` is stateless and only calls chains of `S`. -/
def pureClosed (chains : Chains) (S : List ChainName) : Bool :=
  (pureSub chains S).all fun c => c.2.all (isPureRule S)

/-- Drop from `S` the chains that are not pure relative to `S`, until nothing changes. -/
def pureIter (chains : Chains) : Nat → List ChainName → List ChainName
  | 0, S => S
  | n + 1, S =>
    let S' := S.filter fun name => (chains.rules name).all (isPureRule S)
    if S'.length == S.length then S else pureIter chains n S'

/-- A closed set of pure chain names (checked, so it is closed by construction). -/
def pureNames (chains : Chains) : List ChainName :=
  let S := pureIter chains chains.length (chains.map (·.1))
  if pureClosed chains S then S else []

def symEvalStatefulCalled (chains : Chains) (S : List ChainName) :
    Nat → ChainName → List SymBranch → SymStatefulResult
  | 0, _, branches => { decided := [], fallthrough := branches }
  | depth + 1, name, branches =>
    if branches.isEmpty then { decided := [], fallthrough := [] }
    else symEvalStatefulRules S.contains (symEvalCalled (pureSub chains S) depth)
      (symEvalStatefulCalled chains S depth) (chains.rules name) branches

def symEvalStatefulChain (rules : List Rule) (policy : Action)
    (chains : Chains := []) (depth : Nat := 0) : StatefulPartition :=
  let S := pureNames chains
  let res := symEvalStatefulRules S.contains (symEvalCalled (pureSub chains S) depth)
    (symEvalStatefulCalled chains S depth) rules [SymBranch.univ]
  res.decided ++ res.fallthrough.map fun b => (b, policy)

def symEvalStatefulRuleset (chains : Chains) (depth : Nat) (main : ChainName)
    (policy : Action) : StatefulPartition :=
  symEvalStatefulChain (chains.rules main) policy chains depth

/-! ### Soundness & coverage proofs for stateful symbolic execution -/

private theorem state_eq_of_fields {s1 s2 : State}
    (h1 : s1.mark = s2.mark) (h2 : s1.connmark = s2.connmark)
    (h3 : s1.tokens = s2.tokens) (h4 : s1.recent = s2.recent)
    (h5 : s1.version = s2.version) (h6 : s1.sets = s2.sets := by rfl) : s1 = s2 := by
  cases s1; cases s2; simp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; rfl

private theorem evalRecent_setList_same (km : RecentKeyMap) (rs : RecentSym) (l : Nat)
    (r' : RecentListSym) (p : Packet) (dst : Bool) (mask : Nat)
    (hkey : km.keyOf l = (dst, mask)) :
    (rs.setList l r').evalRecent km p =
      fun l' a =>
        if l' = l ∧ a = p.recentKey dst mask then r'.evalEntry (p.recent l a)
        else rs.evalRecent km p l' a := by
  funext l' a
  unfold RecentSym.evalRecent
  by_cases hl : l' = l
  · subst hl
    rw [RecentSym.lookup_setList_same, hkey]
    by_cases ha : a = p.recentKey dst mask
    · simp [ha]
    · simp [ha]
  · rw [RecentSym.lookup_setList_ne _ _ _ _ hl]
    simp [hl]

private theorem setRecent_eq_evalRecent (km : RecentKeyMap) (b : SymBranch) (l : Nat)
    (r' : RecentListSym) (p : Packet) (dst : Bool) (mask : Nat)
    (hkey : km.keyOf l = (dst, mask)) (when : Bool) (entry : RecentEntry)
    (hE : when = true → r'.evalEntry (p.recent l (p.recentKey dst mask)) = entry)
    (hF : when = false → r'.evalEntry (p.recent l (p.recentKey dst mask)) =
            (b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))) :
    ({ b with recent := b.recent.setList l r' }).evalState km p =
      (b.evalState km p).setRecent l (p.recentKey dst mask) when entry := by
  simp only [State.setRecent, SymBranch.evalState]
  congr 1
  funext l' a
  rw [evalRecent_setList_same km b.recent l r' p dst mask hkey]
  by_cases h : l' = l ∧ a = p.recentKey dst mask
  · obtain ⟨rfl, rfl⟩ := h
    cases when
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte, true_and]
      rw [hF rfl]
      unfold RecentSym.evalRecent
      simp [hkey]
    · simp only [and_true, ↓reduceIte, true_and]
      exact hE rfl
  · have h1 : ¬ (l' = l ∧ a = p.recentKey dst mask ∧ when = true) := fun ⟨a1, a2, _⟩ => h ⟨a1, a2⟩
    simp [h, h1]

private theorem recent_mem_setList (km : RecentKeyMap) (rs : RecentSym) (l : Nat)
    (r' : RecentListSym) (p : Packet) :
    (rs.setList l r').mem km p ↔
      r'.mem (p.recent l (p.recentKey (km.keyOf l).1 (km.keyOf l).2)) ∧
      ∀ l', l' ≠ l → (rs.lookup l').mem (p.recent l' (p.recentKey (km.keyOf l').1 (km.keyOf l').2)) := by
  unfold RecentSym.mem
  constructor
  · intro h
    refine ⟨by have := h l; rwa [RecentSym.lookup_setList_same] at this, fun l' hne => ?_⟩
    have := h l'; rwa [RecentSym.lookup_setList_ne _ _ _ _ hne] at this
  · rintro ⟨hl, hrest⟩ l'
    by_cases h : l' = l
    · subst h; rwa [RecentSym.lookup_setList_same]
    · rw [RecentSym.lookup_setList_ne _ _ _ _ h]; exact hrest l' h

/-- Helper: lift a boolean predicate split on `c.test` to `(c.negated)` handling. -/
private theorem neg_split_spec {α : Type} {neg : Bool} {pred : Bool} {P Q : α → Prop}
    {ts fs : List α} {x : Prop}
    (ht : ∀ a ∈ ts, P a → x ∧ pred = true ∧ Q a)
    (hf : ∀ a ∈ fs, P a → x ∧ pred = false ∧ Q a)
    (hc : x → (∃ a ∈ ts, P a) ∨ (∃ a ∈ fs, P a)) :
    (∀ a ∈ (if neg then (fs, ts) else (ts, fs)).1, P a → x ∧ (if neg then !pred else pred) = true ∧ Q a) ∧
    (∀ a ∈ (if neg then (fs, ts) else (ts, fs)).2, P a → x ∧ (if neg then !pred else pred) = false ∧ Q a) ∧
    (x → (∃ a ∈ (if neg then (fs, ts) else (ts, fs)).1, P a) ∨
         (∃ a ∈ (if neg then (fs, ts) else (ts, fs)).2, P a)) := by
  cases neg
  · exact ⟨ht, hf, hc⟩
  · refine ⟨fun a ha hp => ?_, fun a ha hp => ?_, fun hx => (hc hx).symm⟩
    · obtain ⟨hx, hpr, hq⟩ := hf a ha hp; exact ⟨hx, by simp [hpr], hq⟩
    · obtain ⟨hx, hpr, hq⟩ := ht a ha hp; exact ⟨hx, by simp [hpr], hq⟩

private theorem evalCondSymRaw_stateless (km : RecentKeyMap) (neg : Bool) (m : Match)
    (b : SymBranch) (p : Packet)
    (hstateless : isStatelessMatch m = true)
    (hrawEq : evalCondSymRaw ⟨neg, m⟩ b =
      let g := compileMatch m
      let tB := [{ b with pkts := SymSet.inter b.pkts g }]
      let fB := [{ b with pkts := SymSet.diff b.pkts g }]
      if neg then (fB, tB) else (tB, fB)) :
    (∀ b' ∈ (evalCondSymRaw ⟨neg, m⟩ b).1, b'.mem km p →
      b.mem km p ∧ (Cond.mk neg m).holds p (b.evalState km p) = true ∧
      b'.evalState km p = (Cond.mk neg m).after p (b.evalState km p)) ∧
    (∀ b' ∈ (evalCondSymRaw ⟨neg, m⟩ b).2, b'.mem km p →
      b.mem km p ∧ (Cond.mk neg m).holds p (b.evalState km p) = false ∧
      b'.evalState km p = (Cond.mk neg m).after p (b.evalState km p)) ∧
    (b.mem km p →
      (∃ b' ∈ (evalCondSymRaw ⟨neg, m⟩ b).1, b'.mem km p) ∨
      (∃ b' ∈ (evalCondSymRaw ⟨neg, m⟩ b).2, b'.mem km p)) := by
  have hafter : Cond.after ⟨neg, m⟩ p (b.evalState km p) = b.evalState km p :=
    cond_after_stateless ⟨neg, m⟩ hstateless p (b.evalState km p)
  rw [hrawEq]
  simp only [Cond.holds, hafter]
  apply neg_split_spec (P := fun b' : SymBranch => b'.mem km p)
    (Q := fun b' : SymBranch => b'.evalState km p = b.evalState km p)
  · intro b' hb' hm'
    simp only [List.mem_singleton] at hb'; subst hb'
    obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
    obtain ⟨hpkt0, hg⟩ := (SymSet.mem_inter _ _ _).1 hpkt
    exact ⟨⟨hp, hpkt0, hmk, htk, hrc, hat, hst⟩,
      (mem_compileMatch m hstateless p hp (b.evalState km p)).1 hg, rfl⟩
  · intro b' hb' hm'
    simp only [List.mem_singleton] at hb'; subst hb'
    obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
    obtain ⟨hpkt0, hng⟩ := (SymSet.mem_diff _ _ _).1 hpkt
    refine ⟨⟨hp, hpkt0, hmk, htk, hrc, hat, hst⟩, ?_, rfl⟩
    cases h : Match.holds m p (b.evalState km p) with
    | false => rfl
    | true => exact absurd ((mem_compileMatch m hstateless p hp (b.evalState km p)).2 h) hng
  · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
    by_cases hg : SymSet.mem (compileMatch m) (StatelessPacket.ofPacket p hp)
    · exact Or.inl ⟨_, List.mem_singleton.2 rfl, hp, (SymSet.mem_inter _ _ _).2 ⟨hpkt, hg⟩,
        hmk, htk, hrc, hat, hst⟩
    · exact Or.inr ⟨_, List.mem_singleton.2 rfl, hp, (SymSet.mem_diff _ _ _).2 ⟨hpkt, hg⟩,
        hmk, htk, hrc, hat, hst⟩

/-- `evalCondSymRaw_correct` for `--ctstate` with SNAT or DNAT: the state, or a tracked connection
    whose status has one of the bits. -/
private theorem evalState_with (km : RecentKeyMap) (b : SymBranch) (pkts : PacketSet) (attrs : AttrSym)
    (p : Packet) : SymBranch.evalState km { b with pkts, attrs } p = b.evalState km p := rfl

private theorem evalState_pkts (km : RecentKeyMap) (b : SymBranch) (pkts : PacketSet) (p : Packet) :
    SymBranch.evalState km { b with pkts } p = b.evalState km p := rfl

private theorem evalState_setEntry (km : RecentKeyMap) (b : SymBranch) (n : Nat) (e : SetBitSym)
    (p : Packet) (he : ∀ x, e.eval x = (b.sets.lookup n).eval x) :
    SymBranch.evalState km { b with sets := b.sets.setEntry n e } p = b.evalState km p := by
  simp only [SymBranch.evalState, SetSym.evalSets_setEntry km b.sets n e p he]

private theorem evalCondSymRaw_status (km : RecentKeyMap) (neg : Bool) (ss : List ConnState) (bits : Nat)
    (hc : [0, 16, 32, 48].contains bits = true) (b : SymBranch) (p : Packet) :
    (∀ b' ∈ (evalCondSymRaw ⟨neg, .statesOrStatus ss bits⟩ b).1, b'.mem km p →
      b.mem km p ∧ Cond.holds ⟨neg, .statesOrStatus ss bits⟩ p (b.evalState km p) = true ∧
      b'.evalState km p = Cond.after ⟨neg, .statesOrStatus ss bits⟩ p (b.evalState km p)) ∧
    (∀ b' ∈ (evalCondSymRaw ⟨neg, .statesOrStatus ss bits⟩ b).2, b'.mem km p →
      b.mem km p ∧ Cond.holds ⟨neg, .statesOrStatus ss bits⟩ p (b.evalState km p) = false ∧
      b'.evalState km p = Cond.after ⟨neg, .statesOrStatus ss bits⟩ p (b.evalState km p)) ∧
    (b.mem km p →
      (∃ b' ∈ (evalCondSymRaw ⟨neg, .statesOrStatus ss bits⟩ b).1, b'.mem km p) ∨
      (∃ b' ∈ (evalCondSymRaw ⟨neg, .statesOrStatus ss bits⟩ b).2, b'.mem km p)) := by
  simp only [evalCondSymRaw, Cond.holds, Cond.after, Match.holds]
  have htrOf : ∀ hp : p.headerValid, (StatelessPacket.ofPacket p hp).toPacket.tracked = p.tracked :=
    fun _ => rfl
  have hsts : ∀ hp : p.headerValid, SymSet.mem (compileMatch (.states ss)) (StatelessPacket.ofPacket p hp) ↔
      ss.any (fun s => decide (p.connState = s)) = true :=
    fun hp => mem_compileMatch (.states ss) rfl p hp p.initial
  apply neg_split_spec (P := fun b' : SymBranch => b'.mem km p)
    (Q := fun b' : SymBranch => b'.evalState km p = b.evalState km p)
  · intro b' hb' hm'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl
    · obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hpkt0, hg⟩ := (SymSet.mem_inter _ _ _).1 hpkt
      refine ⟨⟨hp, hpkt0, hmk, htk, hrc, hat, hst⟩, ?_, evalState_pkts km b _ p⟩
      rw [(hsts hp).1 hg, Bool.true_or]
    · obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hpkt1, htr⟩ := (SymSet.mem_inter _ _ _).1 hpkt
      obtain ⟨hpkt0, _⟩ := (SymSet.mem_diff _ _ _).1 hpkt1
      obtain ⟨hat0, hn⟩ := (AttrSym.mem_restrictNat b.attrs (natHolds bits) p.attr).1 hat
      have htrp : p.tracked = true := by rw [← htrOf hp]; exact (SymBranch.mem_trackedPkts _).1 htr
      refine ⟨⟨hp, hpkt0, hmk, htk, hrc, hat0, hst⟩, ?_, evalState_with km b _ _ p⟩
      rw [htrp, (natHolds_iff bits _ hc).2 hn, Bool.true_and, Bool.or_true]
  · intro b' hb' hm'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl
    · obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hpkt1, htr⟩ := (SymSet.mem_inter _ _ _).1 hpkt
      obtain ⟨hpkt0, hng⟩ := (SymSet.mem_diff _ _ _).1 hpkt1
      have htrp : p.tracked = false := by rw [← htrOf hp]; exact (SymBranch.mem_untrackedPkts _).1 htr
      have hany : ss.any (fun s => decide (p.connState = s)) = false :=
        Bool.eq_false_iff.2 fun h => hng ((hsts hp).2 h)
      refine ⟨⟨hp, hpkt0, hmk, htk, hrc, hat, hst⟩, ?_, evalState_pkts km b _ p⟩
      rw [hany, htrp, Bool.false_and, Bool.or_false]
    · obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hpkt1, htr⟩ := (SymSet.mem_inter _ _ _).1 hpkt
      obtain ⟨hpkt0, hng⟩ := (SymSet.mem_diff _ _ _).1 hpkt1
      obtain ⟨hat0, hn⟩ := (AttrSym.mem_restrictNat b.attrs (natFails bits) p.attr).1 hat
      have hany : ss.any (fun s => decide (p.connState = s)) = false :=
        Bool.eq_false_iff.2 fun h => hng ((hsts hp).2 h)
      refine ⟨⟨hp, hpkt0, hmk, htk, hrc, hat0, hst⟩, ?_, evalState_with km b _ _ p⟩
      rw [hany, (natFails_iff bits _ hc).2 hn, Bool.and_false, Bool.or_false]
  · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
    by_cases hg : SymSet.mem (compileMatch (.states ss)) (StatelessPacket.ofPacket p hp)
    · exact Or.inl ⟨_, List.mem_cons_self, hp, (SymSet.mem_inter _ _ _).2 ⟨hpkt, hg⟩,
        hmk, htk, hrc, hat, hst⟩
    · have hrest : SymSet.mem (SymSet.diff b.pkts (compileMatch (.states ss)))
          (StatelessPacket.ofPacket p hp) := (SymSet.mem_diff _ _ _).2 ⟨hpkt, hg⟩
      cases htr : p.tracked with
      | false =>
        exact Or.inr ⟨_, List.mem_cons_self, hp, (SymSet.mem_inter _ _ _).2
          ⟨hrest, (SymBranch.mem_untrackedPkts _).2 (by rw [htrOf hp]; exact htr)⟩, hmk, htk, hrc, hat, hst⟩
      | true =>
        have htp := (SymBranch.mem_trackedPkts _).2 (by rw [htrOf hp]; exact htr)
        cases hb : !decide (p.attr .ctStatus &&& bits = 0) with
        | true =>
          exact Or.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hp,
            (SymSet.mem_inter _ _ _).2 ⟨hrest, htp⟩, hmk, htk, hrc,
            (AttrSym.mem_restrictNat b.attrs (natHolds bits) p.attr).2 ⟨hat, (natHolds_iff bits _ hc).1 hb⟩, hst⟩
        | false =>
          exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hp,
            (SymSet.mem_inter _ _ _).2 ⟨hrest, htp⟩, hmk, htk, hrc,
            (AttrSym.mem_restrictNat b.attrs (natFails bits) p.attr).2 ⟨hat, (natFails_iff bits _ hc).1 hb⟩, hst⟩

theorem evalCondSymRaw_correct (km : RecentKeyMap) (c : Cond) (hc : isStatefulCond km c = true)
    (b : SymBranch) (p : Packet) (hv : p.valid) :
    (∀ b' ∈ (evalCondSymRaw c b).1, b'.mem km p →
      b.mem km p ∧ c.holds p (b.evalState km p) = true ∧
      b'.evalState km p = c.after p (b.evalState km p)) ∧
    (∀ b' ∈ (evalCondSymRaw c b).2, b'.mem km p →
      b.mem km p ∧ c.holds p (b.evalState km p) = false ∧
      b'.evalState km p = c.after p (b.evalState km p)) ∧
    (b.mem km p →
      (∃ b' ∈ (evalCondSymRaw c b).1, b'.mem km p) ∨
      (∃ b' ∈ (evalCondSymRaw c b).2, b'.mem km p)) := by
  rcases c with ⟨neg, test⟩
  have hCondHolds : ∀ s, Cond.holds ⟨neg, test⟩ p s = if neg then !test.holds p s else test.holds p s :=
    fun _ => rfl
  cases test with
  | mark mask value =>
    simp only [evalCondSymRaw, Cond.holds, Cond.after, Match.holds]
    apply neg_split_spec (P := fun b' : SymBranch => b'.mem km p)
      (Q := fun b' : SymBranch => b'.evalState km p = b.evalState km p)
    · intro b' hb' hm'
      simp only [List.mem_singleton] at hb'; subst hb'
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hmk0, heq⟩ := (MarkSym.mem_constrainEq false mask value b.marks p.mark p.connmark).1 hmk
      simp only [Bool.false_eq_true, ↓reduceIte] at heq
      have hvlt : value < 4294967296 := heq ▸ and_lt_two_pow_left (MarkSym.evalMark_lt _ _ _) mask
      refine ⟨⟨hp, hpkt, hmk0, htk, hrc, hat, hst⟩, by simp [SymBranch.evalState, heq], ?_⟩
      exact state_eq_of_fields (MarkSym.evalMark_constrainEq false mask value b.marks p.mark p.connmark hvlt)
        (MarkSym.evalConn_constrainEq false mask value b.marks p.mark p.connmark hvlt) rfl rfl rfl
    · intro b' hb' hm'
      obtain ⟨ms, hms, rfl⟩ := List.mem_map.1 hb'
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hmk0, hne⟩ := (MarkSym.mem_constrainNe false mask value b.marks p.mark p.connmark).1 ⟨ms, hms, hmk⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hne
      obtain ⟨he1, he2⟩ := MarkSym.eval_constrainNe hms p.mark p.connmark
      refine ⟨⟨hp, hpkt, hmk0, htk, hrc, hat, hst⟩, by simp [SymBranch.evalState, hne], ?_⟩
      exact state_eq_of_fields he1 he2 rfl rfl rfl
    · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
      by_cases heq : b.marks.evalMark p.mark p.connmark &&& mask = value
      · exact Or.inl ⟨_, List.mem_singleton.2 rfl, hp, hpkt,
          (MarkSym.mem_constrainEq false mask value b.marks p.mark p.connmark).2 ⟨hmk, heq⟩, htk, hrc, hat, hst⟩
      · obtain ⟨ms, hms, hmsM⟩ := (MarkSym.mem_constrainNe false mask value b.marks p.mark p.connmark).2 ⟨hmk, heq⟩
        exact Or.inr ⟨{ b with marks := ms }, List.mem_map.2 ⟨ms, hms, rfl⟩, hp, hpkt, hmsM, htk, hrc, hat, hst⟩
  | connmark mask value =>
    simp only [evalCondSymRaw, Cond.holds, Cond.after, Match.holds]
    apply neg_split_spec (P := fun b' : SymBranch => b'.mem km p)
      (Q := fun b' : SymBranch => b'.evalState km p = b.evalState km p)
    · intro b' hb' hm'
      simp only [List.mem_singleton] at hb'; subst hb'
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hmk0, heq⟩ := (MarkSym.mem_constrainEq true mask value b.marks p.mark p.connmark).1 hmk
      simp only [↓reduceIte] at heq
      have hvlt : value < 4294967296 := heq ▸ and_lt_two_pow_left (MarkSym.evalConn_lt _ _ _) mask
      refine ⟨⟨hp, hpkt, hmk0, htk, hrc, hat, hst⟩, by simp [SymBranch.evalState, heq], ?_⟩
      exact state_eq_of_fields (MarkSym.evalMark_constrainEq true mask value b.marks p.mark p.connmark hvlt)
        (MarkSym.evalConn_constrainEq true mask value b.marks p.mark p.connmark hvlt) rfl rfl rfl
    · intro b' hb' hm'
      obtain ⟨ms, hms, rfl⟩ := List.mem_map.1 hb'
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hmk0, hne⟩ := (MarkSym.mem_constrainNe true mask value b.marks p.mark p.connmark).1 ⟨ms, hms, hmk⟩
      simp only [↓reduceIte] at hne
      obtain ⟨he1, he2⟩ := MarkSym.eval_constrainNe hms p.mark p.connmark
      refine ⟨⟨hp, hpkt, hmk0, htk, hrc, hat, hst⟩, by simp [SymBranch.evalState, hne], ?_⟩
      exact state_eq_of_fields he1 he2 rfl rfl rfl
    · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
      by_cases heq : b.marks.evalConn p.mark p.connmark &&& mask = value
      · exact Or.inl ⟨_, List.mem_singleton.2 rfl, hp, hpkt,
          (MarkSym.mem_constrainEq true mask value b.marks p.mark p.connmark).2 ⟨hmk, heq⟩, htk, hrc, hat, hst⟩
      · obtain ⟨ms, hms, hmsM⟩ := (MarkSym.mem_constrainNe true mask value b.marks p.mark p.connmark).2 ⟨hmk, heq⟩
        exact Or.inr ⟨{ b with marks := ms }, List.mem_map.2 ⟨ms, hms, rfl⟩, hp, hpkt, hmsM, htk, hrc, hat, hst⟩
  | limit bucket =>
    simp only [evalCondSymRaw, Cond.holds, Cond.after, Match.holds]
    apply neg_split_spec (P := fun b' : SymBranch => b'.mem km p)
      (Q := fun b' : SymBranch => b'.evalState km p =
        { b.evalState km p with tokens := fun i => if i = bucket then (b.evalState km p).tokens i - 1 else (b.evalState km p).tokens i })
    · intro b' hb' hm'
      simp only [List.mem_singleton] at hb'; subst hb'
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨htk0, hholds⟩ := (TokenSym.mem_stepLimit bucket true b.tokens p.tokens).1 htk
      refine ⟨⟨hp, hpkt, hmk, htk0, hrc, hat, hst⟩, hholds, ?_⟩
      exact state_eq_of_fields rfl rfl (TokenSym.evalTokens_stepLimit bucket true b.tokens p.tokens) rfl rfl
    · intro b' hb' hm'
      simp only [List.mem_singleton] at hb'; subst hb'
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨htk0, hholds⟩ := (TokenSym.mem_stepLimit bucket false b.tokens p.tokens).1 htk
      refine ⟨⟨hp, hpkt, hmk, htk0, hrc, hat, hst⟩, hholds, ?_⟩
      exact state_eq_of_fields rfl rfl (TokenSym.evalTokens_stepLimit bucket false b.tokens p.tokens) rfl rfl
    · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
      cases h : decide (0 < b.tokens.evalTokens p.tokens bucket)
      · exact Or.inr ⟨_, List.mem_singleton.2 rfl, hp, hpkt, hmk,
          (TokenSym.mem_stepLimit bucket false b.tokens p.tokens).2 ⟨htk, h⟩, hrc, hat, hst⟩
      · exact Or.inl ⟨_, List.mem_singleton.2 rfl, hp, hpkt, hmk,
          (TokenSym.mem_stepLimit bucket true b.tokens p.tokens).2 ⟨htk, h⟩, hrc, hat, hst⟩
  | recent op l dst mask window count ttl =>
    have hkey : km.keyOf l = (dst, mask) := by
      simp only [isStatefulCond, isStatefulMatch, decide_eq_true_eq] at hc; exact hc
    have hrecLookup : (b.evalState km p).recent l (p.recentKey dst mask) =
        (b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask)) := by
      simp [SymBranch.evalState, RecentSym.evalRecent, hkey]
    cases op with
    | set =>
      simp only [evalCondSymRaw, Cond.holds, Cond.after, Match.holds]
      have hStep : ∀ (b' : SymBranch), b' = { b with recent := b.recent.setList l (b.recent.lookup l).touch } →
          b'.mem km p → b.mem km p ∧
            b'.evalState km p = (b.evalState km p).setRecent l (p.recentKey dst mask) true
              ((b.evalState km p).recent l (p.recentKey dst mask)).touch := by
        rintro b' rfl ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
        obtain ⟨hl, hrest⟩ := (recent_mem_setList km b.recent l _ p).1 hrc
        rw [RecentListSym.mem_touch] at hl
        refine ⟨⟨hp, hpkt, hmk, htk, fun l' => ?_, hat, hst⟩, ?_⟩
        · by_cases hll : l' = l
          · subst hll; exact hl
          · exact hrest l' hll
        · exact setRecent_eq_evalRecent km b l _ p dst mask hkey true _
            (fun _ => by rw [RecentListSym.evalEntry_touch, hrecLookup]) (fun h => by cases h)
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨(fun b' hb' hm' => ?_), (fun _ hb' => by cases hb'), ?_⟩
        · obtain ⟨hb, hs⟩ := hStep b' (List.mem_singleton.1 hb') hm'
          exact ⟨hb, trivial, hs⟩
        · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
          refine Or.inl ⟨_, List.mem_singleton.2 rfl, hp, hpkt, hmk, htk, ?_, hat, hst⟩
          rw [recent_mem_setList]
          exact ⟨(RecentListSym.mem_touch _ _).2 (hrc l), fun l' _ => hrc l'⟩
      · simp only [↓reduceIte]
        refine ⟨(fun _ hb' => by cases hb'), (fun b' hb' hm' => ?_), ?_⟩
        · obtain ⟨hb, hs⟩ := hStep b' (List.mem_singleton.1 hb') hm'
          exact ⟨hb, rfl, hs⟩
        · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
          refine Or.inr ⟨_, List.mem_singleton.2 rfl, hp, hpkt, hmk, htk, ?_, hat, hst⟩
          rw [recent_mem_setList]
          exact ⟨(RecentListSym.mem_touch _ _).2 (hrc l), fun l' _ => hrc l'⟩
    | check =>
      simp only [evalCondSymRaw, Cond.holds, Cond.after, Match.holds, hrecLookup]
      have hsp := RecentListSym.splitCheck_correct window count ttl (b.recent.lookup l)
        (p.recent l (p.recentKey dst mask))
      apply neg_split_spec (P := fun b' : SymBranch => b'.mem km p)
        (Q := fun b' : SymBranch => b'.evalState km p = b.evalState km p)
      · intro b' hb' hm'
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hb'
        obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
        obtain ⟨hl, hrest⟩ := (recent_mem_setList km b.recent l r' p).1 hrc
        rw [hkey] at hl
        obtain ⟨hl0, hev, hholds⟩ := hsp.1 r' hr' hl
        refine ⟨⟨hp, hpkt, hmk, htk, fun l' => ?_, hat, hst⟩, hholds, ?_⟩
        · by_cases hll : l' = l
          · subst hll; rwa [hkey]
          · exact hrest l' hll
        · have hs := setRecent_eq_evalRecent km b l r' p dst mask hkey false
            ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask)))
            (fun h => by cases h) (fun _ => hev)
          rw [hs]; simp only [State.setRecent]; cases (b.evalState km p); congr 1; funext l' a; simp
      · intro b' hb' hm'
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hb'
        obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
        obtain ⟨hl, hrest⟩ := (recent_mem_setList km b.recent l r' p).1 hrc
        rw [hkey] at hl
        obtain ⟨hl0, hev, hholds⟩ := hsp.2.1 r' hr' hl
        refine ⟨⟨hp, hpkt, hmk, htk, fun l' => ?_, hat, hst⟩, hholds, ?_⟩
        · by_cases hll : l' = l
          · subst hll; rwa [hkey]
          · exact hrest l' hll
        · have hs := setRecent_eq_evalRecent km b l r' p dst mask hkey false
            ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask)))
            (fun h => by cases h) (fun _ => hev)
          rw [hs]; simp only [State.setRecent]; cases (b.evalState km p); congr 1; funext l' a; simp
      · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
        have hl := hrc l; rw [hkey] at hl
        rcases hsp.2.2 hl with ⟨r', hr', hr'm⟩ | ⟨r', hr', hr'm⟩
        · refine Or.inl ⟨{ b with recent := b.recent.setList l r' }, List.mem_map.2 ⟨r', hr', rfl⟩,
            hp, hpkt, hmk, htk, ?_, hat, hst⟩
          rw [recent_mem_setList]; exact ⟨by rwa [hkey], fun l' _ => hrc l'⟩
        · refine Or.inr ⟨{ b with recent := b.recent.setList l r' }, List.mem_map.2 ⟨r', hr', rfl⟩,
            hp, hpkt, hmk, htk, ?_, hat, hst⟩
          rw [recent_mem_setList]; exact ⟨by rwa [hkey], fun l' _ => hrc l'⟩
    | update =>
      simp only [evalCondSymRaw, Cond.holds, Cond.after, Match.holds, hrecLookup]
      have hsp := RecentListSym.splitCheck_correct window count ttl (b.recent.lookup l)
        (p.recent l (p.recentKey dst mask))
      let ts := ((b.recent.lookup l).splitCheck window count ttl).1
      let fs := ((b.recent.lookup l).splitCheck window count ttl).2
      have hHoldSpec : ∀ r' ∈ (if neg then (fs, ts) else (ts, fs)).1,
          r'.mem (p.recent l (p.recentKey dst mask)) →
          (b.recent.lookup l).mem (p.recent l (p.recentKey dst mask)) ∧
          r'.evalEntry (p.recent l (p.recentKey dst mask)) =
            (b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask)) ∧
          (if neg then !(decide (count ≤ ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).hits window) &&
              (!ttl || ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).sameTtl))
           else decide (count ≤ ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).hits window) &&
              (!ttl || ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).sameTtl)) = true := by
        cases neg
        · exact hsp.1
        · intro r' hr' hm'; obtain ⟨h1, h2, h3⟩ := hsp.2.1 r' hr' hm'; exact ⟨h1, h2, by simp [h3]⟩
      have hNotHoldSpec : ∀ r' ∈ (if neg then (fs, ts) else (ts, fs)).2,
          r'.mem (p.recent l (p.recentKey dst mask)) →
          (b.recent.lookup l).mem (p.recent l (p.recentKey dst mask)) ∧
          r'.evalEntry (p.recent l (p.recentKey dst mask)) =
            (b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask)) ∧
          (if neg then !(decide (count ≤ ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).hits window) &&
              (!ttl || ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).sameTtl))
           else decide (count ≤ ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).hits window) &&
              (!ttl || ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).sameTtl)) = false := by
        cases neg
        · exact hsp.2.1
        · intro r' hr' hm'; obtain ⟨h1, h2, h3⟩ := hsp.1 r' hr' hm'; exact ⟨h1, h2, by simp [h3]⟩
      refine ⟨?_, ?_, ?_⟩
      · intro b' hb' hm'
        obtain ⟨r', hr', hb''⟩ := List.mem_flatMap.1 hb'
        have hsp2 := RecentListSym.splitCheck_correct none 1 ttl r' (p.recent l (p.recentKey dst mask))
        rcases List.mem_append.1 hb'' with hm1 | hm2
        · obtain ⟨r'', hr'', rfl⟩ := List.mem_map.1 hm1
          obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
          obtain ⟨hl, hrest⟩ := (recent_mem_setList km b.recent l _ p).1 hrc
          rw [hkey, RecentListSym.mem_touch] at hl
          obtain ⟨hr'm, he2, hhas⟩ := hsp2.1 r'' hr'' hl
          obtain ⟨hl0, he1, hholds⟩ := hHoldSpec r' hr' hr'm
          refine ⟨⟨hp, hpkt, hmk, htk, fun l' => ?_, hat, hst⟩, hholds, ?_⟩
          · by_cases hll : l' = l
            · subst hll; rwa [hkey]
            · exact hrest l' hll
          · have hhas' : (b.evalState km p).hasEntry l (p.recentKey dst mask) ttl = true := by
              unfold State.hasEntry; rw [hrecLookup, ← he1]; exact hhas
            rw [hholds, hhas']
            exact setRecent_eq_evalRecent km b l r''.touch p dst mask hkey true _
              (fun _ => by rw [RecentListSym.evalEntry_touch, he2, he1]) (fun h => by cases h)
        · obtain ⟨r'', hr'', rfl⟩ := List.mem_map.1 hm2
          obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
          obtain ⟨hl, hrest⟩ := (recent_mem_setList km b.recent l _ p).1 hrc
          rw [hkey] at hl
          obtain ⟨hr'm, he2, hnohas⟩ := hsp2.2.1 r'' hr'' hl
          obtain ⟨hl0, he1, hholds⟩ := hHoldSpec r' hr' hr'm
          refine ⟨⟨hp, hpkt, hmk, htk, fun l' => ?_, hat, hst⟩, hholds, ?_⟩
          · by_cases hll : l' = l
            · subst hll; rwa [hkey]
            · exact hrest l' hll
          · have hhas' : (b.evalState km p).hasEntry l (p.recentKey dst mask) ttl = false := by
              unfold State.hasEntry; rw [hrecLookup, ← he1]; exact hnohas
            rw [hholds, hhas']
            exact setRecent_eq_evalRecent km b l r'' p dst mask hkey false _
              (fun h => by cases h) (fun _ => he2.trans he1)
      · intro b' hb' hm'
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hb'
        obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
        obtain ⟨hl, hrest⟩ := (recent_mem_setList km b.recent l r' p).1 hrc
        rw [hkey] at hl
        obtain ⟨hl0, he1, hholds⟩ := hNotHoldSpec r' hr' hl
        refine ⟨⟨hp, hpkt, hmk, htk, fun l' => ?_, hat, hst⟩, hholds, ?_⟩
        · by_cases hll : l' = l
          · subst hll; rwa [hkey]
          · exact hrest l' hll
        · rw [hholds]
          exact setRecent_eq_evalRecent km b l r' p dst mask hkey false _
            (fun h => by cases h) (fun _ => he1)
      · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
        have hl := hrc l; rw [hkey] at hl
        have hcov : (∃ r' ∈ (if neg then (fs, ts) else (ts, fs)).1, r'.mem (p.recent l (p.recentKey dst mask))) ∨
                    (∃ r' ∈ (if neg then (fs, ts) else (ts, fs)).2, r'.mem (p.recent l (p.recentKey dst mask))) := by
          cases neg
          · exact hsp.2.2 hl
          · exact (hsp.2.2 hl).symm
        rcases hcov with ⟨r', hr', hr'm⟩ | ⟨r', hr', hr'm⟩
        · left
          have hsp2 := RecentListSym.splitCheck_correct none 1 ttl r' (p.recent l (p.recentKey dst mask))
          rcases hsp2.2.2 hr'm with ⟨r'', hr'', hr''m⟩ | ⟨r'', hr'', hr''m⟩
          · refine ⟨{ b with recent := b.recent.setList l r''.touch },
              List.mem_flatMap.2 ⟨r', hr', List.mem_append.2 (Or.inl (List.mem_map.2 ⟨r'', hr'', rfl⟩))⟩,
              hp, hpkt, hmk, htk, ?_, hat, hst⟩
            rw [recent_mem_setList]
            exact ⟨by rw [hkey, RecentListSym.mem_touch]; exact hr''m, fun l' _ => hrc l'⟩
          · refine ⟨{ b with recent := b.recent.setList l r'' },
              List.mem_flatMap.2 ⟨r', hr', List.mem_append.2 (Or.inr (List.mem_map.2 ⟨r'', hr'', rfl⟩))⟩,
              hp, hpkt, hmk, htk, ?_, hat, hst⟩
            rw [recent_mem_setList]
            exact ⟨by rwa [hkey], fun l' _ => hrc l'⟩
        · right
          refine ⟨{ b with recent := b.recent.setList l r' }, List.mem_map.2 ⟨r', hr', rfl⟩,
            hp, hpkt, hmk, htk, ?_, hat, hst⟩
          rw [recent_mem_setList]
          exact ⟨by rwa [hkey], fun l' _ => hrc l'⟩
    | remove =>
      simp only [evalCondSymRaw, Cond.holds, Cond.after, Match.holds, hrecLookup]
      have hsp := RecentListSym.splitCheck_correct window count ttl (b.recent.lookup l)
        (p.recent l (p.recentKey dst mask))
      let ts := ((b.recent.lookup l).splitCheck window count ttl).1
      let fs := ((b.recent.lookup l).splitCheck window count ttl).2
      have hRemoveSpec : ∀ (rs : List RecentListSym) (want : Bool),
          (∀ r' ∈ rs, r'.mem (p.recent l (p.recentKey dst mask)) →
            (b.recent.lookup l).mem (p.recent l (p.recentKey dst mask)) ∧
            r'.evalEntry (p.recent l (p.recentKey dst mask)) =
              (b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask)) ∧
            (if neg then !(decide (count ≤ ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).hits window) &&
                (!ttl || ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).sameTtl))
             else decide (count ≤ ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).hits window) &&
                (!ttl || ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).sameTtl)) = want) →
          ∀ b' ∈ (rs.flatMap fun r' =>
            let (hasE, noE) := r'.splitCheck none 1 ttl
            (hasE.map fun r'' => { b with recent := b.recent.setList l r''.reset }) ++
            (noE.map fun r'' => { b with recent := b.recent.setList l r'' })),
            b'.mem km p →
            b.mem km p ∧
            (if neg then !(decide (count ≤ ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).hits window) &&
                (!ttl || ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).sameTtl))
             else decide (count ≤ ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).hits window) &&
                (!ttl || ((b.recent.lookup l).evalEntry (p.recent l (p.recentKey dst mask))).sameTtl)) = want ∧
            b'.evalState km p = (b.evalState km p).setRecent l (p.recentKey dst mask)
              ((b.evalState km p).hasEntry l (p.recentKey dst mask) ttl) {} := by
        intro rs want hRs b' hb' hm'
        obtain ⟨r', hr', hb''⟩ := List.mem_flatMap.1 hb'
        have hsp2 := RecentListSym.splitCheck_correct none 1 ttl r' (p.recent l (p.recentKey dst mask))
        rcases List.mem_append.1 hb'' with hm1 | hm2
        · obtain ⟨r'', hr'', rfl⟩ := List.mem_map.1 hm1
          obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
          obtain ⟨hl, hrest⟩ := (recent_mem_setList km b.recent l _ p).1 hrc
          rw [hkey, RecentListSym.mem_reset] at hl
          obtain ⟨hr'm, he2, hhas⟩ := hsp2.1 r'' hr'' hl
          obtain ⟨hl0, he1, hholds⟩ := hRs r' hr' hr'm
          refine ⟨⟨hp, hpkt, hmk, htk, fun l' => ?_, hat, hst⟩, hholds, ?_⟩
          · by_cases hll : l' = l
            · subst hll; rwa [hkey]
            · exact hrest l' hll
          · have hhas' : (b.evalState km p).hasEntry l (p.recentKey dst mask) ttl = true := by
              unfold State.hasEntry; rw [hrecLookup, ← he1]; exact hhas
            rw [hhas']
            exact setRecent_eq_evalRecent km b l r''.reset p dst mask hkey true {}
              (fun _ => RecentListSym.evalEntry_reset _ _) (fun h => by cases h)
        · obtain ⟨r'', hr'', rfl⟩ := List.mem_map.1 hm2
          obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
          obtain ⟨hl, hrest⟩ := (recent_mem_setList km b.recent l _ p).1 hrc
          rw [hkey] at hl
          obtain ⟨hr'm, he2, hnohas⟩ := hsp2.2.1 r'' hr'' hl
          obtain ⟨hl0, he1, hholds⟩ := hRs r' hr' hr'm
          refine ⟨⟨hp, hpkt, hmk, htk, fun l' => ?_, hat, hst⟩, hholds, ?_⟩
          · by_cases hll : l' = l
            · subst hll; rwa [hkey]
            · exact hrest l' hll
          · have hhas' : (b.evalState km p).hasEntry l (p.recentKey dst mask) ttl = false := by
              unfold State.hasEntry; rw [hrecLookup, ← he1]; exact hnohas
            rw [hhas']
            exact setRecent_eq_evalRecent km b l r'' p dst mask hkey false {}
              (fun h => by cases h) (fun _ => he2.trans he1)
      have hRemoveCov : ∀ (rs : List RecentListSym), b.mem km p →
          (∃ r' ∈ rs, r'.mem (p.recent l (p.recentKey dst mask))) →
          ∃ b' ∈ (rs.flatMap fun r' =>
            let (hasE, noE) := r'.splitCheck none 1 ttl
            (hasE.map fun r'' => { b with recent := b.recent.setList l r''.reset }) ++
            (noE.map fun r'' => { b with recent := b.recent.setList l r'' })), b'.mem km p := by
        rintro rs ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ ⟨r', hr', hr'm⟩
        have hsp2 := RecentListSym.splitCheck_correct none 1 ttl r' (p.recent l (p.recentKey dst mask))
        rcases hsp2.2.2 hr'm with ⟨r'', hr'', hr''m⟩ | ⟨r'', hr'', hr''m⟩
        · refine ⟨{ b with recent := b.recent.setList l r''.reset },
            List.mem_flatMap.2 ⟨r', hr', List.mem_append.2 (Or.inl (List.mem_map.2 ⟨r'', hr'', rfl⟩))⟩,
            hp, hpkt, hmk, htk, ?_, hat, hst⟩
          rw [recent_mem_setList]
          exact ⟨by rw [hkey, RecentListSym.mem_reset]; exact hr''m, fun l' _ => hrc l'⟩
        · refine ⟨{ b with recent := b.recent.setList l r'' },
            List.mem_flatMap.2 ⟨r', hr', List.mem_append.2 (Or.inr (List.mem_map.2 ⟨r'', hr'', rfl⟩))⟩,
            hp, hpkt, hmk, htk, ?_, hat, hst⟩
          rw [recent_mem_setList]
          exact ⟨by rwa [hkey], fun l' _ => hrc l'⟩
      refine ⟨hRemoveSpec _ true ?_, hRemoveSpec _ false ?_, fun hbm => ?_⟩
      · cases neg
        · exact hsp.1
        · intro r' hr' hm'; obtain ⟨h1, h2, h3⟩ := hsp.2.1 r' hr' hm'; exact ⟨h1, h2, by simp [h3]⟩
      · cases neg
        · exact hsp.2.1
        · intro r' hr' hm'; obtain ⟨h1, h2, h3⟩ := hsp.1 r' hr' hm'; exact ⟨h1, h2, by simp [h3]⟩
      · have ⟨_, _, _, _, hrc, _⟩ := hbm
        have hl := hrc l; rw [hkey] at hl
        have hcov : (∃ r' ∈ (if neg then (fs, ts) else (ts, fs)).1, r'.mem (p.recent l (p.recentKey dst mask))) ∨
                    (∃ r' ∈ (if neg then (fs, ts) else (ts, fs)).2, r'.mem (p.recent l (p.recentKey dst mask))) := by
          cases neg
          · exact hsp.2.2 hl
          · exact (hsp.2.2 hl).symm
        rcases hcov with h1 | h2
        · exact Or.inl (hRemoveCov _ hbm h1)
        · exact Or.inr (hRemoveCov _ hbm h2)
  | attrIn f rs =>
    simp only [evalCondSymRaw, Cond.holds, Cond.after, Match.holds]
    let s := NatSet.ofRanges (rs.map fun r => (r.lo, r.hi))
    have hsIff : s.mem (p.attr f) ↔ rs.any (fun r => r.contains (p.attr f)) = true := by
      simp only [s, NatSet.mem_ofRanges, List.mem_map, Prod.exists, List.any_eq_true,
                 Network.Interval.contains, decide_eq_true_eq]
      exact ⟨fun ⟨_, _, ⟨r, hr, h⟩, hle⟩ => by cases h; exact ⟨r, hr, hle⟩,
             fun ⟨r, hr, hle⟩ => ⟨r.lo, r.hi, ⟨r, hr, rfl⟩, hle⟩⟩
    apply neg_split_spec (P := fun b' : SymBranch => b'.mem km p)
      (Q := fun b' : SymBranch => b'.evalState km p = b.evalState km p)
    · intro b' hb' hm'
      simp only [List.mem_singleton] at hb'; subst hb'
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hat0, hsm⟩ := (AttrSym.mem_restrict b.attrs f s p.attr).1 hat
      exact ⟨⟨hp, hpkt, hmk, htk, hrc, hat0, hst⟩, hsIff.1 hsm, rfl⟩
    · intro b' hb' hm'
      simp only [List.mem_singleton] at hb'; subst hb'
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hat0, hsm⟩ := (AttrSym.mem_restrict b.attrs f s.compl p.attr).1 hat
      rw [NatSet.mem_compl] at hsm
      refine ⟨⟨hp, hpkt, hmk, htk, hrc, hat0, hst⟩, ?_, rfl⟩
      cases h : rs.any (fun r => r.contains (p.attr f)) with
      | false => rfl
      | true => exact absurd (hsIff.2 h) hsm
    · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
      by_cases hsm : s.mem (p.attr f)
      · exact Or.inl ⟨_, List.mem_singleton.2 rfl, hp, hpkt, hmk, htk, hrc,
          (AttrSym.mem_restrict b.attrs f s p.attr).2 ⟨hat, hsm⟩, hst⟩
      · exact Or.inr ⟨_, List.mem_singleton.2 rfl, hp, hpkt, hmk, htk, hrc,
          (AttrSym.mem_restrict b.attrs f s.compl p.attr).2 ⟨hat, (NatSet.mem_compl _ _).2 hsm⟩, hst⟩
  | attrBits f mask value =>
    simp only [isStatefulCond, isStatefulMatch] at hc
    cases hfb : fieldBound f with
    | none => simp [hfb] at hc
    | some bd =>
      have hle : p.attr f ≤ bd := hv.2.1.2.1 (f, bd) (mem_of_lookup_eq_some hfb)
      simp only [evalCondSymRaw, Cond.holds, Cond.after, Match.holds, hfb]
      let s := natSetOfPredBounded bd (fun v => decide (v &&& mask = value))
      have hsIff : s.mem (p.attr f) ↔ decide (p.attr f &&& mask = value) = true :=
        mem_natSetOfPredBounded bd _ (p.attr f) hle
      apply neg_split_spec (P := fun b' : SymBranch => b'.mem km p)
        (Q := fun b' : SymBranch => b'.evalState km p = b.evalState km p)
      · intro b' hb' hm'
        simp only [List.mem_singleton] at hb'; subst hb'
        obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
        obtain ⟨hat0, hsm⟩ := (AttrSym.mem_restrict b.attrs f s p.attr).1 hat
        exact ⟨⟨hp, hpkt, hmk, htk, hrc, hat0, hst⟩, hsIff.1 hsm, rfl⟩
      · intro b' hb' hm'
        simp only [List.mem_singleton] at hb'; subst hb'
        obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
        obtain ⟨hat0, hsm⟩ := (AttrSym.mem_restrict b.attrs f s.compl p.attr).1 hat
        rw [NatSet.mem_compl] at hsm
        refine ⟨⟨hp, hpkt, hmk, htk, hrc, hat0, hst⟩, ?_, rfl⟩
        cases h : decide (p.attr f &&& mask = value) with
        | false => rfl
        | true => exact absurd (hsIff.2 h) hsm
      · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
        by_cases hsm : s.mem (p.attr f)
        · exact Or.inl ⟨_, List.mem_singleton.2 rfl, hp, hpkt, hmk, htk, hrc,
            (AttrSym.mem_restrict b.attrs f s p.attr).2 ⟨hat, hsm⟩, hst⟩
        · exact Or.inr ⟨_, List.mem_singleton.2 rfl, hp, hpkt, hmk, htk, hrc,
            (AttrSym.mem_restrict b.attrs f s.compl p.attr).2 ⟨hat, (NatSet.mem_compl _ _).2 hsm⟩, hst⟩
  | attrAnyBit f mask =>
    simp only [isStatefulCond, isStatefulMatch] at hc
    cases hfb : fieldBound f with
    | none => simp [hfb] at hc
    | some bd =>
      have hle : p.attr f ≤ bd := hv.2.1.2.1 (f, bd) (mem_of_lookup_eq_some hfb)
      simp only [evalCondSymRaw, Cond.holds, Cond.after, Match.holds, hfb]
      let s := natSetOfPredBounded bd (fun v => !decide (v &&& mask = 0))
      have hsIff : s.mem (p.attr f) ↔ (!decide (p.attr f &&& mask = 0)) = true :=
        mem_natSetOfPredBounded bd _ (p.attr f) hle
      apply neg_split_spec (P := fun b' : SymBranch => b'.mem km p)
        (Q := fun b' : SymBranch => b'.evalState km p = b.evalState km p)
      · intro b' hb' hm'
        simp only [List.mem_singleton] at hb'; subst hb'
        obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
        obtain ⟨hat0, hsm⟩ := (AttrSym.mem_restrict b.attrs f s p.attr).1 hat
        exact ⟨⟨hp, hpkt, hmk, htk, hrc, hat0, hst⟩, hsIff.1 hsm, rfl⟩
      · intro b' hb' hm'
        simp only [List.mem_singleton] at hb'; subst hb'
        obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
        obtain ⟨hat0, hsm⟩ := (AttrSym.mem_restrict b.attrs f s.compl p.attr).1 hat
        rw [NatSet.mem_compl] at hsm
        refine ⟨⟨hp, hpkt, hmk, htk, hrc, hat0, hst⟩, ?_, rfl⟩
        cases h : !decide (p.attr f &&& mask = 0) with
        | false => rfl
        | true => exact absurd (hsIff.2 h) hsm
      · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
        by_cases hsm : s.mem (p.attr f)
        · exact Or.inl ⟨_, List.mem_singleton.2 rfl, hp, hpkt, hmk, htk, hrc,
            (AttrSym.mem_restrict b.attrs f s p.attr).2 ⟨hat, hsm⟩, hst⟩
        · exact Or.inr ⟨_, List.mem_singleton.2 rfl, hp, hpkt, hmk, htk, hrc,
            (AttrSym.mem_restrict b.attrs f s.compl p.attr).2 ⟨hat, (NatSet.mem_compl _ _).2 hsm⟩, hst⟩
  | statesOrStatus ss bits =>
    exact evalCondSymRaw_status km neg ss bits (by simpa [isStatefulCond, isStatefulMatch] using hc) b p
  | inSet n dims =>
    have hdims : km.setDims n = dims := by
      simp only [isStatefulCond, isStatefulMatch, decide_eq_true_eq] at hc; exact hc
    have hbit : (p.setDimsOk n dims && (b.evalState km p).sets n (p.setKey n dims)) =
        (b.sets.lookup n).eval (SetSym.initBit km p n) := by
      cases hok : p.setDimsOk n dims <;>
        simp [SymBranch.evalState, SetSym.evalSets, SetSym.initBit, hdims, hok, SetBitSym.eval]
    simp only [evalCondSymRaw, Cond.holds, Cond.after, Match.holds, hbit]
    apply neg_split_spec (P := fun b' : SymBranch => b'.mem km p)
      (Q := fun b' : SymBranch => b'.evalState km p = b.evalState km p)
    · intro b' hb' hm'
      simp only [List.mem_singleton] at hb'; subst hb'
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hn, hrest⟩ := (SetSym.mem_setEntry km b.sets n _ p).1 hst
      obtain ⟨hn0, hev⟩ := (SetBitSym.mem_require _ _ _).1 hn
      refine ⟨⟨hp, hpkt, hmk, htk, hrc, hat, fun n' => ?_⟩, hev,
        evalState_setEntry km b n _ p (SetBitSym.eval_require _ _)⟩
      by_cases h : n' = n
      · subst h; exact hn0
      · exact hrest n' h
    · intro b' hb' hm'
      simp only [List.mem_singleton] at hb'; subst hb'
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hn, hrest⟩ := (SetSym.mem_setEntry km b.sets n _ p).1 hst
      obtain ⟨hn0, hev⟩ := (SetBitSym.mem_require _ _ _).1 hn
      refine ⟨⟨hp, hpkt, hmk, htk, hrc, hat, fun n' => ?_⟩, hev,
        evalState_setEntry km b n _ p (SetBitSym.eval_require _ _)⟩
      by_cases h : n' = n
      · subst h; exact hn0
      · exact hrest n' h
    · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
      cases h : (b.sets.lookup n).eval (SetSym.initBit km p n)
      · exact Or.inr ⟨_, List.mem_singleton.2 rfl, hp, hpkt, hmk, htk, hrc, hat,
          (SetSym.mem_setEntry km b.sets n _ p).2 ⟨(SetBitSym.mem_require _ _ _).2 ⟨hst n, h⟩,
            fun n' _ => hst n'⟩⟩
      · exact Or.inl ⟨_, List.mem_singleton.2 rfl, hp, hpkt, hmk, htk, hrc, hat,
          (SetSym.mem_setEntry km b.sets n _ p).2 ⟨(SetBitSym.mem_require _ _ _).2 ⟨hst n, h⟩,
            fun n' _ => hst n'⟩⟩
  | _ =>
    first
    | exact evalCondSymRaw_stateless km neg _ b p hc rfl
    | (rename_i wild; cases wild <;> first
        | exact evalCondSymRaw_stateless km neg _ b p hc rfl
        | simp [isStatefulCond, isStatefulMatch, isStatelessMatch] at hc)
    | simp [isStatefulCond, isStatefulMatch, isStatelessMatch] at hc

theorem evalCondSym_correct (km : RecentKeyMap) (c : Cond) (hc : isStatefulCond km c = true)
    (b : SymBranch) (p : Packet) (hv : p.valid) :
    (∀ b' ∈ (evalCondSym c b).1, b'.mem km p →
      b.mem km p ∧ c.holds p (b.evalState km p) = true ∧
      b'.evalState km p = c.after p (b.evalState km p)) ∧
    (∀ b' ∈ (evalCondSym c b).2, b'.mem km p →
      b.mem km p ∧ c.holds p (b.evalState km p) = false ∧
      b'.evalState km p = c.after p (b.evalState km p)) ∧
    (b.mem km p →
      (∃ b' ∈ (evalCondSym c b).1, b'.mem km p) ∨
      (∃ b' ∈ (evalCondSym c b).2, b'.mem km p)) := by
  have hraw := evalCondSymRaw_correct km c hc b p hv
  unfold evalCondSym
  refine ⟨fun b' hb' hm' => hraw.1 b' (List.mem_filter.1 hb').1 hm',
          fun b' hb' hm' => hraw.2.1 b' (List.mem_filter.1 hb').1 hm',
          fun hbm => ?_⟩
  rcases hraw.2.2 hbm with h1 | h2
  · exact Or.inl ((mem_filterNonEmpty km _ p hv).2 h1)
  · exact Or.inr ((mem_filterNonEmpty km _ p hv).2 h2)

theorem evalCondsSym_correct (km : RecentKeyMap) (cs : List Cond)
    (hcs : cs.all (isStatefulCond km) = true) (bs : List SymBranch) (p : Packet) (hv : p.valid) :
    (∀ b' ∈ (evalCondsSym cs bs).1, b'.mem km p →
      ∃ b ∈ bs, b.mem km p ∧ condsHold p cs (b.evalState km p) = true ∧
        b'.evalState km p = condsAfter p cs (b.evalState km p)) ∧
    (∀ b' ∈ (evalCondsSym cs bs).2, b'.mem km p →
      ∃ b ∈ bs, b.mem km p ∧ condsHold p cs (b.evalState km p) = false ∧
        b'.evalState km p = condsAfter p cs (b.evalState km p)) ∧
    ((∃ b ∈ bs, b.mem km p) →
      (∃ b' ∈ (evalCondsSym cs bs).1, b'.mem km p) ∨
      (∃ b' ∈ (evalCondsSym cs bs).2, b'.mem km p)) := by
  induction cs generalizing bs with
  | nil =>
    refine ⟨fun b' hb' hm' => ⟨b', hb', hm', rfl, rfl⟩, (fun _ hb' => by cases hb'), Or.inl⟩
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hcs
    unfold evalCondsSym
    dsimp only
    let pairs := bs.map (evalCondSym c)
    let ts := pairs.flatMap Prod.fst
    let fs := pairs.flatMap Prod.snd
    have hih := ih hcs.2 ts
    refine ⟨?_, ?_, ?_⟩
    · intro b' hb' hm'
      obtain ⟨t, ht, htm, hholdR, hafterR⟩ := hih.1 b' hb' hm'
      obtain ⟨pr, hpr, htin⟩ := List.mem_flatMap.1 ht
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hpr
      obtain ⟨hbm, hholdC, hafterC⟩ := (evalCondSym_correct km c hcs.1 b p hv).1 t htin htm
      refine ⟨b, hb, hbm, ?_, ?_⟩
      · simp [condsHold, hholdC, ← hafterC, hholdR]
      · simp [condsAfter, hholdC, ← hafterC, hafterR]
    · intro b' hb' hm'
      rcases List.mem_append.1 hb' with hf | hf'
      · obtain ⟨pr, hpr, hfin⟩ := List.mem_flatMap.1 hf
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hpr
        obtain ⟨hbm, hholdC, hafterC⟩ := (evalCondSym_correct km c hcs.1 b p hv).2.1 b' hfin hm'
        refine ⟨b, hb, hbm, ?_, ?_⟩
        · simp [condsHold, hholdC]
        · simp [condsAfter, hholdC, hafterC]
      · obtain ⟨t, ht, htm, hholdR, hafterR⟩ := hih.2.1 b' hf' hm'
        obtain ⟨pr, hpr, htin⟩ := List.mem_flatMap.1 ht
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hpr
        obtain ⟨hbm, hholdC, hafterC⟩ := (evalCondSym_correct km c hcs.1 b p hv).1 t htin htm
        refine ⟨b, hb, hbm, ?_, ?_⟩
        · simp [condsHold, hholdC, ← hafterC, hholdR]
        · simp [condsAfter, hholdC, ← hafterC, hafterR]
    · rintro ⟨b, hb, hbm⟩
      rcases (evalCondSym_correct km c hcs.1 b p hv).2.2 hbm with ⟨t, ht, htm⟩ | ⟨f, hf, hfm⟩
      · have htin : t ∈ ts := List.mem_flatMap.2 ⟨evalCondSym c b, List.mem_map.2 ⟨b, hb, rfl⟩, ht⟩
        rcases hih.2.2 ⟨t, htin, htm⟩ with h1 | ⟨f', hf', hf'm⟩
        · exact Or.inl h1
        · exact Or.inr ⟨f', List.mem_append.2 (Or.inr hf'), hf'm⟩
      · exact Or.inr ⟨f, List.mem_append.2 (Or.inl (List.mem_flatMap.2
          ⟨evalCondSym c b, List.mem_map.2 ⟨b, hb, rfl⟩, hf⟩)), hfm⟩

theorem evalCondsSymFast_correct (km : RecentKeyMap) (cs : List Cond)
    (hcs : cs.all (isStatefulCond km) = true) (bs : List SymBranch) (p : Packet) (hv : p.valid) :
    (∀ b' ∈ (evalCondsSymFast cs bs).1, b'.mem km p →
      ∃ b ∈ bs, b.mem km p ∧ condsHold p cs (b.evalState km p) = true ∧
        b'.evalState km p = condsAfter p cs (b.evalState km p)) ∧
    (∀ b' ∈ (evalCondsSymFast cs bs).2, b'.mem km p →
      ∃ b ∈ bs, b.mem km p ∧ condsHold p cs (b.evalState km p) = false ∧
        b'.evalState km p = condsAfter p cs (b.evalState km p)) ∧
    ((∃ b ∈ bs, b.mem km p) →
      (∃ b' ∈ (evalCondsSymFast cs bs).1, b'.mem km p) ∨
      (∃ b' ∈ (evalCondsSymFast cs bs).2, b'.mem km p)) := by
  unfold evalCondsSymFast
  split
  · rename_i hst
    have hg : ∀ (s : State) (hp : p.headerValid),
        SymSet.mem (cs.foldl (fun a c => SymSet.inter a (compileCond c)) SymSet.univ)
          (StatelessPacket.ofPacket p hp) ↔ condsHold p cs s = true := fun s hp => by
      rw [mem_foldl_inter cs hst SymSet.univ p hp s]; simp [SymSet.mem_univ]
    have haft := condsAfter_stateless cs hst p
    refine ⟨?_, ?_, ?_⟩
    · intro b' hb' hm'
      unfold filterNonEmpty at hb'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hb').1
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hpkt0, hgm⟩ := (SymSet.mem_inter _ _ _).1 hpkt
      refine ⟨b, hb, ⟨hp, hpkt0, hmk, htk, hrc, hat, hst⟩, (hg _ hp).1 hgm, ?_⟩
      rw [haft]; rfl
    · intro b' hb' hm'
      unfold filterNonEmpty at hb'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hb').1
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      obtain ⟨hpkt0, hgm⟩ := (SymSet.mem_diff _ _ _).1 hpkt
      refine ⟨b, hb, ⟨hp, hpkt0, hmk, htk, hrc, hat, hst⟩, ?_, ?_⟩
      · cases h : condsHold p cs (b.evalState km p) with
        | false => rfl
        | true => exact absurd ((hg _ hp).2 h) hgm
      · rw [haft]; rfl
    · rintro ⟨b, hb, hp, hpkt, hmk, htk, hrc, hat, hst⟩
      by_cases hgm : SymSet.mem (cs.foldl (fun a c => SymSet.inter a (compileCond c)) SymSet.univ)
          (StatelessPacket.ofPacket p hp)
      · refine Or.inl ((mem_filterNonEmpty km _ p hv).2 ⟨_, List.mem_map.2 ⟨b, hb, rfl⟩,
          hp, (SymSet.mem_inter _ _ _).2 ⟨hpkt, hgm⟩, hmk, htk, hrc, hat, hst⟩)
      · exact Or.inr ((mem_filterNonEmpty km _ p hv).2 ⟨_, List.mem_map.2 ⟨b, hb, rfl⟩,
          hp, (SymSet.mem_diff _ _ _).2 ⟨hpkt, hgm⟩, hmk, htk, hrc, hat, hst⟩)
  · exact evalCondsSym_correct km cs hcs bs p hv

theorem applyUpdateSym_correct_marks (km : RecentKeyMap) (u : Update)
    (hu : MarkSym.isSupportedUpdate u = true) (b : SymBranch) (p : Packet) (hv : p.valid) :
    (∀ b' ∈ applyUpdateSym u b, b'.mem km p →
      b.mem km p ∧ b'.evalState km p = u.apply p (b.evalState km p)) ∧
    (b.mem km p → ∃ b' ∈ applyUpdateSym u b, b'.mem km p) := by
  have htrOf : ∀ hp : p.headerValid, (StatelessPacket.ofPacket p hp).toPacket.tracked = p.tracked :=
    fun _ => rfl
  cases u with
  | bump _ _ | setMember _ _ _ => simp [MarkSym.isSupportedUpdate] at hu
  | mark keep value =>
    unfold applyUpdateSym
    constructor
    · intro b' hb' hm'
      have hmem := (List.mem_filter.1 hb').1
      simp only [List.mem_singleton] at hmem; subst hmem
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
      rw [MarkSym.mem_applyUpdate] at hmk
      obtain ⟨h1, h2⟩ := MarkSym.applyUpdate_correct p.tracked (.mark keep value) hu b.marks p
        rfl p.mark p.connmark (b.evalState km p) rfl rfl
      refine ⟨⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩, ?_⟩
      exact state_eq_of_fields h1.symm h2.symm rfl rfl rfl
    · intro hbm
      apply (mem_filterNonEmpty km _ p hv).2
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hbm
      exact ⟨{ b with marks := b.marks.applyUpdate true (.mark keep value) },
        List.mem_singleton.2 rfl, hp, hpkt,
        by simpa using (MarkSym.mem_applyUpdate true (.mark keep value) b.marks p.mark p.connmark).2 hmk,
        htk, hrc, hat, hst⟩
  | connmark keep value | saveMark keep mask | restoreMark keep mask =>
    unfold applyUpdateSym
    constructor
    · intro b' hb' hm'
      have hmem := (List.mem_filter.1 hb').1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hEq | hEq
      · subst hEq
        obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
        obtain ⟨hpkt0, htr⟩ := (SymSet.mem_inter _ _ _).1 hpkt
        have htrp : p.tracked = true := by rw [← htrOf hp]; exact (SymBranch.mem_trackedPkts _).1 htr
        rw [MarkSym.mem_applyUpdate] at hmk
        obtain ⟨h1, h2⟩ := MarkSym.applyUpdate_correct true _ hu b.marks p htrp p.mark p.connmark (b.evalState km p) rfl rfl
        exact ⟨⟨hp, hpkt0, hmk, htk, hrc, hat, hst⟩, state_eq_of_fields h1.symm h2.symm rfl rfl rfl⟩
      · subst hEq
        obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
        obtain ⟨hpkt0, htr⟩ := (SymSet.mem_inter _ _ _).1 hpkt
        have htrp : p.tracked = false := by rw [← htrOf hp]; exact (SymBranch.mem_untrackedPkts _).1 htr
        rw [MarkSym.mem_applyUpdate] at hmk
        obtain ⟨h1, h2⟩ := MarkSym.applyUpdate_correct false _ hu b.marks p htrp p.mark p.connmark (b.evalState km p) rfl rfl
        exact ⟨⟨hp, hpkt0, hmk, htk, hrc, hat, hst⟩, state_eq_of_fields h1.symm h2.symm rfl rfl rfl⟩
    · intro hbm
      apply (mem_filterNonEmpty km _ p hv).2
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hbm
      cases htr : p.tracked
      · refine ⟨{ b with pkts := SymSet.inter b.pkts SymBranch.untrackedPkts,
                         marks := b.marks.applyUpdate false _ },
          List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), hp, ?_,
          by simpa using (MarkSym.mem_applyUpdate false _ b.marks p.mark p.connmark).2 hmk, htk, hrc, hat, hst⟩
        exact (SymSet.mem_inter _ _ _).2 ⟨hpkt, (SymBranch.mem_untrackedPkts _).2 (by rwa [htrOf hp])⟩
      · refine ⟨{ b with pkts := SymSet.inter b.pkts SymBranch.trackedPkts,
                         marks := b.marks.applyUpdate true _ },
          List.mem_cons_self, hp, ?_,
          by simpa using (MarkSym.mem_applyUpdate true _ b.marks p.mark p.connmark).2 hmk, htk, hrc, hat, hst⟩
        exact (SymSet.mem_inter _ _ _).2 ⟨hpkt, (SymBranch.mem_trackedPkts _).2 (by rwa [htrOf hp])⟩


/-- A SET target writes the membership of the element of the packet in one set. -/
theorem applyUpdateSym_setMember (km : RecentKeyMap) (n : Nat) (dims : List Bool) (add : Bool)
    (hdims : km.setDims n = dims) (b : SymBranch) (p : Packet) :
    (∀ b' ∈ applyUpdateSym (.setMember n dims add) b, b'.mem km p →
      b.mem km p ∧ b'.evalState km p = (Update.setMember n dims add).apply p (b.evalState km p)) ∧
    (b.mem km p → ∃ b' ∈ applyUpdateSym (.setMember n dims add) b, b'.mem km p) := by
  have hs : (b.sets.setEntry n ((b.sets.lookup n).write add)).mem km p ↔ b.sets.mem km p := by
    rw [SetSym.mem_setEntry]
    constructor
    · rintro ⟨h1, h2⟩ n'
      by_cases h : n' = n
      · subst h; exact h1
      · exact h2 n' h
    · intro h; exact ⟨h n, fun n' _ => h n'⟩
  have hstate : SymBranch.evalState km { b with sets := b.sets.setEntry n ((b.sets.lookup n).write add) } p =
      (Update.setMember n dims add).apply p (b.evalState km p) := by
    simp only [SymBranch.evalState, Update.apply, State.mk.injEq, true_and]
    funext n' k
    simp only [SetSym.evalSets]
    by_cases h : n' = n
    · subst h
      rw [SetSym.lookup_setEntry_same, hdims]
      by_cases hk : k = p.setKey n' dims <;> cases hok : p.setDimsOk n' dims <;>
        simp [hk, hok, SetBitSym.eval_write]
    · rw [SetSym.lookup_setEntry_ne _ _ _ _ h]
      simp [h]
  refine ⟨fun b' hb' hm' => ?_, fun hbm => ?_⟩
  · simp only [applyUpdateSym, List.mem_singleton] at hb'
    subst hb'
    obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm'
    exact ⟨⟨hp, hpkt, hmk, htk, hrc, hat, hs.1 hst⟩, hstate⟩
  · obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hbm
    exact ⟨_, List.mem_singleton.2 rfl, hp, hpkt, hmk, htk, hrc, hat, hs.2 hst⟩

theorem applyUpdateSym_correct (km : RecentKeyMap) (u : Update)
    (hu : isStatefulTarget km (.update u) = true) (b : SymBranch) (p : Packet) (hv : p.valid) :
    (∀ b' ∈ applyUpdateSym u b, b'.mem km p →
      b.mem km p ∧ b'.evalState km p = u.apply p (b.evalState km p)) ∧
    (b.mem km p → ∃ b' ∈ applyUpdateSym u b, b'.mem km p) := by
  cases u with
  | setMember n dims add =>
    simp only [isStatefulTarget, decide_eq_true_eq] at hu
    exact applyUpdateSym_setMember km n dims add hu b p
  | _ => exact applyUpdateSym_correct_marks km _ (by simpa [isStatefulTarget] using hu) b p hv

/-- Correctness invariant for `SymStatefulResult` relative to input `branches` and concrete `eval`. -/
structure SymStatefulResult.Correct (km : RecentKeyMap) (branches : List SymBranch)
    (res : SymStatefulResult) (eval : Packet → State → Result) : Prop where
  sound_decided : ∀ c ∈ res.decided, ∀ p : Packet, p.valid → c.1.mem km p →
    ∃ b ∈ branches, b.mem km p ∧ eval p (b.evalState km p) = (some c.2, c.1.evalState km p)
  sound_fall : ∀ b' ∈ res.fallthrough, ∀ p : Packet, p.valid → b'.mem km p →
    ∃ b ∈ branches, b.mem km p ∧ eval p (b.evalState km p) = (none, b'.evalState km p)
  cover : ∀ p : Packet, p.valid → (∃ b ∈ branches, b.mem km p) →
    (∃ c ∈ res.decided, c.1.mem km p) ∨ (∃ b' ∈ res.fallthrough, b'.mem km p)

/-! ### Header-only segments: correctness of the delegation -/

private theorem insertByPkts_sound (b : SymBranch) (gs : List (PacketSet × List SymBranch)) :
    ∀ g ∈ insertByPkts b gs, ∀ x ∈ g.2,
      (x = b ∧ g.1 = b.pkts) ∨ (∃ g' ∈ gs, g'.1 = g.1 ∧ x ∈ g'.2) := by
  induction gs with
  | nil =>
    intro g hg x hx
    simp only [insertByPkts, List.mem_singleton] at hg
    subst hg
    simp only [List.mem_singleton] at hx
    exact Or.inl ⟨hx, rfl⟩
  | cons g0 gs ih =>
    intro g hg x hx
    unfold insertByPkts at hg
    split at hg
    · next heq =>
      rcases List.mem_cons.1 hg with rfl | hg
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inl ⟨rfl, heq⟩
        · exact Or.inr ⟨g0, List.mem_cons_self, rfl, hx⟩
      · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, rfl, hx⟩
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact Or.inr ⟨g, List.mem_cons_self, rfl, hx⟩
      · rcases ih g hg x hx with h | ⟨g', hg', h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', h1, h2⟩

private theorem insertByPkts_self (b : SymBranch) (gs : List (PacketSet × List SymBranch)) :
    ∃ g ∈ insertByPkts b gs, b ∈ g.2 := by
  induction gs with
  | nil => exact ⟨_, List.mem_singleton.2 rfl, List.mem_singleton.2 rfl⟩
  | cons g0 gs ih =>
    unfold insertByPkts
    split
    · exact ⟨_, List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨g, hg, hb⟩ := ih
      exact ⟨g, List.mem_cons_of_mem _ hg, hb⟩

private theorem insertByPkts_keep (b : SymBranch) (gs : List (PacketSet × List SymBranch)) :
    ∀ g' ∈ gs, ∀ x ∈ g'.2, ∃ g ∈ insertByPkts b gs, x ∈ g.2 := by
  induction gs with
  | nil => intro g' hg'; cases hg'
  | cons g0 gs ih =>
    intro g' hg' x hx
    unfold insertByPkts
    split
    · rcases List.mem_cons.1 hg' with rfl | hg'
      · exact ⟨_, List.mem_cons_self, List.mem_cons_of_mem _ hx⟩
      · exact ⟨g', List.mem_cons_of_mem _ hg', hx⟩
    · rcases List.mem_cons.1 hg' with rfl | hg'
      · exact ⟨g', List.mem_cons_self, hx⟩
      · obtain ⟨g, hg, hxg⟩ := ih g' hg' x hx
        exact ⟨g, List.mem_cons_of_mem _ hg, hxg⟩

theorem groupByPkts_sound (bs : List SymBranch) :
    ∀ g ∈ groupByPkts bs, ∀ x ∈ g.2, x ∈ bs ∧ x.pkts = g.1 := by
  induction bs with
  | nil => intro g hg; cases hg
  | cons b bs ih =>
    intro g hg x hx
    rcases insertByPkts_sound b _ g hg x hx with ⟨rfl, h⟩ | ⟨g', hg', h1, h2⟩
    · exact ⟨List.mem_cons_self, h.symm⟩
    · obtain ⟨hm, hp⟩ := ih g' hg' x h2
      exact ⟨List.mem_cons_of_mem _ hm, hp.trans h1⟩

theorem groupByPkts_cover (bs : List SymBranch) :
    ∀ x ∈ bs, ∃ g ∈ groupByPkts bs, x ∈ g.2 := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact insertByPkts_self x _
    · obtain ⟨g', hg', hxg⟩ := ih x hx
      exact insertByPkts_keep b _ g' hg' x hxg

private theorem insertByEnv_sound (km : RecentKeyMap) (b : SymBranch) (gs : List SymBranch) :
    ∀ y ∈ insertByEnv b gs, ∀ p, y.mem km p →
      (b.mem km p ∧ b.evalState km p = y.evalState km p) ∨
      (∃ g ∈ gs, g.mem km p ∧ g.evalState km p = y.evalState km p) := by
  induction gs with
  | nil =>
    intro y hy p hm
    simp only [insertByEnv, List.mem_singleton] at hy
    subst hy
    exact Or.inl ⟨hm, rfl⟩
  | cons g0 gs ih =>
    intro y hy p hm
    unfold insertByEnv at hy
    split at hy
    · next hse =>
      rcases List.mem_cons.1 hy with rfl | hy
      · obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm
        rcases (SymSet.mem_union _ _ _).1 hpkt with h | h
        · exact Or.inr ⟨g0, List.mem_cons_self, ⟨hp, h, hmk, htk, hrc, hat, hst⟩, rfl⟩
        · refine Or.inl ?_
          rw [SymBranch.sameEnv_eq hse]
          exact ⟨⟨hp, h, hmk, htk, hrc, hat, hst⟩, rfl⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hm, rfl⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact Or.inr ⟨y, List.mem_cons_self, hm, rfl⟩
      · rcases ih y hy p hm with h | ⟨g, hg, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, h⟩

private theorem insertByEnv_cover (km : RecentKeyMap) (b : SymBranch) (gs : List SymBranch)
    (p : Packet) :
    (b.mem km p → ∃ y ∈ insertByEnv b gs, y.mem km p) ∧
    (∀ g ∈ gs, g.mem km p → ∃ y ∈ insertByEnv b gs, y.mem km p) := by
  induction gs with
  | nil =>
    exact ⟨fun hm => ⟨b, List.mem_singleton.2 rfl, hm⟩, fun g hg => by cases hg⟩
  | cons g0 gs ih =>
    unfold insertByEnv
    split
    · next hse =>
      refine ⟨?_, ?_⟩
      · intro hm
        rw [SymBranch.sameEnv_eq hse] at hm
        obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm
        exact ⟨_, List.mem_cons_self, hp, (SymSet.mem_union _ _ _).2 (Or.inr hpkt),
          hmk, htk, hrc, hat, hst⟩
      · intro g hg hm
        rcases List.mem_cons.1 hg with rfl | hg
        · obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm
          exact ⟨_, List.mem_cons_self, hp, (SymSet.mem_union _ _ _).2 (Or.inl hpkt),
            hmk, htk, hrc, hat, hst⟩
        · exact ⟨g, List.mem_cons_of_mem _ hg, hm⟩
    · refine ⟨?_, ?_⟩
      · intro hm
        obtain ⟨y, hy, hym⟩ := ih.1 hm
        exact ⟨y, List.mem_cons_of_mem _ hy, hym⟩
      · intro g hg hm
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨g, List.mem_cons_self, hm⟩
        · obtain ⟨y, hy, hym⟩ := ih.2 g hg hm
          exact ⟨y, List.mem_cons_of_mem _ hy, hym⟩

theorem mergeSameEnv_sound (km : RecentKeyMap) (bs : List SymBranch) :
    ∀ y ∈ mergeSameEnv bs, ∀ p, y.mem km p →
      ∃ b ∈ bs, b.mem km p ∧ b.evalState km p = y.evalState km p := by
  induction bs with
  | nil => intro y hy; cases hy
  | cons b bs ih =>
    intro y hy p hm
    rcases insertByEnv_sound km b _ y hy p hm with ⟨h1, h2⟩ | ⟨g, hg, hgm, hge⟩
    · exact ⟨b, List.mem_cons_self, h1, h2⟩
    · obtain ⟨b', hb', hbm, hbe⟩ := ih g hg p hgm
      exact ⟨b', List.mem_cons_of_mem _ hb', hbm, hbe.trans hge⟩

theorem mergeSameEnv_cover (km : RecentKeyMap) (bs : List SymBranch) (p : Packet) :
    (∃ b ∈ bs, b.mem km p) → ∃ y ∈ mergeSameEnv bs, y.mem km p := by
  induction bs with
  | nil => rintro ⟨b, hb, _⟩; cases hb
  | cons b bs ih =>
    rintro ⟨x, hx, hxm⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (insertByEnv_cover km x _ p).1 hxm
    · obtain ⟨y, hy, hym⟩ := ih ⟨x, hx, hxm⟩
      exact (insertByEnv_cover km b _ p).2 y hy hym

/-- A result that is correct for the merged branches is correct for the branches. -/
theorem SymStatefulResult.Correct.of_merge {km : RecentKeyMap} {bs : List SymBranch}
    {res : SymStatefulResult} {eval : Packet → State → Result}
    (h : SymStatefulResult.Correct km (mergeSameEnv bs) res eval) :
    SymStatefulResult.Correct km bs res eval := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc p hv hm
    obtain ⟨y, hy, hym, he⟩ := h.sound_decided c hc p hv hm
    obtain ⟨b, hb, hbm, hbe⟩ := mergeSameEnv_sound km bs y hy p hym
    exact ⟨b, hb, hbm, by rw [hbe]; exact he⟩
  · intro b' hb' p hv hm
    obtain ⟨y, hy, hym, he⟩ := h.sound_fall b' hb' p hv hm
    obtain ⟨b, hb, hbm, hbe⟩ := mergeSameEnv_sound km bs y hy p hym
    exact ⟨b, hb, hbm, by rw [hbe]; exact he⟩
  · intro p hv hex
    exact h.cover p hv (mergeSameEnv_cover km bs p hex)

/-- Evaluation of `seg ++ rem` is evaluation of `seg`, with `rem` as what comes after it. -/
theorem evalTail_append (call : ChainName → State → Result) (seg rem : List Rule)
    (tail : State → Result) (p : Packet) (s : State) :
    evalTail call (seg ++ rem) tail p s =
      evalTail call seg (fun t => evalTail call rem tail p t) p s := by
  induction seg generalizing s with
  | nil => rfl
  | cons r seg ih =>
    simp only [List.cons_append, evalTail]
    split
    · cases r.target with
      | accept => rfl
      | drop => rfl
      | reject => rfl
      | «continue» => exact ih _
      | update u => exact ih _
      | «return» => rfl
      | jump name =>
        dsimp only
        generalize call name (r.after p s) = x
        obtain ⟨o, t⟩ := x
        cases o with
        | none => exact ih _
        | some a => rfl
      | goto name => rfl
    · exact ih _

/-- Either evaluation reaches the end of the rules, in a state that does not depend on `tail`,
    or it stops before, with a result that does not depend on `tail`. With `return` turned into a
    verdict (`retToAccept`), the first case gives no verdict and the second one gives a verdict. -/
theorem evalTail_seg_cases (call : ChainName → State → Result) (rules : List Rule)
    (hng : ∀ r ∈ rules, ∀ n, r.target ≠ .goto n) (p : Packet) (s : State) :
    (∃ t, (∀ tail, evalTail call rules tail p s = tail t) ∧
      evalTail call (rules.map retToAccept) (fun t => (none, t)) p s = (none, t)) ∨
    (∃ res, (∀ tail, evalTail call rules tail p s = res) ∧
      (evalTail call (rules.map retToAccept) (fun t => (none, t)) p s).1 ≠ none) := by
  induction rules generalizing s with
  | nil => exact Or.inl ⟨s, fun _ => rfl, rfl⟩
  | cons r rest ih =>
    have ih' := ih (fun r hr => hng r (List.mem_cons_of_mem _ hr))
    have hm2 : (retToAccept r).matches p s = r.matches p s := by
      unfold retToAccept; split <;> rfl
    have ha2 : (retToAccept r).after p s = r.after p s := by
      unfold retToAccept; split <;> rfl
    by_cases hm : r.matches p s = true
    · cases ht : r.target with
      | accept =>
        have ht2 : (retToAccept r).target = .accept := by simp [retToAccept, ht]
        exact Or.inr ⟨(some .accept, r.after p s),
          fun tail => by simp only [evalTail, hm, ht, ↓reduceIte],
          by simp [evalTail, List.map_cons, hm2, hm, ht2]⟩
      | drop =>
        have ht2 : (retToAccept r).target = .drop := by simp [retToAccept, ht]
        exact Or.inr ⟨(some .drop, r.after p s),
          fun tail => by simp only [evalTail, hm, ht, ↓reduceIte],
          by simp [evalTail, List.map_cons, hm2, hm, ht2]⟩
      | reject =>
        have ht2 : (retToAccept r).target = .reject := by simp [retToAccept, ht]
        exact Or.inr ⟨(some .reject, r.after p s),
          fun tail => by simp only [evalTail, hm, ht, ↓reduceIte],
          by simp [evalTail, List.map_cons, hm2, hm, ht2]⟩
      | «return» =>
        have ht2 : (retToAccept r).target = .accept := by simp [retToAccept, ht]
        exact Or.inr ⟨(none, r.after p s),
          fun tail => by simp only [evalTail, hm, ht, ↓reduceIte],
          by simp [evalTail, List.map_cons, hm2, hm, ht2]⟩
      | goto name => exact absurd ht (hng r List.mem_cons_self name)
      | «continue» =>
        have ht2 : (retToAccept r).target = .continue := by simp [retToAccept, ht]
        rcases ih' (r.after p s) with ⟨t, h, hc⟩ | ⟨res, h, hc⟩
        · exact Or.inl ⟨t, fun tail => by simp only [evalTail, hm, ht, ↓reduceIte, h],
            by simp only [evalTail, List.map_cons, hm2, hm, ht2, ha2, ↓reduceIte, hc]⟩
        · exact Or.inr ⟨res, fun tail => by simp only [evalTail, hm, ht, ↓reduceIte, h],
            by simp only [evalTail, List.map_cons, hm2, hm, ht2, ha2, ↓reduceIte]; exact hc⟩
      | update u =>
        have ht2 : (retToAccept r).target = .update u := by simp [retToAccept, ht]
        rcases ih' (u.apply p (r.after p s)) with ⟨t, h, hc⟩ | ⟨res, h, hc⟩
        · exact Or.inl ⟨t, fun tail => by simp only [evalTail, hm, ht, ↓reduceIte, h],
            by simp only [evalTail, List.map_cons, hm2, hm, ht2, ha2, ↓reduceIte, hc]⟩
        · exact Or.inr ⟨res, fun tail => by simp only [evalTail, hm, ht, ↓reduceIte, h],
            by simp only [evalTail, List.map_cons, hm2, hm, ht2, ha2, ↓reduceIte]; exact hc⟩
      | jump name =>
        have ht2 : (retToAccept r).target = .jump name := by simp [retToAccept, ht]
        cases hcall : call name (r.after p s) with
        | mk o t =>
          cases o with
          | some a =>
            exact Or.inr ⟨(some a, t),
              fun tail => by simp only [evalTail, hm, ht, ↓reduceIte, hcall],
              by simp [evalTail, List.map_cons, hm2, hm, ht2, ha2, hcall]⟩
          | none =>
            rcases ih' t with ⟨t', h, hc⟩ | ⟨res, h, hc⟩
            · exact Or.inl ⟨t', fun tail => by simp only [evalTail, hm, ht, ↓reduceIte, hcall, h],
                by simp only [evalTail, List.map_cons, hm2, hm, ht2, ha2, ↓reduceIte, hcall, hc]⟩
            · exact Or.inr ⟨res, fun tail => by simp only [evalTail, hm, ht, ↓reduceIte, hcall, h],
                by simp only [evalTail, List.map_cons, hm2, hm, ht2, ha2, ↓reduceIte, hcall]
                   exact hc⟩
    · have hm' : r.matches p s = false := by
        cases h : r.matches p s with
        | false => rfl
        | true => exact absurd h hm
      rcases ih' (r.after p s) with ⟨t, h, hc⟩ | ⟨res, h, hc⟩
      · exact Or.inl ⟨t, fun tail => by
          simp only [evalTail, hm', Bool.false_eq_true, ↓reduceIte, h],
          by simp only [evalTail, List.map_cons, hm2, hm', ha2, Bool.false_eq_true, ↓reduceIte, hc]⟩
      · exact Or.inr ⟨res, fun tail => by
          simp only [evalTail, hm', Bool.false_eq_true, ↓reduceIte, h],
          by simp only [evalTail, List.map_cons, hm2, hm', ha2, Bool.false_eq_true, ↓reduceIte]
             exact hc⟩

/-- A header-only segment `E`, evaluated by the stateless evaluator (`run`): verdicts, packets
    that leave the chain on the way, and packets that reach the end of the segment (`eC` is the
    segment with `return` turned into a verdict), then the rest of the chain (`res`, `e2`) on the
    branches that reach the end of the segment. -/
theorem liftSeg_correct (km : RecentKeyMap)
    (E : (State → Result) → Packet → State → Result) (eC : Packet → State → Result)
    (hE : ∀ p s, (∃ t, (∀ tail, E tail p s = tail t) ∧ eC p s = (none, t)) ∨
      (∃ r, (∀ tail, E tail p s = r) ∧ (eC p s).1 ≠ none))
    {run : PacketSet → SymResult × SymResult × SymResult}
    (hA : ∀ dom, SymResult.Correct dom (run dom).1 (fun p s => E (fun t => (none, t)) p s))
    (hBs : ∀ dom sp, SymSet.mem (run dom).2.1.fallthrough sp → SymSet.mem dom sp)
    (hBf : ∀ dom (p : Packet) (hp : p.headerValid) (s : State),
      SymSet.mem (run dom).2.1.fallthrough (StatelessPacket.ofPacket p hp) →
      E (fun t => (some .accept, t)) p s = (none, s))
    (hBc : ∀ dom (p : Packet) (hp : p.headerValid) (s : State),
      SymSet.mem dom (StatelessPacket.ofPacket p hp) → (∀ tail, E tail p s = (none, s)) →
      SymSet.mem (run dom).2.1.fallthrough (StatelessPacket.ofPacket p hp))
    (hC : ∀ dom, SymResult.Correct dom (run dom).2.2 eC)
    (bs : List SymBranch) {res : SymStatefulResult} {e2 : Packet → State → Result}
    (hrem : SymStatefulResult.Correct km (liftSeg run bs).cont res e2) :
    SymStatefulResult.Correct km bs
      { decided := (liftSeg run bs).decided ++ res.decided
        fallthrough := (liftSeg run bs).exits ++ res.fallthrough }
      (fun p s => E (fun t => e2 p t) p s) := by
  -- the three outcomes of the segment, for a packet in a lifted piece
  have hdec : ∀ c ∈ (liftSeg run bs).decided, ∀ p : Packet, c.1.mem km p →
      ∃ b ∈ bs, b.mem km p ∧ c.1.evalState km p = b.evalState km p ∧
        ∀ tail, E tail p (b.evalState km p) = (some c.2, b.evalState km p) := by
    intro c hc p hm
    simp only [liftSeg, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨x, ⟨g, hg, rfl⟩, piece, hpiece, b, hb, rfl⟩ := hc
    obtain ⟨hbs, hpk⟩ := groupByPkts_sound bs g hg b hb
    obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm
    refine ⟨b, hbs, ⟨hp, ?_, hmk, htk, hrc, hat, hst⟩, rfl, ?_⟩
    · rw [hpk]; exact (hA g.1).sub_decided piece hpiece _ hpkt
    · have h := (hA g.1).sound_decided piece hpiece p hp (b.evalState km p) hpkt
      rcases hE p (b.evalState km p) with ⟨t, ht, _⟩ | ⟨r, hr, _⟩
      · rw [ht] at h; cases h
      · intro tail; rw [hr]; rw [hr] at h; exact h
  have hexit : ∀ b' ∈ (liftSeg run bs).exits, ∀ p : Packet, b'.mem km p →
      ∃ b ∈ bs, b.mem km p ∧ b'.evalState km p = b.evalState km p ∧
        ∀ tail, E tail p (b.evalState km p) = (none, b.evalState km p) := by
    intro b' hb' p hm
    simp only [liftSeg, List.mem_flatMap, List.mem_map] at hb'
    obtain ⟨x, ⟨g, hg, rfl⟩, hb'⟩ := hb'
    split at hb'
    · cases hb'
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      obtain ⟨hbs, hpk⟩ := groupByPkts_sound bs g hg b hb
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm
      refine ⟨b, hbs, ⟨hp, ?_, hmk, htk, hrc, hat, hst⟩, rfl, ?_⟩
      · rw [hpk]; exact hBs g.1 _ hpkt
      · have h := hBf g.1 p hp (b.evalState km p) hpkt
        rcases hE p (b.evalState km p) with ⟨t, ht, _⟩ | ⟨r, hr, _⟩
        · rw [ht] at h; cases h
        · intro tail; rw [hr]; rw [hr] at h; exact h
  have hcont : ∀ b' ∈ (liftSeg run bs).cont, ∀ p : Packet, b'.mem km p →
      ∃ b ∈ bs, b.mem km p ∧ b'.evalState km p = b.evalState km p ∧
        ∀ tail, E tail p (b.evalState km p) = tail (b.evalState km p) := by
    intro b' hb' p hm
    simp only [liftSeg, List.mem_flatMap, List.mem_map] at hb'
    obtain ⟨x, ⟨g, hg, rfl⟩, hb'⟩ := hb'
    split at hb'
    · cases hb'
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      obtain ⟨hbs, hpk⟩ := groupByPkts_sound bs g hg b hb
      obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm
      refine ⟨b, hbs, ⟨hp, ?_, hmk, htk, hrc, hat, hst⟩, rfl, ?_⟩
      · rw [hpk]; exact (hC g.1).sub_fall _ hpkt
      · have h := (hC g.1).sound_fall p hp (b.evalState km p) hpkt
        rcases hE p (b.evalState km p) with ⟨t, ht, hc⟩ | ⟨r, _, hc⟩
        · rw [h] at hc
          have hts : b.evalState km p = t := (Prod.mk.inj hc).2
          intro tail; rw [ht, hts]
        · rw [h] at hc; exact absurd rfl hc
  refine ⟨?_, ?_, ?_⟩
  · intro c hc p hv hm
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨b, hb, hbm, hst, he⟩ := hdec c hc p hm
      exact ⟨b, hb, hbm, by rw [he, hst]⟩
    · obtain ⟨u, hu, hum, he2⟩ := hrem.sound_decided c hc p hv hm
      obtain ⟨b, hb, hbm, hst, he⟩ := hcont u hu p hum
      refine ⟨b, hb, hbm, ?_⟩
      rw [he, ← hst]; exact he2
  · intro b' hb' p hv hm
    rcases List.mem_append.1 hb' with hb' | hb'
    · obtain ⟨b, hb, hbm, hst, he⟩ := hexit b' hb' p hm
      exact ⟨b, hb, hbm, by rw [he, hst]⟩
    · obtain ⟨u, hu, hum, he2⟩ := hrem.sound_fall b' hb' p hv hm
      obtain ⟨b, hb, hbm, hst, he⟩ := hcont u hu p hum
      refine ⟨b, hb, hbm, ?_⟩
      rw [he, ← hst]; exact he2
  · rintro p hv ⟨b, hb, hp, hpkt, hmk, htk, hrc, hat, hst⟩
    obtain ⟨g, hg, hbg⟩ := groupByPkts_cover bs b hb
    have hpk := (groupByPkts_sound bs g hg b hbg).2
    rw [hpk] at hpkt
    rcases (hA g.1).cover _ hpkt with ⟨piece, hpiece, hmem⟩ | hfall
    · refine Or.inl ⟨({ b with pkts := piece.1 }, piece.2), List.mem_append.2 (Or.inl ?_),
        hp, hmem, hmk, htk, hrc, hat, hst⟩
      simp only [liftSeg, List.mem_flatMap, List.mem_map]
      exact ⟨_, ⟨g, hg, rfl⟩, piece, hpiece, b, hbg, rfl⟩
    · have hmemB : SymSet.mem (run g.1).2.1.fallthrough (StatelessPacket.ofPacket p hp) ∨
          SymSet.mem (run g.1).2.2.fallthrough (StatelessPacket.ofPacket p hp) := by
        have h := (hA g.1).sound_fall p hp (b.evalState km p) hfall
        rcases hE p (b.evalState km p) with ⟨t, _, hc⟩ | ⟨r, hr, _⟩
        · rcases (hC g.1).cover _ hpkt with ⟨piece, hpiece, hmem⟩ | hfc
          · have h2 := (hC g.1).sound_decided piece hpiece p hp (b.evalState km p) hmem
            rw [hc] at h2; cases h2
          · exact Or.inr hfc
        · exact Or.inl (hBc g.1 p hp (b.evalState km p) hpkt
            fun tail => (hr tail).trans ((hr _).symm.trans h))
      rcases hmemB with hfb | hc
      · refine Or.inr ⟨{ b with pkts := (run g.1).2.1.fallthrough }, List.mem_append.2 (Or.inl ?_),
          hp, hfb, hmk, htk, hrc, hat, hst⟩
        simp only [liftSeg, List.mem_flatMap, List.mem_map]
        refine ⟨_, ⟨g, hg, rfl⟩, ?_⟩
        have hne : SymSet.isEmpty (run g.1).2.1.fallthrough = false :=
          (SymSet.isEmpty_false_iff _).2 ⟨_, hfb⟩
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map.2 ⟨b, hbg, rfl⟩
      · have hin : { b with pkts := (run g.1).2.2.fallthrough } ∈
            (liftSeg run bs).cont := by
          simp only [liftSeg, List.mem_flatMap, List.mem_map]
          refine ⟨_, ⟨g, hg, rfl⟩, ?_⟩
          have hne : SymSet.isEmpty (run g.1).2.2.fallthrough = false :=
            (SymSet.isEmpty_false_iff _).2 ⟨_, hc⟩
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact List.mem_map.2 ⟨b, hbg, rfl⟩
        rcases hrem.cover p hv ⟨_, hin, hp, hc, hmk, htk, hrc, hat, hst⟩ with ⟨c, hcd, hcmem⟩ | ⟨f, hf, hfm⟩
        · exact Or.inl ⟨c, List.mem_append.2 (Or.inr hcd), hcmem⟩
        · exact Or.inr ⟨f, List.mem_append.2 (Or.inr hf), hfm⟩

private theorem all_takeWhile_aux {α : Type} (f : α → Bool) (l : List α) :
    ∀ x ∈ l.takeWhile f, f x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    intro x hx
    unfold List.takeWhile at hx
    split at hx
    · next ha =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact ih x hx
    · cases hx

theorem isSegRule_stateless {okCall : ChainName → Bool} {r : Rule}
    (h : isSegRule okCall r = true) : isStatelessRule r = true := by
  unfold isSegRule at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem isSegRule_noGoto {okCall : ChainName → Bool} {r : Rule}
    (h : isSegRule okCall r = true) (n : ChainName) : r.target ≠ .goto n := by
  intro ht
  unfold isSegRule at h
  rw [ht] at h
  simp at h

theorem isSegRule_retToAccept {okCall : ChainName → Bool} {r : Rule}
    (h : isSegRule okCall r = true) : isSegRule okCall (retToAccept r) = true := by
  unfold retToAccept
  split
  · unfold isSegRule isStatelessRule at h ⊢
    simp only [Bool.and_eq_true] at h
    simp [h.1.1, isStatelessTarget]
  · exact h

/-! ### Pure chains: the stateless evaluator agrees with the full semantics -/

private theorem rules_all_of_all {cs : Chains} {f : Rule → Bool}
    (h : cs.all (fun c => c.2.all f) = true) (name : ChainName) :
    (cs.rules name).all f = true := by
  unfold Chains.rules
  induction cs with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.lookup]
    split
    · exact h.1
    · exact ih h.2

theorem pureSub_rules (chains : Chains) (S : List ChainName) (name : ChainName)
    (h : S.contains name = true) : (pureSub chains S).rules name = chains.rules name := by
  unfold Chains.rules pureSub
  induction chains with
  | nil => rfl
  | cons e rest ih =>
    by_cases hk : name = e.1
    · subst hk
      simp only [List.filter_cons, h, ↓reduceIte, List.lookup, beq_self_eq_true]
    · have hne : (name == e.1) = false := by simpa using hk
      simp only [List.filter_cons]
      split
      · simp only [List.lookup, hne]; exact ih
      · simp only [List.lookup, hne]; exact ih

theorem pureClosed_stateless {chains : Chains} {S : List ChainName}
    (hcl : pureClosed chains S = true) : isStatelessChains (pureSub chains S) = true := by
  unfold pureClosed at hcl
  unfold isStatelessChains isStatelessRules
  rw [List.all_eq_true] at hcl ⊢
  intro c hc
  have := hcl c hc
  rw [List.all_eq_true] at this ⊢
  intro r hr
  have h := this r hr
  simp only [isPureRule, Bool.and_eq_true] at h
  exact h.1

theorem pureClosed_rules {chains : Chains} {S : List ChainName}
    (hcl : pureClosed chains S = true) (name : ChainName) (h : S.contains name = true) :
    ∀ r ∈ chains.rules name, isPureRule S r = true := by
  rw [← pureSub_rules chains S name h]
  exact List.all_eq_true.1 (rules_all_of_all hcl name)

theorem pureNames_closed (chains : Chains) : pureClosed chains (pureNames chains) = true := by
  unfold pureNames
  dsimp only
  split
  · assumption
  · simp [pureClosed, pureSub]

/-- `evalTail` only depends on the results of the chains that its rules call. -/
theorem evalTail_congr_call (c1 c2 : ChainName → State → Result) (rules : List Rule)
    (tail : State → Result) (p : Packet)
    (h : ∀ r ∈ rules, ∀ n, (r.target = .jump n ∨ r.target = .goto n) → ∀ s, c1 n s = c2 n s)
    (s : State) : evalTail c1 rules tail p s = evalTail c2 rules tail p s := by
  induction rules generalizing s with
  | nil => rfl
  | cons r rest ih =>
    have ih' := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have hr := h r List.mem_cons_self
    simp only [evalTail]
    split
    · cases ht : r.target with
      | accept => rfl
      | drop => rfl
      | reject => rfl
      | «continue» => exact ih' _
      | update u => exact ih' _
      | «return» => rfl
      | jump name =>
        dsimp only
        rw [hr name (Or.inl ht)]
        generalize c2 name (r.after p s) = x
        obtain ⟨o, t⟩ := x
        cases o with
        | none => exact ih' _
        | some a => rfl
      | goto name => exact hr name (Or.inr ht) _
    · exact ih' _

private theorem targetIn_call {S : List ChainName} {r : Rule} (h : targetIn S r.target = true)
    (n : ChainName) (hn : r.target = .jump n ∨ r.target = .goto n) : S.contains n = true := by
  rcases hn with hn | hn <;> (rw [hn] at h; exact h)

/-- On a closed set of pure chains, the restricted chain table gives the same results. -/
theorem evalCalled_pure {chains : Chains} {S : List ChainName}
    (hcl : pureClosed chains S = true) (p : Packet) :
    ∀ (depth : Nat) (name : ChainName), S.contains name = true → ∀ s,
      evalCalled (pureSub chains S) p depth name s = evalCalled chains p depth name s
  | 0, _, _, _ => rfl
  | depth + 1, name, hname, s => by
    unfold evalCalled
    rw [pureSub_rules chains S name hname]
    apply evalTail_congr_call
    intro r hr n hn s'
    have hp := pureClosed_rules hcl name hname r hr
    simp only [isPureRule, Bool.and_eq_true] at hp
    exact evalCalled_pure hcl p depth n (targetIn_call hp.2 n hn) s'

/-- The stateless evaluator is correct on a header-only segment that only calls pure chains. -/
theorem symEvalRules_seg_correct {chains : Chains} {S : List ChainName}
    (hcl : pureClosed chains S = true) (depth : Nat) (seg : List Rule)
    (hseg : seg.all (isSegRule S.contains) = true) (dom : PacketSet) :
    SymResult.Correct dom (symEvalRules (symEvalCalled (pureSub chains S) depth) seg dom)
      (fun p s => evalTail (evalCalled chains p depth) seg (fun t => (none, t)) p s) := by
  rw [List.all_eq_true] at hseg
  have hst : isStatelessRules seg = true := by
    unfold isStatelessRules
    rw [List.all_eq_true]
    exact fun r hr => isSegRule_stateless (hseg r hr)
  have h := symEvalRules_correct (symEvalCalled (pureSub chains S) depth)
    (fun p => evalCalled (pureSub chains S) p depth)
    (symEvalCalled_correct (pureSub chains S) (pureClosed_stateless hcl) depth) seg hst dom
  have heq : (fun p s => evalTail (evalCalled chains p depth) seg (fun t => (none, t)) p s) =
      (fun p s => evalTail (evalCalled (pureSub chains S) p depth) seg
        (fun t => (none, t)) p s) := by
    funext p s
    apply evalTail_congr_call
    intro r hr n hn s'
    have hs := hseg r hr
    unfold isSegRule at hs
    simp only [Bool.and_eq_true] at hs
    rcases hn with hn | hn
    · rw [hn] at hs
      exact (evalCalled_pure hcl p depth n hs.2 s').symm
    · rw [hn] at hs
      exact absurd hs.2 (by simp)
  rw [heq]
  exact h

theorem map_retToAccept_of_noRet (seg : List Rule) (h : seg.any isRetRule = false) :
    seg.map retToAccept = seg := by
  induction seg with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.map_cons, ih h.2]
    congr 1
    have hr := h.1
    unfold isRetRule at hr
    unfold retToAccept
    split
    · next ht => rw [ht] at hr; cases hr
    · rfl

/-- What `liftSeg_correct` needs from the three evaluations of a segment. -/
theorem segRuns_spec (okCall : ChainName → Bool) (scall : ChainName → PacketSet → SymResult)
    (ccall : Packet → ChainName → State → Result)
    (hscall : ∀ seg, seg.all (isSegRule okCall) = true → ∀ dom,
      SymResult.Correct dom (symEvalRules scall seg dom)
        (fun p s => evalTail (ccall p) seg (fun t => (none, t)) p s))
    (seg : List Rule) (hseg : seg.all (isSegRule okCall) = true) (dom : PacketSet) :
    SymResult.Correct dom (segRuns scall seg dom).1
      (fun p s => evalTail (ccall p) seg (fun t => (none, t)) p s) ∧
    SymResult.Correct dom (segRuns scall seg dom).2.2
      (fun p s => evalTail (ccall p) (seg.map retToAccept) (fun t => (none, t)) p s) ∧
    (∀ sp, SymSet.mem (segRuns scall seg dom).2.1.fallthrough sp → SymSet.mem dom sp) ∧
    (∀ (p : Packet) (hp : p.headerValid) (s : State),
      SymSet.mem (segRuns scall seg dom).2.1.fallthrough (StatelessPacket.ofPacket p hp) →
      evalTail (ccall p) seg (fun t => (some .accept, t)) p s = (none, s)) ∧
    (∀ (p : Packet) (hp : p.headerValid) (s : State),
      SymSet.mem dom (StatelessPacket.ofPacket p hp) →
      (∀ tail, evalTail (ccall p) seg tail p s = (none, s)) →
      SymSet.mem (segRuns scall seg dom).2.1.fallthrough (StatelessPacket.ofPacket p hp)) := by
  unfold segRuns
  dsimp only
  split
  · have hsegB : (seg ++ [segSentinel]).all (isSegRule okCall) = true := by
      rw [List.all_append, hseg]; rfl
    have hsegC : (seg.map retToAccept).all (isSegRule okCall) = true := by
      rw [List.all_eq_true] at hseg ⊢
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact isSegRule_retToAccept (hseg y hy)
    have hB : SymResult.Correct dom (symEvalRules scall (seg ++ [segSentinel]) dom)
        (fun p s => evalTail (ccall p) seg (fun t => (some .accept, t)) p s) := by
      have h := hscall _ hsegB dom
      have heq : (fun p s => evalTail (ccall p) (seg ++ [segSentinel]) (fun t => (none, t)) p s) =
          (fun p s => evalTail (ccall p) seg (fun t => (some .accept, t)) p s) := by
        funext p s
        rw [evalTail_append]
        rfl
      rw [heq] at h
      exact h
    refine ⟨hscall _ hseg dom, hscall _ hsegC dom, hB.sub_fall, hB.sound_fall, ?_⟩
    intro p hp s hdom hall
    rcases hB.cover _ hdom with ⟨piece, hpiece, hmem⟩ | hfb
    · have h2 := hB.sound_decided piece hpiece p hp s hmem
      rw [hall] at h2; cases h2
    · exact hfb
  · next hret =>
    have hmap : seg.map retToAccept = seg :=
      map_retToAccept_of_noRet seg (by simpa using hret)
    refine ⟨hscall _ hseg dom, by rw [hmap]; exact hscall _ hseg dom,
      fun _ h => (SymSet.mem_empty _ h).elim, fun _ _ _ h => (SymSet.mem_empty _ h).elim, ?_⟩
    intro p hp s _ hall
    exfalso
    rcases evalTail_seg_cases (ccall p) seg
        (fun x hx => isSegRule_noGoto (List.all_eq_true.1 hseg x hx)) p s with
      ⟨t, ht, _⟩ | ⟨res, _, hc⟩
    · have h := ht (fun _ => (some .accept, s))
      rw [hall] at h; cases h
    · rw [hmap, hall] at hc; exact hc rfl

theorem symEvalStatefulRules_correct (km : RecentKeyMap)
    (okCall : ChainName → Bool) (scall : ChainName → PacketSet → SymResult)
    (call : ChainName → List SymBranch → SymStatefulResult)
    (ccall : Packet → ChainName → State → Result)
    (hscall : ∀ seg, seg.all (isSegRule okCall) = true → ∀ dom,
      SymResult.Correct dom (symEvalRules scall seg dom)
        (fun p s => evalTail (ccall p) seg (fun t => (none, t)) p s))
    (hcall : ∀ name bs, SymStatefulResult.Correct km bs (call name bs) (fun p s => ccall p name s))
    (rules : List Rule) (hrules : isStatefulRules km rules = true) (branches : List SymBranch) :
    SymStatefulResult.Correct km branches (symEvalStatefulRules okCall scall call rules branches)
      (fun p s => evalTail (ccall p) rules (fun t => (none, t)) p s) := by
  induction hn : rules.length using Nat.strongRecOn generalizing rules branches with
  | _ n IH =>
  cases rules with
  | nil =>
    unfold symEvalStatefulRules
    split
    · next hemp =>
      have hnil : branches = [] := List.isEmpty_iff.1 hemp
      subst hnil
      exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ ⟨_, h, _⟩ => by cases h)⟩
    · exact ⟨(fun _ h => by cases h),
             fun b' hb' p _ hm => ⟨b', hb', hm, rfl⟩,
             fun _ _ h => Or.inr h⟩
  | cons r rest =>
    subst hn
    have ih : ∀ (hrest : isStatefulRules km rest = true) (bs : List SymBranch),
        SymStatefulResult.Correct km bs (symEvalStatefulRules okCall scall call rest bs)
          (fun p s => evalTail (ccall p) rest (fun t => (none, t)) p s) :=
      fun hrest bs => IH rest.length (by simp) rest hrest bs rfl
    have hrulesAll := hrules
    simp only [isStatefulRules, List.all_cons, Bool.and_eq_true] at hrules
    obtain ⟨hr, hrest⟩ := hrules
    simp only [isStatefulRule, Bool.and_eq_true] at hr
    obtain ⟨hconds, htarget⟩ := hr
    unfold symEvalStatefulRules
    split
    · next hemp =>
      have hnil : branches = [] := List.isEmpty_iff.1 hemp
      subst hnil
      exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ ⟨_, h, _⟩ => by cases h)⟩
    · dsimp only
      refine SymStatefulResult.Correct.of_merge ?_
      generalize mergeSameEnv branches = branches
      split
      · next hseg =>
        have hsegAll : (r :: rest.takeWhile (isSegRule okCall)).all (isSegRule okCall) = true := by
          simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true]
          exact ⟨hseg, fun x hx => all_takeWhile_aux _ _ x hx⟩
        have hremRules : isStatefulRules km (rest.dropWhile (isSegRule okCall)) = true := by
          unfold isStatefulRules
          rw [List.all_eq_true] at hrest ⊢
          exact fun x hx => hrest x ((List.dropWhile_sublist _).subset hx)
        have hrem := IH (rest.dropWhile (isSegRule okCall)).length
          (Nat.lt_succ_of_le (List.dropWhile_sublist _).length_le) _ hremRules
          (liftSeg (segRuns scall (r :: rest.takeWhile (isSegRule okCall))) branches).cont rfl
        have hspec := segRuns_spec okCall scall ccall hscall _ hsegAll
        have hseq := liftSeg_correct km
          (fun tail p s => evalTail (ccall p) (r :: rest.takeWhile (isSegRule okCall)) tail p s)
          (fun p s => evalTail (ccall p)
            ((r :: rest.takeWhile (isSegRule okCall)).map retToAccept) (fun t => (none, t)) p s)
          (fun p s => evalTail_seg_cases (ccall p) _
            (fun x hx => isSegRule_noGoto (List.all_eq_true.1 hsegAll x hx)) p s)
          (fun dom => (hspec dom).1) (fun dom => (hspec dom).2.2.1)
          (fun dom => (hspec dom).2.2.2.1) (fun dom => (hspec dom).2.2.2.2)
          (fun dom => (hspec dom).2.1) branches hrem
        have heq : (fun p s => evalTail (ccall p) (r :: rest) (fun t => (none, t)) p s) =
            (fun p s => evalTail (ccall p) (r :: rest.takeWhile (isSegRule okCall))
              (fun t => evalTail (ccall p) (rest.dropWhile (isSegRule okCall))
                (fun t => (none, t)) p t) p s) := by
          funext p s
          rw [← evalTail_append]
          simp only [List.cons_append, List.takeWhile_append_dropWhile]
        rw [heq]
        exact hseq
      let matched := (evalCondsSymFast r.conds branches).1
      let unmatched := (evalCondsSymFast r.conds branches).2
      have hcs := fun p hv => evalCondsSymFast_correct km r.conds hconds branches p hv
      cases ht : r.target with
      | accept =>
        have hres := ih hrest unmatched
        refine ⟨?_, ?_, ?_⟩
        · intro c hc p hv hm
          rcases List.mem_append.1 hc with hc | hc
          · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hc
            obtain ⟨b, hb, hbm, hmatch, hafter⟩ := (hcs p hv).1 b' hb' hm
            refine ⟨b, hb, hbm, ?_⟩
            simp [evalTail, Rule.matches, Rule.after, hmatch, ht, hafter]
          · obtain ⟨u, hu, hum, hact⟩ := hres.sound_decided c hc p hv hm
            obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 u hu hum
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
            exact hact
        · intro b' hb' p hv hm
          obtain ⟨u, hu, hum, hfall⟩ := hres.sound_fall b' hb' p hv hm
          obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 u hu hum
          refine ⟨b, hb, hbm, ?_⟩
          simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
          exact hfall
        · intro p hv hbm
          rcases (hcs p hv).2.2 hbm with ⟨m, hm, hmm⟩ | ⟨u, hu, hum⟩
          · exact Or.inl ⟨(m, .accept), List.mem_append.2 (Or.inl (List.mem_map.2 ⟨m, hm, rfl⟩)), hmm⟩
          · rcases hres.cover p hv ⟨u, hu, hum⟩ with ⟨c, hc, hcm⟩ | hf
            · exact Or.inl ⟨c, List.mem_append.2 (Or.inr hc), hcm⟩
            · exact Or.inr hf
      | drop =>
        have hres := ih hrest unmatched
        refine ⟨?_, ?_, ?_⟩
        · intro c hc p hv hm
          rcases List.mem_append.1 hc with hc | hc
          · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hc
            obtain ⟨b, hb, hbm, hmatch, hafter⟩ := (hcs p hv).1 b' hb' hm
            refine ⟨b, hb, hbm, ?_⟩
            simp [evalTail, Rule.matches, Rule.after, hmatch, ht, hafter]
          · obtain ⟨u, hu, hum, hact⟩ := hres.sound_decided c hc p hv hm
            obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 u hu hum
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
            exact hact
        · intro b' hb' p hv hm
          obtain ⟨u, hu, hum, hfall⟩ := hres.sound_fall b' hb' p hv hm
          obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 u hu hum
          refine ⟨b, hb, hbm, ?_⟩
          simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
          exact hfall
        · intro p hv hbm
          rcases (hcs p hv).2.2 hbm with ⟨m, hm, hmm⟩ | ⟨u, hu, hum⟩
          · exact Or.inl ⟨(m, .drop), List.mem_append.2 (Or.inl (List.mem_map.2 ⟨m, hm, rfl⟩)), hmm⟩
          · rcases hres.cover p hv ⟨u, hu, hum⟩ with ⟨c, hc, hcm⟩ | hf
            · exact Or.inl ⟨c, List.mem_append.2 (Or.inr hc), hcm⟩
            · exact Or.inr hf
      | reject =>
        have hres := ih hrest unmatched
        refine ⟨?_, ?_, ?_⟩
        · intro c hc p hv hm
          rcases List.mem_append.1 hc with hc | hc
          · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hc
            obtain ⟨b, hb, hbm, hmatch, hafter⟩ := (hcs p hv).1 b' hb' hm
            refine ⟨b, hb, hbm, ?_⟩
            simp [evalTail, Rule.matches, Rule.after, hmatch, ht, hafter]
          · obtain ⟨u, hu, hum, hact⟩ := hres.sound_decided c hc p hv hm
            obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 u hu hum
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
            exact hact
        · intro b' hb' p hv hm
          obtain ⟨u, hu, hum, hfall⟩ := hres.sound_fall b' hb' p hv hm
          obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 u hu hum
          refine ⟨b, hb, hbm, ?_⟩
          simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
          exact hfall
        · intro p hv hbm
          rcases (hcs p hv).2.2 hbm with ⟨m, hm, hmm⟩ | ⟨u, hu, hum⟩
          · exact Or.inl ⟨(m, .reject), List.mem_append.2 (Or.inl (List.mem_map.2 ⟨m, hm, rfl⟩)), hmm⟩
          · rcases hres.cover p hv ⟨u, hu, hum⟩ with ⟨c, hc, hcm⟩ | hf
            · exact Or.inl ⟨c, List.mem_append.2 (Or.inr hc), hcm⟩
            · exact Or.inr hf
      | «continue» =>
        have hres := ih hrest (matched ++ unmatched)
        refine ⟨?_, ?_, ?_⟩
        · intro c hc p hv hm
          obtain ⟨x, hx, hxm, hact⟩ := hres.sound_decided c hc p hv hm
          rcases List.mem_append.1 hx with hm' | hu'
          · obtain ⟨b, hb, hbm, hmatch, hafter⟩ := (hcs p hv).1 x hm' hxm
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hmatch, ht, ↓reduceIte, ← hafter]
            exact hact
          · obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 x hu' hxm
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
            exact hact
        · intro b' hb' p hv hm
          obtain ⟨x, hx, hxm, hfall⟩ := hres.sound_fall b' hb' p hv hm
          rcases List.mem_append.1 hx with hm' | hu'
          · obtain ⟨b, hb, hbm, hmatch, hafter⟩ := (hcs p hv).1 x hm' hxm
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hmatch, ht, ↓reduceIte, ← hafter]
            exact hfall
          · obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 x hu' hxm
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
            exact hfall
        · intro p hv hbm
          rcases (hcs p hv).2.2 hbm with ⟨m, hm, hmm⟩ | ⟨u, hu, hum⟩
          · exact hres.cover p hv ⟨m, List.mem_append.2 (Or.inl hm), hmm⟩
          · exact hres.cover p hv ⟨u, List.mem_append.2 (Or.inr hu), hum⟩
      | update u =>
        have hu : isStatefulTarget km (.update u) = true := by rw [← ht]; exact htarget
        let updated := matched.flatMap (applyUpdateSym u)
        have hres := ih hrest (updated ++ unmatched)
        refine ⟨?_, ?_, ?_⟩
        · intro c hc p hv hm
          obtain ⟨x, hx, hxm, hact⟩ := hres.sound_decided c hc p hv hm
          rcases List.mem_append.1 hx with hup | hu'
          · obtain ⟨m, hm', hxIn⟩ := List.mem_flatMap.1 hup
            obtain ⟨hmm, hstU⟩ := (applyUpdateSym_correct km u hu m p hv).1 x hxIn hxm
            obtain ⟨b, hb, hbm, hmatch, hafter⟩ := (hcs p hv).1 m hm' hmm
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hmatch, ht, ↓reduceIte, ← hafter, ← hstU]
            exact hact
          · obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 x hu' hxm
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
            exact hact
        · intro b' hb' p hv hm
          obtain ⟨x, hx, hxm, hfall⟩ := hres.sound_fall b' hb' p hv hm
          rcases List.mem_append.1 hx with hup | hu'
          · obtain ⟨m, hm', hxIn⟩ := List.mem_flatMap.1 hup
            obtain ⟨hmm, hstU⟩ := (applyUpdateSym_correct km u hu m p hv).1 x hxIn hxm
            obtain ⟨b, hb, hbm, hmatch, hafter⟩ := (hcs p hv).1 m hm' hmm
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hmatch, ht, ↓reduceIte, ← hafter, ← hstU]
            exact hfall
          · obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 x hu' hxm
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
            exact hfall
        · intro p hv hbm
          rcases (hcs p hv).2.2 hbm with ⟨m, hm, hmm⟩ | ⟨u', hu', hum⟩
          · obtain ⟨x, hx, hxm⟩ := (applyUpdateSym_correct km u hu m p hv).2 hmm
            exact hres.cover p hv ⟨x, List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨m, hm, hx⟩)), hxm⟩
          · exact hres.cover p hv ⟨u', List.mem_append.2 (Or.inr hu'), hum⟩
      | «return» =>
        have hres := ih hrest unmatched
        refine ⟨?_, ?_, ?_⟩
        · intro c hc p hv hm
          obtain ⟨u, hu, hum, hact⟩ := hres.sound_decided c hc p hv hm
          obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 u hu hum
          refine ⟨b, hb, hbm, ?_⟩
          simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
          exact hact
        · intro b' hb' p hv hm
          rcases List.mem_append.1 hb' with hm' | hf
          · obtain ⟨b, hb, hbm, hmatch, hafter⟩ := (hcs p hv).1 b' hm' hm
            refine ⟨b, hb, hbm, ?_⟩
            simp [evalTail, Rule.matches, Rule.after, hmatch, ht, hafter]
          · obtain ⟨u, hu, hum, hfall⟩ := hres.sound_fall b' hf p hv hm
            obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 u hu hum
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
            exact hfall
        · intro p hv hbm
          rcases (hcs p hv).2.2 hbm with ⟨m, hm, hmm⟩ | ⟨u, hu, hum⟩
          · exact Or.inr ⟨m, List.mem_append.2 (Or.inl hm), hmm⟩
          · rcases hres.cover p hv ⟨u, hu, hum⟩ with hdec | ⟨f, hf, hfm⟩
            · exact Or.inl hdec
            · exact Or.inr ⟨f, List.mem_append.2 (Or.inr hf), hfm⟩
      | jump name =>
        let sub := call name matched
        have hsub := hcall name matched
        have hres := ih hrest (sub.fallthrough ++ unmatched)
        refine ⟨?_, ?_, ?_⟩
        · intro c hc p hv hm
          rcases List.mem_append.1 hc with hc | hc
          · obtain ⟨m, hm', hmm, hsubAct⟩ := hsub.sound_decided c hc p hv hm
            obtain ⟨b, hb, hbm, hmatch, hafter⟩ := (hcs p hv).1 m hm' hmm
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hmatch, ht, ↓reduceIte, ← hafter]
            cases hcc : ccall p name (m.evalState km p) with
            | mk act st =>
              simp only [hcc] at hsubAct
              cases act with
              | none => cases hsubAct
              | some a => simpa using hsubAct
          · obtain ⟨x, hx, hxm, hact⟩ := hres.sound_decided c hc p hv hm
            rcases List.mem_append.1 hx with hsf | hu
            · obtain ⟨m, hm', hmm, hsubFall⟩ := hsub.sound_fall x hsf p hv hxm
              obtain ⟨b, hb, hbm, hmatch, hafter⟩ := (hcs p hv).1 m hm' hmm
              refine ⟨b, hb, hbm, ?_⟩
              simp only [evalTail, Rule.matches, Rule.after, hmatch, ht, ↓reduceIte, ← hafter, hsubFall]
              exact hact
            · obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 x hu hxm
              refine ⟨b, hb, hbm, ?_⟩
              simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
              exact hact
        · intro b' hb' p hv hm
          obtain ⟨x, hx, hxm, hfall⟩ := hres.sound_fall b' hb' p hv hm
          rcases List.mem_append.1 hx with hsf | hu
          · obtain ⟨m, hm', hmm, hsubFall⟩ := hsub.sound_fall x hsf p hv hxm
            obtain ⟨b, hb, hbm, hmatch, hafter⟩ := (hcs p hv).1 m hm' hmm
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hmatch, ht, ↓reduceIte, ← hafter, hsubFall]
            exact hfall
          · obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 x hu hxm
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
            exact hfall
        · intro p hv hbm
          rcases (hcs p hv).2.2 hbm with ⟨m, hm, hmm⟩ | ⟨u, hu, hum⟩
          · rcases hsub.cover p hv ⟨m, hm, hmm⟩ with ⟨c, hc, hcm⟩ | ⟨f, hf, hfm⟩
            · exact Or.inl ⟨c, List.mem_append.2 (Or.inl hc), hcm⟩
            · rcases hres.cover p hv ⟨f, List.mem_append.2 (Or.inl hf), hfm⟩ with ⟨c, hc, hcm⟩ | hfall
              · exact Or.inl ⟨c, List.mem_append.2 (Or.inr hc), hcm⟩
              · exact Or.inr hfall
          · rcases hres.cover p hv ⟨u, List.mem_append.2 (Or.inr hu), hum⟩ with ⟨c, hc, hcm⟩ | hfall
            · exact Or.inl ⟨c, List.mem_append.2 (Or.inr hc), hcm⟩
            · exact Or.inr hfall
      | goto name =>
        let sub := call name matched
        have hsub := hcall name matched
        have hres := ih hrest unmatched
        refine ⟨?_, ?_, ?_⟩
        · intro c hc p hv hm
          rcases List.mem_append.1 hc with hc | hc
          · obtain ⟨m, hm', hmm, hsubAct⟩ := hsub.sound_decided c hc p hv hm
            obtain ⟨b, hb, hbm, hmatch, hafter⟩ := (hcs p hv).1 m hm' hmm
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hmatch, ht, ↓reduceIte, ← hafter]
            exact hsubAct
          · obtain ⟨u, hu, hum, hact⟩ := hres.sound_decided c hc p hv hm
            obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 u hu hum
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
            exact hact
        · intro b' hb' p hv hm
          rcases List.mem_append.1 hb' with hsf | hrf
          · obtain ⟨m, hm', hmm, hsubFall⟩ := hsub.sound_fall b' hsf p hv hm
            obtain ⟨b, hb, hbm, hmatch, hafter⟩ := (hcs p hv).1 m hm' hmm
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hmatch, ht, ↓reduceIte, ← hafter]
            exact hsubFall
          · obtain ⟨u, hu, hum, hfall⟩ := hres.sound_fall b' hrf p hv hm
            obtain ⟨b, hb, hbm, hnomatch, hafter⟩ := (hcs p hv).2.1 u hu hum
            refine ⟨b, hb, hbm, ?_⟩
            simp only [evalTail, Rule.matches, Rule.after, hnomatch, Bool.false_eq_true, ↓reduceIte, ← hafter]
            exact hfall
        · intro p hv hbm
          rcases (hcs p hv).2.2 hbm with ⟨m, hm, hmm⟩ | ⟨u, hu, hum⟩
          · rcases hsub.cover p hv ⟨m, hm, hmm⟩ with ⟨c, hc, hcm⟩ | ⟨f, hf, hfm⟩
            · exact Or.inl ⟨c, List.mem_append.2 (Or.inl hc), hcm⟩
            · exact Or.inr ⟨f, List.mem_append.2 (Or.inl hf), hfm⟩
          · rcases hres.cover p hv ⟨u, hu, hum⟩ with ⟨c, hc, hcm⟩ | ⟨f, hf, hfm⟩
            · exact Or.inl ⟨c, List.mem_append.2 (Or.inr hc), hcm⟩
            · exact Or.inr ⟨f, List.mem_append.2 (Or.inr hf), hfm⟩

theorem isStatefulRules_lookup {km : RecentKeyMap} {chains : Chains}
    (hcs : isStatefulChains km chains = true) (name : ChainName) :
    isStatefulRules km (chains.rules name) = true := by
  unfold Chains.rules
  induction chains with
  | nil => rfl
  | cons entry rest ih =>
    simp only [isStatefulChains, List.all_cons, Bool.and_eq_true] at hcs
    simp only [List.lookup]
    split
    · exact hcs.1
    · exact ih hcs.2

theorem symEvalStatefulCalled_correct (km : RecentKeyMap) (chains : Chains)
    (hcs : isStatefulChains km chains = true) (S : List ChainName)
    (hcl : pureClosed chains S = true) :
    ∀ (depth : Nat) (name : ChainName) (branches : List SymBranch),
      SymStatefulResult.Correct km branches (symEvalStatefulCalled chains S depth name branches)
        (fun p s => evalCalled chains p depth name s)
  | 0, _, branches =>
    ⟨(fun _ h => by cases h), fun b' hb' p _ hm => ⟨b', hb', hm, rfl⟩, fun _ _ h => Or.inr h⟩
  | depth + 1, name, branches => by
    unfold symEvalStatefulCalled
    split
    · next hemp =>
      have hnil : branches = [] := List.isEmpty_iff.1 hemp
      subst hnil
      exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ ⟨_, h, _⟩ => by cases h)⟩
    · exact symEvalStatefulRules_correct km S.contains
        (symEvalCalled (pureSub chains S) depth)
        (symEvalStatefulCalled chains S depth)
        (fun p => evalCalled chains p depth)
        (fun seg hseg dom => symEvalRules_seg_correct hcl depth seg hseg dom)
        (symEvalStatefulCalled_correct km chains hcs S hcl depth)
        (chains.rules name) (isStatefulRules_lookup hcs name) branches

/-- Specification of a stateful symbolic partition for a concrete evaluator `f : Packet → Action`. -/
structure StatefulPartition.Correct (km : RecentKeyMap) (part : StatefulPartition)
    (f : Packet → Action) : Prop where
  cover : ∀ p : Packet, p.valid → ∃ c ∈ part, c.1.mem km p
  sound : ∀ c ∈ part, ∀ p : Packet, p.valid → c.1.mem km p → f p = c.2

theorem symEvalStatefulChain_correct (km : RecentKeyMap) (rules : List Rule) (policy : Action)
    (chains : Chains := []) (depth : Nat := 0)
    (hrules : isStatefulRules km rules = true) (hcs : isStatefulChains km chains = true) :
    StatefulPartition.Correct km (symEvalStatefulChain rules policy chains depth)
      (fun p => evalChain rules policy p chains depth) := by
  have hcl := pureNames_closed chains
  have hres := symEvalStatefulRules_correct km (pureNames chains).contains
    (symEvalCalled (pureSub chains (pureNames chains)) depth)
    (symEvalStatefulCalled chains (pureNames chains) depth)
    (fun p => evalCalled chains p depth)
    (fun seg hseg dom => symEvalRules_seg_correct hcl depth seg hseg dom)
    (symEvalStatefulCalled_correct km chains hcs (pureNames chains) hcl depth)
    rules hrules [SymBranch.univ]
  unfold symEvalStatefulChain
  refine ⟨?_, ?_⟩
  · intro p hv
    rcases hres.cover p hv ⟨SymBranch.univ, List.mem_singleton.2 rfl, SymBranch.mem_univ km p hv⟩ with
      ⟨c, hc, hcm⟩ | ⟨f, hf, hfm⟩
    · exact ⟨c, List.mem_append.2 (Or.inl hc), hcm⟩
    · exact ⟨(f, policy), List.mem_append.2 (Or.inr (List.mem_map.2 ⟨f, hf, rfl⟩)), hfm⟩
  · intro c hc p hv hm
    unfold evalChain
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨b, hb, _, hact⟩ := hres.sound_decided c hc p hv hm
      simp only [List.mem_singleton] at hb; subst hb
      rw [SymBranch.evalState_univ km p hv] at hact
      rw [hact]; rfl
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
      obtain ⟨b, hb, _, hfall⟩ := hres.sound_fall f hf p hv hm
      simp only [List.mem_singleton] at hb; subst hb
      rw [SymBranch.evalState_univ km p hv] at hfall
      rw [hfall]; rfl

theorem symEvalStatefulRuleset_correct (km : RecentKeyMap) (chains : Chains) (depth : Nat)
    (main : ChainName) (policy : Action) (hcs : isStatefulChains km chains = true) :
    StatefulPartition.Correct km (symEvalStatefulRuleset chains depth main policy)
      (evalRuleset chains depth main policy) :=
  symEvalStatefulChain_correct km (chains.rules main) policy chains depth
    (isStatefulRules_lookup hcs main) hcs

/-! ## 6. Executable stateful equivalence and differential evolution checkers -/

/-! ### A disjointness test for packet sets that builds no intersection -/

/-- `m` answers `false` only for two descriptions without a common element. -/
def MeetsSound {σ : Type u} {α : Type v} [SymSet σ α] (m : σ → σ → Bool) : Prop :=
  ∀ s t, m s t = false → ∀ a, ¬ (SymSet.mem s a ∧ SymSet.mem t a)

/-- The emptiness of the intersection, for the components of a cube. -/
def leafMeets {σ : Type u} {α : Type v} [SymSet σ α] (s t : σ) : Bool :=
  !SymSet.isEmpty (SymSet.inter s t)

theorem leafMeets_sound {σ : Type u} {α : Type v} [SymSet σ α] :
    MeetsSound (σ := σ) leafMeets := by
  intro s t h a ha
  have he : SymSet.isEmpty (SymSet.inter s t) = true := by simpa [leafMeets] using h
  exact (SymSet.isEmpty_iff _).1 he a ((SymSet.mem_inter s t a).2 ha)

/-- Whether two unions of cubes meet, from tests `m1` and `m2` on the components: no cube of the
    intersection is built, and the test stops at the first pair of cubes that meet. -/
def cubeMeets {σ : Type u} {τ : Type v} (m1 : σ → σ → Bool) (m2 : τ → τ → Bool)
    (s t : CubeSet σ τ) : Bool :=
  s.cubes.any fun c => t.cubes.any fun d => m1 c.1 d.1 && m2 c.2 d.2

theorem cubeMeets_sound {σ : Type u} {τ : Type v} {α : Type w} {β : Type x}
    [SymSet σ α] [SymSet τ β] {m1 : σ → σ → Bool} {m2 : τ → τ → Bool}
    (h1 : MeetsSound m1) (h2 : MeetsSound m2) : MeetsSound (σ := CubeSet σ τ) (cubeMeets m1 m2) := by
  intro s t h p ⟨⟨c, hc, hc1, hc2⟩, ⟨d, hd, hd1, hd2⟩⟩
  have hcd := List.any_eq_false.1 (Bool.eq_false_iff.2 (List.any_eq_false.1 h c hc)) d hd
  cases hm1 : m1 c.1 d.1 with
  | false => exact h1 _ _ hm1 _ ⟨hc1, hd1⟩
  | true =>
    cases hm2 : m2 c.2 d.2 with
    | false => exact h2 _ _ hm2 _ ⟨hc2, hd2⟩
    | true => simp [hm1, hm2] at hcd

section PacketMeets

private abbrev DC1 := CubeSet (BoundedSet 256) (BoundedSet 256)
private abbrev DC2 := CubeSet (EnumSet (Fin 64)) DC1
private abbrev DC3 := CubeSet (EnumSet ConnState) DC2
private abbrev DC4 := CubeSet (BoundedSet 65536) DC3
private abbrev DC5 := CubeSet (BoundedSet 256) DC4
private abbrev DC6 := CubeSet (BoundedSet 4294967296) DC5
private abbrev SC0 := CubeSet (FinCofin (Option Nat)) LitSet
private abbrev SC1 := CubeSet (BoundedSet 65536) SC0
private abbrev SC2 := CubeSet (BoundedSet 4294967296) SC1

private def dc1 : DC1 → DC1 → Bool := cubeMeets leafMeets leafMeets
private def dc2 : DC2 → DC2 → Bool := cubeMeets leafMeets dc1
private def dc3 : DC3 → DC3 → Bool := cubeMeets leafMeets dc2
private def dc4 : DC4 → DC4 → Bool := cubeMeets leafMeets dc3
private def dc5 : DC5 → DC5 → Bool := cubeMeets leafMeets dc4
private def dc6 : DC6 → DC6 → Bool := cubeMeets leafMeets dc5
private def dstMeets : DstCube → DstCube → Bool := cubeMeets BoundedPrefixSet.meets dc6
private def sc0 : SC0 → SC0 → Bool := cubeMeets leafMeets leafMeets
private def sc1 : SC1 → SC1 → Bool := cubeMeets leafMeets sc0
private def sc2 : SC2 → SC2 → Bool := cubeMeets leafMeets sc1
private def srcMeets : SrcCube → SrcCube → Bool := cubeMeets BoundedPrefixSet.meets sc2

/-- Whether two packet sets have a common packet; `false` only when they have none. -/
def pktsMeet (s t : PacketSet) : Bool := cubeMeets srcMeets dstMeets s.tuples t.tuples

theorem pktsMeet_sound {s t : PacketSet} (h : pktsMeet s t = false) (sp : StatelessPacket) :
    ¬ (SymSet.mem s sp ∧ SymSet.mem t sp) := by
  have hi : MeetsSound (σ := BoundedPrefixSet 15) BoundedPrefixSet.meets :=
    fun a b h s => BoundedPrefixSet.meets_sound a b h s
  have hd : MeetsSound dstMeets :=
    cubeMeets_sound hi (cubeMeets_sound leafMeets_sound (cubeMeets_sound
      leafMeets_sound (cubeMeets_sound leafMeets_sound (cubeMeets_sound leafMeets_sound
      (cubeMeets_sound leafMeets_sound (cubeMeets_sound leafMeets_sound leafMeets_sound))))))
  have hs : MeetsSound srcMeets :=
    cubeMeets_sound hi (cubeMeets_sound leafMeets_sound
      (cubeMeets_sound leafMeets_sound (cubeMeets_sound leafMeets_sound leafMeets_sound)))
  exact cubeMeets_sound hs hd s.tuples t.tuples h (RecordTuple.toTuple sp)

end PacketMeets

/-! ### A fast equality test for packet sets -/

/-- `e` answers `true` only for equal values. -/
def EqSound {σ : Type u} (e : σ → σ → Bool) : Prop := ∀ a b, e a b = true → a = b

/-- Equality of two lists, from a test `e` on their elements. -/
def listBeq {σ : Type u} (e : σ → σ → Bool) : List σ → List σ → Bool
  | [], [] => true
  | a :: as, b :: bs => e a b && listBeq e as bs
  | _, _ => false

theorem listBeq_sound {σ : Type u} {e : σ → σ → Bool} (h : EqSound e) : EqSound (listBeq e)
  | [], [], _ => rfl
  | a :: as, b :: bs, hab => by
    simp only [listBeq, Bool.and_eq_true] at hab
    rw [h a b hab.1, listBeq_sound h as bs hab.2]
  | [], _ :: _, hab => by simp [listBeq] at hab
  | _ :: _, [], hab => by simp [listBeq] at hab

theorem decide_sound {σ : Type u} [DecidableEq σ] : EqSound (σ := σ) fun a b => decide (a = b) :=
  fun _ _ h => of_decide_eq_true h

def cubeBeq {σ : Type u} {τ : Type v} (e1 : σ → σ → Bool) (e2 : τ → τ → Bool)
    (s t : CubeSet σ τ) : Bool :=
  listBeq (fun c d => e1 c.1 d.1 && e2 c.2 d.2) s.cubes t.cubes

theorem cubeBeq_sound {σ : Type u} {τ : Type v} {e1 : σ → σ → Bool} {e2 : τ → τ → Bool}
    (h1 : EqSound e1) (h2 : EqSound e2) : EqSound (cubeBeq e1 e2) := by
  intro s t h
  have hc : EqSound (σ := σ × τ) fun c d => e1 c.1 d.1 && e2 c.2 d.2 := by
    intro c d hcd
    simp only [Bool.and_eq_true] at hcd
    exact Prod.ext (h1 _ _ hcd.1) (h2 _ _ hcd.2)
  obtain ⟨ls⟩ := s
  obtain ⟨lt⟩ := t
  have := listBeq_sound hc ls lt h
  rw [this]

def boundedBeq {n : Nat} (a b : BoundedSet n) : Bool :=
  listBeq (fun i j => i.lo == j.lo && i.hi == j.hi) a.set.intervals b.set.intervals

theorem boundedBeq_sound {n : Nat} : EqSound (boundedBeq (n := n)) := by
  intro a b h
  have hi : EqSound (σ := Interval) fun i j => i.lo == j.lo && i.hi == j.hi := by
    intro i j hij
    simp only [Bool.and_eq_true, beq_iff_eq] at hij
    cases i; cases j
    simp_all
  have := listBeq_sound hi _ _ h
  obtain ⟨⟨la, _⟩, _⟩ := a
  obtain ⟨⟨lb, _⟩, _⟩ := b
  simp only at this
  subst this
  rfl

section PacketBeq

private def dq1 : DC1 → DC1 → Bool := cubeBeq boundedBeq boundedBeq
private def dq2 : DC2 → DC2 → Bool := cubeBeq (fun a b => decide (a = b)) dq1
private def dq3 : DC3 → DC3 → Bool := cubeBeq (fun a b => decide (a = b)) dq2
private def dq4 : DC4 → DC4 → Bool := cubeBeq boundedBeq dq3
private def dq5 : DC5 → DC5 → Bool := cubeBeq boundedBeq dq4
private def dq6 : DC6 → DC6 → Bool := cubeBeq boundedBeq dq5
private def dstBeq : DstCube → DstCube → Bool := cubeBeq BoundedPrefixSet.beq dq6
private def sq1 : SC1 → SC1 → Bool := cubeBeq boundedBeq (fun a b => decide (a = b))
private def sq2 : SC2 → SC2 → Bool := cubeBeq boundedBeq sq1
private def srcBeq : SrcCube → SrcCube → Bool := cubeBeq BoundedPrefixSet.beq sq2

/-- Equality of two packet sets (same cubes in the same order). -/
def pktsBeq (s t : PacketSet) : Bool := cubeBeq srcBeq dstBeq s.tuples t.tuples

theorem eq_of_pktsBeq {s t : PacketSet} (h : pktsBeq s t = true) : s = t := by
  have hd : EqSound dstBeq :=
    cubeBeq_sound BoundedPrefixSet.eq_of_beq (cubeBeq_sound boundedBeq_sound (cubeBeq_sound boundedBeq_sound
      (cubeBeq_sound boundedBeq_sound (cubeBeq_sound decide_sound (cubeBeq_sound decide_sound
      (cubeBeq_sound boundedBeq_sound boundedBeq_sound))))))
  have hs : EqSound srcBeq :=
    cubeBeq_sound BoundedPrefixSet.eq_of_beq (cubeBeq_sound boundedBeq_sound
      (cubeBeq_sound boundedBeq_sound decide_sound))
  have := cubeBeq_sound hs hd _ _ h
  cases s; cases t
  simp only at this
  rw [this]

end PacketBeq

/-! ### Pieces that both partitions share -/

/-- Equality of two pieces. -/
def pieceEq (c d : SymBranch × Action) : Bool :=
  c.2 == d.2 && pktsBeq c.1.pkts d.1.pkts && c.1.sameEnv d.1

theorem eq_of_pieceEq {c d : SymBranch × Action} (h : pieceEq c d = true) : c = d := by
  simp only [pieceEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ha, hp⟩, he⟩ := h
  have hp := eq_of_pktsBeq hp
  obtain ⟨b, a⟩ := c
  obtain ⟨b', a'⟩ := d
  simp only at ha hp he
  have := SymBranch.sameEnv_eq he
  rw [← hp] at this
  rw [ha, this]

/-- A cheap summary of a piece, so that equal pieces have equal summaries: its decision and the
    source and destination address intervals of its cubes. It only chooses which pieces are
    compared with `pieceEq`. Plain `Nat` arithmetic, so that the kernel can evaluate it too. -/
def pieceHash (c : SymBranch × Action) : Nat :=
  let step (h x : Nat) : Nat := (h * 1000003 + x) % 2147483647
  let ivs (s : NatSet) (h : Nat) : Nat :=
    s.intervals.foldl (fun h i => step (step h i.lo) (i.hi.getD 0)) h
  let act : Nat := match c.2 with | .accept => 1 | .drop => 2 | .reject => 3
  c.1.pkts.tuples.cubes.foldl (fun h cu =>
    let h := cu.1.cubes.foldl (fun h s => s.2.cubes.foldl (fun h t => ivs t.1.set h) h) h
    cu.2.cubes.foldl (fun h s => s.2.cubes.foldl (fun h t => ivs t.1.set h) h) h) act

/-- The positions of the pieces of a partition, in buckets by `pieceHash`. -/
structure PieceIndex where
  buckets : Array (List Nat)

def PieceIndex.bucket (idx : PieceIndex) (c : SymBranch × Action) : List Nat :=
  idx.buckets.getD (pieceHash c % idx.buckets.size) []

def pieceIndex (p : StatefulPartition) : PieceIndex := Id.run do
  let size := p.length + 1
  let mut buckets : Array (List Nat) := Array.replicate size []
  let mut j := 0
  for c in p do
    buckets := buckets.modify (pieceHash c % size) (j :: ·)
    j := j + 1
  return ⟨buckets⟩

/-- Whether the piece `c` is also a piece of `p`, found through the index `idx` of `p`. Any index
    is sound: the piece found is compared with `c`. -/
def isSharedPiece (p : Array (SymBranch × Action)) (idx : PieceIndex)
    (c : SymBranch × Action) : Bool :=
  (idx.bucket c).any fun j =>
    match p[j]? with
    | some d => pieceEq c d
    | none => false

theorem mem_of_isSharedPiece {p : StatefulPartition} {idx : PieceIndex}
    {c : SymBranch × Action} (h : isSharedPiece p.toArray idx c = true) : c ∈ p := by
  obtain ⟨j, _, hj⟩ := List.any_eq_true.1 h
  split at hj
  · next d hd =>
    rw [eq_of_pieceEq hj]
    exact List.mem_toArray.1 (Array.mem_of_getElem? hd)
  · cases hj

/-! ### Address hulls of packet sets -/

/-- The smallest interval with both intervals in it. -/
def joinIv (a b : Interval) : Interval :=
  ⟨min a.lo b.lo, match a.hi, b.hi with
    | some x, some y => some (max x y)
    | _, _ => none⟩

theorem contains_joinIv {a b : Interval} {n : Nat} (h : a.contains n = true ∨ b.contains n = true) :
    (joinIv a b).contains n = true := by
  unfold joinIv
  rcases h with h | h <;>
  · simp only [Interval.contains, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨hlo, hhi⟩ := h
    refine ⟨by omega, ?_⟩
    cases ha : a.hi <;> cases hb : b.hi <;> simp_all [belowTop] <;> omega

/-- An interval with the intervals `f x` of the elements of a list in it. -/
def hullL {γ : Type u} (f : γ → Interval) : List γ → Interval
  | [] => ⟨0, some 0⟩
  | x :: xs => if xs.isEmpty then f x else joinIv (f x) (hullL f xs)

theorem contains_hullL {γ : Type u} {f : γ → Interval} {n : Nat} :
    ∀ {l : List γ} {x : γ}, x ∈ l → (f x).contains n = true → (hullL f l).contains n = true
  | y :: ys, x, hx, h => by
    unfold hullL
    rcases List.mem_cons.1 hx with rfl | hx
    · split
      · exact h
      · exact contains_joinIv (Or.inl h)
    · have hne : ys.isEmpty = false := by cases ys <;> simp_all
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact contains_joinIv (Or.inr (contains_hullL hx h))

theorem exists_of_memL {n : Nat} : ∀ {l : List Interval}, Interval.MemL l n →
    ∃ i ∈ l, i.contains n = true
  | i :: t, h => by
    rcases h with h | h
    · exact ⟨i, List.mem_cons_self, h⟩
    · obtain ⟨j, hj, hjn⟩ := exists_of_memL h
      exact ⟨j, List.mem_cons_of_mem _ hj, hjn⟩

/-- An interval with the source addresses of a packet set in it. -/
def srcHull (s : PacketSet) : Interval :=
  hullL (fun cu : SrcCube × DstCube => hullL (fun c => hullL (fun d => hullL id d.1.set.intervals)
    c.2.cubes) cu.1.cubes) s.tuples.cubes

/-- An interval with the destination addresses of a packet set in it. -/
def dstHull (s : PacketSet) : Interval :=
  hullL (fun cu : SrcCube × DstCube => hullL (fun c => hullL (fun d => hullL id d.1.set.intervals)
    c.2.cubes) cu.2.cubes) s.tuples.cubes

theorem contains_srcHull {s : PacketSet} {sp : StatelessPacket} (h : SymSet.mem s sp) :
    (srcHull s).contains sp.srcIp.val = true := by
  obtain ⟨cu, hcu, ⟨c, hc, -, d, hd, hdm, -⟩, -⟩ := h
  obtain ⟨i, hi, hin⟩ := exists_of_memL hdm
  exact contains_hullL hcu (contains_hullL hc (contains_hullL hd (contains_hullL (f := id) hi hin)))

theorem contains_dstHull {s : PacketSet} {sp : StatelessPacket} (h : SymSet.mem s sp) :
    (dstHull s).contains sp.dstIp.val = true := by
  obtain ⟨cu, hcu, -, ⟨c, hc, -, d, hd, hdm, -⟩⟩ := h
  obtain ⟨i, hi, hin⟩ := exists_of_memL hdm
  exact contains_hullL hcu (contains_hullL hc (contains_hullL hd (contains_hullL (f := id) hi hin)))

/-- Whether two intervals may meet; `false` only when they have no common number. -/
def ivMeets (a b : Interval) : Bool := belowTop a.lo b.hi && belowTop b.lo a.hi

theorem ivMeets_of_contains {a b : Interval} {n : Nat} (ha : a.contains n = true)
    (hb : b.contains n = true) : ivMeets a b = true := by
  simp only [Interval.contains, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  simp only [ivMeets, Bool.and_eq_true]
  cases h1 : a.hi <;> cases h2 : b.hi <;> simp_all [belowTop] <;> omega

/-- The source and destination address hulls of a packet set. -/
abbrev Hulls := Interval × Interval

def hulls (s : PacketSet) : Hulls := (srcHull s, dstHull s)

def hullsMeet (a b : Hulls) : Bool := ivMeets a.1 b.1 && ivMeets a.2 b.2

theorem hullsMeet_of_mem {s t : PacketSet} {sp : StatelessPacket} (hs : SymSet.mem s sp)
    (ht : SymSet.mem t sp) : hullsMeet (hulls s) (hulls t) = true := by
  simp only [hullsMeet, hulls, Bool.and_eq_true]
  exact ⟨ivMeets_of_contains (contains_srcHull hs) (contains_srcHull ht),
    ivMeets_of_contains (contains_dstHull hs) (contains_dstHull ht)⟩

/-- What a piece of a partition is grouped by in `findStatefulDiff`: its decision and the parts of
    its state that can be compared. -/
abbrev PieceKey := Action × TokenSym × RecentSym

def pieceKey (c : SymBranch × Action) : PieceKey := (c.2, c.1.tokens, c.1.recent)

/-- The keys of the pieces of a partition, each once. -/
def pieceKeys : StatefulPartition → List PieceKey
  | [] => []
  | c :: cs =>
    let ks := pieceKeys cs
    if ks.contains (pieceKey c) then ks else pieceKey c :: ks

theorem mem_pieceKeys {c : SymBranch × Action} : ∀ {p : StatefulPartition}, c ∈ p →
    pieceKey c ∈ pieceKeys p
  | d :: ds, h => by
    simp only [pieceKeys]
    rcases List.mem_cons.1 h with rfl | h
    · split
      · next hc => exact List.contains_iff_mem.1 hc
      · exact List.mem_cons_self
    · have := mem_pieceKeys h
      split
      · exact this
      · exact List.mem_cons_of_mem _ this

/-- The pieces of a partition that meet `region` and that `keep` accepts, in groups of the same
    key, with the hulls of their packet sets. -/
def pieceGroups (p : StatefulPartition) (region : PacketSet) (keep : SymBranch × Action → Bool) :
    List (PieceKey × List ((SymBranch × Action) × Hulls)) :=
  let live := p.filter fun c => pktsMeet region c.1.pkts && keep c
  (pieceKeys live).map fun k =>
    (k, (live.filter fun c => pieceKey c == k).map fun c => (c, hulls c.1.pkts))

theorem mem_pieceGroups {p : StatefulPartition} {region : PacketSet} {keep : SymBranch × Action → Bool}
    {g : PieceKey × List ((SymBranch × Action) × Hulls)} (hg : g ∈ pieceGroups p region keep)
    {x : (SymBranch × Action) × Hulls} (hx : x ∈ g.2) : x.1 ∈ p := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hg
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact (List.mem_filter.1 (List.mem_filter.1 hc).1).1

theorem exists_pieceGroups {p : StatefulPartition} {region : PacketSet}
    {keep : SymBranch × Action → Bool} {c : SymBranch × Action} (hc : c ∈ p)
    (hr : pktsMeet region c.1.pkts = true) (hk : keep c = true) :
    ∃ g ∈ pieceGroups p region keep, g.1 = pieceKey c ∧ (c, hulls c.1.pkts) ∈ g.2 := by
  have hl : c ∈ p.filter fun c => pktsMeet region c.1.pkts && keep c :=
    List.mem_filter.2 ⟨hc, by simp [hr, hk]⟩
  exact ⟨_, List.mem_map.2 ⟨_, mem_pieceKeys hl, rfl⟩, rfl,
    List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hl, by simp⟩, rfl⟩⟩

theorem RecentSym.not_mem_of_isEmpty {rs : RecentSym} (h : rs.isEmpty = true) (km : RecentKeyMap)
    (p : Packet) : ¬ rs.mem km p := by
  obtain ⟨q, _, hemp⟩ := List.any_eq_true.1 h
  intro hmem
  exact (RecentListSym.isEmpty_iff _).1 hemp _ (hmem q.1)

/-- A packet of `region` in both `c1` and `c2`, when their decisions differ; `r1` is the part of
    `region` in `c1`. -/
def pairDiff (region r1 : PacketSet) (c1 c2 : SymBranch × Action) : Option Packet :=
  if c1.2 == c2.2 then none
  else if !pktsMeet r1 c2.1.pkts then none
  else
    let b := SymBranch.interInit c1.1 c2.1
    let pk := SymSet.inter region b.pkts
    if SymSet.isEmpty pk then none else ({ b with pkts := pk }).choose

theorem pairDiff_some {km : RecentKeyMap} {region r1 : PacketSet} {c1 c2 : SymBranch × Action}
    {p : Packet} (h : pairDiff region r1 c1 c2 = some p) :
    p.valid ∧ (∃ hp : p.headerValid, SymSet.mem region (StatelessPacket.ofPacket p hp)) ∧
      c1.1.mem km p ∧ c2.1.mem km p ∧ c1.2 ≠ c2.2 := by
  unfold pairDiff at h
  by_cases hEq : c1.2 == c2.2
  · simp [hEq] at h
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · exact absurd h (by simp)
    split at h
    · exact absurd h (by simp)
    obtain ⟨hv, hp, hpkt, hmk, htk, hrc, hat, hst⟩ := SymBranch.choose_mem km _ p h
    obtain ⟨hreg, hpkt12⟩ := (SymSet.mem_inter _ _ _).1 hpkt
    have h12 : (SymBranch.interInit c1.1 c2.1).mem km p := ⟨hp, hpkt12, hmk, htk, hrc, hat, hst⟩
    obtain ⟨hm1, hm2⟩ := (SymBranch.mem_interInit km c1.1 c2.1 p hv).1 h12
    exact ⟨hv, ⟨hp, hreg⟩, hm1, hm2, fun heq => hEq (beq_iff_eq.2 heq)⟩

theorem pairDiff_none {km : RecentKeyMap} {region : PacketSet} {c1 c2 : SymBranch × Action}
    (h : pairDiff region (SymSet.inter region c1.1.pkts) c1 c2 = none)
    {p : Packet} (hv : p.valid) (hreg : SymSet.mem region (StatelessPacket.ofPacket p hv.1))
    (hm1 : c1.1.mem km p) (hm2 : c2.1.mem km p) : c1.2 = c2.2 := by
  refine Decidable.byContradiction fun hne => ?_
  obtain ⟨hp, hpkt12, hmk, htk, hrc, hat, hst⟩ :=
    (SymBranch.mem_interInit km c1.1 c2.1 p hv).2 ⟨hm1, hm2⟩
  have hpk : SymSet.mem c1.1.pkts (StatelessPacket.ofPacket p hp) ∧
      SymSet.mem c2.1.pkts (StatelessPacket.ofPacket p hp) :=
    (SymSet.mem_inter c1.1.pkts c2.1.pkts _).1 hpkt12
  have hr1 := (SymSet.mem_inter _ _ _).2 ⟨hreg, hpk.1⟩
  unfold pairDiff at h
  have hbeq : (c1.2 == c2.2) = false := beq_false_of_ne hne
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hemp
    exact pktsMeet_sound (by simpa using hemp) _ ⟨hr1, hpk.2⟩
  split at h
  · rename_i hemp
    exact (SymSet.isEmpty_iff _).1 hemp _ ((SymSet.mem_inter _ _ _).2 ⟨hreg, hpkt12⟩)
  exact (SymBranch.choose_none_iff km _).1 h p hv
    ⟨hp, (SymSet.mem_inter _ _ _).2 ⟨hreg, hpkt12⟩, hmk, htk, hrc, hat, hst⟩

/-- Find a concrete valid packet (with full environment) inside `region` where `p1` and `p2`
    disagree, or `none` if they agree everywhere on `region`.
    - A piece that is also a piece of the other partition is skipped: both partitions give its
      decision to its packets. This is found through an index of the pieces by `pieceHash`.
    - The part of `region` in a piece of `p1` is computed once, and the piece is skipped when this
      part is empty.
    - The other pieces of `p2` that meet `region` are grouped by decision, tokens and `recent`
      state. A group is skipped for a piece of `p1` when it has the same decision, or when the
      tokens or `recent` states of the two cannot hold together.
    - In a group, `pktsMeet` dismisses the pieces that do not meet without building the
      intersection. -/
def findStatefulDiff (p1 p2 : StatefulPartition) (region : PacketSet := SymSet.univ) :
    Option Packet :=
  let a1 := p1.toArray
  let a2 := p2.toArray
  -- Built only when a piece meets `region`
  let idx1 := Thunk.mk fun _ => pieceIndex p1
  let idx2 := Thunk.mk fun _ => pieceIndex p2
  let groups := pieceGroups p2 region fun c => !isSharedPiece a1 idx1.get c
  p1.findSome? fun c1 =>
    if !pktsMeet region c1.1.pkts then none
    else if isSharedPiece a2 idx2.get c1 then none
    else
      let r1 := SymSet.inter region c1.1.pkts
      let h1 := hulls r1
      groups.findSome? fun g =>
        if c1.2 == g.1.1 then none
        else if (TokenSym.interInit c1.1.tokens g.1.2.1).isEmpty then none
        else if (RecentSym.interInit c1.1.recent g.1.2.2).isEmpty then none
        else g.2.findSome? fun x =>
          if hullsMeet h1 x.2 then pairDiff region r1 c1 x.1 else none

theorem findStatefulDiff_some {km : RecentKeyMap} {p1 p2 : StatefulPartition}
    {f1 f2 : Packet → Action}
    (h1 : StatefulPartition.Correct km p1 f1) (h2 : StatefulPartition.Correct km p2 f2)
    (region : PacketSet) {p : Packet}
    (h : findStatefulDiff p1 p2 region = some p) :
    p.valid ∧ (∃ hp : p.headerValid, SymSet.mem region (StatelessPacket.ofPacket p hp)) ∧
      f1 p ≠ f2 p := by
  obtain ⟨c1, hc1, h'⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h'
  split at h'
  · cases h'
  split at h'
  · cases h'
  obtain ⟨g, hg, h''⟩ := List.exists_of_findSome?_eq_some h'
  split at h''
  · cases h''
  split at h''
  · cases h''
  split at h''
  · cases h''
  obtain ⟨x, hx, h'''⟩ := List.exists_of_findSome?_eq_some h''
  split at h'''
  · obtain ⟨hv, hreg, hm1, hm2, hne⟩ := pairDiff_some (km := km) h'''
    refine ⟨hv, hreg, ?_⟩
    rw [h1.sound c1 hc1 p hv hm1, h2.sound x.1 (mem_pieceGroups hg hx) p hv hm2]
    exact hne
  · cases h'''

theorem findStatefulDiff_none_iff {km : RecentKeyMap} {p1 p2 : StatefulPartition}
    {f1 f2 : Packet → Action}
    (h1 : StatefulPartition.Correct km p1 f1) (h2 : StatefulPartition.Correct km p2 f2)
    (region : PacketSet) :
    findStatefulDiff p1 p2 region = none ↔
      ∀ (p : Packet) (hv : p.valid),
        SymSet.mem region (StatelessPacket.ofPacket p hv.1) → f1 p = f2 p := by
  constructor
  · intro hnone p hv hreg
    obtain ⟨c1, hc1, hm1⟩ := h1.cover p hv
    obtain ⟨c2, hc2, hm2⟩ := h2.cover p hv
    have e1 := h1.sound c1 hc1 p hv hm1
    have e2 := h2.sound c2 hc2 p hv hm2
    rw [e1, e2]
    refine Decidable.byContradiction fun hne => ?_
    have h1' := List.findSome?_eq_none_iff.1 hnone c1 hc1
    obtain ⟨hp, hpkt1, hmk1, htk1, hrc1, hat1⟩ := id hm1
    obtain ⟨hp2, hpkt2, hmk2, htk2, hrc2, hat2⟩ := id hm2
    have hr1 := (SymSet.mem_inter _ _ _).2 ⟨hreg, hpkt1⟩
    have hr2 := (SymSet.mem_inter _ _ _).2 ⟨hreg, hpkt2⟩
    dsimp only at h1'
    split at h1'
    · next hemp => exact pktsMeet_sound (by simpa using hemp) _ ⟨hreg, hpkt1⟩
    split at h1'
    · next hsh =>
      -- `c1` is a piece of `p2` too
      exact hne (e2 ▸ h2.sound c1 (mem_of_isSharedPiece hsh) p hv hm1).symm
    have hr2e : pktsMeet region c2.1.pkts = true := by
      cases hh : pktsMeet region c2.1.pkts with
      | true => rfl
      | false => exact absurd ⟨hreg, hpkt2⟩ (pktsMeet_sound hh _)
    have hkeep : (!isSharedPiece p1.toArray (pieceIndex p1) c2) = true := by
      cases hsh : isSharedPiece p1.toArray (pieceIndex p1) c2 with
      | false => rfl
      | true =>
        -- `c2` is a piece of `p1` too
        exact absurd (e1 ▸ h1.sound c2 (mem_of_isSharedPiece hsh) p hv hm2) hne
    obtain ⟨g, hg, hgk, hcg⟩ := exists_pieceGroups
      (keep := fun c => !isSharedPiece p1.toArray (Thunk.mk fun _ => pieceIndex p1).get c) hc2 hr2e hkeep
    have h2' := List.findSome?_eq_none_iff.1 h1' g hg
    rw [hgk] at h2'
    simp only [pieceKey] at h2'
    have hbeq : (c1.2 == c2.2) = false := beq_false_of_ne hne
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h2'
    cases ht : (TokenSym.interInit c1.1.tokens c2.1.tokens).isEmpty with
    | true =>
      exact (TokenSym.isEmpty_iff _).1 ht _ ((TokenSym.mem_interInit _ _ _).2 ⟨htk1, htk2⟩)
    | false =>
    cases hrr : (RecentSym.interInit c1.1.recent c2.1.recent).isEmpty with
    | true =>
      exact RecentSym.not_mem_of_isEmpty hrr km p
        ((RecentSym.mem_interInit km _ _ p hv.2.2).2 ⟨hrc1, hrc2⟩)
    | false =>
    simp only [ht, hrr, Bool.false_eq_true, ↓reduceIte] at h2'
    have h3 := List.findSome?_eq_none_iff.1 h2' _ hcg
    simp only [hullsMeet_of_mem hr1 hpkt2, ↓reduceIte] at h3
    exact hne (pairDiff_none h3 hv hreg hm1 hm2)
  · intro hall
    cases h : findStatefulDiff p1 p2 region with
    | none => rfl
    | some p =>
      obtain ⟨hv, ⟨_, hreg⟩, hne⟩ := findStatefulDiff_some h1 h2 region h
      exact absurd (hall p hv hreg) hne

/-- Check equivalence of two stateful partitions across all valid packets (and environments). -/
def checkStatefulEquiv (p1 p2 : StatefulPartition) (region : PacketSet := SymSet.univ) :
    Option Packet :=
  findStatefulDiff p1 p2 region

theorem checkStatefulEquiv_none_iff {km : RecentKeyMap} {p1 p2 : StatefulPartition}
    {f1 f2 : Packet → Action}
    (h1 : StatefulPartition.Correct km p1 f1) (h2 : StatefulPartition.Correct km p2 f2) :
    checkStatefulEquiv p1 p2 = none ↔ ∀ p : Packet, p.valid → f1 p = f2 p := by
  unfold checkStatefulEquiv
  rw [findStatefulDiff_none_iff h1 h2 SymSet.univ]
  exact ⟨fun h p hv => h p hv (SymSet.mem_univ _), fun h p hv _ => h p hv⟩

theorem checkStatefulEquiv_some {km : RecentKeyMap} {p1 p2 : StatefulPartition}
    {f1 f2 : Packet → Action}
    (h1 : StatefulPartition.Correct km p1 f1) (h2 : StatefulPartition.Correct km p2 f2)
    {p : Packet} (h : checkStatefulEquiv p1 p2 = some p) :
    p.valid ∧ f1 p ≠ f2 p := by
  obtain ⟨hv, _, hne⟩ := findStatefulDiff_some h1 h2 SymSet.univ h
  exact ⟨hv, hne⟩

/-- Check `Safety` for a stateful partition against a `SafetySpec`. A piece whose packets do not
    meet the region of the obligation (`pktsMeet`, which builds no intersection) has no packet to
    choose, and is passed over before the intersection with `valid` is built. -/
def checkStatefulSafety (p2 : StatefulPartition) (valid : PacketSet) (spec : SafetySpec) :
    Option Packet :=
  spec.findSome? fun (req, allowed) =>
    p2.findSome? fun (b, act) =>
      if allowed act then none
      else if !pktsMeet req b.pkts then none
      else ({ b with pkts := SymSet.inter valid (SymSet.inter req b.pkts) }).choose

theorem checkStatefulSafety_some {km : RecentKeyMap} {p2 : StatefulPartition} {f2 : Packet → Action}
    (h2 : StatefulPartition.Correct km p2 f2) (valid : PacketSet) (spec : SafetySpec)
    {p : Packet} (h : checkStatefulSafety p2 valid spec = some p) :
    p.valid ∧ (∃ hp : p.headerValid, SymSet.mem valid (StatelessPacket.ofPacket p hp) ∧
      ∃ r ∈ spec, SymSet.mem r.1 (StatelessPacket.ofPacket p hp) ∧ r.2 (f2 p) = false) := by
  obtain ⟨r, hr, h'⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨c, hc, h''⟩ := List.exists_of_findSome?_eq_some h'
  cases ha : r.2 c.2 with
  | true => simp [ha] at h''
  | false =>
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at h''
    split at h''
    · cases h''
    obtain ⟨hv, hp, hpkt, hmk, htk, hrc, hat, hst⟩ := SymBranch.choose_mem km _ p h''
    obtain ⟨hval, hreqb⟩ := (SymSet.mem_inter _ _ _).1 hpkt
    obtain ⟨hreq, hb⟩ := (SymSet.mem_inter _ _ _).1 hreqb
    have hcm : c.1.mem km p := ⟨hp, hb, hmk, htk, hrc, hat, hst⟩
    refine ⟨hv, hp, hval, r, hr, hreq, ?_⟩
    rw [h2.sound c hc p hv hcm]; exact ha

theorem checkStatefulSafety_none_iff {km : RecentKeyMap} {p2 : StatefulPartition}
    {f2 : Packet → Action}
    (h2 : StatefulPartition.Correct km p2 f2) (valid : PacketSet) (spec : SafetySpec) :
    checkStatefulSafety p2 valid spec = none ↔
      ∀ (p : Packet) (hv : p.valid),
        SymSet.mem valid (StatelessPacket.ofPacket p hv.1) →
        ∀ r ∈ spec, SymSet.mem r.1 (StatelessPacket.ofPacket p hv.1) → r.2 (f2 p) = true := by
  constructor
  · intro hnone p hv hval r hr hreq
    obtain ⟨c, hc, hmc⟩ := h2.cover p hv
    rw [h2.sound c hc p hv hmc]
    cases ha : r.2 c.2 with
    | true => rfl
    | false =>
      exfalso
      have h1 := List.findSome?_eq_none_iff.1 hnone r hr
      have h2' := List.findSome?_eq_none_iff.1 h1 c hc
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at h2'
      obtain ⟨hp, hb, hmk, htk, hrc, hat, hst⟩ := hmc
      split at h2'
      · next hm => exact pktsMeet_sound (by simpa using hm) _ ⟨hreq, hb⟩
      exact (SymBranch.choose_none_iff km _).1 h2' p hv
        ⟨hp, (SymSet.mem_inter _ _ _).2 ⟨hval, (SymSet.mem_inter _ _ _).2 ⟨hreq, hb⟩⟩, hmk, htk, hrc, hat, hst⟩
  · intro hall
    cases h : checkStatefulSafety p2 valid spec with
    | none => rfl
    | some p =>
      obtain ⟨hv, _, hval, r, hr, hreq, hfalse⟩ := checkStatefulSafety_some h2 valid spec h
      have htrue := hall p hv hval r hr hreq
      rw [htrue] at hfalse; cases hfalse

/-- Failure modes for stateful differential evolution checking (carrying concrete `Packet` witnesses). -/
inductive StatefulEvolutionFailure where
  | safetyViolation (cex : Packet)
  | ineffective
  | regression (cex : Packet)

def checkStatefulEvolution (p1 p2 : StatefulPartition) (valid delta : PacketSet)
    (spec : SafetySpec) : Option StatefulEvolutionFailure :=
  match checkStatefulSafety p2 valid spec with
  | some cex => some (.safetyViolation cex)
  | none =>
    match findStatefulDiff p1 p2 (SymSet.inter valid delta) with
    | none => some .ineffective
    | some _ =>
      match findStatefulDiff p1 p2 (SymSet.diff valid delta) with
      | some cex => some (.regression cex)
      | none => none

theorem checkStatefulEvolution_none_iff {km : RecentKeyMap} {p1 p2 : StatefulPartition}
    {f1 f2 : Packet → Action}
    (h1 : StatefulPartition.Correct km p1 f1) (h2 : StatefulPartition.Correct km p2 f2)
    (valid delta : PacketSet) (spec : SafetySpec) :
    checkStatefulEvolution p1 p2 valid delta spec = none ↔
      CertifiedEvolution (mkContract f1 f2 valid delta spec) := by
  unfold checkStatefulEvolution
  constructor
  · intro h
    cases hs : checkStatefulSafety p2 valid spec with
    | some cex => simp [hs] at h
    | none =>
      simp only [hs] at h
      cases he : findStatefulDiff p1 p2 (SymSet.inter valid delta) with
      | none => simp [he] at h
      | some wit =>
        simp only [he] at h
        cases hn : findStatefulDiff p1 p2 (SymSet.diff valid delta) with
        | some cex => simp [hn] at h
        | none =>
          refine ⟨?_, ?_, ?_⟩
          · intro p ⟨hp, hv, hval⟩ hp' r hr hreq
            exact (checkStatefulSafety_none_iff h2 valid spec).1 hs p hv hval r hr hreq
          · obtain ⟨hv, ⟨hp, hvd⟩, hne⟩ := findStatefulDiff_some h1 h2 (SymSet.inter valid delta) he
            obtain ⟨hval, hdel⟩ := (SymSet.mem_inter valid delta _).1 hvd
            exact ⟨wit, ⟨hp, hv, hval⟩, ⟨hp, hdel⟩, hne⟩
          · intro p ⟨hp, hv, hval⟩ hndel
            have hnd : ¬ SymSet.mem delta (StatelessPacket.ofPacket p hp) := fun hd => hndel ⟨hp, hd⟩
            exact (findStatefulDiff_none_iff h1 h2 (SymSet.diff valid delta)).1 hn p hv
              ((SymSet.mem_diff valid delta _).2 ⟨hval, hnd⟩)
  · rintro ⟨hsafe, heff, hnonreg⟩
    have hs : checkStatefulSafety p2 valid spec = none := by
      cases h : checkStatefulSafety p2 valid spec with
      | none => rfl
      | some cex =>
        obtain ⟨hv, hp, hval, r, hr, hreq, hfalse⟩ := checkStatefulSafety_some h2 valid spec h
        have htrue : r.2 (f2 cex) = true := hsafe cex ⟨hp, hv, hval⟩ hp r hr hreq
        rw [htrue] at hfalse; cases hfalse
    have he : ∃ wit, findStatefulDiff p1 p2 (SymSet.inter valid delta) = some wit := by
      cases h : findStatefulDiff p1 p2 (SymSet.inter valid delta) with
      | some wit => exact ⟨wit, rfl⟩
      | none =>
        exfalso
        obtain ⟨p, ⟨hp, hv, hval⟩, ⟨_, hdel⟩, hne⟩ := heff
        exact hne ((findStatefulDiff_none_iff h1 h2 (SymSet.inter valid delta)).1 h p hv
          ((SymSet.mem_inter valid delta _).2 ⟨hval, hdel⟩))
    have hn : findStatefulDiff p1 p2 (SymSet.diff valid delta) = none := by
      cases h : findStatefulDiff p1 p2 (SymSet.diff valid delta) with
      | none => rfl
      | some cex =>
        obtain ⟨hv, ⟨hp, hdiff⟩, hne⟩ := findStatefulDiff_some h1 h2 (SymSet.diff valid delta) h
        obtain ⟨hval, hndel⟩ := (SymSet.mem_diff valid delta _).1 hdiff
        have hnd : ¬ (mkContract f1 f2 valid delta spec).inDelta cex := fun ⟨_, hd⟩ => hndel hd
        have heq : f1 cex = f2 cex := hnonreg cex ⟨hp, hv, hval⟩ hnd
        exact absurd heq hne
    obtain ⟨wit, hwit⟩ := he
    simp [hs, hwit, hn]

/-- Convenience wrapper: check stateful equivalence of two rulesets. -/
def checkStatefulRulesetEquiv (c1 : Chains) (d1 : Nat) (p1 : Action)
    (c2 : Chains) (d2 : Nat) (p2 : Action) (main : ChainName) : Option Packet :=
  checkStatefulEquiv (symEvalStatefulRuleset c1 d1 main p1) (symEvalStatefulRuleset c2 d2 main p2)

theorem checkStatefulRulesetEquiv_none_iff (km : RecentKeyMap)
    (c1 : Chains) (d1 : Nat) (p1 : Action)
    (c2 : Chains) (d2 : Nat) (p2 : Action) (main : ChainName)
    (h1 : isStatefulChains km c1 = true) (h2 : isStatefulChains km c2 = true) :
    checkStatefulRulesetEquiv c1 d1 p1 c2 d2 p2 main = none ↔
      ∀ p : Packet, p.valid →
        evalRuleset c1 d1 main p1 p = evalRuleset c2 d2 main p2 p :=
  checkStatefulEquiv_none_iff
    (symEvalStatefulRuleset_correct km c1 d1 main p1 h1)
    (symEvalStatefulRuleset_correct km c2 d2 main p2 h2)

/-- Convenience wrapper: check stateful differential evolution of two rulesets. -/
def checkStatefulRulesetEvolution (c1 : Chains) (d1 : Nat) (p1 : Action)
    (c2 : Chains) (d2 : Nat) (p2 : Action) (main : ChainName)
    (valid delta : PacketSet) (spec : SafetySpec) : Option StatefulEvolutionFailure :=
  checkStatefulEvolution (symEvalStatefulRuleset c1 d1 main p1)
    (symEvalStatefulRuleset c2 d2 main p2) valid delta spec

theorem checkStatefulRulesetEvolution_none_iff (km : RecentKeyMap)
    (c1 : Chains) (d1 : Nat) (p1 : Action)
    (c2 : Chains) (d2 : Nat) (p2 : Action) (main : ChainName)
    (valid delta : PacketSet) (spec : SafetySpec)
    (h1 : isStatefulChains km c1 = true) (h2 : isStatefulChains km c2 = true) :
    checkStatefulRulesetEvolution c1 d1 p1 c2 d2 p2 main valid delta spec = none ↔
      CertifiedEvolution (mkContract
        (evalRuleset c1 d1 main p1) (evalRuleset c2 d2 main p2) valid delta spec) :=
  checkStatefulEvolution_none_iff
    (symEvalStatefulRuleset_correct km c1 d1 main p1 h1)
    (symEvalStatefulRuleset_correct km c2 d2 main p2 h2)
    valid delta spec

/-! ## 7. The full result: decision and persistent state

`checkStatefulEquiv` compares the decisions of two rulesets for a packet that both see in the same
state. A version that writes less (no `recent --set`, no `CONNMARK --save-mark`, one `limit` token
less) can give every packet the same decision and still decide the next packets differently. The
checkers below compare the decision and the persistent state that the evaluation leaves
(`Network.evalRulesetFull`). -/

/-- A partition is correct for `f` with the persistent state: every piece gives its decision, and
    the persistent state of its branch is what the evaluation leaves. -/
structure StatefulPartition.FullCorrect (km : RecentKeyMap) (part : StatefulPartition)
    (f : Packet → Action × Persistent) : Prop where
  cover : ∀ p : Packet, p.valid → ∃ c ∈ part, c.1.mem km p
  sound : ∀ c ∈ part, ∀ p : Packet, p.valid → c.1.mem km p →
    f p = (c.2, (c.1.evalState km p).persistent)

theorem StatefulPartition.FullCorrect.correct {km : RecentKeyMap} {part : StatefulPartition}
    {f : Packet → Action × Persistent} (h : StatefulPartition.FullCorrect km part f) :
    StatefulPartition.Correct km part (fun p => (f p).1) :=
  ⟨h.cover, fun c hc p hv hm => by rw [h.sound c hc p hv hm]⟩

/-- `symEvalStatefulChain_correct` with the persistent state. -/
theorem symEvalStatefulChain_fullCorrect (km : RecentKeyMap) (rules : List Rule) (policy : Action)
    (chains : Chains) (depth : Nat)
    (hrules : isStatefulRules km rules = true) (hcs : isStatefulChains km chains = true) :
    StatefulPartition.FullCorrect km (symEvalStatefulChain rules policy chains depth)
      (fun p =>
        let r := evalTail (evalCalled chains p depth) rules (fun t => (none, t)) p p.initial
        (r.1.getD policy, r.2.persistent)) := by
  have hcl := pureNames_closed chains
  have hres := symEvalStatefulRules_correct km (pureNames chains).contains
    (symEvalCalled (pureSub chains (pureNames chains)) depth)
    (symEvalStatefulCalled chains (pureNames chains) depth)
    (fun p => evalCalled chains p depth)
    (fun seg hseg dom => symEvalRules_seg_correct hcl depth seg hseg dom)
    (symEvalStatefulCalled_correct km chains hcs (pureNames chains) hcl depth)
    rules hrules [SymBranch.univ]
  have hbase := symEvalStatefulChain_correct km rules policy chains depth hrules hcs
  refine ⟨hbase.cover, ?_⟩
  intro c hc p hv hm
  unfold symEvalStatefulChain at hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨b, hb, _, hact⟩ := hres.sound_decided c hc p hv hm
    simp only [List.mem_singleton] at hb; subst hb
    rw [SymBranch.evalState_univ km p hv] at hact
    simp only [hact]; rfl
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
    obtain ⟨b, hb, _, hfall⟩ := hres.sound_fall f hf p hv hm
    simp only [List.mem_singleton] at hb; subst hb
    rw [SymBranch.evalState_univ km p hv] at hfall
    simp only [hfall]; rfl

/-- `symEvalStatefulRuleset_correct` with the persistent state. -/
theorem symEvalStatefulRuleset_fullCorrect (km : RecentKeyMap) (chains : Chains) (depth : Nat)
    (main : ChainName) (policy : Action) (hcs : isStatefulChains km chains = true) :
    StatefulPartition.FullCorrect km (symEvalStatefulRuleset chains depth main policy)
      (evalRulesetFull chains depth main policy) :=
  symEvalStatefulChain_fullCorrect km (chains.rules main) policy chains depth
    (isStatefulRules_lookup hcs main) hcs

/-! ### Restricting a branch to the packets for which a persistent cell differs -/

namespace MarkSym

/-- Keep, at bit `i`, only the initial bit pairs that `t` accepts. -/
def restrictBit (ms : MarkSym) (i : Fin 32) (t : BitTable) : MarkSym :=
  { ms with allowed := fun j a c => ms.allowed j a c && (decide (j ≠ i) || t a c) }

theorem mem_restrictBit (ms : MarkSym) (i : Fin 32) (t : BitTable) (m0 c0 : Nat) :
    (ms.restrictBit i t).mem m0 c0 ↔
      ms.mem m0 c0 ∧ t (m0.testBit i.val) (c0.testBit i.val) = true := by
  simp only [mem, restrictBit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hm, hc, h⟩
    refine ⟨⟨hm, hc, fun j => (h j).1⟩, ?_⟩
    rcases (h i).2 with h' | h'
    · exact absurd rfl h'
    · exact h'
  · rintro ⟨⟨hm, hc, h⟩, ht⟩
    refine ⟨hm, hc, fun j => ⟨h j, ?_⟩⟩
    by_cases hj : j = i
    · subst hj; exact Or.inr ht
    · exact Or.inl hj

/-- Two `connmark` values differ exactly when one bit differs. -/
theorem evalConn_ne_iff (a b : MarkSym) (m0 c0 : Nat) :
    a.evalConn m0 c0 ≠ b.evalConn m0 c0 ↔
      ∃ i : Fin 32, a.curConn i (m0.testBit i.val) (c0.testBit i.val) ≠
        b.curConn i (m0.testBit i.val) (c0.testBit i.val) := by
  constructor
  · intro hne
    refine Classical.byContradiction fun hall => hne ?_
    refine nat_eq_of_lt_2_32 (evalConn_lt _ _ _) (evalConn_lt _ _ _) fun i => ?_
    rw [testBit_evalConn, testBit_evalConn]
    exact Classical.byContradiction fun h => hall ⟨i, h⟩
  · rintro ⟨i, hi⟩ heq
    apply hi
    rw [← testBit_evalConn, ← testBit_evalConn, heq]

end MarkSym

namespace TokenSym

/-- Keep only the initial token counts of bucket `b` in `s`. -/
def restrict (ts : TokenSym) (b : Nat) (s : NatSet) : TokenSym :=
  ts.setBucket b ((ts.lookup b).1.inter s, (ts.lookup b).2)

theorem mem_restrict (ts : TokenSym) (b : Nat) (s : NatSet) (toks : Nat → Nat) :
    (ts.restrict b s).mem toks ↔ ts.mem toks ∧ s.mem (toks b) := by
  unfold restrict mem
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = b
      · subst hi
        have hb := h i
        rw [lookup_setBucket_same] at hb
        exact ((NatSet.mem_inter _ _ _).1 hb).1
      · have hi' := h i
        rwa [lookup_setBucket_ne _ _ _ _ hi] at hi'
    · have hb := h b
      rw [lookup_setBucket_same] at hb
      exact ((NatSet.mem_inter _ _ _).1 hb).2
  · rintro ⟨hmem, hs⟩ i
    by_cases hi : i = b
    · subst hi
      rw [lookup_setBucket_same]
      exact (NatSet.mem_inter _ _ _).2 ⟨hmem i, hs⟩
    · rw [lookup_setBucket_ne _ _ _ _ hi]
      exact hmem i

theorem lookup_of_not_mem (ts : TokenSym) (b : Nat) (h : b ∉ ts.buckets.map Prod.fst) :
    ts.lookup b = (NatSet.univ, 0) := by
  have hnone : ts.buckets.lookup b = none := by
    cases hl : ts.buckets.lookup b with
    | none => rfl
    | some v =>
      exact absurd (List.mem_map.2 ⟨(b, v), mem_of_lookup_eq_some hl, rfl⟩) h
  simp [lookup, hnone]

end TokenSym

/-- The entry that a track gives from the initial entry. -/
def RecentTrack.apply : RecentTrack → RecentEntry → RecentEntry
  | .fromInit k t, e0 => { hits := fun w => e0.hits w + k, sameTtl := t || e0.sameTtl }
  | .cleared k t, _ => { hits := fun _ => k, sameTtl := t }

theorem RecentListSym.evalEntry_eq (r : RecentListSym) (e0 : RecentEntry) :
    r.evalEntry e0 = r.track.apply e0 := by
  unfold RecentListSym.evalEntry
  cases r.track <;> rfl

theorem RecentEntry.eq_iff (e f : RecentEntry) :
    e = f ↔ (∀ w, e.hits w = f.hits w) ∧ e.sameTtl = f.sameTtl := by
  constructor
  · rintro rfl; exact ⟨fun _ => rfl, rfl⟩
  · rintro ⟨hh, hs⟩
    cases e; cases f
    simp only at hh hs
    rw [funext hh, hs]

namespace RecentListSym

/-- The constraints of `r` on the initial entry, with the identity as track. -/
def initOnly (r : RecentListSym) : RecentListSym := { r with track := .fromInit 0 false }

theorem mem_initOnly (r : RecentListSym) (e0 : RecentEntry) : r.initOnly.mem e0 ↔ r.mem e0 :=
  Iff.rfl

theorem mem_initOnly_reqHitsGe (r : RecentListSym) (w : Option Nat) (count : Nat)
    (e0 : RecentEntry) :
    (r.initOnly.reqHitsGe w count).mem e0 ↔ r.mem e0 ∧ count ≤ e0.hits w := by
  rw [mem_reqHitsGe, evalEntry_eq, mem_initOnly]; simp [initOnly, RecentTrack.apply]

theorem mem_initOnly_reqHitsLt (r : RecentListSym) (w : Option Nat) (count : Nat)
    (e0 : RecentEntry) :
    (r.initOnly.reqHitsLt w count).mem e0 ↔ r.mem e0 ∧ e0.hits w < count := by
  rw [mem_reqHitsLt, evalEntry_eq, mem_initOnly]; simp [initOnly, RecentTrack.apply]

theorem mem_initOnly_reqSameTtl (r : RecentListSym) (want : Bool) (e0 : RecentEntry) :
    (r.initOnly.reqSameTtl want).mem e0 ↔ r.mem e0 ∧ e0.sameTtl = want := by
  rw [mem_reqSameTtl, evalEntry_eq, mem_initOnly]; simp [initOnly, RecentTrack.apply]

/-- Restrictions of `r` whose union is the set of initial entries for which a track that adds `k1`
    hits and the TTL flag `t1` gives another entry than one cleared to `k2` hits and the flag `t2`. -/
def initClearedDiffs (k1 : Nat) (t1 : Bool) (k2 : Nat) (t2 : Bool) (r : RecentListSym) :
    List RecentListSym :=
  if k2 < k1 then [r.initOnly]
  else
    [r.initOnly.reqHitsGe none (k2 - k1 + 1), r.initOnly.reqHitsLt (some 0) (k2 - k1)] ++
      (if t1 then (if t2 then [] else [r.initOnly]) else [r.initOnly.reqSameTtl (!t2)])

/-- Restrictions of `r` whose union is the set of initial entries for which the tracks `t1` and `t2`
    give different entries. -/
def trackDiffs : RecentTrack → RecentTrack → RecentListSym → List RecentListSym
  | .fromInit k1 t1, .fromInit k2 t2, r =>
    if k1 ≠ k2 then [r.initOnly]
    else if t1 = t2 then []
    else [r.initOnly.reqSameTtl false]
  | .cleared k1 t1, .cleared k2 t2, r =>
    if k1 ≠ k2 ∨ t1 ≠ t2 then [r.initOnly] else []
  | .fromInit k1 t1, .cleared k2 t2, r => initClearedDiffs k1 t1 k2 t2 r
  | .cleared k1 t1, .fromInit k2 t2, r => initClearedDiffs k2 t2 k1 t1 r

theorem mem_initClearedDiffs (k1 : Nat) (t1 : Bool) (k2 : Nat) (t2 : Bool) (r : RecentListSym)
    (e0 : RecentEntry) :
    (∃ r' ∈ initClearedDiffs k1 t1 k2 t2 r, r'.mem e0) ↔
      r.mem e0 ∧ (RecentTrack.fromInit k1 t1).apply e0 ≠ (RecentTrack.cleared k2 t2).apply e0 := by
  simp only [RecentTrack.apply, ne_eq, RecentEntry.eq_iff]
  unfold initClearedDiffs
  by_cases hk : k2 < k1
  · simp only [hk, ↓reduceIte, List.mem_singleton, exists_eq_left, mem_initOnly]
    constructor
    · intro h; exact ⟨h, fun ⟨hh, _⟩ => by have := hh none; omega⟩
    · exact fun h => h.1
  · simp only [hk, ↓reduceIte, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨r', hr', hm⟩
      rcases hr' with (rfl | rfl) | hr'
      · obtain ⟨hm, hge⟩ := (mem_initOnly_reqHitsGe _ _ _ _).1 hm
        exact ⟨hm, fun ⟨hh, _⟩ => by have := hh none; omega⟩
      · obtain ⟨hm, hlt⟩ := (mem_initOnly_reqHitsLt _ _ _ _).1 hm
        exact ⟨hm, fun ⟨hh, _⟩ => by have := hh (some 0); omega⟩
      · cases t1 <;> cases t2 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
          List.not_mem_nil] at hr'
        · subst hr'
          obtain ⟨hm, hs⟩ := (mem_initOnly_reqSameTtl _ _ _).1 hm
          exact ⟨hm, fun ⟨_, h⟩ => by simp_all⟩
        · subst hr'
          obtain ⟨hm, hs⟩ := (mem_initOnly_reqSameTtl _ _ _).1 hm
          exact ⟨hm, fun ⟨_, h⟩ => by simp_all⟩
        · subst hr'
          exact ⟨hm, fun ⟨_, h⟩ => by simp_all⟩
    · rintro ⟨hm, hne⟩
      have hv := hm.1
      by_cases hh : ∀ w, e0.hits w + k1 = k2
      · have hs : (t1 || e0.sameTtl) ≠ t2 := fun h => hne ⟨hh, h⟩
        cases t1 <;> cases t2
        · exact ⟨r.initOnly.reqSameTtl true, Or.inr (by simp),
            (mem_initOnly_reqSameTtl _ _ _).2 ⟨hm, by simpa using hs⟩⟩
        · exact ⟨r.initOnly.reqSameTtl false, Or.inr (by simp),
            (mem_initOnly_reqSameTtl _ _ _).2 ⟨hm, by simpa using hs⟩⟩
        · exact ⟨r.initOnly, Or.inr (by simp), hm⟩
        · simp at hs
      · obtain ⟨w, hw⟩ : ∃ w, e0.hits w + k1 ≠ k2 :=
          Classical.byContradiction fun h => hh fun w => Classical.byContradiction fun h' => h ⟨w, h'⟩
        have hmono0 : e0.hits (some 0) ≤ e0.hits w := by
          cases w with
          | none => exact hv.2 0
          | some n => exact hv.1 0 n (Nat.zero_le n)
        have hmonoN : e0.hits w ≤ e0.hits none := by
          cases w with
          | none => exact Nat.le_refl _
          | some n => exact hv.2 n
        by_cases hgt : e0.hits w + k1 > k2
        · exact ⟨_, Or.inl (Or.inl rfl), (mem_initOnly_reqHitsGe _ _ _ _).2 ⟨hm, by omega⟩⟩
        · exact ⟨_, Or.inl (Or.inr rfl), (mem_initOnly_reqHitsLt _ _ _ _).2 ⟨hm, by omega⟩⟩

theorem mem_trackDiffs (t1 t2 : RecentTrack) (r : RecentListSym) (e0 : RecentEntry) :
    (∃ r' ∈ trackDiffs t1 t2 r, r'.mem e0) ↔ r.mem e0 ∧ t1.apply e0 ≠ t2.apply e0 := by
  cases t1 with
  | fromInit k1 s1 =>
    cases t2 with
    | fromInit k2 s2 =>
      simp only [trackDiffs, RecentTrack.apply, ne_eq, RecentEntry.eq_iff]
      by_cases hk : k1 = k2
      · subst hk
        by_cases hs : s1 = s2
        · subst hs; simp
        · simp only [ne_eq, not_true_eq_false, ↓reduceIte, hs, List.mem_singleton, exists_eq_left,
            mem_initOnly_reqSameTtl, true_and]
          cases s1 <;> cases s2 <;> cases e0.sameTtl <;> simp_all
      · simp only [ne_eq, hk, not_false_eq_true, ↓reduceIte, List.mem_singleton, exists_eq_left,
          mem_initOnly]
        exact ⟨fun h => ⟨h, fun ⟨hh, _⟩ => hk (by have := hh none; omega)⟩, fun h => h.1⟩
    | cleared k2 s2 => exact mem_initClearedDiffs k1 s1 k2 s2 r e0
  | cleared k1 s1 =>
    cases t2 with
    | fromInit k2 s2 =>
      rw [show trackDiffs (.cleared k1 s1) (.fromInit k2 s2) r = initClearedDiffs k2 s2 k1 s1 r from rfl,
        mem_initClearedDiffs]
      exact and_congr_right fun _ => ne_comm
    | cleared k2 s2 =>
      simp only [trackDiffs, RecentTrack.apply, ne_eq, RecentEntry.eq_iff]
      by_cases h : k1 ≠ k2 ∨ s1 ≠ s2
      · simp only [h, ↓reduceIte, List.mem_singleton, exists_eq_left, mem_initOnly]
        refine ⟨fun hm => ⟨hm, fun ⟨hh, hs⟩ => ?_⟩, fun h => h.1⟩
        rcases h with h | h
        · exact h (hh none)
        · exact h hs
      · have h' : k1 = k2 ∧ s1 = s2 :=
          ⟨Classical.byContradiction fun hk => h (Or.inl hk),
           Classical.byContradiction fun hs => h (Or.inr hs)⟩
        obtain ⟨rfl, rfl⟩ := h'
        simp

end RecentListSym

namespace RecentSym

theorem mem_setList (km : RecentKeyMap) (rs : RecentSym) (l : Nat) (r : RecentListSym)
    (p : Packet) :
    (rs.setList l r).mem km p ↔
      (∀ l', l' ≠ l → (rs.lookup l').mem (p.recent l' (p.recentKey (km.keyOf l').1 (km.keyOf l').2))) ∧
        r.mem (p.recent l (p.recentKey (km.keyOf l).1 (km.keyOf l).2)) := by
  unfold mem
  constructor
  · intro h
    refine ⟨fun l' hl' => ?_, ?_⟩
    · have := h l'; rwa [lookup_setList_ne _ _ _ _ hl'] at this
    · have := h l; rwa [lookup_setList_same] at this
  · rintro ⟨hne, hl⟩ l'
    by_cases h : l' = l
    · subst h; rw [lookup_setList_same]; exact hl
    · rw [lookup_setList_ne _ _ _ _ h]; exact hne l' h

theorem lookup_of_not_mem (rs : RecentSym) (l : Nat) (h : l ∉ rs.lists.map Prod.fst) :
    rs.lookup l = RecentListSym.init :=
  lookup_init_of_not_mem rs l fun ⟨q, hq, hql⟩ => h (List.mem_map.2 ⟨q, hq, hql⟩)

end RecentSym

/-- Keep the initial memberships for which two current memberships differ. -/
def SetBitSym.restrictDiff (c1 c2 : Option Bool) (e : SetBitSym) : SetBitSym :=
  { e with initTrue := e.initTrue && (c1.getD true != c2.getD true),
           initFalse := e.initFalse && (c1.getD false != c2.getD false),
           initShort := false }

theorem SetBitSym.mem_restrictDiff (c1 c2 : Option Bool) (e : SetBitSym) (x : Option Bool) :
    (e.restrictDiff c1 c2).mem x ↔ e.mem x ∧ x.any (fun b => c1.getD b != c2.getD b) = true := by
  rcases x with _ | x
  · simp [restrictDiff, mem]
  · cases x <;> simp [restrictDiff, mem]

theorem SetSym.lookup_of_not_mem (ss : SetSym) (n : Nat) (h : n ∉ ss.sets.map Prod.fst) :
    ss.lookup n = {} := by
  have hnone : ss.sets.lookup n = none := by
    cases hl : ss.sets.lookup n with
    | none => rfl
    | some v => exact absurd (List.mem_map.2 ⟨(n, v), mem_of_lookup_eq_some hl, rfl⟩) h
  simp [SetSym.lookup, hnone]

/-- Branches whose union is the set of packets of `b` for which `b1` and `b2` leave different
    persistent states: one per bit of `connmark`, one per bucket whose consumption differs, and the
    restrictions of the `recent` entry of the packet for each list. -/
def persistDiffs (b1 b2 b : SymBranch) : List SymBranch :=
  ((List.finRange 32).map fun i =>
    { b with marks := b.marks.restrictBit i fun x y => b1.marks.curConn i x y != b2.marks.curConn i x y }) ++
  ((b1.tokens.buckets.map Prod.fst ++ b2.tokens.buckets.map Prod.fst).filterMap fun k =>
    let c1 := (b1.tokens.lookup k).2
    let c2 := (b2.tokens.lookup k).2
    if c1 = c2 then none
    else some { b with tokens := b.tokens.restrict k (NatSet.atLeast (min c1 c2 + 1)) }) ++
  ((b1.recent.lists.map Prod.fst ++ b2.recent.lists.map Prod.fst).flatMap fun l =>
    (RecentListSym.trackDiffs (b1.recent.lookup l).track (b2.recent.lookup l).track
      (b.recent.lookup l)).map fun r => { b with recent := b.recent.setList l r }) ++
  ((b1.sets.sets.map Prod.fst ++ b2.sets.sets.map Prod.fst).map fun n =>
    let e := (b.sets.lookup n).restrictDiff (b1.sets.lookup n).cur (b2.sets.lookup n).cur
    { b with sets := b.sets.setEntry n e })

theorem State.persistent_ne_iff (s t : State) :
    s.persistent ≠ t.persistent ↔
      s.connmark ≠ t.connmark ∨ (∃ k, s.tokens k ≠ t.tokens k) ∨
        (∃ l a, s.recent l a ≠ t.recent l a) ∨ (∃ n k, s.sets n k ≠ t.sets n k) := by
  constructor
  · intro hne
    refine Classical.byContradiction fun h => hne ?_
    simp only [not_or, not_exists, Classical.not_not] at h
    obtain ⟨hc, ht, hr, hs⟩ := h
    simp only [State.persistent, hc, funext ht, funext fun l => funext (hr l),
      funext fun n => funext (hs n)]
  · intro h heq
    simp only [State.persistent, Persistent.mk.injEq] at heq
    obtain ⟨hc, ht, hr, hs⟩ := heq
    rcases h with h | ⟨k, h⟩ | ⟨l, a, h⟩ | ⟨n, k, h⟩
    · exact h hc
    · exact h (congrFun ht k)
    · exact h (congrFun (congrFun hr l) a)
    · exact h (congrFun (congrFun hs n) k)

theorem mem_persistDiffs (km : RecentKeyMap) (b1 b2 b : SymBranch) (p : Packet) :
    (∃ d ∈ persistDiffs b1 b2 b, d.mem km p) ↔
      b.mem km p ∧ (b1.evalState km p).persistent ≠ (b2.evalState km p).persistent := by
  rw [State.persistent_ne_iff]
  simp only [SymBranch.evalState]
  constructor
  · rintro ⟨d, hd, hm⟩
    simp only [persistDiffs, List.mem_append, List.mem_map, List.mem_filterMap,
      List.mem_flatMap] at hd
    rcases hd with ((⟨i, _, rfl⟩ | ⟨k, _, hk⟩) | ⟨l, hl, r, hr, rfl⟩) | ⟨n, hn, rfl⟩
    · obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm
      obtain ⟨hmk, hbit⟩ := (MarkSym.mem_restrictBit _ _ _ _ _).1 hmk
      refine ⟨⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩, Or.inl ?_⟩
      exact (MarkSym.evalConn_ne_iff _ _ _ _).2 ⟨i, by simpa using hbit⟩
    · split at hk
      · cases hk
      · rename_i hc
        cases hk
        obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm
        obtain ⟨htk, hs⟩ := (TokenSym.mem_restrict _ _ _ _).1 htk
        refine ⟨⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩, Or.inr (Or.inl ⟨k, ?_⟩)⟩
        have := (NatSet.mem_atLeast _ _).1 hs
        simp only [TokenSym.evalTokens]
        omega
    · obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm
      obtain ⟨hother, hr'⟩ := (RecentSym.mem_setList _ _ _ _ _).1 hrc
      obtain ⟨hlm, hne⟩ := (RecentListSym.mem_trackDiffs _ _ _ _).1 ⟨r, hr, hr'⟩
      refine ⟨⟨hp, hpkt, hmk, htk, fun l' => ?_, hat, hst⟩,
        Or.inr (Or.inr (Or.inl ⟨l, p.recentKey (km.keyOf l).1 (km.keyOf l).2, ?_⟩))⟩
      · by_cases h : l' = l
        · subst h; exact hlm
        · exact hother l' h
      · simp only [RecentSym.evalRecent, ↓reduceIte, RecentListSym.evalEntry_eq]
        exact hne
    · obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm
      obtain ⟨hn', hother⟩ := (SetSym.mem_setEntry _ _ _ _ _).1 hst
      obtain ⟨hnm, hne⟩ := (SetBitSym.mem_restrictDiff _ _ _ _).1 hn'
      refine ⟨⟨hp, hpkt, hmk, htk, hrc, hat, fun n' => ?_⟩,
        Or.inr (Or.inr (Or.inr ⟨n, p.setKey n (km.setDims n), ?_⟩))⟩
      · by_cases h : n' = n
        · subst h; exact hnm
        · exact hother n' h
      · unfold SetSym.initBit at hne
        simp only [SetSym.evalSets, SetBitSym.eval, and_true]
        cases hok : p.setDimsOk n (km.setDims n) <;> simp only [hok] at hne ⊢
        · simp at hne
        · simpa using hne
  · rintro ⟨hm, h⟩
    obtain ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩ := hm
    rcases h with h | ⟨k, h⟩ | ⟨l, a, h⟩ | ⟨n, k, h⟩
    · obtain ⟨i, hi⟩ := (MarkSym.evalConn_ne_iff _ _ _ _).1 h
      refine ⟨_, List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
        (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)))))), hp, hpkt, ?_, htk, hrc, hat, hst⟩
      exact (MarkSym.mem_restrictBit _ _ _ _ _).2 ⟨hmk, by simpa using hi⟩
    · simp only [TokenSym.evalTokens] at h
      have hc : (b1.tokens.lookup k).2 ≠ (b2.tokens.lookup k).2 := fun hc => h (by rw [hc])
      have hkeys : k ∈ b1.tokens.buckets.map Prod.fst ++ b2.tokens.buckets.map Prod.fst := by
        refine Classical.byContradiction fun hk => hc ?_
        simp only [List.mem_append, not_or] at hk
        rw [TokenSym.lookup_of_not_mem _ _ hk.1, TokenSym.lookup_of_not_mem _ _ hk.2]
      let lo := min (b1.tokens.lookup k).2 (b2.tokens.lookup k).2 + 1
      refine ⟨{ b with tokens := b.tokens.restrict k (NatSet.atLeast lo) },
        List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
        (List.mem_filterMap.2 ⟨k, hkeys, ?_⟩)))))), hp, hpkt, hmk, ?_, hrc, hat, hst⟩
      · simp only [hc, ↓reduceIte]; rfl
      · exact (TokenSym.mem_restrict _ _ _ _).2 ⟨htk, (NatSet.mem_atLeast _ _).2 (by omega)⟩
    · simp only [RecentSym.evalRecent] at h
      split at h
      · rename_i ha
        subst ha
        rw [RecentListSym.evalEntry_eq, RecentListSym.evalEntry_eq] at h
        have hkeys : l ∈ b1.recent.lists.map Prod.fst ++ b2.recent.lists.map Prod.fst := by
          refine Classical.byContradiction fun hk => h ?_
          simp only [List.mem_append, not_or] at hk
          rw [RecentSym.lookup_of_not_mem _ _ hk.1, RecentSym.lookup_of_not_mem _ _ hk.2]
        obtain ⟨r, hr, hrm⟩ := (RecentListSym.mem_trackDiffs _ _ (b.recent.lookup l) _).2 ⟨hrc l, h⟩
        refine ⟨_, List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨l, hkeys,
          List.mem_map.2 ⟨r, hr, rfl⟩⟩)))), hp, hpkt, hmk, htk, ?_, hat, hst⟩
        exact (RecentSym.mem_setList _ _ _ _ _).2 ⟨fun l' _ => hrc l', hrm⟩
      · exact absurd rfl h
    · simp only [SetSym.evalSets] at h
      split at h
      · rename_i hk
        have hinit : SetSym.initBit km p n = some (p.sets n (p.setKey n (km.setDims n))) := by
          simp [SetSym.initBit, hk.1]
        have hne : (SetSym.initBit km p n).any
            (fun b => (b1.sets.lookup n).cur.getD b != (b2.sets.lookup n).cur.getD b) = true := by
          rw [hinit]; obtain ⟨_, rfl⟩ := hk; simpa [SetBitSym.eval] using h
        have hkeys : n ∈ b1.sets.sets.map Prod.fst ++ b2.sets.sets.map Prod.fst := by
          refine Classical.byContradiction fun hn => ?_
          simp only [List.mem_append, not_or] at hn
          rw [SetSym.lookup_of_not_mem _ _ hn.1, SetSym.lookup_of_not_mem _ _ hn.2, hinit] at hne
          simp at hne
        refine ⟨_, List.mem_append.2 (Or.inr (List.mem_map.2 ⟨n, hkeys, rfl⟩)),
          hp, hpkt, hmk, htk, hrc, hat, ?_⟩
        exact (SetSym.mem_setEntry _ _ _ _ _).2
          ⟨(SetBitSym.mem_restrictDiff _ _ _ _).2 ⟨hst n, hne⟩, fun n' _ => hst n'⟩
      · exact absurd rfl h

/-- A cheap test that two branches leave the same persistent state for every packet: same
    `connmark` tables, same consumption of every bucket, same track of every `recent` list. -/
def samePersist (b1 b2 : SymBranch) : Bool :=
  tableEq b1.marks.curConn b2.marks.curConn &&
  (b1.tokens.buckets.map Prod.fst ++ b2.tokens.buckets.map Prod.fst).all (fun k =>
    (b1.tokens.lookup k).2 == (b2.tokens.lookup k).2) &&
  (b1.recent.lists.map Prod.fst ++ b2.recent.lists.map Prod.fst).all (fun l =>
    (b1.recent.lookup l).track == (b2.recent.lookup l).track) &&
  (b1.sets.sets.map Prod.fst ++ b2.sets.sets.map Prod.fst).all (fun n =>
    (b1.sets.lookup n).cur == (b2.sets.lookup n).cur)

theorem samePersist_sound {b1 b2 : SymBranch} (h : samePersist b1 b2 = true) (km : RecentKeyMap)
    (p : Packet) : (b1.evalState km p).persistent = (b2.evalState km p).persistent := by
  simp only [samePersist, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hc, ht⟩, hr⟩, hs⟩ := h
  refine Classical.byContradiction fun hne => ?_
  rcases (State.persistent_ne_iff _ _).1 hne with h | ⟨k, h⟩ | ⟨l, a, h⟩ | ⟨n, k, h⟩
  · simp only [SymBranch.evalState, MarkSym.evalConn, tableEq_eq hc] at h
    exact h rfl
  · simp only [SymBranch.evalState, TokenSym.evalTokens] at h
    by_cases hk : k ∈ b1.tokens.buckets.map Prod.fst ++ b2.tokens.buckets.map Prod.fst
    · exact h (by rw [ht k hk])
    · simp only [List.mem_append, not_or] at hk
      rw [TokenSym.lookup_of_not_mem _ _ hk.1, TokenSym.lookup_of_not_mem _ _ hk.2] at h
      exact h rfl
  · simp only [SymBranch.evalState, RecentSym.evalRecent, RecentListSym.evalEntry_eq] at h
    split at h
    · by_cases hl : l ∈ b1.recent.lists.map Prod.fst ++ b2.recent.lists.map Prod.fst
      · exact h (by rw [hr l hl])
      · simp only [List.mem_append, not_or] at hl
        rw [RecentSym.lookup_of_not_mem _ _ hl.1, RecentSym.lookup_of_not_mem _ _ hl.2] at h
        exact h rfl
    · exact h rfl
  · simp only [SymBranch.evalState, SetSym.evalSets, SetBitSym.eval] at h
    split at h
    · by_cases hn : n ∈ b1.sets.sets.map Prod.fst ++ b2.sets.sets.map Prod.fst
      · exact h (by rw [hs n hn])
      · simp only [List.mem_append, not_or] at hn
        rw [SetSym.lookup_of_not_mem _ _ hn.1, SetSym.lookup_of_not_mem _ _ hn.2] at h
        exact h rfl
    · exact h rfl

/-! ### Searching for a packet whose full result differs -/

/-- Agreement of two full results: the persistent states are equal, and so are the decisions when
    `cmp` (with `cmp = false`, only the persistent states are compared). -/
def FullAgree (cmp : Bool) (x y : Action × Persistent) : Prop :=
  (cmp = true → x.1 = y.1) ∧ x.2 = y.2

theorem fullAgree_true (x y : Action × Persistent) : FullAgree true x y ↔ x = y := by
  constructor
  · rintro ⟨h1, h2⟩; exact Prod.ext (h1 rfl) h2
  · rintro rfl; exact ⟨fun _ => rfl, rfl⟩

/-- A packet of `region` in both `c1` and `c2` whose full results differ (only the persistent
    states when `!cmp`); `r1` is the part of `region` in `c1`. -/
def pairFullDiff (cmp : Bool) (region r1 : PacketSet) (c1 c2 : SymBranch × Action) :
    Option Packet :=
  if !pktsMeet r1 c2.1.pkts then none
  else
    let b0 := SymBranch.interInit c1.1 c2.1
    let pk := SymSet.inter region b0.pkts
    if SymSet.isEmpty pk then none
    else
      let b : SymBranch := { b0 with pkts := pk }
      if cmp && c1.2 != c2.2 then b.choose
      else (persistDiffs c1.1 c2.1 b).findSome? SymBranch.choose

private theorem mem_restrictPkts {km : RecentKeyMap} {b0 : SymBranch} {region : PacketSet}
    {p : Packet} :
    SymBranch.mem km { b0 with pkts := SymSet.inter region b0.pkts } p ↔
      (∃ hp : p.headerValid, SymSet.mem region (StatelessPacket.ofPacket p hp)) ∧ b0.mem km p := by
  constructor
  · rintro ⟨hp, hpkt, hmk, htk, hrc, hat, hst⟩
    obtain ⟨hreg, hb⟩ := (SymSet.mem_inter _ _ _).1 hpkt
    exact ⟨⟨hp, hreg⟩, hp, hb, hmk, htk, hrc, hat, hst⟩
  · rintro ⟨⟨hp, hreg⟩, _, hb, hmk, htk, hrc, hat, hst⟩
    exact ⟨hp, (SymSet.mem_inter _ _ _).2 ⟨hreg, hb⟩, hmk, htk, hrc, hat, hst⟩

theorem pairFullDiff_some {km : RecentKeyMap} {cmp : Bool} {region r1 : PacketSet}
    {c1 c2 : SymBranch × Action} {p : Packet} (h : pairFullDiff cmp region r1 c1 c2 = some p) :
    p.valid ∧ (∃ hp : p.headerValid, SymSet.mem region (StatelessPacket.ofPacket p hp)) ∧
      c1.1.mem km p ∧ c2.1.mem km p ∧
      ¬ FullAgree cmp (c1.2, (c1.1.evalState km p).persistent) (c2.2, (c2.1.evalState km p).persistent) := by
  unfold pairFullDiff at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · next hne =>
    obtain ⟨hv, hm⟩ := SymBranch.choose_mem km _ p h
    obtain ⟨hreg, hb⟩ := mem_restrictPkts.1 hm
    obtain ⟨hm1, hm2⟩ := (SymBranch.mem_interInit km c1.1 c2.1 p hv).1 hb
    simp only [Bool.and_eq_true, bne_iff_ne] at hne
    exact ⟨hv, hreg, hm1, hm2, fun ⟨ha, _⟩ => hne.2 (ha hne.1)⟩
  · obtain ⟨d, hd, hc⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨hv, hm⟩ := SymBranch.choose_mem km _ p hc
    obtain ⟨hb, hne⟩ := (mem_persistDiffs km _ _ _ p).1 ⟨d, hd, hm⟩
    obtain ⟨hreg, hb⟩ := mem_restrictPkts.1 hb
    obtain ⟨hm1, hm2⟩ := (SymBranch.mem_interInit km c1.1 c2.1 p hv).1 hb
    exact ⟨hv, hreg, hm1, hm2, fun ⟨_, hs⟩ => hne hs⟩

theorem pairFullDiff_none {km : RecentKeyMap} {cmp : Bool} {region : PacketSet}
    {c1 c2 : SymBranch × Action}
    (h : pairFullDiff cmp region (SymSet.inter region c1.1.pkts) c1 c2 = none)
    {p : Packet} (hv : p.valid) (hreg : SymSet.mem region (StatelessPacket.ofPacket p hv.1))
    (hm1 : c1.1.mem km p) (hm2 : c2.1.mem km p) :
    FullAgree cmp (c1.2, (c1.1.evalState km p).persistent) (c2.2, (c2.1.evalState km p).persistent) := by
  have h12 := (SymBranch.mem_interInit km c1.1 c2.1 p hv).2 ⟨hm1, hm2⟩
  have hb : SymBranch.mem km { SymBranch.interInit c1.1 c2.1 with
      pkts := SymSet.inter region (SymBranch.interInit c1.1 c2.1).pkts } p :=
    mem_restrictPkts.2 ⟨⟨hv.1, hreg⟩, h12⟩
  obtain ⟨hp, hpkt12, _⟩ := h12
  have hpk : SymSet.mem c1.1.pkts (StatelessPacket.ofPacket p hp) ∧
      SymSet.mem c2.1.pkts (StatelessPacket.ofPacket p hp) :=
    (SymSet.mem_inter c1.1.pkts c2.1.pkts _).1 hpkt12
  unfold pairFullDiff at h
  split at h
  · rename_i hemp
    exact absurd ⟨(SymSet.mem_inter _ _ _).2 ⟨hreg, hpk.1⟩, hpk.2⟩
      (pktsMeet_sound (by simpa using hemp) _)
  dsimp only at h
  split at h
  · rename_i hemp
    exact absurd ((SymSet.mem_inter _ _ _).2 ⟨hreg, hpkt12⟩) ((SymSet.isEmpty_iff _).1 hemp _)
  split at h
  · exact absurd hb ((SymBranch.choose_none_iff km _).1 h p hv)
  · next hne =>
    simp only [Bool.and_eq_true, bne_iff_ne, not_and, Classical.not_not] at hne
    refine ⟨hne, Classical.byContradiction fun hs => ?_⟩
    obtain ⟨d, hd, hdm⟩ := (mem_persistDiffs km c1.1 c2.1 _ p).2 ⟨hb, hs⟩
    exact (SymBranch.choose_none_iff km d).1 (List.findSome?_eq_none_iff.1 h d hd) p hv hdm

/-- Find a valid packet of `region` whose full results under `p1` and `p2` differ (only the
    persistent states when `!cmp`), or `none` if there is none. Shared pieces and pieces whose
    `recent` or token constraints cannot hold together are skipped as in `findStatefulDiff`; pairs
    with the same decision (or `!cmp`) and the same persistent effect (`samePersist`) are skipped
    without building an intersection. -/
def findStatefulFullDiff (cmp : Bool) (p1 p2 : StatefulPartition)
    (region : PacketSet := SymSet.univ) : Option Packet :=
  let a1 := p1.toArray
  let a2 := p2.toArray
  let idx1 := Thunk.mk fun _ => pieceIndex p1
  let idx2 := Thunk.mk fun _ => pieceIndex p2
  let groups := pieceGroups p2 region fun c => !isSharedPiece a1 idx1.get c
  p1.findSome? fun c1 =>
    if !pktsMeet region c1.1.pkts then none
    else if isSharedPiece a2 idx2.get c1 then none
    else
      let r1 := SymSet.inter region c1.1.pkts
      let h1 := hulls r1
      groups.findSome? fun g =>
        if (TokenSym.interInit c1.1.tokens g.1.2.1).isEmpty then none
        else if (RecentSym.interInit c1.1.recent g.1.2.2).isEmpty then none
        else g.2.findSome? fun x =>
          if !hullsMeet h1 x.2 then none
          else if (!cmp || c1.2 == x.1.2) && samePersist c1.1 x.1.1 then none
          else pairFullDiff cmp region r1 c1 x.1

theorem findStatefulFullDiff_some {km : RecentKeyMap} {p1 p2 : StatefulPartition}
    {f1 f2 : Packet → Action × Persistent}
    (h1 : StatefulPartition.FullCorrect km p1 f1) (h2 : StatefulPartition.FullCorrect km p2 f2)
    (cmp : Bool) (region : PacketSet) {p : Packet}
    (h : findStatefulFullDiff cmp p1 p2 region = some p) :
    p.valid ∧ (∃ hp : p.headerValid, SymSet.mem region (StatelessPacket.ofPacket p hp)) ∧
      ¬ FullAgree cmp (f1 p) (f2 p) := by
  obtain ⟨c1, hc1, h'⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h'
  split at h'
  · cases h'
  split at h'
  · cases h'
  obtain ⟨g, hg, h''⟩ := List.exists_of_findSome?_eq_some h'
  split at h''
  · cases h''
  split at h''
  · cases h''
  obtain ⟨x, hx, h'''⟩ := List.exists_of_findSome?_eq_some h''
  split at h'''
  · cases h'''
  split at h'''
  · cases h'''
  obtain ⟨hv, hreg, hm1, hm2, hne⟩ := pairFullDiff_some (km := km) h'''
  refine ⟨hv, hreg, ?_⟩
  rw [h1.sound c1 hc1 p hv hm1, h2.sound x.1 (mem_pieceGroups hg hx) p hv hm2]
  exact hne

theorem findStatefulFullDiff_none_iff {km : RecentKeyMap} {p1 p2 : StatefulPartition}
    {f1 f2 : Packet → Action × Persistent}
    (h1 : StatefulPartition.FullCorrect km p1 f1) (h2 : StatefulPartition.FullCorrect km p2 f2)
    (cmp : Bool) (region : PacketSet) :
    findStatefulFullDiff cmp p1 p2 region = none ↔
      ∀ (p : Packet) (hv : p.valid),
        SymSet.mem region (StatelessPacket.ofPacket p hv.1) → FullAgree cmp (f1 p) (f2 p) := by
  constructor
  · intro hnone p hv hreg
    obtain ⟨c1, hc1, hm1⟩ := h1.cover p hv
    obtain ⟨c2, hc2, hm2⟩ := h2.cover p hv
    have e1 := h1.sound c1 hc1 p hv hm1
    have e2 := h2.sound c2 hc2 p hv hm2
    rw [e1, e2]
    have hrefl : ∀ y, FullAgree cmp y y := fun _ => ⟨fun _ => rfl, rfl⟩
    refine Classical.byContradiction fun hne => ?_
    have h1' := List.findSome?_eq_none_iff.1 hnone c1 hc1
    obtain ⟨hp, hpkt1, hmk1, htk1, hrc1, hat1⟩ := id hm1
    obtain ⟨hp2, hpkt2, hmk2, htk2, hrc2, hat2⟩ := id hm2
    have hr1 := (SymSet.mem_inter _ _ _).2 ⟨hreg, hpkt1⟩
    dsimp only at h1'
    split at h1'
    · next hemp => exact pktsMeet_sound (by simpa using hemp) _ ⟨hreg, hpkt1⟩
    split at h1'
    · next hsh =>
      -- `c1` is a piece of `p2` too
      have := h2.sound c1 (mem_of_isSharedPiece hsh) p hv hm1
      rw [e2] at this
      exact hne (this ▸ hrefl _)
    have hr2e : pktsMeet region c2.1.pkts = true := by
      cases hh : pktsMeet region c2.1.pkts with
      | true => rfl
      | false => exact absurd ⟨hreg, hpkt2⟩ (pktsMeet_sound hh _)
    have hkeep : (!isSharedPiece p1.toArray (pieceIndex p1) c2) = true := by
      cases hsh : isSharedPiece p1.toArray (pieceIndex p1) c2 with
      | false => rfl
      | true =>
        -- `c2` is a piece of `p1` too
        have := h1.sound c2 (mem_of_isSharedPiece hsh) p hv hm2
        rw [e1] at this
        exact absurd (this ▸ hrefl _) hne
    obtain ⟨g, hg, hgk, hcg⟩ := exists_pieceGroups
      (keep := fun c => !isSharedPiece p1.toArray (Thunk.mk fun _ => pieceIndex p1).get c) hc2 hr2e hkeep
    have h2' := List.findSome?_eq_none_iff.1 h1' g hg
    rw [hgk] at h2'
    simp only [pieceKey] at h2'
    cases ht : (TokenSym.interInit c1.1.tokens c2.1.tokens).isEmpty with
    | true =>
      exact (TokenSym.isEmpty_iff _).1 ht _ ((TokenSym.mem_interInit _ _ _).2 ⟨htk1, htk2⟩)
    | false =>
    cases hrr : (RecentSym.interInit c1.1.recent c2.1.recent).isEmpty with
    | true =>
      exact RecentSym.not_mem_of_isEmpty hrr km p
        ((RecentSym.mem_interInit km _ _ p hv.2.2).2 ⟨hrc1, hrc2⟩)
    | false =>
    simp only [ht, hrr, Bool.false_eq_true, ↓reduceIte] at h2'
    have h3 := List.findSome?_eq_none_iff.1 h2' _ hcg
    simp only [hullsMeet_of_mem hr1 hpkt2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
    split at h3
    · next hskip =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hskip
      obtain ⟨hact, hsame⟩ := hskip
      refine hne ⟨fun hc => ?_, samePersist_sound hsame km p⟩
      rcases hact with hc' | hc'
      · rw [hc] at hc'; cases hc'
      · exact hc'
    · exact hne (pairFullDiff_none h3 hv hreg hm1 hm2)
  · intro hall
    cases h : findStatefulFullDiff cmp p1 p2 region with
    | none => rfl
    | some p =>
      obtain ⟨hv, ⟨_, hreg⟩, hne⟩ := findStatefulFullDiff_some h1 h2 cmp region h
      exact absurd (hall p hv hreg) hne

/-- Check that two stateful partitions give the same decision and leave the same persistent state
    for every valid packet. -/
def checkStatefulFullEquiv (p1 p2 : StatefulPartition) : Option Packet :=
  findStatefulFullDiff true p1 p2 SymSet.univ

theorem checkStatefulFullEquiv_none_iff {km : RecentKeyMap} {p1 p2 : StatefulPartition}
    {f1 f2 : Packet → Action × Persistent}
    (h1 : StatefulPartition.FullCorrect km p1 f1) (h2 : StatefulPartition.FullCorrect km p2 f2) :
    checkStatefulFullEquiv p1 p2 = none ↔ ∀ p : Packet, p.valid → f1 p = f2 p := by
  unfold checkStatefulFullEquiv
  rw [findStatefulFullDiff_none_iff h1 h2 true SymSet.univ]
  exact ⟨fun h p hv => (fullAgree_true _ _).1 (h p hv (SymSet.mem_univ _)),
    fun h p hv _ => (fullAgree_true _ _).2 (h p hv)⟩

theorem checkStatefulFullEquiv_some {km : RecentKeyMap} {p1 p2 : StatefulPartition}
    {f1 f2 : Packet → Action × Persistent}
    (h1 : StatefulPartition.FullCorrect km p1 f1) (h2 : StatefulPartition.FullCorrect km p2 f2)
    {p : Packet} (h : checkStatefulFullEquiv p1 p2 = some p) :
    p.valid ∧ f1 p ≠ f2 p := by
  obtain ⟨hv, _, hne⟩ := findStatefulFullDiff_some h1 h2 true SymSet.univ h
  exact ⟨hv, fun heq => hne ((fullAgree_true _ _).2 heq)⟩

/-- Check that two rulesets give the same decision and leave the same persistent state. -/
def checkStatefulRulesetFullEquiv (c1 : Chains) (d1 : Nat) (p1 : Action)
    (c2 : Chains) (d2 : Nat) (p2 : Action) (main : ChainName) : Option Packet :=
  checkStatefulFullEquiv (symEvalStatefulRuleset c1 d1 main p1) (symEvalStatefulRuleset c2 d2 main p2)

theorem checkStatefulRulesetFullEquiv_none_iff (km : RecentKeyMap)
    (c1 : Chains) (d1 : Nat) (p1 : Action)
    (c2 : Chains) (d2 : Nat) (p2 : Action) (main : ChainName)
    (h1 : isStatefulChains km c1 = true) (h2 : isStatefulChains km c2 = true) :
    checkStatefulRulesetFullEquiv c1 d1 p1 c2 d2 p2 main = none ↔
      ∀ p : Packet, p.valid →
        evalRulesetFull c1 d1 main p1 p = evalRulesetFull c2 d2 main p2 p :=
  checkStatefulFullEquiv_none_iff
    (symEvalStatefulRuleset_fullCorrect km c1 d1 main p1 h1)
    (symEvalStatefulRuleset_fullCorrect km c2 d2 main p2 h2)

/-- A certified full equivalence holds on every trace (`Network.runTrace_eq`). -/
theorem checkStatefulRulesetFullEquiv_trace (km : RecentKeyMap)
    (c1 : Chains) (d1 : Nat) (p1 : Action)
    (c2 : Chains) (d2 : Nat) (p2 : Action) (main : ChainName)
    (h1 : isStatefulChains km c1 = true) (h2 : isStatefulChains km c2 = true)
    (h : checkStatefulRulesetFullEquiv c1 d1 p1 c2 d2 p2 main = none)
    (s : Store) (trace : List TraceStep) (hv : TraceValid (evalRulesetFull c1 d1 main p1) s trace) :
    runTrace (evalRulesetFull c1 d1 main p1) s trace = runTrace (evalRulesetFull c2 d2 main p2) s trace :=
  runTrace_eq ((checkStatefulRulesetFullEquiv_none_iff km c1 d1 p1 c2 d2 p2 main h1 h2).1 h) s trace hv

/-! ### Evolution with the persistent state -/

/-- The contract of a firewall evolution on full results: the safety obligations are on the
    decision of V2, the effect is a change of the full result in the delta, and outside the delta
    the full results are equal. -/
def mkFullContract (f1 f2 : Packet → Action × Persistent) (valid delta : PacketSet)
    (spec : SafetySpec) : DiffContract Packet (Action × Persistent) where
  v1 := f1
  v2 := f2
  validInput := fun p => ∃ hp : p.headerValid, p.valid ∧
    SymSet.mem valid (StatelessPacket.ofPacket p hp)
  inDelta := fun p => ∃ hp : p.headerValid, SymSet.mem delta (StatelessPacket.ofPacket p hp)
  specV2 := fun p r =>
    ∀ hp : p.headerValid, ∀ o ∈ spec, SymSet.mem o.1 (StatelessPacket.ofPacket p hp) → o.2 r.1 = true

/-- The persistent state is the same for every valid packet of the delta: only decisions change
    there. An intent with `state_changes: allowed` drops this obligation. -/
def StateKept (f1 f2 : Packet → Action × Persistent) (valid delta : PacketSet) : Prop :=
  ∀ (p : Packet) (hv : p.valid), SymSet.mem (SymSet.inter valid delta) (StatelessPacket.ofPacket p hv.1) →
    (f1 p).2 = (f2 p).2

/-- A regression: a packet outside the delta whose full result changes, or, unless
    `stateChanges`, a packet of the delta whose persistent state changes. -/
def stateRegression (stateChanges : Bool) (p1 p2 : StatefulPartition) (valid delta : PacketSet) :
    Option Packet :=
  match findStatefulFullDiff true p1 p2 (SymSet.diff valid delta) with
  | some cex => some cex
  | none => if stateChanges then none else findStatefulFullDiff false p1 p2 (SymSet.inter valid delta)

theorem stateRegression_none_iff {km : RecentKeyMap} {p1 p2 : StatefulPartition}
    {f1 f2 : Packet → Action × Persistent}
    (h1 : StatefulPartition.FullCorrect km p1 f1) (h2 : StatefulPartition.FullCorrect km p2 f2)
    (stateChanges : Bool) (valid delta : PacketSet) :
    stateRegression stateChanges p1 p2 valid delta = none ↔
      (∀ (p : Packet) (hv : p.valid), SymSet.mem (SymSet.diff valid delta)
        (StatelessPacket.ofPacket p hv.1) → f1 p = f2 p) ∧
      (stateChanges = false → StateKept f1 f2 valid delta) := by
  unfold stateRegression StateKept
  have hout := findStatefulFullDiff_none_iff h1 h2 true (SymSet.diff valid delta)
  have hin := findStatefulFullDiff_none_iff h1 h2 false (SymSet.inter valid delta)
  have hfa : ∀ x y : Action × Persistent, FullAgree false x y ↔ x.2 = y.2 :=
    fun x y => ⟨fun h => h.2, fun h => ⟨fun h' => absurd h' Bool.false_ne_true, h⟩⟩
  simp only [hfa] at hin
  cases ho : findStatefulFullDiff true p1 p2 (SymSet.diff valid delta) with
  | some cex =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hall
    obtain ⟨hv, ⟨_, hreg⟩, hne⟩ := findStatefulFullDiff_some h1 h2 true _ ho
    exact absurd ((fullAgree_true _ _).2 (hall cex hv hreg)) hne
  | none =>
    have hall := hout.1 ho
    have hall' : ∀ (p : Packet) (hv : p.valid), SymSet.mem (SymSet.diff valid delta)
        (StatelessPacket.ofPacket p hv.1) → f1 p = f2 p :=
      fun p hv hm => (fullAgree_true _ _).1 (hall p hv hm)
    cases stateChanges with
    | true => simp only [↓reduceIte, true_iff]; exact ⟨hall', fun h => by cases h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hin, forall_const]
      exact ⟨fun h => ⟨hall', h⟩, fun h => h.2⟩

/-- `checkStatefulEvolution` on full results: safety of V2, a change of the full result in the
    delta, no change of the full result outside it, and, unless `stateChanges`, no change of the
    persistent state in the delta. -/
def checkStatefulFullEvolution (p1 p2 : StatefulPartition) (valid delta : PacketSet)
    (spec : SafetySpec) (stateChanges : Bool) : Option StatefulEvolutionFailure :=
  match checkStatefulSafety p2 valid spec with
  | some cex => some (.safetyViolation cex)
  | none =>
    match findStatefulFullDiff true p1 p2 (SymSet.inter valid delta) with
    | none => some .ineffective
    | some _ =>
      match stateRegression stateChanges p1 p2 valid delta with
      | some cex => some (.regression cex)
      | none => none

theorem checkStatefulFullEvolution_none_iff {km : RecentKeyMap} {p1 p2 : StatefulPartition}
    {f1 f2 : Packet → Action × Persistent}
    (h1 : StatefulPartition.FullCorrect km p1 f1) (h2 : StatefulPartition.FullCorrect km p2 f2)
    (valid delta : PacketSet) (spec : SafetySpec) (stateChanges : Bool) :
    checkStatefulFullEvolution p1 p2 valid delta spec stateChanges = none ↔
      CertifiedEvolution (mkFullContract f1 f2 valid delta spec) ∧
        (stateChanges = false → StateKept f1 f2 valid delta) := by
  have hc2 := h2.correct
  unfold checkStatefulFullEvolution
  constructor
  · intro h
    cases hs : checkStatefulSafety p2 valid spec with
    | some cex => simp [hs] at h
    | none =>
      simp only [hs] at h
      cases he : findStatefulFullDiff true p1 p2 (SymSet.inter valid delta) with
      | none => simp [he] at h
      | some wit =>
        simp only [he] at h
        cases hn : stateRegression stateChanges p1 p2 valid delta with
        | some cex => simp [hn] at h
        | none =>
          obtain ⟨hout, hkept⟩ := (stateRegression_none_iff h1 h2 stateChanges valid delta).1 hn
          refine ⟨⟨?_, ?_, ?_⟩, hkept⟩
          · intro p ⟨hp, hv, hval⟩ hp' r hr hreq
            exact (checkStatefulSafety_none_iff hc2 valid spec).1 hs p hv hval r hr hreq
          · obtain ⟨hv, ⟨hp, hvd⟩, hne⟩ := findStatefulFullDiff_some h1 h2 true _ he
            obtain ⟨hval, hdel⟩ := (SymSet.mem_inter valid delta _).1 hvd
            exact ⟨wit, ⟨hp, hv, hval⟩, ⟨hp, hdel⟩, fun heq => hne ((fullAgree_true _ _).2 heq)⟩
          · intro p ⟨hp, hv, hval⟩ hndel
            have hnd : ¬ SymSet.mem delta (StatelessPacket.ofPacket p hp) := fun hd => hndel ⟨hp, hd⟩
            exact hout p hv ((SymSet.mem_diff valid delta _).2 ⟨hval, hnd⟩)
  · rintro ⟨⟨hsafe, heff, hnonreg⟩, hkept⟩
    have hs : checkStatefulSafety p2 valid spec = none := by
      cases h : checkStatefulSafety p2 valid spec with
      | none => rfl
      | some cex =>
        obtain ⟨hv, hp, hval, r, hr, hreq, hfalse⟩ := checkStatefulSafety_some hc2 valid spec h
        have htrue : r.2 (f2 cex).1 = true := hsafe cex ⟨hp, hv, hval⟩ hp r hr hreq
        rw [htrue] at hfalse; cases hfalse
    have he : ∃ wit, findStatefulFullDiff true p1 p2 (SymSet.inter valid delta) = some wit := by
      cases h : findStatefulFullDiff true p1 p2 (SymSet.inter valid delta) with
      | some wit => exact ⟨wit, rfl⟩
      | none =>
        exfalso
        obtain ⟨p, ⟨hp, hv, hval⟩, ⟨_, hdel⟩, hne⟩ := heff
        exact hne ((fullAgree_true _ _).1 ((findStatefulFullDiff_none_iff h1 h2 true _).1 h p hv
          ((SymSet.mem_inter valid delta _).2 ⟨hval, hdel⟩)))
    have hn : stateRegression stateChanges p1 p2 valid delta = none := by
      refine (stateRegression_none_iff h1 h2 stateChanges valid delta).2 ⟨?_, hkept⟩
      intro p hv hdiff
      obtain ⟨hval, hndel⟩ := (SymSet.mem_diff valid delta _).1 hdiff
      exact hnonreg p ⟨hv.1, hv, hval⟩ fun ⟨_, hd⟩ => hndel hd
    obtain ⟨wit, hwit⟩ := he
    simp [hs, hwit, hn]

/-- Convenience wrapper: check a stateful evolution of two rulesets on full results. -/
def checkStatefulRulesetFullEvolution (c1 : Chains) (d1 : Nat) (p1 : Action)
    (c2 : Chains) (d2 : Nat) (p2 : Action) (main : ChainName)
    (valid delta : PacketSet) (spec : SafetySpec) (stateChanges : Bool) :
    Option StatefulEvolutionFailure :=
  checkStatefulFullEvolution (symEvalStatefulRuleset c1 d1 main p1)
    (symEvalStatefulRuleset c2 d2 main p2) valid delta spec stateChanges

theorem checkStatefulRulesetFullEvolution_none_iff (km : RecentKeyMap)
    (c1 : Chains) (d1 : Nat) (p1 : Action)
    (c2 : Chains) (d2 : Nat) (p2 : Action) (main : ChainName)
    (valid delta : PacketSet) (spec : SafetySpec) (stateChanges : Bool)
    (h1 : isStatefulChains km c1 = true) (h2 : isStatefulChains km c2 = true) :
    checkStatefulRulesetFullEvolution c1 d1 p1 c2 d2 p2 main valid delta spec stateChanges = none ↔
      CertifiedEvolution (mkFullContract
        (evalRulesetFull c1 d1 main p1) (evalRulesetFull c2 d2 main p2) valid delta spec) ∧
      (stateChanges = false →
        StateKept (evalRulesetFull c1 d1 main p1) (evalRulesetFull c2 d2 main p2) valid delta) :=
  checkStatefulFullEvolution_none_iff
    (symEvalStatefulRuleset_fullCorrect km c1 d1 main p1 h1)
    (symEvalStatefulRuleset_fullCorrect km c2 d2 main p2 h2)
    valid delta spec stateChanges

/-! ### The same searches, on several threads

  The pieces of `p1` are cut into consecutive chunks, and each chunk is searched in its own task
  (`Task.spawn`); the first chunk with an answer gives it. The answer is that of the search on one
  thread (`findStatefulDiffPar_eq`, `findStatefulFullDiffPar_eq`), so every theorem about
  `findStatefulDiff` and `findStatefulFullDiff` holds for them. -/

/-- `l` cut into consecutive chunks of `n` elements (one chunk for `n = 0`). -/
def chunks {α : Type} (n : Nat) (l : List α) : List (List α) :=
  if n = 0 then [l] else
  match l with
  | [] => []
  | x :: xs => (x :: xs).take n :: chunks n ((x :: xs).drop n)
termination_by l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

theorem chunks_flatten {α : Type} (n : Nat) (l : List α) : (chunks n l).flatten = l := by
  rw [chunks.eq_def]
  split
  · simp
  · split
    · rfl
    · next x xs =>
      show ((x :: xs).take n ++ (chunks n ((x :: xs).drop n)).flatten) = x :: xs
      rw [chunks_flatten n ((x :: xs).drop n)]
      exact List.take_append_drop n (x :: xs)
termination_by l.length
decreasing_by all_goals simp_all only [List.length_drop, List.length_cons]; omega

/-- The first answer of `f` on the elements of the chunks, each chunk in its own task. -/
def parFindSome {α β : Type} (f : α → Option β) (cs : List (List α)) : Option β :=
  let tasks := cs.map fun c => Task.spawn fun _ => c.findSome? f
  tasks.foldr (fun t acc => t.get.or acc) none

theorem parFindSome_eq {α β : Type} (f : α → Option β) (cs : List (List α)) :
    parFindSome f cs = cs.flatten.findSome? f := by
  unfold parFindSome
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.foldr_cons, List.flatten_cons, List.findSome?_append] at ih ⊢
    rw [ih]
    rfl

/-- How many pieces of `p1` each task searches. -/
def parChunk : Nat := 256

/-- `findStatefulDiff`, with the pieces of `p1` searched in chunks at the same time. -/
def findStatefulDiffPar (p1 p2 : StatefulPartition) (region : PacketSet := SymSet.univ) :
    Option Packet :=
  let a1 := p1.toArray
  let a2 := p2.toArray
  let idx1 := Thunk.mk fun _ => pieceIndex p1
  let idx2 := Thunk.mk fun _ => pieceIndex p2
  let groups := pieceGroups p2 region fun c => !isSharedPiece a1 idx1.get c
  parFindSome (fun c1 =>
    if !pktsMeet region c1.1.pkts then none
    else if isSharedPiece a2 idx2.get c1 then none
    else
      let r1 := SymSet.inter region c1.1.pkts
      let h1 := hulls r1
      groups.findSome? fun g =>
        if c1.2 == g.1.1 then none
        else if (TokenSym.interInit c1.1.tokens g.1.2.1).isEmpty then none
        else if (RecentSym.interInit c1.1.recent g.1.2.2).isEmpty then none
        else g.2.findSome? fun x =>
          if hullsMeet h1 x.2 then pairDiff region r1 c1 x.1 else none) (chunks parChunk p1)

theorem findStatefulDiffPar_eq (p1 p2 : StatefulPartition) (region : PacketSet) :
    findStatefulDiffPar p1 p2 region = findStatefulDiff p1 p2 region := by
  unfold findStatefulDiffPar findStatefulDiff
  simp only [parFindSome_eq, chunks_flatten]

/-- `findStatefulFullDiff`, with the pieces of `p1` searched in chunks at the same time. -/
def findStatefulFullDiffPar (cmp : Bool) (p1 p2 : StatefulPartition)
    (region : PacketSet := SymSet.univ) : Option Packet :=
  let a1 := p1.toArray
  let a2 := p2.toArray
  let idx1 := Thunk.mk fun _ => pieceIndex p1
  let idx2 := Thunk.mk fun _ => pieceIndex p2
  let groups := pieceGroups p2 region fun c => !isSharedPiece a1 idx1.get c
  parFindSome (fun c1 =>
    if !pktsMeet region c1.1.pkts then none
    else if isSharedPiece a2 idx2.get c1 then none
    else
      let r1 := SymSet.inter region c1.1.pkts
      let h1 := hulls r1
      groups.findSome? fun g =>
        if (TokenSym.interInit c1.1.tokens g.1.2.1).isEmpty then none
        else if (RecentSym.interInit c1.1.recent g.1.2.2).isEmpty then none
        else g.2.findSome? fun x =>
          if !hullsMeet h1 x.2 then none
          else if (!cmp || c1.2 == x.1.2) && samePersist c1.1 x.1.1 then none
          else pairFullDiff cmp region r1 c1 x.1) (chunks parChunk p1)

theorem findStatefulFullDiffPar_eq (cmp : Bool) (p1 p2 : StatefulPartition) (region : PacketSet) :
    findStatefulFullDiffPar cmp p1 p2 region = findStatefulFullDiff cmp p1 p2 region := by
  unfold findStatefulFullDiffPar findStatefulFullDiff
  simp only [parFindSome_eq, chunks_flatten]

end DiffProve.FirewallStatefulSym

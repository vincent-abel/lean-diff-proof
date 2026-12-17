/-
  DiffProve.SymSet
  ----------------
  Symbolic sets: finite descriptions of possibly infinite sets, with executable operations and
  proved laws. This layer knows nothing about firewalls or web servers.

  Interface (`SymSet σ α`): a value of `σ` describes a subset of `α`.
    - `mem` is the meaning of a description, `contains` decides it (`contains_iff`);
    - `empty`, `univ`, `inter`, `union`, `compl`, `diff` have the membership of the corresponding
      logical connective (`mem_empty`, ..., `mem_diff`);
    - `isEmpty s = true` exactly when nothing is in `s` (`isEmpty_iff`);
    - `choose s` gives an element of `s` (`choose_mem`), and fails only on the empty set
      (`choose_none_iff`).

  Every instance below proves all of these laws:
    1. The interface, and inclusion with its decision (`subset_iff`)
    2. `NatSet`: natural numbers, as sorted disjoint intervals; the last one may have no upper end.
       The description of a set is unique (`NatSet.ext_mem`)
    3. `BoundedSet bound`: the same for `Fin bound` (addresses, ports, protocol numbers)
    4. `FinCofin α`: finite sets and complements of finite sets, for a type with fresh elements
    5. `EnumSet α`: bit sets over an explicit enumeration of a finite type
    6. `CubeSet σ τ`: finite unions of products of two component sets; nesting gives n-ary products
    7. `RecordSet σ β`: sets of records, through a correspondence between records and tuples
    8. `partition`: splits the universe along a first-match list of guards (`partition_correct`)
    9. `PrefixSet`: strings, as a trie with exact names and prefixes (interface names and `eth+`)
   10. `LitSet`: valuations of Boolean unknowns, as terms of literals (uninterpreted tests)
   11. A record with four fields of different kinds, as an example
-/

namespace DiffProve

/-! ## 1. Interface -/

/-- Values of `σ` describe subsets of `α`, with decidable operations that satisfy the set laws. -/
class SymSet (σ : Type u) (α : outParam (Type v)) where
  /-- Meaning of a description. -/
  mem : σ → α → Prop
  contains : σ → α → Bool
  empty : σ
  univ : σ
  inter : σ → σ → σ
  union : σ → σ → σ
  compl : σ → σ
  diff : σ → σ → σ
  isEmpty : σ → Bool
  /-- An element of the set, if there is one. -/
  choose : σ → Option α
  contains_iff : ∀ s a, contains s a = true ↔ mem s a
  mem_empty : ∀ a, ¬ mem empty a
  mem_univ : ∀ a, mem univ a
  mem_inter : ∀ s t a, mem (inter s t) a ↔ mem s a ∧ mem t a
  mem_union : ∀ s t a, mem (union s t) a ↔ mem s a ∨ mem t a
  mem_compl : ∀ s a, mem (compl s) a ↔ ¬ mem s a
  mem_diff : ∀ s t a, mem (diff s t) a ↔ mem s a ∧ ¬ mem t a
  isEmpty_iff : ∀ s, isEmpty s = true ↔ ∀ a, ¬ mem s a
  choose_mem : ∀ s a, choose s = some a → mem s a
  choose_none_iff : ∀ s, choose s = none ↔ isEmpty s = true
  /-- A cheap test that may answer `true` only for a description of the whole universe. -/
  isUniv : σ → Bool := fun _ => false
  /-- A cheap test that may answer `true` only for two descriptions of the same set. -/
  eqb : σ → σ → Bool := fun _ _ => false
  isUniv_sound : ∀ s, isUniv s = true → ∀ a, mem s a := by exact fun _ h => Bool.noConfusion h
  eqb_sound : ∀ s t, eqb s t = true → ∀ a, mem s a ↔ mem t a := by
    exact fun _ _ h => Bool.noConfusion h

namespace SymSet

variable {σ : Type u} {α : Type v} [SymSet σ α]

instance (s : σ) (a : α) : Decidable (mem s a) :=
  decidable_of_iff (contains s a = true) (contains_iff s a)

theorem isEmpty_false_iff (s : σ) : isEmpty s = false ↔ ∃ a, mem s a := by
  constructor
  · intro h
    cases hc : choose s with
    | none => rw [(choose_none_iff s).1 hc] at h; cases h
    | some a => exact ⟨a, choose_mem s a hc⟩
  · rintro ⟨a, ha⟩
    cases h : isEmpty s with
    | false => rfl
    | true => exact absurd ha ((isEmpty_iff s).1 h a)

/-- Decides inclusion. When it fails, `choose (diff s t)` is an element of `s` outside `t`. -/
def subset (s t : σ) : Bool := isEmpty (diff s t)

theorem subset_iff (s t : σ) : subset s t = true ↔ ∀ a, mem s a → mem t a := by
  unfold subset
  rw [isEmpty_iff]
  constructor
  · intro h a hs
    exact Decidable.byContradiction fun ht => h a ((mem_diff s t a).2 ⟨hs, ht⟩)
  · intro h a hd
    have := (mem_diff s t a).1 hd
    exact this.2 (h a this.1)

end SymSet

/-! ## 2. Natural numbers as sorted disjoint intervals -/

/-- The numbers from `lo` to `hi` inclusive, or all numbers from `lo` when `hi` is `none`. -/
structure Interval where
  lo : Nat
  hi : Option Nat
  deriving DecidableEq, Repr

/-- `n` is not above the optional upper end. -/
def belowTop (n : Nat) : Option Nat → Bool
  | none => true
  | some h => decide (n ≤ h)

/-- The first upper end is not above the second one. -/
def topLe : Option Nat → Option Nat → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => decide (a ≤ b)

namespace Interval

def contains (i : Interval) (n : Nat) : Bool := decide (i.lo ≤ n) && belowTop n i.hi

/-- Membership in one of the intervals of a list. -/
def MemL : List Interval → Nat → Prop
  | [], _ => False
  | i :: t, n => i.contains n = true ∨ MemL t n

def containsL (l : List Interval) (n : Nat) : Bool := l.any (·.contains n)

theorem containsL_iff (l : List Interval) (n : Nat) : containsL l n = true ↔ MemL l n := by
  induction l with
  | nil => simp [containsL, MemL]
  | cons i t ih => simp only [containsL, MemL, List.any_cons, Bool.or_eq_true] at ih ⊢; rw [ih]

/--
The list is sorted, its intervals are not empty, and there is a gap between two consecutive ones.
Every number in it is at least `c`.
-/
def Norm : Nat → List Interval → Prop
  | _, [] => True
  | c, i :: t =>
    c ≤ i.lo ∧ match i.hi with
      | none => t = []
      | some h => i.lo ≤ h ∧ Norm (h + 2) t

theorem Norm.mono {c d : Nat} {l : List Interval} (h : Norm c l) (hd : d ≤ c) : Norm d l := by
  cases l with
  | nil => trivial
  | cons i t => exact ⟨Nat.le_trans hd h.1, h.2⟩

theorem Norm.le_of_mem {n : Nat} : ∀ {l : List Interval} {c : Nat}, Norm c l → MemL l n → c ≤ n
  | [], _, _, hm => hm.elim
  | ⟨lo, hi⟩ :: t, c, h, hm => by
    have hc : c ≤ lo := h.1
    rcases hm with hm | hm
    · simp [contains] at hm; omega
    · cases hi with
      | none => have ht : t = [] := h.2; subst ht; exact hm.elim
      | some e =>
        have h2 : lo ≤ e ∧ Norm (e + 2) t := h.2
        have := Norm.le_of_mem h2.2 hm
        omega

/-- What the tail of a normalized list contains lies after the end of its head. -/
theorem Norm.tail_mem {n c : Nat} {i : Interval} {t : List Interval} (h : Norm c (i :: t))
    (hm : MemL t n) : ∃ e, i.hi = some e ∧ i.lo ≤ e ∧ e + 2 ≤ n := by
  obtain ⟨lo, hi⟩ := i
  cases hi with
  | none => have ht : t = [] := h.2; subst ht; exact hm.elim
  | some e =>
    have h2 : lo ≤ e ∧ Norm (e + 2) t := h.2
    exact ⟨e, rfl, h2.1, h2.2.le_of_mem hm⟩

/-! ### Complement -/

/-- The numbers from `c` that are not in the list. -/
def complFrom (c : Nat) : List Interval → List Interval
  | [] => [⟨c, none⟩]
  | i :: t =>
    let rest := match i.hi with
      | none => []
      | some h => complFrom (h + 1) t
    if c < i.lo then ⟨c, some (i.lo - 1)⟩ :: rest else rest

theorem norm_complFrom : ∀ (l : List Interval) (c : Nat), Norm c l → Norm c (complFrom c l)
  | [], c, _ => ⟨Nat.le_refl c, rfl⟩
  | ⟨lo, none⟩ :: t, c, h => by
    have hc : c ≤ lo := h.1
    unfold complFrom
    by_cases hlt : c < lo
    · simp only [hlt]
      exact ⟨Nat.le_refl c, by show c ≤ lo - 1; omega, trivial⟩
    · simp only [hlt]; trivial
  | ⟨lo, some e⟩ :: t, c, h => by
    have hc : c ≤ lo := h.1
    have h2 : lo ≤ e ∧ Norm (e + 2) t := h.2
    have ih := norm_complFrom t (e + 1) (h2.2.mono (by omega))
    unfold complFrom
    by_cases hlt : c < lo
    · simp only [hlt]
      exact ⟨Nat.le_refl c, by show c ≤ lo - 1; omega, ih.mono (by omega)⟩
    · simp only [hlt]; exact ih.mono (by omega)

theorem mem_complFrom (n : Nat) : ∀ (l : List Interval) (c : Nat), Norm c l →
    (MemL (complFrom c l) n ↔ c ≤ n ∧ ¬ MemL l n)
  | [], c, _ => by simp [complFrom, MemL, contains, belowTop]
  | ⟨lo, none⟩ :: t, c, h => by
    have hc : c ≤ lo := h.1
    have ht : t = [] := h.2
    subst ht
    unfold complFrom
    by_cases hlt : c < lo
    · simp [hlt, MemL, contains, belowTop]; omega
    · simp [hlt, MemL, contains, belowTop]; omega
  | ⟨lo, some e⟩ :: t, c, h => by
    have hc : c ≤ lo := h.1
    have h2 : lo ≤ e ∧ Norm (e + 2) t := h.2
    have ih := mem_complFrom n t (e + 1) (h2.2.mono (by omega))
    have hle : MemL t n → e + 2 ≤ n := h2.2.le_of_mem
    unfold complFrom
    by_cases hm : MemL t n
    · have := hle hm
      by_cases hlt : c < lo
      · simp [hlt, MemL, contains, belowTop, ih, hm]; omega
      · simp [hlt, MemL, ih, hm]
    · by_cases hlt : c < lo
      · simp [hlt, MemL, contains, belowTop, ih, hm]; omega
      · simp [hlt, MemL, contains, belowTop, ih, hm]; omega

/-! ### Intersection -/

/-- Adds the intersection of `x` and `y` in front of a list, if it is not empty. -/
def overlapCons (x y : Interval) (t : List Interval) : List Interval :=
  let lo := if x.lo ≤ y.lo then y.lo else x.lo
  let hi := if topLe x.hi y.hi then x.hi else y.hi
  if belowTop lo hi then ⟨lo, hi⟩ :: t else t

/-- Intersects `x :: xs` with a list, given the function that intersects `xs` with a list. -/
def interGo (x : Interval) (rest : List Interval → List Interval) : List Interval → List Interval
  | [] => []
  | y :: ys =>
    overlapCons x y (if topLe x.hi y.hi then rest (y :: ys) else interGo x rest ys)

/-- Intersection of two normalized lists, in one pass over both. -/
def interL : List Interval → List Interval → List Interval
  | [] => fun _ => []
  | x :: xs => interGo x (interL xs)

theorem mem_overlapCons (x y : Interval) (t : List Interval) (n : Nat) :
    MemL (overlapCons x y t) n ↔ (x.contains n = true ∧ y.contains n = true) ∨ MemL t n := by
  obtain ⟨xl, xh⟩ := x
  obtain ⟨yl, yh⟩ := y
  have key : ((decide ((if xl ≤ yl then yl else xl) ≤ n) &&
      belowTop n (if topLe xh yh then xh else yh)) = true) ↔
      (contains ⟨xl, xh⟩ n = true ∧ contains ⟨yl, yh⟩ n = true) := by
    cases xh <;> cases yh <;> simp [topLe, contains, belowTop] <;> grind
  unfold overlapCons
  by_cases hb : belowTop (if xl ≤ yl then yl else xl) (if topLe xh yh then xh else yh) = true
  · rw [ite_eq_left hb]
    simp only [MemL, contains] at key ⊢
    rw [key]
  · rw [ite_eq_right hb]
    rw [← key]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · refine absurd ?_ hb
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        revert h
        cases (if topLe xh yh then xh else yh) with
        | none => intro _; rfl
        | some e => simp only [belowTop, decide_eq_true_eq]; omega
      · exact h

theorem mem_interGo {n c : Nat} {x : Interval} {xs : List Interval}
    {rest : List Interval → List Interval} (hx : Norm c (x :: xs))
    (hr : ∀ d b, Norm d b → (MemL (rest b) n ↔ MemL xs n ∧ MemL b n)) :
    ∀ (b : List Interval) (d : Nat), Norm d b →
      (MemL (interGo x rest b) n ↔ MemL (x :: xs) n ∧ MemL b n)
  | [], _, _ => by simp [interGo, MemL]
  | y :: ys, d, hy => by
    have h1 := fun h => hx.tail_mem (n := n) h
    have h2 := fun h => hy.tail_mem (n := n) h
    have hys : ∃ d', Norm d' ys := by
      obtain ⟨lo, hi⟩ := y
      cases hi with
      | none => have ht : ys = [] := hy.2; subst ht; exact ⟨0, trivial⟩
      | some e => exact ⟨e + 2, hy.2.2⟩
    obtain ⟨d', hd'⟩ := hys
    have ih := mem_interGo hx hr ys d' hd'
    unfold interGo
    rw [mem_overlapCons]
    by_cases ht : topLe x.hi y.hi = true
    · rw [ite_eq_left ht, hr d (y :: ys) hy]
      simp only [MemL]
      have hno : x.contains n = true → ¬ MemL ys n := by
        intro hc hm
        obtain ⟨e, he, _, hn⟩ := h2 hm
        rw [he] at ht
        cases hxh : x.hi with
        | none => simp [hxh, topLe] at ht
        | some f => simp [hxh, topLe, contains, belowTop] at ht hc; omega
      grind
    · rw [ite_eq_right ht, ih]
      simp only [MemL]
      have hno : y.contains n = true → ¬ MemL xs n := by
        intro hc hm
        obtain ⟨e, he, _, hn⟩ := h1 hm
        rw [he] at ht
        cases hyh : y.hi with
        | none => simp [hyh, topLe] at ht
        | some f => simp [hyh, topLe, contains, belowTop] at ht hc; omega
      grind

theorem mem_interL (n : Nat) : ∀ (a : List Interval) (c : Nat), Norm c a → ∀ (d : Nat)
    (b : List Interval), Norm d b → (MemL (interL a b) n ↔ MemL a n ∧ MemL b n)
  | [], _, _, _, _, _ => by simp [interL, MemL]
  | x :: xs, c, hx, d, b, hb => by
    have hxs : ∃ c', Norm c' xs := by
      obtain ⟨lo, hi⟩ := x
      cases hi with
      | none => have ht : xs = [] := hx.2; subst ht; exact ⟨0, trivial⟩
      | some e => exact ⟨e + 2, hx.2.2⟩
    obtain ⟨c', hc'⟩ := hxs
    exact mem_interGo hx (mem_interL n xs c' hc') b d hb

/-- `overlapCons` keeps a list normalized if the tail starts after `e`, the first of the two ends. -/
theorem norm_overlapCons {x y : Interval} {t : List Interval} {m : Nat} {e : Option Nat}
    (hm : m ≤ x.lo ∨ m ≤ y.lo) (he : (if topLe x.hi y.hi then x.hi else y.hi) = e)
    (ht : match e with
      | none => t = []
      | some h => Norm (h + 2) t)
    (hmt : Norm m t) : Norm m (overlapCons x y t) := by
  unfold overlapCons
  rw [he]
  by_cases hb : belowTop (if x.lo ≤ y.lo then y.lo else x.lo) e = true
  · rw [ite_eq_left hb]
    refine ⟨by show m ≤ (if x.lo ≤ y.lo then y.lo else x.lo); split <;> omega, ?_⟩
    cases e with
    | none => exact ht
    | some e => exact ⟨by simpa [belowTop] using hb, ht⟩
  · rw [ite_eq_right hb]; exact hmt

theorem norm_interGo {c : Nat} {x : Interval} {xs : List Interval}
    {rest : List Interval → List Interval} (hx : Norm c (x :: xs))
    (hnil : xs = [] → ∀ b, rest b = [])
    (hr : ∀ c' d b, Norm c' xs → Norm d b → Norm (max c' d) (rest b)) :
    ∀ (b : List Interval) (d : Nat), Norm d b → Norm (max c d) (interGo x rest b)
  | [], _, _ => trivial
  | y :: ys, d, hy => by
    have hcx : c ≤ x.lo := hx.1
    have hdy : d ≤ y.lo := hy.1
    have hm : max c d ≤ x.lo ∨ max c d ≤ y.lo := by omega
    unfold interGo
    by_cases ht : topLe x.hi y.hi = true
    · rw [ite_eq_left ht]
      cases hxh : x.hi with
      | none =>
        have hxs : xs = [] := by have := hx.2; rw [hxh] at this; exact this
        rw [hnil hxs]
        exact norm_overlapCons hm ((ite_eq_left ht).trans hxh) rfl trivial
      | some e =>
        have h2 : x.lo ≤ e ∧ Norm (e + 2) xs := by have := hx.2; rw [hxh] at this; exact this
        have hn := hr (e + 2) d (y :: ys) h2.2 hy
        have h3 : max c d ≤ max (e + 2) d := by omega
        exact norm_overlapCons hm ((ite_eq_left ht).trans hxh) (hn.mono (Nat.le_max_left _ _))
          (hn.mono h3)
    · rw [ite_eq_right ht]
      cases hyh : y.hi with
      | none => rw [hyh] at ht; exact absurd (by cases x.hi <;> rfl) ht
      | some e =>
        have h2 : y.lo ≤ e ∧ Norm (e + 2) ys := by have := hy.2; rw [hyh] at this; exact this
        have hn := norm_interGo hx hnil hr ys (e + 2) h2.2
        have h3 : max c d ≤ max c (e + 2) := by omega
        exact norm_overlapCons hm ((ite_eq_right ht).trans hyh) (hn.mono (Nat.le_max_right _ _))
          (hn.mono h3)

theorem norm_interL : ∀ (a : List Interval) (c d : Nat) (b : List Interval), Norm c a → Norm d b →
    Norm (max c d) (interL a b)
  | [], _, _, _, _, _ => trivial
  | x :: xs, _, d, b, hx, hb =>
    norm_interGo hx (by intro h b; subst h; rfl) (norm_interL xs) b d hb

/-! ### Uniqueness of the normalized list -/

theorem MemL.head {c : Nat} {i : Interval} {t : List Interval} (h : Norm c (i :: t)) :
    MemL (i :: t) i.lo := by
  obtain ⟨lo, hi⟩ := i
  refine Or.inl ?_
  cases hi with
  | none => simp [contains, belowTop]
  | some e => have : lo ≤ e := h.2.1; simpa [contains, belowTop] using this

theorem head_le {c n : Nat} {i : Interval} {t : List Interval} (h : Norm c (i :: t))
    (hm : MemL (i :: t) n) : i.lo ≤ n :=
  Norm.le_of_mem (l := i :: t) (c := i.lo) ⟨Nat.le_refl _, h.2⟩ hm

/-- The number after the end of the head is not in a normalized list. -/
theorem not_mem_gap {c lo e : Nat} {t : List Interval} (h : Norm c (⟨lo, some e⟩ :: t)) :
    ¬ MemL (⟨lo, some e⟩ :: t) (e + 1) := by
  rintro (hm | hm)
  · simp [contains, belowTop] at hm; omega
  · have := Norm.le_of_mem h.2.2 hm; omega

/-- With the same numbers and the same start, the first end is not before the second one. -/
theorem end_le {c d lo e : Nat} {hi : Option Nat} {s t : List Interval}
    (hs : Norm c (⟨lo, some e⟩ :: s)) (ht : Norm d (⟨lo, hi⟩ :: t))
    (h : ∀ n, MemL (⟨lo, some e⟩ :: s) n ↔ MemL (⟨lo, hi⟩ :: t) n) : ∃ f, hi = some f ∧ f ≤ e := by
  have hle : lo ≤ e := hs.2.1
  have hgap := fun hm => not_mem_gap hs ((h (e + 1)).2 hm)
  cases hi with
  | none => exact absurd (Or.inl (by simp [contains, belowTop]; omega)) hgap
  | some f =>
    refine ⟨f, rfl, Nat.le_of_not_lt fun hlt => hgap (Or.inl ?_)⟩
    simp [contains, belowTop]; omega

theorem norm_unique : ∀ (s t : List Interval) (c d : Nat), Norm c s → Norm d t →
    (∀ n, MemL s n ↔ MemL t n) → s = t
  | [], [], _, _, _, _, _ => rfl
  | [], i :: t, _, _, _, ht, h => ((h i.lo).2 (MemL.head ht)).elim
  | i :: s, [], _, _, hs, _, h => ((h i.lo).1 (MemL.head hs)).elim
  | ⟨lo, hi⟩ :: s, ⟨lo', hi'⟩ :: t, c, d, hs, ht, h => by
    have h1 : lo' ≤ lo := head_le ht ((h lo).1 (MemL.head hs))
    have h2 : lo ≤ lo' := head_le hs ((h lo').2 (MemL.head ht))
    have hlo : lo = lo' := by omega
    subst hlo
    have hhi : hi = hi' := by
      cases hi with
      | none =>
        cases hi' with
        | none => rfl
        | some e => obtain ⟨f, hf, _⟩ := end_le ht hs (fun n => (h n).symm); cases hf
      | some e =>
        obtain ⟨f, hf, hfe⟩ := end_le hs ht h
        subst hf
        obtain ⟨g, hg, hge⟩ := end_le ht hs (fun n => (h n).symm)
        cases hg
        rw [Nat.le_antisymm hfe hge]
    subst hhi
    cases hi with
    | none =>
      have e1 : s = [] := hs.2
      have e2 : t = [] := ht.2
      rw [e1, e2]
    | some e =>
      rw [norm_unique s t (e + 2) (e + 2) hs.2.2 ht.2.2 fun n => ?_]
      have hn := h n
      simp only [MemL] at hn
      constructor
      · intro hm
        have hl := Norm.le_of_mem hs.2.2 hm
        rcases hn.1 (Or.inr hm) with hc | hc
        · simp [contains, belowTop] at hc; omega
        · exact hc
      · intro hm
        have hl := Norm.le_of_mem ht.2.2 hm
        rcases hn.2 (Or.inr hm) with hc | hc
        · simp [contains, belowTop] at hc; omega
        · exact hc

end Interval

open Interval in
/-- A set of natural numbers: a finite union of intervals, the last of which may be unbounded. -/
structure NatSet where
  intervals : List Interval
  norm : Norm 0 intervals
  deriving DecidableEq, Repr

namespace NatSet

open Interval

def mem (s : NatSet) (n : Nat) : Prop := MemL s.intervals n
def contains (s : NatSet) (n : Nat) : Bool := containsL s.intervals n
def empty : NatSet := ⟨[], trivial⟩
/-- All numbers from `lo`. -/
def atLeast (lo : Nat) : NatSet := ⟨[⟨lo, none⟩], Nat.zero_le _, rfl⟩
def univ : NatSet := atLeast 0
/-- The numbers from `lo` to `hi` inclusive; empty if `hi < lo`. -/
def range (lo hi : Nat) : NatSet :=
  if h : lo ≤ hi then ⟨[⟨lo, some hi⟩], Nat.zero_le _, h, trivial⟩ else empty
def singleton (n : Nat) : NatSet := range n n
def compl (s : NatSet) : NatSet := ⟨complFrom 0 s.intervals, norm_complFrom _ _ s.norm⟩
def inter (s t : NatSet) : NatSet :=
  ⟨interL s.intervals t.intervals, norm_interL _ 0 0 _ s.norm t.norm⟩
def union (s t : NatSet) : NatSet := compl (inter (compl s) (compl t))
def diff (s t : NatSet) : NatSet := inter s (compl t)
/-- Union of inclusive ranges given in any order, with any overlap. -/
def ofRanges (l : List (Nat × Nat)) : NatSet := l.foldr (fun r s => union (range r.1 r.2) s) empty
def isEmpty (s : NatSet) : Bool := s.intervals.isEmpty
/-- The smallest element. -/
def choose (s : NatSet) : Option Nat := s.intervals.head?.map (·.lo)

theorem contains_iff (s : NatSet) (n : Nat) : s.contains n = true ↔ s.mem n := containsL_iff _ _
theorem mem_empty (n : Nat) : ¬ empty.mem n := id

theorem mem_atLeast (lo n : Nat) : (atLeast lo).mem n ↔ lo ≤ n := by
  simp [mem, atLeast, MemL, Interval.contains, belowTop]

theorem mem_univ (n : Nat) : univ.mem n := (mem_atLeast 0 n).2 (Nat.zero_le n)

theorem mem_range (lo hi n : Nat) : (range lo hi).mem n ↔ lo ≤ n ∧ n ≤ hi := by
  unfold range
  split
  · simp [mem, MemL, Interval.contains, belowTop]
  · exact ⟨fun h => (mem_empty n h).elim, fun h => by omega⟩

theorem mem_singleton (m n : Nat) : (singleton m).mem n ↔ n = m := by
  unfold singleton; rw [mem_range]; omega

theorem mem_compl (s : NatSet) (n : Nat) : s.compl.mem n ↔ ¬ s.mem n := by
  simpa [mem, compl] using mem_complFrom n s.intervals 0 s.norm

theorem mem_inter (s t : NatSet) (n : Nat) : (s.inter t).mem n ↔ s.mem n ∧ t.mem n :=
  mem_interL n _ 0 s.norm 0 _ t.norm

theorem mem_union (s t : NatSet) (n : Nat) : (s.union t).mem n ↔ s.mem n ∨ t.mem n := by
  unfold union
  rw [mem_compl, mem_inter, mem_compl, mem_compl, ← not_or, Classical.not_not]

theorem mem_diff (s t : NatSet) (n : Nat) : (s.diff t).mem n ↔ s.mem n ∧ ¬ t.mem n := by
  unfold diff; rw [mem_inter, mem_compl]

theorem mem_ofRanges (l : List (Nat × Nat)) (n : Nat) :
    (ofRanges l).mem n ↔ ∃ r ∈ l, r.1 ≤ n ∧ n ≤ r.2 := by
  induction l with
  | nil => simp [ofRanges, mem_empty]
  | cons r t ih =>
    have : ofRanges (r :: t) = union (range r.1 r.2) (ofRanges t) := rfl
    rw [this, mem_union, mem_range, ih]; simp

theorem choose_mem (s : NatSet) (n : Nat) (h : s.choose = some n) : s.mem n := by
  obtain ⟨l, hl⟩ := s
  cases l with
  | nil => cases h
  | cons i t => cases h; exact MemL.head hl

theorem choose_none_iff (s : NatSet) : s.choose = none ↔ s.isEmpty = true := by
  obtain ⟨l, hl⟩ := s
  cases l <;> simp [choose, isEmpty]

theorem isEmpty_iff (s : NatSet) : s.isEmpty = true ↔ ∀ n, ¬ s.mem n := by
  obtain ⟨l, hl⟩ := s
  cases l with
  | nil => exact ⟨fun _ _ => id, fun _ => rfl⟩
  | cons i t => exact ⟨fun h => (by cases h),fun h => (h i.lo (MemL.head hl)).elim⟩

/-- `choose` gives the smallest element. -/
theorem choose_le (s : NatSet) (m n : Nat) (h : s.choose = some m) (hn : s.mem n) : m ≤ n := by
  obtain ⟨l, hl⟩ := s
  cases l with
  | nil => cases h
  | cons i t => cases h; exact head_le hl hn

/-- Two descriptions of the same set are equal. -/
theorem ext_mem (s t : NatSet) (h : ∀ n, s.mem n ↔ t.mem n) : s = t := by
  obtain ⟨l, hl⟩ := s
  obtain ⟨m, hm⟩ := t
  have : l = m := norm_unique l m 0 0 hl hm h
  subst this; rfl

instance : SymSet NatSet Nat where
  mem := mem
  contains := contains
  empty := empty
  univ := univ
  inter := inter
  union := union
  compl := compl
  diff := diff
  isEmpty := isEmpty
  choose := choose
  contains_iff := contains_iff
  mem_empty := mem_empty
  mem_univ := mem_univ
  mem_inter := mem_inter
  mem_union := mem_union
  mem_compl := mem_compl
  mem_diff := mem_diff
  isEmpty_iff := isEmpty_iff
  choose_mem := choose_mem
  choose_none_iff := choose_none_iff
  isUniv s := decide (s = univ)
  eqb s t := decide (s = t)
  isUniv_sound s h a := by rw [of_decide_eq_true h]; exact mem_univ a
  eqb_sound s t h a := by rw [of_decide_eq_true h]

end NatSet

/-! ## 3. Bounded natural numbers -/

/-- A set of numbers below `bound`, with the same intervals as `NatSet`. -/
structure BoundedSet (bound : Nat) where
  set : NatSet
  lt_bound : ∀ n, set.mem n → n < bound
  deriving DecidableEq, Repr

namespace BoundedSet

variable {bound : Nat}

def mem (s : BoundedSet bound) (n : Fin bound) : Prop := s.set.mem n.val
def contains (s : BoundedSet bound) (n : Fin bound) : Bool := s.set.contains n.val

/-- The numbers of `s` that are below `bound`. -/
def clip (bound : Nat) (s : NatSet) : BoundedSet bound where
  set := s.diff (NatSet.atLeast bound)
  lt_bound n h := by
    have := ((NatSet.mem_diff _ _ _).1 h).2
    rw [NatSet.mem_atLeast] at this
    omega

def empty : BoundedSet bound := ⟨NatSet.empty, fun _ h => h.elim⟩
def univ : BoundedSet bound := clip bound NatSet.univ
/-- The numbers below `bound` from `lo` to `hi` inclusive. -/
def range (lo hi : Nat) : BoundedSet bound := clip bound (NatSet.range lo hi)
def singleton (n : Fin bound) : BoundedSet bound := range n.val n.val
/-- Union of inclusive ranges given in any order, with any overlap. -/
def ofRanges (l : List (Nat × Nat)) : BoundedSet bound := clip bound (NatSet.ofRanges l)
def compl (s : BoundedSet bound) : BoundedSet bound := clip bound s.set.compl
def inter (s t : BoundedSet bound) : BoundedSet bound :=
  ⟨s.set.inter t.set, fun n h => s.lt_bound n ((NatSet.mem_inter _ _ _).1 h).1⟩
def union (s t : BoundedSet bound) : BoundedSet bound :=
  ⟨s.set.union t.set, fun n h => ((NatSet.mem_union _ _ _).1 h).elim (s.lt_bound n) (t.lt_bound n)⟩
def diff (s t : BoundedSet bound) : BoundedSet bound :=
  ⟨s.set.diff t.set, fun n h => s.lt_bound n ((NatSet.mem_diff _ _ _).1 h).1⟩
def isEmpty (s : BoundedSet bound) : Bool := s.set.isEmpty
/-- The smallest element. -/
def choose (s : BoundedSet bound) : Option (Fin bound) :=
  match h : s.set.choose with
  | none => none
  | some n => some ⟨n, s.lt_bound n (s.set.choose_mem n h)⟩

theorem contains_iff (s : BoundedSet bound) (n : Fin bound) : s.contains n = true ↔ s.mem n :=
  NatSet.contains_iff _ _

theorem mem_clip (s : NatSet) (n : Fin bound) : (clip bound s).mem n ↔ s.mem n.val := by
  have := n.isLt
  show (s.diff (NatSet.atLeast bound)).mem n.val ↔ _
  rw [NatSet.mem_diff, NatSet.mem_atLeast]
  exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩

theorem mem_empty (n : Fin bound) : ¬ empty.mem n := id
theorem mem_univ (n : Fin bound) : univ.mem n := (mem_clip _ _).2 (NatSet.mem_univ _)

theorem mem_range (lo hi : Nat) (n : Fin bound) :
    (range lo hi).mem n ↔ lo ≤ n.val ∧ n.val ≤ hi := by
  unfold range; rw [mem_clip, NatSet.mem_range]

theorem mem_singleton (m n : Fin bound) : (singleton m).mem n ↔ n = m := by
  unfold singleton; rw [mem_range, Fin.ext_iff]; omega

theorem mem_ofRanges (l : List (Nat × Nat)) (n : Fin bound) :
    (ofRanges l).mem n ↔ ∃ r ∈ l, r.1 ≤ n.val ∧ n.val ≤ r.2 := by
  unfold ofRanges; rw [mem_clip, NatSet.mem_ofRanges]

theorem mem_compl (s : BoundedSet bound) (n : Fin bound) : s.compl.mem n ↔ ¬ s.mem n := by
  unfold compl; rw [mem_clip, NatSet.mem_compl]; rfl

theorem mem_inter (s t : BoundedSet bound) (n : Fin bound) :
    (s.inter t).mem n ↔ s.mem n ∧ t.mem n := NatSet.mem_inter _ _ _

theorem mem_union (s t : BoundedSet bound) (n : Fin bound) :
    (s.union t).mem n ↔ s.mem n ∨ t.mem n := NatSet.mem_union _ _ _

theorem mem_diff (s t : BoundedSet bound) (n : Fin bound) :
    (s.diff t).mem n ↔ s.mem n ∧ ¬ t.mem n := NatSet.mem_diff _ _ _

theorem isEmpty_iff (s : BoundedSet bound) : s.isEmpty = true ↔ ∀ n, ¬ s.mem n := by
  unfold isEmpty
  rw [NatSet.isEmpty_iff]
  exact ⟨fun h n => h n.val, fun h n hn => h ⟨n, s.lt_bound n hn⟩ hn⟩

theorem choose_mem (s : BoundedSet bound) (n : Fin bound) (h : s.choose = some n) : s.mem n := by
  unfold choose at h
  split at h
  · cases h
  · next m hm => cases h; exact s.set.choose_mem m hm

theorem choose_none_iff (s : BoundedSet bound) : s.choose = none ↔ s.isEmpty = true := by
  unfold choose isEmpty
  rw [← NatSet.choose_none_iff]
  split
  · next h => simp [h]
  · next m h => simp [h]

/-- Two descriptions of the same set are equal. -/
theorem ext_mem (s t : BoundedSet bound) (h : ∀ n, s.mem n ↔ t.mem n) : s = t := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨t, ht⟩ := t
  have : s = t := NatSet.ext_mem s t fun n =>
    ⟨fun hn => (h ⟨n, hs n hn⟩).1 hn, fun hn => (h ⟨n, ht n hn⟩).2 hn⟩
  subst this; rfl

instance : SymSet (BoundedSet bound) (Fin bound) where
  mem := mem
  contains := contains
  empty := empty
  univ := univ
  inter := inter
  union := union
  compl := compl
  diff := diff
  isEmpty := isEmpty
  choose := choose
  contains_iff := contains_iff
  mem_empty := mem_empty
  mem_univ := mem_univ
  mem_inter := mem_inter
  mem_union := mem_union
  mem_compl := mem_compl
  mem_diff := mem_diff
  isEmpty_iff := isEmpty_iff
  choose_mem := choose_mem
  choose_none_iff := choose_none_iff
  isUniv s := decide (s = univ)
  eqb s t := decide (s = t)
  isUniv_sound s h a := by rw [of_decide_eq_true h]; exact mem_univ a
  eqb_sound s t h a := by rw [of_decide_eq_true h]

end BoundedSet

/-! ## 4. Finite and cofinite sets -/

/-- A type in which every finite list misses an element, which can be computed. -/
class Fresh (α : Type u) where
  fresh : List α → α
  fresh_not_mem : ∀ xs, fresh xs ∉ xs

/-- The first value of an injective sequence that is not in the list. -/
def firstFresh [DecidableEq α] (seq : Nat → α) (xs : List α) : α :=
  match (List.range (xs.length + 1)).find? fun i => decide (seq i ∉ xs) with
  | some i => seq i
  | none => seq 0

theorem firstFresh_not_mem [DecidableEq α] (seq : Nat → α) (hinj : ∀ i j, seq i = seq j → i = j)
    (xs : List α) : firstFresh seq xs ∉ xs := by
  unfold firstFresh
  split
  · next i h => simpa using List.find?_some h
  · next h =>
    exfalso
    rw [List.find?_eq_none] at h
    have hsub : (List.range (xs.length + 1)).map seq ⊆ xs := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      simpa using h i hi
    have hnd : ((List.range (xs.length + 1)).map seq).Nodup :=
      List.pairwise_map.2 (List.nodup_range.imp fun hne he => hne (hinj _ _ he))
    have := hnd.length_le_of_subset hsub
    simp at this
    omega

/-- A `Fresh` instance from an injective sequence. -/
@[reducible] def Fresh.ofInjective [DecidableEq α] (seq : Nat → α)
    (hinj : ∀ i j, seq i = seq j → i = j) : Fresh α :=⟨firstFresh seq, firstFresh_not_mem seq hinj⟩

instance : Fresh Nat := Fresh.ofInjective id fun _ _ h => h

/-- The names `x0`, `x1`, `x2`, ... -/
def freshName (i : Nat) : String := "x" ++ Nat.repr i

theorem freshName_inj (i j : Nat) (h : freshName i = freshName j) : i = j := by
  have h1 := (String.append_right_inj "x").1 h
  rw [Nat.repr_eq_ofList_toDigits, Nat.repr_eq_ofList_toDigits] at h1
  have h2 := congrArg (fun l => Nat.ofDigitChars 10 l 0) (String.ofList_injective h1)
  simpa [Nat.ofDigitChars_toDigits] using h2

instance : Fresh String := Fresh.ofInjective freshName freshName_inj

instance : Fresh (List Char) :=
  Fresh.ofInjective (fun i => (freshName i).toList) fun i j h =>
    freshName_inj i j (by simpa using congrArg String.ofList h)

/-- The elements of a list, or everything except the elements of a list. -/
inductive FinCofin (α : Type u) where
  | fin (xs : List α)
  | cofin (xs : List α)
  deriving DecidableEq, Repr

namespace FinCofin

variable {α : Type u}

def mem : FinCofin α → α → Prop
  | fin xs, a => a ∈ xs
  | cofin xs, a => a ∉ xs

def empty : FinCofin α := fin []
def univ : FinCofin α := cofin []
def singleton (a : α) : FinCofin α := fin [a]

def compl : FinCofin α → FinCofin α
  | fin xs => cofin xs
  | cofin xs => fin xs

def isEmpty : FinCofin α → Bool
  | fin xs => xs.isEmpty
  | cofin _ => false

def choose [Fresh α] : FinCofin α → Option α
  | fin xs => xs.head?
  | cofin xs => some (Fresh.fresh xs)

variable [DecidableEq α]

def contains : FinCofin α → α → Bool
  | fin xs, a => decide (a ∈ xs)
  | cofin xs, a => decide (a ∉ xs)

/-- The elements of either list, without repeating those of the second one. -/
def merge (xs ys : List α) : List α := xs.filter (fun a => decide (a ∉ ys)) ++ ys

def inter : FinCofin α → FinCofin α → FinCofin α
  | fin xs, fin ys => fin (xs.filter fun a => decide (a ∈ ys))
  | fin xs, cofin ys => fin (xs.filter fun a => decide (a ∉ ys))
  | cofin xs, fin ys => fin (ys.filter fun a => decide (a ∉ xs))
  | cofin xs, cofin ys => cofin (merge xs ys)

def union (s t : FinCofin α) : FinCofin α := compl (inter (compl s) (compl t))
def diff (s t : FinCofin α) : FinCofin α := inter s (compl t)

theorem contains_iff (s : FinCofin α) (a : α) : s.contains a = true ↔ s.mem a := by
  cases s <;> simp [contains, mem]

omit [DecidableEq α] in
theorem mem_empty (a : α) : ¬ empty.mem a := by simp [empty, mem]

omit [DecidableEq α] in
theorem mem_univ (a : α) : univ.mem a := by simp [univ, mem]

omit [DecidableEq α] in
theorem mem_singleton (a b : α) : (singleton a).mem b ↔ b = a := by simp [singleton, mem]

omit [DecidableEq α] in
theorem mem_compl (s : FinCofin α) (a : α) : s.compl.mem a ↔ ¬ s.mem a := by
  cases s <;> simp [compl, mem]

theorem mem_merge (xs ys : List α) (a : α) : a ∈ merge xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  by_cases h : a ∈ ys <;> simp [merge, h]

theorem mem_inter (s t : FinCofin α) (a : α) : (s.inter t).mem a ↔ s.mem a ∧ t.mem a := by
  cases s <;> cases t <;> simp [inter, mem, mem_merge, and_comm]

theorem mem_union (s t : FinCofin α) (a : α) : (s.union t).mem a ↔ s.mem a ∨ t.mem a := by
  unfold union
  rw [mem_compl, mem_inter, mem_compl, mem_compl, ← not_or, Classical.not_not]

theorem mem_diff (s t : FinCofin α) (a : α) : (s.diff t).mem a ↔ s.mem a ∧ ¬ t.mem a := by
  unfold diff; rw [mem_inter, mem_compl]

variable [Fresh α]

omit [DecidableEq α] in
theorem isEmpty_iff (s : FinCofin α) : s.isEmpty = true ↔ ∀ a, ¬ s.mem a := by
  cases s with
  | fin xs => simp [isEmpty, mem, List.eq_nil_iff_forall_not_mem]
  | cofin xs =>
    exact ⟨fun h => (by cases h),fun h => (h (Fresh.fresh xs) (Fresh.fresh_not_mem xs)).elim⟩

omit [DecidableEq α] in
theorem choose_mem (s : FinCofin α) (a : α) (h : s.choose = some a) : s.mem a := by
  cases s with
  | fin xs => exact List.mem_of_head? h
  | cofin xs => cases h; exact Fresh.fresh_not_mem xs

omit [DecidableEq α] in
theorem choose_none_iff (s : FinCofin α) : s.choose = none ↔ s.isEmpty = true := by
  cases s <;> simp [choose, isEmpty]

instance : SymSet (FinCofin α) α where
  mem := mem
  contains := contains
  empty := empty
  univ := univ
  inter := inter
  union := union
  compl := compl
  diff := diff
  isEmpty := isEmpty
  choose := choose
  contains_iff := contains_iff
  mem_empty := mem_empty
  mem_univ := mem_univ
  mem_inter := mem_inter
  mem_union := mem_union
  mem_compl := mem_compl
  mem_diff := mem_diff
  isEmpty_iff := isEmpty_iff
  choose_mem := choose_mem
  choose_none_iff := choose_none_iff
  isUniv s := decide (s = univ)
  eqb s t := decide (s = t)
  isUniv_sound s h a := by rw [of_decide_eq_true h]; exact mem_univ a
  eqb_sound s t h a := by rw [of_decide_eq_true h]

end FinCofin

/-! ## 5. Finite enumerable types -/

/-- An explicit enumeration of a finite type. -/
class Enumerable (α : Type u) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ a, a ∈ elems

instance : Enumerable Bool := ⟨[false, true], by decide, by decide⟩
instance : Enumerable (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

/-- Bit `i` of `mask` tells whether the element number `i` of the enumeration is in the set. -/
structure EnumSet (α : Type u) [Enumerable α] where
  mask : Nat
  lt_size : mask < 2 ^ (Enumerable.elems (α := α)).length
  deriving DecidableEq, Repr

namespace EnumSet

open Enumerable

/-- The mask whose bit `i` is the value of `p` on the element number `i` of the list. -/
def maskOf (p : α → Bool) : List α → Nat
  | [] => 0
  | a :: t => (if p a then 1 else 0) + 2 * maskOf p t

theorem maskOf_lt (p : α → Bool) : ∀ l : List α, maskOf p l < 2 ^ l.length
  | [] => by simp [maskOf]
  | a :: t => by
    have := maskOf_lt p t
    simp only [maskOf, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem testBit_maskOf (p : α → Bool) : ∀ (l : List α) (i : Nat) (h : i < l.length),
    (maskOf p l).testBit i = p l[i]
  | a :: t, 0, _ => by
    simp only [maskOf, Nat.testBit_zero, List.getElem_cons_zero]
    cases p a <;> simp <;> omega
  | a :: t, i + 1, h => by
    have hd : ((if p a then 1 else 0) + 2 * maskOf p t) / 2 = maskOf p t := by split <;> omega
    simp only [maskOf, Nat.testBit_succ, hd, List.getElem_cons_succ]
    exact testBit_maskOf p t i (by simpa using h)

variable {α : Type u} [Enumerable α]

/-- The elements that satisfy `p`. -/
def ofPred (p : α → Bool) : EnumSet α := ⟨maskOf p elems, maskOf_lt p _⟩
def empty : EnumSet α := ⟨0, Nat.two_pow_pos _⟩
def univ : EnumSet α :=
  ⟨2 ^ (elems (α := α)).length - 1, Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos⟩
def inter (s t : EnumSet α) : EnumSet α := ⟨s.mask &&& t.mask, Nat.and_lt_two_pow _ t.lt_size⟩
def union (s t : EnumSet α) : EnumSet α := ⟨s.mask ||| t.mask, Nat.or_lt_two_pow s.lt_size t.lt_size⟩
def compl (s : EnumSet α) : EnumSet α :=
  ⟨univ.mask ^^^ s.mask, Nat.xor_lt_two_pow univ.lt_size s.lt_size⟩
def diff (s t : EnumSet α) : EnumSet α := inter s (compl t)
def isEmpty (s : EnumSet α) : Bool := s.mask == 0

variable [DecidableEq α]

def contains (s : EnumSet α) (a : α) : Bool := s.mask.testBit (elems.idxOf a)
def mem (s : EnumSet α) (a : α) : Prop := s.contains a = true
/-- The elements of a list. -/
def ofList (xs : List α) : EnumSet α := ofPred fun a => decide (a ∈ xs)
/-- The first element in the order of the enumeration. -/
def choose (s : EnumSet α) : Option α := elems.find? s.contains

theorem contains_iff (s : EnumSet α) (a : α) : s.contains a = true ↔ s.mem a := Iff.rfl

theorem idx_lt (a : α) : elems.idxOf a < (elems (α := α)).length :=
  List.idxOf_lt_length_iff.2 (complete a)

theorem mem_ofPred (p : α → Bool) (a : α) : (ofPred p).mem a ↔ p a = true := by
  show (maskOf p elems).testBit (elems.idxOf a) = true ↔ _
  rw [testBit_maskOf p _ _ (idx_lt a), List.getElem_idxOf (idx_lt a)]

theorem mem_ofList (xs : List α) (a : α) : (ofList xs).mem a ↔ a ∈ xs := by
  unfold ofList; rw [mem_ofPred]; simp

theorem mem_empty (a : α) : ¬ empty.mem a := by simp [empty, mem, contains]

theorem mem_univ (a : α) : univ.mem a := by
  simpa [univ, mem, contains, Nat.testBit_two_pow_sub_one] using idx_lt a

theorem mem_inter (s t : EnumSet α) (a : α) : (s.inter t).mem a ↔ s.mem a ∧ t.mem a := by
  simp [inter, mem, contains, Nat.testBit_and]

theorem mem_union (s t : EnumSet α) (a : α) : (s.union t).mem a ↔ s.mem a ∨ t.mem a := by
  simp [union, mem, contains, Nat.testBit_or]

theorem mem_compl (s : EnumSet α) (a : α) : s.compl.mem a ↔ ¬ s.mem a := by
  have h : univ.mask.testBit (elems.idxOf a) = true := mem_univ a
  simp [compl, mem, contains, Nat.testBit_xor, h]

theorem mem_diff (s t : EnumSet α) (a : α) : (s.diff t).mem a ↔ s.mem a ∧ ¬ t.mem a := by
  unfold diff; rw [mem_inter, mem_compl]

theorem isEmpty_iff (s : EnumSet α) : s.isEmpty = true ↔ ∀ a, ¬ s.mem a := by
  unfold isEmpty
  rw [beq_iff_eq]
  constructor
  · intro h a; simp [mem, contains, h]
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.zero_testBit]
    by_cases hi : i < (elems (α := α)).length
    · have := h (elems[i])
      simpa [mem, contains, (nodup (α := α)).idxOf_getElem i hi] using this
    · exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le s.lt_size (Nat.pow_le_pow_right (by omega) (by omega)))

theorem choose_mem (s : EnumSet α) (a : α) (h : s.choose = some a) : s.mem a := List.find?_some h

theorem choose_none_iff (s : EnumSet α) : s.choose = none ↔ s.isEmpty = true := by
  unfold choose
  rw [isEmpty_iff, List.find?_eq_none]
  exact ⟨fun h a => h a (complete a), fun h a _ => h a⟩

instance : SymSet (EnumSet α) α where
  mem := mem
  contains := contains
  empty := empty
  univ := univ
  inter := inter
  union := union
  compl := compl
  diff := diff
  isEmpty := isEmpty
  choose := choose
  contains_iff := contains_iff
  mem_empty := mem_empty
  mem_univ := mem_univ
  mem_inter := mem_inter
  mem_union := mem_union
  mem_compl := mem_compl
  mem_diff := mem_diff
  isEmpty_iff := isEmpty_iff
  choose_mem := choose_mem
  choose_none_iff := choose_none_iff
  isUniv s := decide (s = univ)
  eqb s t := decide (s = t)
  isUniv_sound s h a := by rw [of_decide_eq_true h]; exact mem_univ a
  eqb_sound s t h a := by rw [of_decide_eq_true h]

end EnumSet

/-! ## 6. Products -/

/--
A set of pairs: a finite union of cubes. The cube `(s, t)` is the set of pairs with a first
component in `s` and a second one in `t`. Since `CubeSet σ τ` is itself a component kind, nesting on
the right handles any number of components.
-/
structure CubeSet (σ : Type u) (τ : Type v) where
  cubes : List (σ × τ)
  deriving DecidableEq, Repr

namespace CubeSet

variable {σ : Type u} {τ : Type v} {α : Type w} {β : Type x} [SymSet σ α] [SymSet τ β]

/-- Membership in one of the cubes of a list. -/
def MemL (l : List (σ × τ)) (p : α × β) : Prop :=
  ∃ c ∈ l, SymSet.mem c.1 p.1 ∧ SymSet.mem c.2 p.2

/-- The list with one cube, or no cube if it is empty. -/
def cubeL (s : σ) (t : τ) : List (σ × τ) :=
  if SymSet.isEmpty s || SymSet.isEmpty t then [] else [(s, t)]

/-- A cube minus a cube. A cube that does not meet `d` is left whole, and a component of `d`
    that is the whole universe is not subtracted. -/
def diffCube (d c : σ × τ) : List (σ × τ) :=
  if SymSet.isUniv d.1 then
    if SymSet.isUniv d.2 then []
    else if SymSet.isEmpty (SymSet.inter c.2 d.2) then [c]
    else cubeL c.1 (SymSet.diff c.2 d.2)
  else
    if SymSet.isEmpty (SymSet.inter c.1 d.1) then [c]
    else if SymSet.isUniv d.2 then cubeL (SymSet.diff c.1 d.1) c.2
    else if SymSet.isEmpty (SymSet.inter c.2 d.2) then [c]
    else cubeL (SymSet.diff c.1 d.1) c.2 ++ cubeL (SymSet.inter c.1 d.1) (SymSet.diff c.2 d.2)

/-- A union of cubes minus a union of cubes, removed one after the other. -/
def diffL (l : List (σ × τ)) : List (σ × τ) → List (σ × τ)
  | [] => l
  | d :: ds => diffL (l.flatMap (diffCube d)) ds

def mem (s : CubeSet σ τ) (p : α × β) : Prop := MemL s.cubes p
def contains (s : CubeSet σ τ) (p : α × β) : Bool :=
  s.cubes.any fun c => SymSet.contains c.1 p.1 && SymSet.contains c.2 p.2
def cube (s : σ) (t : τ) : CubeSet σ τ := ⟨cubeL s t⟩
def empty : CubeSet σ τ := ⟨[]⟩
def univ : CubeSet σ τ := cube SymSet.univ SymSet.univ
/-- Intersection of two components, without work when one of them is the whole universe. -/
def interU {σ : Type u} {α : Type w} [SymSet σ α] (a b : σ) : σ :=
  if SymSet.isUniv b then a else if SymSet.isUniv a then b else SymSet.inter a b

/-- Intersection of two cubes. The second components are not intersected when the first ones do
    not meet. -/
def interCube (c d : σ × τ) : List (σ × τ) :=
  let a := interU c.1 d.1
  if SymSet.isEmpty a then []
  else
    let b := interU c.2 d.2
    if SymSet.isEmpty b then [] else [(a, b)]

def inter (s t : CubeSet σ τ) : CubeSet σ τ :=
  ⟨s.cubes.flatMap fun c => t.cubes.flatMap fun d => interCube c d⟩

/-- Add the cube `d` to a list. It is merged with the first cube that has the same first or the
    same second component, so that the list stays a product of unions where it can. -/
def insertCube (d : σ × τ) : List (σ × τ) → List (σ × τ)
  | [] => [d]
  | c :: cs =>
    if SymSet.eqb c.2 d.2 then (SymSet.union c.1 d.1, c.2) :: cs
    else if SymSet.eqb c.1 d.1 then (c.1, SymSet.union c.2 d.2) :: cs
    else c :: insertCube d cs

def union (s t : CubeSet σ τ) : CubeSet σ τ :=
  if s.cubes.length ≤ t.cubes.length then ⟨s.cubes.foldl (fun acc d => insertCube d acc) t.cubes⟩
  else ⟨t.cubes.foldl (fun acc d => insertCube d acc) s.cubes⟩

/-- Component by component comparison of two lists of cubes. -/
def eqbL : List (σ × τ) → List (σ × τ) → Bool
  | [], [] => true
  | a :: as, b :: bs => SymSet.eqb a.1 b.1 && SymSet.eqb a.2 b.2 && eqbL as bs
  | _, _ => false

def isUniv (s : CubeSet σ τ) : Bool :=
  match s.cubes with
  | [c] => SymSet.isUniv c.1 && SymSet.isUniv c.2
  | _ => false
def diff (s t : CubeSet σ τ) : CubeSet σ τ := ⟨diffL s.cubes t.cubes⟩
def compl (s : CubeSet σ τ) : CubeSet σ τ := diff univ s
def isEmpty (s : CubeSet σ τ) : Bool :=
  s.cubes.all fun c => SymSet.isEmpty c.1 || SymSet.isEmpty c.2

def chooseCube (c : σ × τ) : Option (α × β) :=
  match SymSet.choose c.1, SymSet.choose c.2 with
  | some a, some b => some (a, b)
  | _, _ => none

def choose (s : CubeSet σ τ) : Option (α × β) := s.cubes.findSome? chooseCube

theorem contains_iff (s : CubeSet σ τ) (p : α × β) : s.contains p = true ↔ s.mem p := by
  simp [contains, mem, MemL, SymSet.contains_iff]

theorem cube_isEmpty_iff (s : σ) (t : τ) : (SymSet.isEmpty s || SymSet.isEmpty t) = true ↔
    ∀ p : α × β, ¬ (SymSet.mem s p.1 ∧ SymSet.mem t p.2) := by
  rw [Bool.or_eq_true, SymSet.isEmpty_iff, SymSet.isEmpty_iff]
  constructor
  · rintro (h | h) p ⟨h1, h2⟩
    · exact h _ h1
    · exact h _ h2
  · intro h
    by_cases hs : ∀ a, ¬ SymSet.mem s a
    · exact Or.inl hs
    · refine Or.inr fun b hb => hs fun a ha => h (a, b) ⟨ha, hb⟩

theorem mem_cubeL (s : σ) (t : τ) (p : α × β) :
    MemL (cubeL s t) p ↔ SymSet.mem s p.1 ∧ SymSet.mem t p.2 := by
  unfold cubeL
  split
  · next h => simpa [MemL] using (cube_isEmpty_iff s t).1 h p
  · simp [MemL]

theorem mem_append (l m : List (σ × τ)) (p : α × β) : MemL (l ++ m) p ↔ MemL l p ∨ MemL m p := by
  simp only [MemL, List.mem_append]
  constructor
  · rintro ⟨c, h | h, hc⟩
    · exact Or.inl ⟨c, h, hc⟩
    · exact Or.inr ⟨c, h, hc⟩
  · rintro (⟨c, h, hc⟩ | ⟨c, h, hc⟩)
    · exact ⟨c, Or.inl h, hc⟩
    · exact ⟨c, Or.inr h, hc⟩

theorem mem_flatMap {γ : Type y} (l : List γ) (f : γ → List (σ × τ)) (p : α × β) :
    MemL (l.flatMap f) p ↔ ∃ c ∈ l, MemL (f c) p := by
  simp only [MemL, List.mem_flatMap]
  constructor
  · rintro ⟨c, ⟨g, hg, hc⟩, hp⟩; exact ⟨g, hg, c, hc, hp⟩
  · rintro ⟨g, hg, c, hc, hp⟩; exact ⟨c, ⟨g, hg, hc⟩, hp⟩

theorem mem_diffCube (d c : σ × τ) (p : α × β) : MemL (diffCube d c) p ↔
    (SymSet.mem c.1 p.1 ∧ SymSet.mem c.2 p.2) ∧ ¬ (SymSet.mem d.1 p.1 ∧ SymSet.mem d.2 p.2) := by
  have hu1 : SymSet.isUniv d.1 = true → SymSet.mem d.1 p.1 := fun h => SymSet.isUniv_sound _ h _
  have hu2 : SymSet.isUniv d.2 = true → SymSet.mem d.2 p.2 := fun h => SymSet.isUniv_sound _ h _
  have he1 : SymSet.isEmpty (SymSet.inter c.1 d.1) = true →
      ¬ (SymSet.mem c.1 p.1 ∧ SymSet.mem d.1 p.1) := fun h hm =>
    (SymSet.isEmpty_iff _).1 h p.1 ((SymSet.mem_inter _ _ _).2 hm)
  have he2 : SymSet.isEmpty (SymSet.inter c.2 d.2) = true →
      ¬ (SymSet.mem c.2 p.2 ∧ SymSet.mem d.2 p.2) := fun h hm =>
    (SymSet.isEmpty_iff _).1 h p.2 ((SymSet.mem_inter _ _ _).2 hm)
  have hs : MemL [c] p ↔ SymSet.mem c.1 p.1 ∧ SymSet.mem c.2 p.2 := by simp [MemL]
  have hn : ¬ MemL ([] : List (σ × τ)) p := by simp [MemL]
  unfold diffCube
  split
  · next h1 =>
    split
    · next h2 => grind
    · split
      · next h => rw [hs]; grind
      · rw [mem_cubeL, SymSet.mem_diff]; grind
  · split
    · next h => rw [hs]; grind
    · split
      · next h2 => rw [mem_cubeL, SymSet.mem_diff]; grind
      · split
        · next h => rw [hs]; grind
        · rw [mem_append, mem_cubeL, mem_cubeL, SymSet.mem_diff, SymSet.mem_diff,
            SymSet.mem_inter]
          grind

theorem mem_diffL (p : α × β) : ∀ ds l : List (σ × τ), MemL (diffL l ds) p ↔ MemL l p ∧ ¬ MemL ds p
  | [], l => by simp [diffL, MemL]
  | d :: ds, l => by
    unfold diffL
    rw [mem_diffL p ds, mem_flatMap]
    simp only [mem_diffCube]
    simp only [MemL, List.mem_cons]
    grind

theorem mem_empty (p : α × β) : ¬ (empty : CubeSet σ τ).mem p := by simp [empty, mem, MemL]

theorem mem_cube (s : σ) (t : τ) (p : α × β) :
    (cube s t).mem p ↔ SymSet.mem s p.1 ∧ SymSet.mem t p.2 := mem_cubeL s t p

theorem mem_univ (p : α × β) : (univ : CubeSet σ τ).mem p :=
  (mem_cube _ _ p).2 ⟨SymSet.mem_univ _, SymSet.mem_univ _⟩

theorem mem_interU {σ : Type u} {α : Type w} [SymSet σ α] (a b : σ) (x : α) :
    SymSet.mem (interU a b) x ↔ SymSet.mem a x ∧ SymSet.mem b x := by
  unfold interU
  split
  · next h => exact ⟨fun ha => ⟨ha, SymSet.isUniv_sound _ h _⟩, fun ha => ha.1⟩
  · split
    · next h => exact ⟨fun hb => ⟨SymSet.isUniv_sound _ h _, hb⟩, fun hb => hb.2⟩
    · exact SymSet.mem_inter _ _ _

theorem mem_interCube (c d : σ × τ) (p : α × β) : MemL (interCube c d) p ↔
    (SymSet.mem c.1 p.1 ∧ SymSet.mem d.1 p.1) ∧ (SymSet.mem c.2 p.2 ∧ SymSet.mem d.2 p.2) := by
  unfold interCube
  simp only
  split
  · next h =>
    have := (SymSet.isEmpty_iff _).1 h p.1
    rw [mem_interU] at this
    simp only [MemL, List.not_mem_nil, false_and, exists_false, false_iff]
    exact fun hm => this hm.1
  · split
    · next h =>
      have := (SymSet.isEmpty_iff _).1 h p.2
      rw [mem_interU] at this
      simp only [MemL, List.not_mem_nil, false_and, exists_false, false_iff]
      exact fun hm => this hm.2
    · simp only [MemL, List.mem_singleton, exists_eq_left, mem_interU]

theorem mem_inter (s t : CubeSet σ τ) (p : α × β) : (s.inter t).mem p ↔ s.mem p ∧ t.mem p := by
  unfold inter mem
  simp only [mem_flatMap, mem_interCube]
  constructor
  · rintro ⟨c, hc, d, hd, h⟩; exact ⟨⟨c, hc, h.1.1, h.2.1⟩, ⟨d, hd, h.1.2, h.2.2⟩⟩
  · rintro ⟨⟨c, hc, h1⟩, ⟨d, hd, h2⟩⟩; exact ⟨c, hc, d, hd, ⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

theorem mem_cons (c : σ × τ) (l : List (σ × τ)) (p : α × β) :
    MemL (c :: l) p ↔ (SymSet.mem c.1 p.1 ∧ SymSet.mem c.2 p.2) ∨ MemL l p := by
  simp [MemL]

theorem mem_insertCube (d : σ × τ) (p : α × β) : ∀ l : List (σ × τ),
    MemL (insertCube d l) p ↔ MemL l p ∨ (SymSet.mem d.1 p.1 ∧ SymSet.mem d.2 p.2)
  | [] => by simp [insertCube, MemL]
  | c :: cs => by
    unfold insertCube
    split
    · next h =>
      have := SymSet.eqb_sound _ _ h p.2
      rw [mem_cons, mem_cons, SymSet.mem_union]
      grind
    · split
      · next h =>
        have := SymSet.eqb_sound _ _ h p.1
        rw [mem_cons, mem_cons, SymSet.mem_union]
        grind
      · rw [mem_cons, mem_cons, mem_insertCube d p cs]
        grind

theorem mem_foldl_insertCube (p : α × β) : ∀ l acc : List (σ × τ),
    MemL (l.foldl (fun acc d => insertCube d acc) acc) p ↔ MemL acc p ∨ MemL l p
  | [], acc => by simp [MemL]
  | d :: l, acc => by
    rw [List.foldl_cons, mem_foldl_insertCube p l, mem_insertCube, mem_cons]
    grind

theorem mem_union (s t : CubeSet σ τ) (p : α × β) : (s.union t).mem p ↔ s.mem p ∨ t.mem p := by
  unfold union mem
  split
  · rw [mem_foldl_insertCube]; exact Or.comm
  · rw [mem_foldl_insertCube]

theorem isUniv_sound (s : CubeSet σ τ) (h : s.isUniv = true) (p : α × β) : s.mem p := by
  unfold isUniv at h
  split at h
  · next c hc =>
    rw [Bool.and_eq_true] at h
    exact ⟨c, by rw [hc]; exact List.mem_singleton_self c,
      SymSet.isUniv_sound _ h.1 _, SymSet.isUniv_sound _ h.2 _⟩
  · cases h

theorem eqbL_sound (p : α × β) : ∀ l m : List (σ × τ), eqbL l m = true → (MemL l p ↔ MemL m p)
  | [], [], _ => Iff.rfl
  | a :: as, b :: bs, h => by
    simp only [eqbL, Bool.and_eq_true] at h
    rw [mem_cons, mem_cons, SymSet.eqb_sound _ _ h.1.1, SymSet.eqb_sound _ _ h.1.2,
      eqbL_sound p as bs h.2]
  | [], _ :: _, h => by simp [eqbL] at h
  | _ :: _, [], h => by simp [eqbL] at h

theorem mem_diff (s t : CubeSet σ τ) (p : α × β) : (s.diff t).mem p ↔ s.mem p ∧ ¬ t.mem p :=
  mem_diffL p _ _

theorem mem_compl (s : CubeSet σ τ) (p : α × β) : s.compl.mem p ↔ ¬ s.mem p := by
  unfold compl; rw [mem_diff]; exact ⟨fun h => h.2, fun h => ⟨mem_univ p, h⟩⟩

theorem isEmpty_iff (s : CubeSet σ τ) : s.isEmpty = true ↔ ∀ p, ¬ s.mem p := by
  unfold isEmpty
  rw [List.all_eq_true]
  constructor
  · rintro h p ⟨c, hc, hp⟩; exact (cube_isEmpty_iff c.1 c.2).1 (h c hc) p hp
  · intro h c hc; exact (cube_isEmpty_iff c.1 c.2).2 fun p hp => h p ⟨c, hc, hp⟩

theorem choose_mem (s : CubeSet σ τ) (p : α × β) (h : s.choose = some p) : s.mem p := by
  obtain ⟨c, hc, hp⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨c, hc, ?_⟩
  unfold chooseCube at hp
  split at hp
  · next a b ha hb => cases hp; exact ⟨SymSet.choose_mem _ _ ha, SymSet.choose_mem _ _ hb⟩
  · cases hp

theorem chooseCube_none_iff (c : σ × τ) :
    chooseCube c = none ↔ (SymSet.isEmpty c.1 || SymSet.isEmpty c.2) = true := by
  rw [Bool.or_eq_true, ← SymSet.choose_none_iff, ← SymSet.choose_none_iff]
  unfold chooseCube
  cases SymSet.choose c.1 <;> cases SymSet.choose c.2 <;> simp

theorem choose_none_iff (s : CubeSet σ τ) : s.choose = none ↔ s.isEmpty = true := by
  unfold choose isEmpty
  rw [List.findSome?_eq_none_iff, List.all_eq_true]
  simp only [chooseCube_none_iff]

instance : SymSet (CubeSet σ τ) (α × β) where
  mem := mem
  contains := contains
  empty := empty
  univ := univ
  inter := inter
  union := union
  compl := compl
  diff := diff
  isEmpty := isEmpty
  choose := choose
  contains_iff := contains_iff
  mem_empty := mem_empty
  mem_univ := mem_univ
  mem_inter := mem_inter
  mem_union := mem_union
  mem_compl := mem_compl
  mem_diff := mem_diff
  isEmpty_iff := isEmpty_iff
  choose_mem := choose_mem
  choose_none_iff := choose_none_iff
  isUniv := isUniv
  eqb s t := eqbL s.cubes t.cubes
  isUniv_sound := isUniv_sound
  eqb_sound _ _ h p := eqbL_sound p _ _ h

end CubeSet

/-! ## 7. Records -/

/-- A correspondence between the records `β` and the nested tuples `α` of their fields. -/
class RecordTuple (β : Type u) (α : outParam (Type v)) where
  toTuple : β → α
  ofTuple : α → β
  toTuple_ofTuple : ∀ a, toTuple (ofTuple a) = a

/-- A set of records of type `β`, described by the set of their tuples. -/
structure RecordSet (σ : Type u) (β : Type v) where
  tuples : σ
  deriving DecidableEq, Repr

namespace RecordSet

open RecordTuple

variable {σ : Type u} {α : Type v} {β : Type w} [SymSet σ α] [RecordTuple β α]

def mem (s : RecordSet σ β) (b : β) : Prop := SymSet.mem s.tuples (toTuple b)

instance : SymSet (RecordSet σ β) β where
  mem := mem
  isUniv s := SymSet.isUniv s.tuples
  eqb s t := SymSet.eqb s.tuples t.tuples
  isUniv_sound _ h _ := SymSet.isUniv_sound _ h _
  eqb_sound _ _ h _ := SymSet.eqb_sound _ _ h _
  contains s b := SymSet.contains s.tuples (toTuple b)
  empty := ⟨SymSet.empty⟩
  univ := ⟨SymSet.univ⟩
  inter s t := ⟨SymSet.inter s.tuples t.tuples⟩
  union s t := ⟨SymSet.union s.tuples t.tuples⟩
  compl s := ⟨SymSet.compl s.tuples⟩
  diff s t := ⟨SymSet.diff s.tuples t.tuples⟩
  isEmpty s := SymSet.isEmpty s.tuples
  choose s := (SymSet.choose s.tuples).map ofTuple
  contains_iff _ _ := SymSet.contains_iff _ _
  mem_empty _ := SymSet.mem_empty _
  mem_univ _ := SymSet.mem_univ _
  mem_inter _ _ _ := SymSet.mem_inter _ _ _
  mem_union _ _ _ := SymSet.mem_union _ _ _
  mem_compl _ _ := SymSet.mem_compl _ _
  mem_diff _ _ _ := SymSet.mem_diff _ _ _
  isEmpty_iff s := by
    rw [SymSet.isEmpty_iff]
    constructor
    · exact fun h b => h (toTuple b)
    · intro h a ha
      refine h (ofTuple a) ?_
      unfold mem
      rw [toTuple_ofTuple]
      exact ha
  choose_mem s b h := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold mem
    rw [toTuple_ofTuple]
    exact SymSet.choose_mem _ _ ha
  choose_none_iff s := by rw [Option.map_eq_none_iff, SymSet.choose_none_iff]

end RecordSet

/-! ## 8. First-match partition -/

namespace SymSet

variable {σ : Type u} {α : Type v} {β : Type w} [SymSet σ α]

/-- The label of the first guard that contains `a`, or the default label. -/
def firstMatch : List (σ × β) → β → α → β
  | [], d, _ => d
  | (g, l) :: gs, d, a => if contains g a then l else firstMatch gs d a

/-- The list with one labeled set, or nothing if the set is empty. -/
def piece (s : σ) (l : β) : List (σ × β) := if isEmpty s then [] else [(s, l)]

/-- `partition` restricted to `rest`, the set that no previous guard contains. -/
def partitionFrom (rest : σ) : List (σ × β) → β → List (σ × β)
  | [], d => piece rest d
  | (g, l) :: gs, d =>
    if isEmpty rest then [] else piece (inter rest g) l ++ partitionFrom (diff rest g) gs d

/-- Nonempty labeled sets that describe `firstMatch guards default`, in the order of the guards. -/
def partition (guards : List (σ × β)) (default : β) : List (σ × β) :=
  partitionFrom univ guards default

theorem mem_piece {s : σ} {l : β} {p : σ × β} :
    p ∈ piece s l ↔ p = (s, l) ∧ isEmpty s = false := by
  unfold piece
  cases isEmpty s <;> simp

theorem partitionFrom_sound (d : β) (a : α) : ∀ (gs : List (σ × β)) (rest : σ) (p : σ × β),
    p ∈ partitionFrom rest gs d → mem p.1 a → mem rest a ∧ p.2 = firstMatch gs d a
  | [], rest, p, hp, ha => by
    obtain ⟨rfl, _⟩ := mem_piece.1 hp
    exact ⟨ha, rfl⟩
  | (g, l) :: gs, rest, p, hp, ha => by
    unfold partitionFrom at hp
    split at hp
    · cases hp
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨rfl, _⟩ := mem_piece.1 hp
        have h := (mem_inter rest g a).1 ha
        exact ⟨h.1, by simp [firstMatch, (contains_iff g a).2 h.2]⟩
      · obtain ⟨h1, h2⟩ := partitionFrom_sound d a gs _ p hp ha
        have h := (mem_diff rest g a).1 h1
        refine ⟨h.1, ?_⟩
        rw [h2]
        simp [firstMatch, mt (contains_iff g a).1 h.2]

theorem partitionFrom_cover (d : β) (a : α) : ∀ (gs : List (σ × β)) (rest : σ), mem rest a →
    ∃ p ∈ partitionFrom rest gs d, mem p.1 a
  | [], rest, ha => ⟨(rest, d), mem_piece.2 ⟨rfl, (isEmpty_false_iff rest).2 ⟨a, ha⟩⟩, ha⟩
  | (g, l) :: gs, rest, ha => by
    unfold partitionFrom
    rw [(isEmpty_false_iff rest).2 ⟨a, ha⟩]
    by_cases hg : mem g a
    · have h := (mem_inter rest g a).2 ⟨ha, hg⟩
      exact ⟨(inter rest g, l), List.mem_append.2
        (Or.inl (mem_piece.2 ⟨rfl, (isEmpty_false_iff _).2 ⟨a, h⟩⟩)), h⟩
    · obtain ⟨p, hp, h⟩ := partitionFrom_cover d a gs (diff rest g) ((mem_diff _ _ _).2 ⟨ha, hg⟩)
      exact ⟨p, List.mem_append.2 (Or.inr hp), h⟩

/-- No element is in both sets. -/
def Disjoint (s t : σ) : Prop := ∀ a : α, ¬ (mem s a ∧ mem t a)

theorem pairwise_piece (s : σ) (l : β) :
    (piece s l).Pairwise fun p q => Disjoint p.1 q.1 := by
  unfold piece
  split
  · exact List.Pairwise.nil
  · exact List.pairwise_singleton _ _

theorem partitionFrom_disjoint (d : β) : ∀ (gs : List (σ × β)) (rest : σ),
    (partitionFrom rest gs d).Pairwise fun p q => Disjoint p.1 q.1
  | [], rest => pairwise_piece rest d
  | (g, l) :: gs, rest => by
    unfold partitionFrom
    split
    · exact List.Pairwise.nil
    · refine List.pairwise_append.2
        ⟨pairwise_piece _ _, partitionFrom_disjoint d gs _, fun p hp q hq a h => ?_⟩
      obtain ⟨rfl, _⟩ := mem_piece.1 hp
      exact ((mem_diff _ _ _).1 (partitionFrom_sound d a gs _ q hq h.2).1).2
        ((mem_inter _ _ _).1 h.1).2

theorem partitionFrom_nonempty (d : β) : ∀ (gs : List (σ × β)) (rest : σ) (p : σ × β),
    p ∈ partitionFrom rest gs d → isEmpty p.1 = false
  | [], rest, p, hp => by obtain ⟨rfl, h⟩ := mem_piece.1 hp; exact h
  | (g, l) :: gs, rest, p, hp => by
    unfold partitionFrom at hp
    split at hp
    · cases hp
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨rfl, h⟩ := mem_piece.1 hp; exact h
      · exact partitionFrom_nonempty d gs _ p hp

theorem partition_disjoint (gs : List (σ × β)) (d : β) :
    (partition gs d).Pairwise fun p q => Disjoint p.1 q.1 := partitionFrom_disjoint d gs univ

theorem partition_cover (gs : List (σ × β)) (d : β) (a : α) : ∃ p ∈ partition gs d, mem p.1 a :=
  partitionFrom_cover d a gs univ (mem_univ a)

theorem partition_label (gs : List (σ × β)) (d : β) (p : σ × β) (hp : p ∈ partition gs d) (a : α)
    (ha : mem p.1 a) : p.2 = firstMatch gs d a := (partitionFrom_sound d a gs univ p hp ha).2

/-- Every piece has an element, so a property of the pieces can be refuted by `choose`. -/
theorem partition_nonempty (gs : List (σ × β)) (d : β) (p : σ × β) (hp : p ∈ partition gs d) :
    ∃ a, mem p.1 a := (isEmpty_false_iff _).1 (partitionFrom_nonempty d gs univ p hp)

/--
The pieces are pairwise disjoint, they cover every element, and the label of the piece of an element
is the label of the first guard that contains it, or the default label if there is none.
-/
theorem partition_correct (gs : List (σ × β)) (d : β) :
    ((partition gs d).Pairwise fun p q => Disjoint p.1 q.1) ∧
    (∀ a : α, ∃ p ∈ partition gs d, mem p.1 a) ∧
    (∀ p ∈ partition gs d, ∀ a : α, mem p.1 a → p.2 = firstMatch gs d a) :=
  ⟨partition_disjoint gs d, partition_cover gs d, partition_label gs d⟩

end SymSet

/-! ## 9. Strings: exact names and prefixes -/

/-- A set of strings, as a trie. `here` says whether the empty string is in it; the entry of a
    character in `kids` is the set of the rests of the strings that start with it; `rest` says whether
    the strings that start with another character are in it. When a character has two entries, the
    first one counts. -/
inductive PrefixSet where
  | node (here rest : Bool) (kids : List (Char × PrefixSet))
  deriving Repr

namespace PrefixSet

def here : PrefixSet → Bool | node h _ _ => h
def rest : PrefixSet → Bool | node _ r _ => r
def kids : PrefixSet → List (Char × PrefixSet) | node _ _ k => k

/-- All strings, or none. -/
def const (b : Bool) : PrefixSet := node b b []

/-- The set of the rests of the strings of `t` that start with `c`. -/
def child (t : PrefixSet) (c : Char) : PrefixSet := (t.kids.lookup c).getD (const t.rest)

def contains : PrefixSet → List Char → Bool
  | t, [] => t.here
  | t, c :: s => contains (t.child c) s

def mem (t : PrefixSet) (s : List Char) : Prop := t.contains s = true

mutual
def map (f : Bool → Bool) : PrefixSet → PrefixSet
  | node h r k => node (f h) (f r) (mapKids f k)
def mapKids (f : Bool → Bool) : List (Char × PrefixSet) → List (Char × PrefixSet)
  | [] => []
  | (c, u) :: k => (c, map f u) :: mapKids f k
end

/-- The entries of `l` whose character has no entry in `k`. -/
def others (k l : List (Char × PrefixSet)) : List (Char × PrefixSet) :=
  l.filter fun e => !(k.any fun d => d.1 == e.1)

mutual
/-- The set of the strings `s` with `f (s ∈ t1) (s ∈ t2)`. -/
def map2 (f : Bool → Bool → Bool) : PrefixSet → PrefixSet → PrefixSet
  | node h r k, t => node (f h t.here) (f r t.rest) (map2Kids f k t ++ mapKids (f r) (others k t.kids))
def map2Kids (f : Bool → Bool → Bool) : List (Char × PrefixSet) → PrefixSet → List (Char × PrefixSet)
  | [], _ => []
  | (c, u) :: k, t => (c, map2 f u (t.child c)) :: map2Kids f k t
end

/-- The string `name` alone. -/
def exact : List Char → PrefixSet
  | [] => node true false []
  | c :: s => node false false [(c, exact s)]

/-- The strings that start with `pre`. -/
def ofPrefix : List Char → PrefixSet
  | [] => const true
  | c :: s => node false false [(c, ofPrefix s)]

/-- Characters tried first for a witness: digits after a prefix, so that a name is like `eth0`, and
    letters for the first character. -/
def digitsFirst : List Char := "0123456789abcdefghijklmnopqrstuvwxyz".toList
def lettersFirst : List Char := "xyzabcdefghijklmnopqrstuvw0123456789".toList

/-- A character outside `used`, from `preferred` if there is one there. -/
def freshChar (preferred used : List Char) : Option Char :=
  match preferred.find? fun c => !used.contains c with
  | some c => some c
  | none => ((List.range 0x110000).map Char.ofNat).find? fun c => !used.contains c

mutual
/-- A string of the set. At the root (`top`), a string that starts with a letter and has two characters
    comes first. -/
def choose (top : Bool) : PrefixSet → Option (List Char)
  | node h r k =>
    match (if r then freshChar (if top then lettersFirst else digitsFirst) (k.map Prod.fst) else none) with
    | some c => some (if top then [c, '0'] else [c])
    | none => if h then some [] else chooseKids [] k
def chooseKids (seen : List Char) : List (Char × PrefixSet) → Option (List Char)
  | [] => none
  | (c, u) :: k =>
    if seen.contains c then chooseKids seen k
    else match choose false u with
      | some s => some (c :: s)
      | none => chooseKids (c :: seen) k
end

def isEmpty (t : PrefixSet) : Bool := (choose true t).isNone

/-! ### Laws -/

theorem lookup_cons (c d : Char) (u : PrefixSet) (k : List (Char × PrefixSet)) :
    ((d, u) :: k).lookup c = if c = d then some u else k.lookup c := by
  by_cases h : c = d
  · subst h; simp [List.lookup]
  · have : (c == d) = false := by simpa using h
    simp [List.lookup, h, this]

theorem lookup_append (c : Char) (k l : List (Char × PrefixSet)) :
    (k ++ l).lookup c = match k.lookup c with | some u => some u | none => l.lookup c := by
  induction k with
  | nil => rfl
  | cons e k ih =>
    obtain ⟨d, u⟩ := e
    rw [List.cons_append, lookup_cons, lookup_cons, ih]
    by_cases h : c = d <;> simp [h]

theorem lookup_mapKids (f : Bool → Bool) (c : Char) (k : List (Char × PrefixSet)) :
    (mapKids f k).lookup c = (k.lookup c).map (map f) := by
  induction k with
  | nil => simp [mapKids, List.lookup]
  | cons e k ih =>
    obtain ⟨d, u⟩ := e
    rw [mapKids, lookup_cons, lookup_cons, ih]
    by_cases h : c = d <;> simp [h]

theorem lookup_map2Kids (f : Bool → Bool → Bool) (c : Char) (t : PrefixSet) (k : List (Char × PrefixSet)) :
    (map2Kids f k t).lookup c = (k.lookup c).map fun u => map2 f u (t.child c) := by
  induction k with
  | nil => simp [map2Kids, List.lookup]
  | cons e k ih =>
    obtain ⟨d, u⟩ := e
    rw [map2Kids, lookup_cons, lookup_cons, ih]
    by_cases h : c = d
    · subst h; simp
    · simp [h]

theorem any_eq_lookup (c : Char) (k : List (Char × PrefixSet)) :
    (k.any fun d => d.1 == c) = (k.lookup c).isSome := by
  induction k with
  | nil => rfl
  | cons e k ih =>
    obtain ⟨d, u⟩ := e
    rw [List.any_cons, lookup_cons, ih]
    by_cases h : c = d
    · subst h; simp
    · have : (d == c) = false := by simpa using Ne.symm h
      simp [h, this]

theorem lookup_others (c : Char) (k l : List (Char × PrefixSet)) (hk : k.lookup c = none) :
    (others k l).lookup c = l.lookup c := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨d, u⟩ := e
    unfold others at ih ⊢
    rw [List.filter_cons]
    by_cases h : c = d
    · subst h
      have : (k.any fun x => x.1 == c) = false := by rw [any_eq_lookup, hk]; rfl
      simp only [this, Bool.not_false, if_true, lookup_cons, if_pos rfl]
    · split
      · rw [lookup_cons, lookup_cons, if_neg h, if_neg h, ih]
      · rw [lookup_cons, if_neg h, ih]

theorem contains_const (b : Bool) : ∀ s, (const b).contains s = b
  | [] => rfl
  | _ :: s => by simp only [contains, child, const, kids, rest, List.lookup, Option.getD_none]; exact contains_const b s

theorem contains_map (f : Bool → Bool) : ∀ s t, (map f t).contains s = f (t.contains s)
  | [], node h r k => by simp [map, contains, here]
  | c :: s, node h r k => by
    simp only [contains, child, map, kids, rest]
    rw [lookup_mapKids]
    cases hk : k.lookup c with
    | none => simp only [Option.map_none, Option.getD_none]; rw [contains_const, contains_const]
    | some u => simp only [Option.map_some, Option.getD_some]; exact contains_map f s u

theorem contains_map2 (f : Bool → Bool → Bool) :
    ∀ s t1 t2, (map2 f t1 t2).contains s = f (t1.contains s) (t2.contains s)
  | [], node h r k, t => by simp [map2, contains, here]
  | c :: s, node h r k, node h2 r2 k2 => by
    simp only [contains, child, map2, kids, rest]
    rw [lookup_append, lookup_map2Kids]
    cases hk : k.lookup c with
    | some u =>
      simp only [Option.map_some, Option.getD_some]
      exact contains_map2 f s u _
    | none =>
      simp only [Option.map_none, Option.getD_none]
      rw [lookup_mapKids, lookup_others c k _ hk, contains_const]
      cases hl : k2.lookup c with
      | none => simp [contains_const]
      | some w =>
        simp only [Option.map_some, Option.getD_some]
        exact contains_map _ s w

theorem contains_exact : ∀ (n s : List Char), (exact n).contains s = (s == n)
  | [], [] => rfl
  | [], _ :: _ => by simp [exact, contains, child, kids, rest, List.lookup, contains_const]
  | _ :: _, [] => rfl
  | c :: n, d :: s => by
    simp only [exact, contains, child, kids, rest]
    rw [lookup_cons]
    by_cases h : d = c
    · subst h; simp [contains_exact n s]
    · simp [h, List.lookup, contains_const]

theorem contains_ofPrefix : ∀ (pre s : List Char), (ofPrefix pre).contains s = pre.isPrefixOf s
  | [], s => by simp [ofPrefix, contains_const, List.isPrefixOf]
  | _ :: _, [] => rfl
  | c :: pre, d :: s => by
    simp only [ofPrefix, contains, child, kids, rest, List.isPrefixOf]
    rw [lookup_cons]
    by_cases h : d = c
    · subst h; simp [contains_ofPrefix pre s]
    · have : (c == d) = false := by simpa using Ne.symm h
      simp [h, this, List.lookup, contains_const]

theorem mem_of_lookup {c : Char} {u : PrefixSet} :
    ∀ {k : List (Char × PrefixSet)}, k.lookup c = some u → (c, u) ∈ k
  | [], h => by simp [List.lookup] at h
  | (d, v) :: k, h => by
    rw [lookup_cons] at h
    by_cases hc : c = d
    · rw [if_pos hc] at h; cases h; subst hc; exact List.mem_cons_self
    · rw [if_neg hc] at h; exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem toNat_lt (c : Char) : c.toNat < 0x110000 := by
  have := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at this
  simp only [Char.toNat]
  omega

theorem freshChar_not_mem {pre used : List Char} {c : Char} (h : freshChar pre used = some c) :
    c ∉ used := by
  unfold freshChar at h
  split at h
  · rename_i hf
    cases h
    have := List.find?_some hf
    simpa using this
  · have := List.find?_some h
    simpa using this

theorem freshChar_isSome (pre used : List Char) (c : Char) (hc : c ∉ used) :
    (freshChar pre used).isSome := by
  unfold freshChar
  split
  · rfl
  · rw [List.find?_isSome]
    refine ⟨c, List.mem_map.2 ⟨c.toNat, List.mem_range.2 (toNat_lt c), Char.ofNat_toNat c⟩, ?_⟩
    simpa using hc

theorem chooseKids_some {seen : List Char} {k : List (Char × PrefixSet)} {x : List Char}
    (h : chooseKids seen k = some x) :
    ∃ c s u, x = c :: s ∧ c ∉ seen ∧ k.lookup c = some u ∧ choose false u = some s := by
  induction k generalizing seen with
  | nil => simp [chooseKids] at h
  | cons e k ih =>
    obtain ⟨d, u⟩ := e
    simp only [chooseKids] at h
    split at h
    · rename_i hd
      obtain ⟨c, s, v, hx, hc, hl, hv⟩ := ih h
      have hcd : c ≠ d := fun hcd => hc (by subst hcd; simpa using hd)
      exact ⟨c, s, v, hx, hc, by rw [lookup_cons, if_neg hcd]; exact hl, hv⟩
    · rename_i hd
      split at h
      · rename_i s hs
        cases h
        exact ⟨d, s, u, rfl, by simpa using hd, by rw [lookup_cons, if_pos rfl], hs⟩
      · obtain ⟨c, s, v, hx, hc, hl, hv⟩ := ih h
        have hcd : c ≠ d := fun hcd => hc (by simp [hcd])
        exact ⟨c, s, v, hx, fun hm => hc (List.mem_cons_of_mem _ hm),
          by rw [lookup_cons, if_neg hcd]; exact hl, hv⟩

theorem chooseKids_none {seen : List Char} {k : List (Char × PrefixSet)}
    (h : chooseKids seen k = none) (c : Char) (u : PrefixSet) (hl : k.lookup c = some u)
    (hc : c ∉ seen) : choose false u = none := by
  induction k generalizing seen with
  | nil => simp [List.lookup] at hl
  | cons e k ih =>
    obtain ⟨d, v⟩ := e
    simp only [chooseKids] at h
    rw [lookup_cons] at hl
    split at h
    · rename_i hd
      have hcd : c ≠ d := fun hcd => hc (by subst hcd; simpa using hd)
      rw [if_neg hcd] at hl
      exact ih h hl hc
    · split at h
      · cases h
      · rename_i hv
        by_cases hcd : c = d
        · rw [if_pos hcd] at hl; cases hl; exact hv
        · rw [if_neg hcd] at hl
          exact ih h hl (by simp [hcd, hc])

theorem choose_contains : ∀ (s : List Char) (top : Bool) (t : PrefixSet), choose top t = some s →
    t.contains s = true
  | s, top, node h r k, hs => by
    simp only [choose] at hs
    split at hs
    · rename_i c hc
      cases hr : r <;> simp only [hr, Bool.false_eq_true, if_false, reduceCtorEq] at hc
      have hnot := freshChar_not_mem hc
      have hl : k.lookup c = none := by
        cases hl : k.lookup c with
        | none => rfl
        | some u =>
          exact absurd (List.mem_map.2 ⟨(c, u), mem_of_lookup hl, rfl⟩) hnot
      cases hs
      cases top <;> simp [contains, child, kids, rest, hl, hr, contains_const, const, here]
    · split at hs
      · cases hs; simp_all [contains, here]
      · obtain ⟨c, s', u, rfl, _, hl, hu⟩ := chooseKids_some hs
        simp only [contains, child, kids, hl, Option.getD_some]
        exact choose_contains s' false u hu

theorem choose_none : ∀ (s : List Char) (top : Bool) (t : PrefixSet), choose top t = none →
    t.contains s = false
  | [], top, node h r k, hs => by
    simp only [choose] at hs
    split at hs
    · cases hs
    · split at hs
      · cases hs
      · rename_i hh; simpa [contains, here] using hh
  | c :: s, top, node h r k, hs => by
    simp only [choose] at hs
    split at hs
    · cases hs
    · rename_i hf
      split at hs
      · cases hs
      · simp only [contains, child, kids, rest]
        cases hl : k.lookup c with
        | some u =>
          simp only [Option.getD_some]
          exact choose_none s false u (chooseKids_none hs c u hl (by simp))
        | none =>
          simp only [Option.getD_none, contains_const]
          cases hr : r with
          | false => rfl
          | true =>
            have hc : c ∉ k.map Prod.fst := by
              intro hm
              obtain ⟨⟨d, u⟩, hdu, rfl⟩ := List.mem_map.1 hm
              have := any_eq_lookup d k
              rw [hl] at this
              simp only [Option.isSome_none, List.any_eq_false] at this
              exact absurd (beq_self_eq_true d) (this (d, u) hdu)
            have := freshChar_isSome (if top then lettersFirst else digitsFirst) _ c hc
            simp only [hr, if_true] at hf
            rw [hf] at this
            cases this

mutual
/-- Equality of two descriptions, entry by entry. -/
def beq : PrefixSet → PrefixSet → Bool
  | node h r k, node h' r' k' => h == h' && r == r' && beqKids k k'
def beqKids : List (Char × PrefixSet) → List (Char × PrefixSet) → Bool
  | [], [] => true
  | (c, u) :: k, (c', u') :: k' => c == c' && beq u u' && beqKids k k'
  | _, _ => false
end

mutual
theorem eq_of_beq : ∀ a b : PrefixSet, beq a b = true → a = b
  | node h r k, node h' r' k', hb => by
    simp only [beq, Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := hb
    rw [eq_of_beqKids k k' hk]
theorem eq_of_beqKids : ∀ k k' : List (Char × PrefixSet), beqKids k k' = true → k = k'
  | [], [], _ => rfl
  | (c, u) :: k, (c', u') :: k', hb => by
    simp only [beqKids, Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨⟨rfl, hu⟩, hk⟩ := hb
    rw [eq_of_beq u u' hu, eq_of_beqKids k k' hk]
  | [], _ :: _, hb => by simp [beqKids] at hb
  | _ :: _, [], hb => by simp [beqKids] at hb
end

mutual
theorem beq_self : ∀ a : PrefixSet, beq a a = true
  | node h r k => by simp only [beq, beq_self_eq_true, Bool.and_true, Bool.true_and]; exact beqKids_self k
theorem beqKids_self : ∀ k : List (Char × PrefixSet), beqKids k k = true
  | [] => rfl
  | (c, u) :: k => by
    simp only [beqKids, beq_self_eq_true, Bool.true_and]; rw [beq_self u, beqKids_self k]; rfl
end

instance : DecidableEq PrefixSet := fun a b =>
  if h : beq a b = true then isTrue (eq_of_beq a b h)
  else isFalse fun e => h (e ▸ beq_self a)

def isUniv : PrefixSet → Bool
  | node true true [] => true
  | _ => false

theorem isUniv_sound (t : PrefixSet) (h : t.isUniv = true) (s : List Char) : t.mem s := by
  match t, h with
  | node true true [], _ => exact contains_const true s

instance : SymSet PrefixSet (List Char) where
  mem := mem
  contains := contains
  empty := const false
  univ := const true
  inter := map2 (· && ·)
  union := map2 (· || ·)
  compl := map (! ·)
  diff := map2 fun a b => a && !b
  isEmpty := isEmpty
  choose := choose true
  isUniv := isUniv
  eqb := beq
  contains_iff _ _ := Iff.rfl
  mem_empty s := by simp [mem, contains_const]
  mem_univ s := by simp [mem, contains_const]
  mem_inter _ _ s := by simp [mem, contains_map2]
  mem_union _ _ s := by simp [mem, contains_map2]
  mem_compl _ s := by simp [mem, contains_map]
  mem_diff _ _ s := by simp [mem, contains_map2]
  isEmpty_iff t := by
    unfold isEmpty
    constructor
    · intro h s hs
      have := choose_none s true t (Option.isNone_iff_eq_none.1 h)
      simp [mem, this] at hs
    · intro h
      cases hc : choose true t with
      | none => rfl
      | some s => exact absurd (choose_contains s true t hc) (h s)
  choose_mem t s h := choose_contains s true t h
  choose_none_iff t := by unfold isEmpty; cases choose true t <;> simp
  isUniv_sound := isUniv_sound
  eqb_sound a b h s := by rw [eq_of_beq a b h]

theorem mem_univ' (s : List Char) : (const true).mem s := contains_const true s

theorem mem_exact (n s : List Char) : (exact n).mem s ↔ s = n := by
  simp [mem, contains_exact]

theorem mem_ofPrefix (pre s : List Char) : (ofPrefix pre).mem s ↔ pre.isPrefixOf s = true := by
  simp [mem, contains_ofPrefix]

mutual
/-- Choose a witness string of length at most `bound` in `t`, if one exists. -/
def chooseBounded : Nat → Bool → PrefixSet → Option (List Char)
  | 0, _, node h _ _ => if h then some [] else none
  | b + 1, top, node h r k =>
    match if r then freshChar (if top then lettersFirst else digitsFirst) (k.map Prod.fst) else none with
    | some c => some [c]
    | none => if h then some [] else chooseKidsBounded b [] k

def chooseKidsBounded : Nat → List Char → List (Char × PrefixSet) → Option (List Char)
  | _, _, [] => none
  | b, seen, (c, u) :: k =>
    if c ∈ seen then chooseKidsBounded b seen k
    else match chooseBounded b false u with
    | some s => some (c :: s)
    | none => chooseKidsBounded b (c :: seen) k
end

theorem chooseKidsBounded_some {b : Nat} {seen : List Char} {k : List (Char × PrefixSet)} {x : List Char}
    (h : chooseKidsBounded b seen k = some x) :
    ∃ c s u, x = c :: s ∧ c ∉ seen ∧ k.lookup c = some u ∧ chooseBounded b false u = some s := by
  induction k generalizing seen with
  | nil => simp [chooseKidsBounded] at h
  | cons e k ih =>
    obtain ⟨d, u⟩ := e
    simp only [chooseKidsBounded] at h
    split at h
    · rename_i hd
      obtain ⟨c, s, v, hx, hc, hl, hv⟩ := ih h
      have hcd : c ≠ d := fun hcd => hc (by subst hcd; simpa using hd)
      exact ⟨c, s, v, hx, hc, by rw [lookup_cons, ite_eq_right hcd]; exact hl, hv⟩
    · rename_i hd
      split at h
      · rename_i s hs
        cases h
        exact ⟨d, s, u, rfl, by simpa using hd, by rw [lookup_cons, ite_eq_left rfl], hs⟩
      · obtain ⟨c, s, v, hx, hc, hl, hv⟩ := ih h
        have hcd : c ≠ d := fun hcd => hc (by simp [hcd])
        exact ⟨c, s, v, hx, fun hm => hc (List.mem_cons_of_mem _ hm),
          by rw [lookup_cons, ite_eq_right hcd]; exact hl, hv⟩

theorem chooseKidsBounded_none {b : Nat} {seen : List Char} {k : List (Char × PrefixSet)}
    (h : chooseKidsBounded b seen k = none) (c : Char) (u : PrefixSet) (hl : k.lookup c = some u)
    (hc : c ∉ seen) : chooseBounded b false u = none := by
  induction k generalizing seen with
  | nil => simp [List.lookup] at hl
  | cons e k ih =>
    obtain ⟨d, v⟩ := e
    simp only [chooseKidsBounded] at h
    rw [lookup_cons] at hl
    split at h
    · rename_i hd
      have hcd : c ≠ d := fun hcd => hc (by subst hcd; simpa using hd)
      rw [ite_eq_right hcd] at hl
      exact ih h hl hc
    · split at h
      · cases h
      · rename_i hv
        by_cases hcd : c = d
        · rw [ite_eq_left hcd] at hl; cases hl; exact hv
        · rw [ite_eq_right hcd] at hl
          exact ih h hl (by simp [hcd, hc])

theorem chooseBounded_spec : ∀ (b : Nat) (s : List Char) (top : Bool) (t : PrefixSet),
    chooseBounded b top t = some s → s.length ≤ b ∧ t.contains s = true
  | 0, s, _, node h _ _, hs => by
    simp only [chooseBounded] at hs
    split at hs
    · cases hs; exact ⟨Nat.le_refl 0, by simpa [contains, here]⟩
    · cases hs
  | b + 1, s, top, node h r k, hs => by
    simp only [chooseBounded] at hs
    split at hs
    · rename_i c hc
      cases hr : r <;> simp only [hr, Bool.false_eq_true, ite_false, reduceCtorEq] at hc
      have hnot := freshChar_not_mem hc
      have hl : k.lookup c = none := by
        cases hl : k.lookup c with
        | none => rfl
        | some u =>
          exact absurd (List.mem_map.2 ⟨(c, u), mem_of_lookup hl, rfl⟩) hnot
      cases hs
      exact ⟨Nat.succ_le_succ (Nat.zero_le _),
        by simp [contains, child, kids, rest, hl, const, here]⟩
    · split at hs
      · cases hs; exact ⟨Nat.zero_le _, by simp_all [contains, here]⟩
      · obtain ⟨c, s', u, rfl, _, hl, hu⟩ := chooseKidsBounded_some hs
        have ⟨hlen, hcon⟩ := chooseBounded_spec b s' false u hu
        refine ⟨Nat.succ_le_succ hlen, ?_⟩
        simp only [contains, child, kids, hl, Option.getD_some]
        exact hcon

theorem chooseBounded_none : ∀ (b : Nat) (s : List Char) (top : Bool) (t : PrefixSet),
    s.length ≤ b → chooseBounded b top t = none → t.contains s = false
  | 0, [], _, node h _ _, _, hs => by
    simp only [chooseBounded] at hs
    split at hs
    · cases hs
    · rename_i hh; simpa [contains, here] using hh
  | 0, _ :: _, _, _, hlen, _ => by simp at hlen
  | b + 1, [], _, node h r k, _, hs => by
    simp only [chooseBounded] at hs
    split at hs
    · cases hs
    · split at hs
      · cases hs
      · rename_i hh; simpa [contains, here] using hh
  | b + 1, c :: s, top, node h r k, hlen, hs => by
    simp only [chooseBounded] at hs
    split at hs
    · cases hs
    · rename_i hf
      split at hs
      · cases hs
      · simp only [contains, child, kids, rest]
        cases hl : k.lookup c with
        | some u =>
          simp only [Option.getD_some]
          exact chooseBounded_none b s false u (Nat.le_of_succ_le_succ hlen)
            (chooseKidsBounded_none hs c u hl (by simp))
        | none =>
          simp only [Option.getD_none, contains_const]
          cases hr : r with
          | false => rfl
          | true =>
            have hc : c ∉ k.map Prod.fst := by
              intro hm
              obtain ⟨⟨d, u⟩, hdu, rfl⟩ := List.mem_map.1 hm
              have := any_eq_lookup d k
              rw [hl] at this
              simp only [Option.isSome_none, List.any_eq_false] at this
              exact absurd (beq_self_eq_true d) (this (d, u) hdu)
            have := freshChar_isSome (if top then lettersFirst else digitsFirst) _ c hc
            simp only [hr, ite_true] at hf
            rw [hf] at this
            cases this

/-! ### Normal form and a direct test of a common string

  `map2` keeps every branch of both tries, even one that holds no string or all of them, so the
  tries of repeated set operations grow. `norm` drops the second entries of a character and the
  branches equal to the default (`const rest`); `meetsB` tells whether two tries may have a common
  string without building their intersection. -/

/-- The trie is `const r`: no entry, and `r` for the empty string and every other one. -/
def isConstOf (r : Bool) : PrefixSet → Bool
  | node h r' [] => h == r && r' == r
  | _ => false

theorem eq_const_of_isConstOf {r : Bool} : ∀ {t : PrefixSet}, t.isConstOf r = true → t = const r
  | node h r' [], ht => by
    simp only [isConstOf, Bool.and_eq_true, beq_iff_eq] at ht
    rw [ht.1, ht.2]; rfl
  | node _ _ (_ :: _), ht => by simp [isConstOf] at ht

mutual
/-- The same set, without the entries that change nothing (`contains_norm`). -/
def norm : PrefixSet → PrefixSet
  | node h r k => node h r (normKids r [] k)
/-- The first entry of each character not in `seen`, normalised, unless it is the default. -/
def normKids (r : Bool) (seen : List Char) : List (Char × PrefixSet) → List (Char × PrefixSet)
  | [] => []
  | (c, u) :: k =>
    if seen.contains c then normKids r seen k
    else if (norm u).isConstOf r then normKids r (c :: seen) k
    else (c, norm u) :: normKids r (c :: seen) k
end

theorem lookup_normKids (r : Bool) (c : Char) : ∀ (k : List (Char × PrefixSet)) (seen : List Char),
    (normKids r seen k).lookup c =
      if c ∈ seen then none
      else (k.lookup c).bind fun u => if (norm u).isConstOf r then none else some (norm u)
  | [], seen => by simp [normKids, List.lookup]
  | (d, u) :: k, seen => by
    have ih := lookup_normKids r c k seen
    have ih' := lookup_normKids r c k (d :: seen)
    rw [normKids, lookup_cons]
    by_cases hd : d ∈ seen
    · simp only [List.contains_iff_mem, hd, if_true, ih]
      by_cases hcd : c = d
      · subst hcd; simp [hd]
      · simp [hcd]
    · simp only [List.contains_iff_mem, hd, Bool.false_eq_true, if_false]
      by_cases hcd : c = d
      · subst hcd
        simp only [List.mem_cons, true_or, if_true] at ih'
        simp only [hd, if_false, ite_true, ↓reduceIte, Option.bind_some]
        split
        · exact ih'
        · simp [lookup_cons]
      · simp only [List.mem_cons, hcd, false_or] at ih'
        simp only [if_neg hcd]
        split
        · exact ih'
        · rw [lookup_cons, if_neg hcd, ih']

theorem child_norm (t : PrefixSet) (c : Char) :
    (norm t).child c = match (t.kids.lookup c) with
      | none => const t.rest
      | some u => if (norm u).isConstOf t.rest then const t.rest else norm u := by
  obtain ⟨h, r, k⟩ := t
  simp only [norm, child, kids, rest]
  rw [lookup_normKids]
  simp only [List.not_mem_nil, if_false]
  cases k.lookup c with
  | none => rfl
  | some u =>
    simp only [Option.bind_some]
    split <;> simp_all

theorem contains_norm : ∀ (s : List Char) (t : PrefixSet), (norm t).contains s = t.contains s
  | [], node h r k => rfl
  | c :: s, t => by
    simp only [contains]
    rw [child_norm]
    unfold child
    cases t.kids.lookup c with
    | none => rfl
    | some u =>
      simp only [Option.getD_some]
      split
      · next hc =>
        rw [← contains_norm s u, eq_const_of_isConstOf hc]
      · exact contains_norm s u

/-- Whether two tries may have a common string of length at most `n`: `false` only when they have
    none (`meetsB_sound`). -/
def meetsB : Nat → PrefixSet → PrefixSet → Bool
  | 0, a, b => a.here && b.here
  | n + 1, a, b =>
    (a.here && b.here) || (a.rest && b.rest) ||
      a.kids.any (fun e => meetsB n (a.child e.1) (b.child e.1)) ||
      b.kids.any (fun e => !(a.kids.any fun d => d.1 == e.1) && meetsB n (a.child e.1) (b.child e.1))

theorem child_of_not_key {t : PrefixSet} {c : Char} (h : (t.kids.any fun d => d.1 == c) = false) :
    t.child c = const t.rest := by
  unfold child
  rw [any_eq_lookup] at h
  cases hl : t.kids.lookup c with
  | none => rfl
  | some _ => simp [hl] at h

theorem exists_key {t : PrefixSet} {c : Char} (h : (t.kids.any fun d => d.1 == c) = true) :
    ∃ e ∈ t.kids, e.1 = c := by
  obtain ⟨e, he, hc⟩ := List.any_eq_true.1 h
  exact ⟨e, he, by simpa using hc⟩

theorem meetsB_sound : ∀ (s : List Char) (n : Nat) (a b : PrefixSet), s.length ≤ n →
    meetsB n a b = false → ¬ (a.contains s = true ∧ b.contains s = true)
  | [], 0, a, b, _, hm, ⟨ha, hb⟩ => by
    simp only [meetsB, contains] at hm ha hb; simp [ha, hb] at hm
  | [], _ + 1, a, b, _, hm, ⟨ha, hb⟩ => by
    simp only [meetsB, contains] at hm ha hb; simp [ha, hb] at hm
  | _ :: _, 0, _, _, hl, _, _ => by simp at hl
  | c :: s, n + 1, a, b, hl, hm, ⟨ha, hb⟩ => by
    simp only [meetsB, Bool.or_eq_false_iff] at hm
    obtain ⟨⟨⟨_, hr⟩, hka⟩, hkb⟩ := hm
    simp only [contains] at ha hb
    have hl' : s.length ≤ n := by simp at hl; omega
    by_cases hca : (a.kids.any fun d => d.1 == c) = true
    · obtain ⟨e, he, rfl⟩ := exists_key hca
      have := List.any_eq_false.1 hka e he
      exact meetsB_sound s n _ _ hl' (by simpa using this) ⟨ha, hb⟩
    · by_cases hcb : (b.kids.any fun d => d.1 == c) = true
      · obtain ⟨e, he, rfl⟩ := exists_key hcb
        have := List.any_eq_false.1 hkb e he
        simp only [Bool.not_eq_true] at hca
        simp only [hca, Bool.not_false, Bool.true_and] at this
        exact meetsB_sound s n _ _ hl' (by simpa using this) ⟨ha, hb⟩
      · simp only [Bool.not_eq_true] at hca hcb
        rw [child_of_not_key hca, contains_const] at ha
        rw [child_of_not_key hcb, contains_const] at hb
        simp [ha, hb] at hr

end PrefixSet

/-- A `PrefixSet` restricted to strings of length at most `maxLen` (e.g. Linux `IFNAMSIZ - 1 = 15`). -/
structure BoundedPrefixSet (maxLen : Nat) where
  raw : PrefixSet
  deriving DecidableEq, Repr

namespace BoundedPrefixSet

abbrev BoundedStr (maxLen : Nat) := { s : List Char // s.length ≤ maxLen }

def mem (b : BoundedPrefixSet n) (s : BoundedStr n) : Prop := b.raw.mem s.1
def contains (b : BoundedPrefixSet n) (s : BoundedStr n) : Bool := b.raw.contains s.1
def const (val : Bool) : BoundedPrefixSet n := ⟨PrefixSet.const val⟩
def exact (name : List Char) : BoundedPrefixSet n := ⟨PrefixSet.exact name⟩
def ofPrefix (pre : List Char) : BoundedPrefixSet n := ⟨PrefixSet.ofPrefix pre⟩
def beq (a b : BoundedPrefixSet n) : Bool := PrefixSet.beq a.raw b.raw

theorem eq_of_beq (a b : BoundedPrefixSet n) (h : beq a b = true) : a = b := by
  cases a; cases b; congr; exact PrefixSet.eq_of_beq _ _ h

def choose (b : BoundedPrefixSet n) : Option (BoundedStr n) :=
  match h : PrefixSet.chooseBounded n true b.raw with
  | none => none
  | some s => some ⟨s, (PrefixSet.chooseBounded_spec n s true b.raw h).1⟩

def isEmpty (b : BoundedPrefixSet n) : Bool := (choose b).isNone

instance : SymSet (BoundedPrefixSet n) (BoundedStr n) where
  mem := mem
  contains := contains
  empty := const false
  univ := const true
  inter a b := ⟨(PrefixSet.map2 (· && ·) a.raw b.raw).norm⟩
  union a b := ⟨(PrefixSet.map2 (· || ·) a.raw b.raw).norm⟩
  compl a := ⟨PrefixSet.map (! ·) a.raw⟩
  diff a b := ⟨(PrefixSet.map2 (fun x y => x && !y) a.raw b.raw).norm⟩
  isEmpty := isEmpty
  choose := choose
  isUniv a := a.raw.isUniv
  eqb := beq
  contains_iff _ _ := Iff.rfl
  mem_empty s := by simp [mem, const, PrefixSet.mem, PrefixSet.contains_const]
  mem_univ s := by simp [mem, const, PrefixSet.mem, PrefixSet.contains_const]
  mem_inter _ _ s := by simp [mem, PrefixSet.mem, PrefixSet.contains_norm, PrefixSet.contains_map2]
  mem_union _ _ s := by simp [mem, PrefixSet.mem, PrefixSet.contains_norm, PrefixSet.contains_map2]
  mem_compl _ s := by simp [mem, PrefixSet.mem, PrefixSet.contains_map]
  mem_diff _ _ s := by simp [mem, PrefixSet.mem, PrefixSet.contains_norm, PrefixSet.contains_map2]
  isEmpty_iff b := by
    unfold isEmpty choose
    split
    · next hc =>
      simp only [Option.isNone_none, true_iff]
      intro s hs
      have := PrefixSet.chooseBounded_none n s.1 true b.raw s.2 hc
      simp [mem, PrefixSet.mem, this] at hs
    · next s hc =>
      simp only [Option.isNone_some, Bool.false_eq_true, false_iff]
      intro hall
      exact hall ⟨s, (PrefixSet.chooseBounded_spec n s true b.raw hc).1⟩
        (PrefixSet.chooseBounded_spec n s true b.raw hc).2
  choose_mem b s h := by
    unfold choose at h
    split at h
    · cases h
    · next w hw =>
      cases h
      exact (PrefixSet.chooseBounded_spec n w true b.raw hw).2
  choose_none_iff b := by unfold isEmpty; cases choose b <;> simp
  isUniv_sound a h s := PrefixSet.isUniv_sound a.raw h s.1
  eqb_sound a b h s := by rw [eq_of_beq a b h]

theorem mem_univ' (s : BoundedStr n) : (const true : BoundedPrefixSet n).mem s :=
  PrefixSet.contains_const true s.1

theorem mem_exact (name : List Char) (s : BoundedStr n) : (exact name : BoundedPrefixSet n).mem s ↔ s.1 = name :=
  PrefixSet.mem_exact name s.1

theorem mem_ofPrefix (pre : List Char) (s : BoundedStr n) :
    (ofPrefix pre : BoundedPrefixSet n).mem s ↔ pre.isPrefixOf s.1 = true :=
  PrefixSet.mem_ofPrefix pre s.1

/-- Whether two sets may have a common name, without building their intersection. -/
def meets (a b : BoundedPrefixSet n) : Bool := PrefixSet.meetsB n a.raw b.raw

theorem meets_sound (a b : BoundedPrefixSet n) (h : meets a b = false) (s : BoundedStr n) :
    ¬ (a.mem s ∧ b.mem s) :=
  PrefixSet.meetsB_sound s.1 n a.raw b.raw s.2 h

end BoundedPrefixSet

/-! ## 10. Valuations of Boolean unknowns -/

/-- A literal: the unknown `l.1` has the value `l.2`. -/
abbrev Literal := Nat × Bool

/-- A set of valuations of the unknowns numbered by `Nat`, in disjunctive normal form: a valuation is
    in it when it gives their values to all the literals of one of the terms. -/
structure LitSet where
  terms : List (List Literal)
  deriving DecidableEq, Repr

namespace LitSet

/-- The valuation satisfies all the literals of the term. -/
def sat (t : List Literal) (v : Nat → Bool) : Bool := t.all fun l => v l.1 == l.2

def contains (s : LitSet) (v : Nat → Bool) : Bool := s.terms.any fun t => sat t v
def mem (s : LitSet) (v : Nat → Bool) : Prop := s.contains v = true

/-- No two literals of the term give two values to one unknown. -/
def consistent (t : List Literal) : Bool :=
  t.all fun l => t.all fun l' => l.1 != l'.1 || l.2 == l'.2

/-- The valuation that a term gives; the unknowns that it does not mention are false. -/
def witness (t : List Literal) (i : Nat) : Bool := (t.lookup i).getD false

def empty : LitSet := ⟨[]⟩
def univ : LitSet := ⟨[[]]⟩
/-- The valuations in which the unknown `i` is true. -/
def holds (i : Nat) : LitSet := ⟨[[(i, true)]]⟩
/-- The same set: `univ` when a term has no literal, so that terms do not pile up. -/
def tidy (s : LitSet) : LitSet := if s.terms.any (·.isEmpty) then univ else s
def interRaw (s t : LitSet) : LitSet :=
  ⟨s.terms.flatMap fun a => (t.terms.map (a ++ ·)).filter consistent⟩
def inter (s t : LitSet) : LitSet :=
  if s.terms.any (·.isEmpty) then t.tidy
  else if t.terms.any (·.isEmpty) then s.tidy
  else interRaw s t
def union (s t : LitSet) : LitSet := tidy ⟨s.terms ++ t.terms⟩
/-- The valuations that falsify one of the literals of the term. -/
def negTerm (t : List Literal) : LitSet := ⟨t.map fun l => [(l.1, !l.2)]⟩
def compl (s : LitSet) : LitSet := s.terms.foldr (fun a acc => inter (negTerm a) acc) univ
def diff (s t : LitSet) : LitSet := inter s (compl t)
def isEmpty (s : LitSet) : Bool := !s.terms.any consistent
def choose (s : LitSet) : Option (Nat → Bool) := (s.terms.find? consistent).map witness
def isUniv (s : LitSet) : Bool := s.terms.any (·.isEmpty)

theorem sat_iff (t : List Literal) (v : Nat → Bool) : sat t v = true ↔ ∀ l ∈ t, v l.1 = l.2 := by
  simp [sat]

theorem mem_iff (s : LitSet) (v : Nat → Bool) : s.mem v ↔ ∃ t ∈ s.terms, sat t v = true := by
  simp [mem, contains]

theorem not_sat_of_inconsistent {t : List Literal} (h : consistent t = false) (v : Nat → Bool) :
    sat t v = false := by
  simp only [consistent, List.all_eq_false, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    not_or, Classical.not_not, Bool.not_eq_true] at h
  obtain ⟨l, hl, l', hl', heq, hne⟩ := h
  rw [Bool.eq_false_iff]
  intro hs
  rw [sat_iff] at hs
  have h1 := hs l hl
  have h2 := hs l' hl'
  rw [heq] at h1
  exact hne (h1.symm.trans h2)

theorem lookup_agree : ∀ (t : List Literal), (∀ a ∈ t, ∀ b ∈ t, a.1 = b.1 → a.2 = b.2) →
    ∀ l ∈ t, t.lookup l.1 = some l.2
  | [], _, _, hl => by simp at hl
  | x :: t, hc, l, hl => by
    by_cases hx : l.1 = x.1
    · have : (l.1 == x.1) = true := by simpa using hx
      simp only [List.lookup, this]
      exact congrArg some (hc x List.mem_cons_self l hl hx.symm)
    · have : (l.1 == x.1) = false := by simpa using hx
      simp only [List.lookup, this]
      have hl' : l ∈ t := by
        rcases List.mem_cons.1 hl with h | h
        · exact absurd (congrArg Prod.fst h) hx
        · exact h
      exact lookup_agree t (fun a ha b hb => hc a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb)) l hl'

theorem sat_witness {t : List Literal} (h : consistent t = true) : sat t (witness t) = true := by
  rw [sat_iff]
  intro l hl
  have hc : ∀ a ∈ t, ∀ b ∈ t, a.1 = b.1 → a.2 = b.2 := by
    intro a ha b hb hab
    simp only [consistent, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    exact (h a ha b hb).resolve_left (fun hn => hn hab)
  simp [witness, lookup_agree t hc l hl]

theorem mem_empty (v : Nat → Bool) : ¬ empty.mem v := by simp [mem_iff, empty]
theorem mem_univ (v : Nat → Bool) : univ.mem v := by simp [mem_iff, univ, sat]
theorem mem_holds (i : Nat) (v : Nat → Bool) : (holds i).mem v ↔ v i = true := by
  simp [mem_iff, holds, sat]

theorem mem_of_any_isEmpty {s : LitSet} (h : (s.terms.any (·.isEmpty)) = true) (v : Nat → Bool) :
    s.mem v := by
  obtain ⟨t, ht, he⟩ := List.any_eq_true.1 h
  rw [List.isEmpty_iff] at he
  subst he
  exact (mem_iff s v).2 ⟨[], ht, rfl⟩

theorem mem_tidy (s : LitSet) (v : Nat → Bool) : (tidy s).mem v ↔ s.mem v := by
  unfold tidy
  split
  · next h => exact ⟨fun _ => mem_of_any_isEmpty h v, fun _ => mem_univ v⟩
  · exact Iff.rfl

theorem mem_interRaw (s t : LitSet) (v : Nat → Bool) : (s.interRaw t).mem v ↔ s.mem v ∧ t.mem v := by
  simp only [mem_iff, interRaw, List.mem_flatMap, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨u, ⟨a, ha, ⟨b, hb, hab⟩, _⟩, hs⟩
    subst hab
    simp only [sat, List.all_append, Bool.and_eq_true] at hs
    exact ⟨⟨a, ha, hs.1⟩, ⟨b, hb, hs.2⟩⟩
  · rintro ⟨⟨a, ha, hsa⟩, ⟨b, hb, hsb⟩⟩
    have hs : sat (a ++ b) v = true := by
      simp only [sat, List.all_append, Bool.and_eq_true] at hsa hsb ⊢; exact ⟨hsa, hsb⟩
    refine ⟨a ++ b, ⟨a, ha, ⟨b, hb, rfl⟩, ?_⟩, hs⟩
    cases hc : consistent (a ++ b) with
    | true => rfl
    | false => rw [not_sat_of_inconsistent hc v] at hs; cases hs

theorem mem_inter (s t : LitSet) (v : Nat → Bool) : (s.inter t).mem v ↔ s.mem v ∧ t.mem v := by
  unfold inter
  split
  · next h => rw [mem_tidy]; exact ⟨fun ht => ⟨mem_of_any_isEmpty h v, ht⟩, fun h' => h'.2⟩
  · split
    · next h => rw [mem_tidy]; exact ⟨fun hs => ⟨hs, mem_of_any_isEmpty h v⟩, fun h' => h'.1⟩
    · exact mem_interRaw s t v

theorem mem_union (s t : LitSet) (v : Nat → Bool) : (s.union t).mem v ↔ s.mem v ∨ t.mem v := by
  unfold union
  rw [mem_tidy]
  simp only [mem_iff, List.mem_append]
  constructor
  · rintro ⟨a, ha | ha, hs⟩
    · exact Or.inl ⟨a, ha, hs⟩
    · exact Or.inr ⟨a, ha, hs⟩
  · rintro (⟨a, ha, hs⟩ | ⟨a, ha, hs⟩)
    · exact ⟨a, Or.inl ha, hs⟩
    · exact ⟨a, Or.inr ha, hs⟩

theorem mem_negTerm (t : List Literal) (v : Nat → Bool) : (negTerm t).mem v ↔ sat t v = false := by
  simp only [mem_iff, negTerm, List.mem_map, sat, Bool.not_eq_true]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hs⟩
    rw [List.all_eq_false]
    simp only [List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hs
    exact ⟨l, hl, by cases h : v l.1 <;> simp_all⟩
  · intro h
    rw [List.all_eq_false] at h
    obtain ⟨l, hl, hne⟩ := h
    refine ⟨[(l.1, !l.2)], ⟨l, hl, rfl⟩, ?_⟩
    simp only [List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq]
    cases h : v l.1 <;> cases hb : l.2 <;> simp_all

theorem mem_compl (s : LitSet) (v : Nat → Bool) : s.compl.mem v ↔ ¬ s.mem v := by
  obtain ⟨terms⟩ := s
  unfold compl
  simp only [mem_iff]
  induction terms with
  | nil => simp [mem_univ]; exact ⟨[], by simp [univ], rfl⟩
  | cons a rest ih =>
    simp only [List.foldr_cons]
    rw [← mem_iff, mem_inter, mem_negTerm, mem_iff, ih]
    simp only [List.mem_cons, exists_eq_or_imp, not_or, Bool.not_eq_true]

theorem mem_diff (s t : LitSet) (v : Nat → Bool) : (s.diff t).mem v ↔ s.mem v ∧ ¬ t.mem v := by
  unfold diff; rw [mem_inter, mem_compl]

theorem isEmpty_iff (s : LitSet) : s.isEmpty = true ↔ ∀ v, ¬ s.mem v := by
  simp only [isEmpty, Bool.not_eq_true', List.any_eq_false, mem_iff, not_exists, not_and]
  constructor
  · intro h v t ht hs
    cases hc : consistent t with
    | true => exact h t ht hc
    | false => rw [not_sat_of_inconsistent hc v] at hs; cases hs
  · intro h t ht hc
    exact h (witness t) t ht (sat_witness hc)

theorem choose_mem (s : LitSet) (v : Nat → Bool) (h : s.choose = some v) : s.mem v := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [mem_iff]
  exact ⟨t, List.mem_of_find?_eq_some ht, sat_witness (List.find?_some ht)⟩

theorem choose_none_iff (s : LitSet) : s.choose = none ↔ s.isEmpty = true := by
  simp [choose, isEmpty, List.find?_eq_none]

theorem isUniv_sound (s : LitSet) (h : s.isUniv = true) (v : Nat → Bool) : s.mem v := by
  simp only [isUniv, List.any_eq_true, List.isEmpty_iff] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact (mem_iff s v).2 ⟨[], ht, rfl⟩

instance : SymSet LitSet (Nat → Bool) where
  mem := mem
  contains := contains
  empty := empty
  univ := univ
  inter := inter
  union := union
  compl := compl
  diff := diff
  isEmpty := isEmpty
  choose := choose
  contains_iff _ _ := Iff.rfl
  mem_empty := mem_empty
  mem_univ := mem_univ
  mem_inter := mem_inter
  mem_union := mem_union
  mem_compl := mem_compl
  mem_diff := mem_diff
  isEmpty_iff := isEmpty_iff
  choose_mem := choose_mem
  choose_none_iff := choose_none_iff
  isUniv := isUniv
  eqb s t := decide (s = t)
  isUniv_sound := isUniv_sound
  eqb_sound s t h v := by rw [of_decide_eq_true h]

end LitSet

/-! ## 11. Example: a record with four fields of different kinds -/

namespace SymSetExample

structure Flow where
  addr  : Fin 4294967296
  iface : String
  flags : Fin 64
  size  : Nat
  deriving DecidableEq, Repr

instance : RecordTuple Flow (Fin 4294967296 × String × Fin 64 × Nat) where
  toTuple f := (f.addr, f.iface, f.flags, f.size)
  ofTuple t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  toTuple_ofTuple _ := rfl

abbrev FlowSet : Type :=
  RecordSet (CubeSet (BoundedSet 4294967296)
    (CubeSet (FinCofin String) (CubeSet (EnumSet (Fin 64)) NatSet))) Flow

/-- The flows with each field in the given set. -/
def box (addr : BoundedSet 4294967296) (iface : FinCofin String) (flags : EnumSet (Fin 64))
    (size : NatSet) : FlowSet :=
  ⟨CubeSet.cube addr (CubeSet.cube iface (CubeSet.cube flags size))⟩

theorem mem_box (addr : BoundedSet 4294967296) (iface : FinCofin String)
    (flags : EnumSet (Fin 64)) (size : NatSet) (f : Flow) :
    SymSet.mem (box addr iface flags size) f ↔
      addr.mem f.addr ∧ iface.mem f.iface ∧ flags.mem f.flags ∧ size.mem f.size := by
  show (CubeSet.cube addr (CubeSet.cube iface (CubeSet.cube flags size))).mem
    (f.addr, f.iface, f.flags, f.size) ↔ _
  rw [CubeSet.mem_cube]
  refine and_congr Iff.rfl ((CubeSet.mem_cube _ _ _).trans (and_congr Iff.rfl ?_))
  exact CubeSet.mem_cube _ _ _

end SymSetExample

end DiffProve

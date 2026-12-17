/-
  DiffProve.RegexDFA
  ------------------
  Verified regular-language library over `List Char` implementing `DiffProve.SymSet`.

  Characters are grouped into equivalence classes by a sorted list of boundary characters
  (`CharPartition`), keeping DFAs compact for ASCII/HTTP paths while remaining exact over all
  of `Char`.

  Contents:
    1. `CharPartition`: equivalence classes of `Char` with representative extraction and refinement
    2. `DFA`: complete deterministic finite automata with boolean operations (`inter`, `union`,
       `compl`, `diff`), BFS shortest-witness extraction (`choose`), emptiness (`isEmpty`), and
       a proved `SymSet DFA (List Char)` instance
    3. Direct verified constructors for nginx path languages: `exactPath` and `prefixPath`
    4. Epsilon-free `NFA` algebra and certified powerset construction (`NFA.toDFA`)
    5. Verified compiler `ofRegex` from `DiffProve.Regex` to `DFA` with exact soundness against
       `Regex.test`
    6. `Machine.toDFA`: automata of deterministic machines with a decidable state type
    7. `PathExpr`: texts that contain a part of the request path, and the paths for which two of
       them are equal
    8. `UriExpr`: the same without the end of the path (`Cut`), with or without a final newline
    9. `Captures.captureShape`: the patterns whose captures are a part of the subject, and the
       proof for `Regex.search` (`Captures.captureShape_search`)
-/

import DiffProve.SymSet
import DiffProve.Regex

namespace DiffProve

/-! ## 1. Character Equivalence Classes (`CharPartition`) -/

namespace CharPartition

theorem char_eq_of_toNat_eq {a b : Char} (h : a.toNat = b.toNat) : a = b := by
  exact Char.ext (UInt32.toNat_inj.mp h)

/-- Strictly increasing list of characters whose code points are all strictly above `lo`. -/
def SortedFrom (lo : Nat) : List Char → Prop
  | [] => True
  | b :: bs => lo < b.toNat ∧ SortedFrom b.toNat bs

theorem SortedFrom.mono {a b : Nat} {bs : List Char} (h : SortedFrom b bs) (hab : a ≤ b) :
    SortedFrom a bs := by
  cases bs with
  | nil => trivial
  | cons c cs => exact ⟨Nat.lt_of_le_of_lt hab h.1, h.2⟩

theorem SortedFrom.gt_of_mem {lo : Nat} {c : Char} :
    ∀ {bs : List Char}, SortedFrom lo bs → c ∈ bs → lo < c.toNat
  | [], _, hc => by cases hc
  | b :: bs, h, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 (SortedFrom.gt_of_mem h.2 hc)

/-- Classify code point `n` against sorted boundaries `bs`: index of the interval containing `n`. -/
def classifyGo : List Char → Nat → Nat
  | [], _ => 0
  | b :: bs, n => if n < b.toNat then 0 else 1 + classifyGo bs n

theorem classifyGo_lt (bs : List Char) (n : Nat) : classifyGo bs n < bs.length + 1 := by
  induction bs with
  | nil => simp [classifyGo]
  | cons b bs ih =>
    unfold classifyGo
    split
    · omega
    · simp only [List.length_cons]; omega

/-- Canonical representative character for class `k` in partition `bs`. -/
def repGo : List Char → Nat → Char
  | _, 0 => Char.ofNat 0
  | [], _ + 1 => Char.ofNat 0
  | b :: _, 1 => b
  | _ :: bs, k + 2 => repGo bs (k + 1)

theorem repGo_mem {bs : List Char} {k : Nat} (hk : k < bs.length) :
    repGo bs (k + 1) ∈ bs := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero => simp [repGo]
    | succ j =>
      simp only [repGo, List.mem_cons]
      exact Or.inr (ih (by simp at hk; omega))

theorem classifyGo_repGo : ∀ (bs : List Char) (lo k : Nat),
    SortedFrom lo bs → k < bs.length + 1 →
    (k = 0 → lo = 0) →
    classifyGo bs (repGo bs k).toNat = k
  | [], _, k, _, hk, _ => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl
  | b :: bs, lo, 0, h, _, hlo => by
    have h0 : lo = 0 := hlo rfl
    subst h0
    have hb : 0 < b.toNat := h.1
    have hzero : (Char.ofNat 0).toNat = 0 := by decide
    simp [repGo, classifyGo, hzero, hb]
  | b :: bs, _, 1, h, _, _ => by
    unfold repGo classifyGo
    simp only [Nat.lt_irrefl, ↓reduceIte]
    cases bs with
    | nil => rfl
    | cons b2 bs2 =>
      have hb2 : b.toNat < b2.toNat := h.2.1
      simp [classifyGo, hb2]
  | b :: bs, _, k + 2, h, hk, _ => by
    have hk' : k + 1 < bs.length + 1 := by simp at hk; omega
    have hmem : repGo bs (k + 1) ∈ bs := repGo_mem (by omega)
    have hgt : b.toNat < (repGo bs (k + 1)).toNat := SortedFrom.gt_of_mem h.2 hmem
    unfold repGo classifyGo
    have hnot : ¬ (repGo bs (k + 1)).toNat < b.toNat := by omega
    simp only [hnot, ↓reduceIte]
    have ih := classifyGo_repGo bs b.toNat (k + 1) h.2 hk' (by intro h'; omega)
    omega

/-- Key property: `repGo bs (classifyGo bs n)` lies on the same side of every boundary in `bs` as `n`. -/
theorem boundary_side_repGo : ∀ (bs : List Char) (lo n : Nat),
    SortedFrom lo bs → lo = 0 →
    ∀ b ∈ bs, (n < b.toNat ↔ (repGo bs (classifyGo bs n)).toNat < b.toNat)
  | [], _, _, _, _, _, hb => by cases hb
  | b0 :: bs, lo, n, h, hlo, b, hb => by
    subst hlo
    unfold classifyGo
    by_cases hlt : n < b0.toNat
    · simp only [hlt, ↓reduceIte, repGo]
      have hzero : (Char.ofNat 0).toNat = 0 := by decide
      rw [hzero]
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact ⟨fun _ => h.1, fun _ => hlt⟩
      · have hgt : b0.toNat < b.toNat := SortedFrom.gt_of_mem h.2 hb'
        exact ⟨fun _ => by omega, fun _ => by omega⟩
    · simp only [hlt, ↓reduceIte]
      have hclass : classifyGo bs n < bs.length + 1 := classifyGo_lt bs n
      cases hc : classifyGo bs n with
      | zero =>
        simp only [repGo]
        have hn_lt : ∀ x ∈ bs, n < x.toNat := by
          cases bs with
          | nil => intro x hx; cases hx
          | cons b1 bs1 =>
            intro x hx
            unfold classifyGo at hc
            have hn1 : n < b1.toNat := by
              by_cases h1 : n < b1.toNat
              · exact h1
              · simp [h1] at hc
            rcases List.mem_cons.1 hx with rfl | hx'
            · exact hn1
            · have := SortedFrom.gt_of_mem h.2.2 hx'; omega
        rcases List.mem_cons.1 hb with rfl | hb'
        · exact ⟨fun h1 => absurd h1 hlt, fun h1 => absurd h1 (Nat.lt_irrefl _)⟩
        · have hgt : b0.toNat < b.toNat := SortedFrom.gt_of_mem h.2 hb'
          exact ⟨fun _ => hgt, fun _ => hn_lt b hb'⟩
      | succ k =>
        have hrep_eq : repGo (b0 :: bs) (1 + (k + 1)) = repGo bs (k + 1) := by
          rw [Nat.add_comm 1 (k + 1)]; rfl
        rw [hrep_eq]
        rcases List.mem_cons.1 hb with rfl | hb'
        · have hmem : repGo bs (k + 1) ∈ bs := repGo_mem (by omega)
          have hgt : b.toNat < (repGo bs (k + 1)).toNat := SortedFrom.gt_of_mem h.2 hmem
          exact ⟨fun h1 => absurd h1 hlt, fun h1 => by omega⟩
        · have ih := boundary_side_repGo bs 0 n (h.2.mono (Nat.zero_le _)) rfl b hb'
          rw [hc] at ih
          exact ih

/-- If two code points fall on the same side of every boundary in `bs`, they get the same class. -/
theorem classifyGo_eq_of_same_side : ∀ (bs : List Char) (n m : Nat),
    (∀ b ∈ bs, n < b.toNat ↔ m < b.toNat) → classifyGo bs n = classifyGo bs m
  | [], _, _, _ => rfl
  | b :: bs, n, m, h => by
    unfold classifyGo
    have hb := h b (List.mem_cons_self ..)
    have ih := classifyGo_eq_of_same_side bs n m (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hn : n < b.toNat
    · have hm : m < b.toNat := hb.1 hn
      simp [hn, hm]
    · have hm : ¬ m < b.toNat := fun h' => hn (hb.2 h')
      simp [hn, hm, ih]

/-- `mergeGo` with a bound on the number of steps, so that it is structurally recursive. -/
def mergeFuel : Nat → List Char → List Char → List Char
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, _ :: _, _ :: _ => []
  | fuel + 1, x :: xs, y :: ys =>
    if x.toNat < y.toNat then x :: mergeFuel fuel xs (y :: ys)
    else if y.toNat < x.toNat then y :: mergeFuel fuel (x :: xs) ys
    else x :: mergeFuel fuel xs ys

/-- Sorted deduplicating merge of two boundary lists. -/
def mergeGo (xs ys : List Char) : List Char := mergeFuel (xs.length + ys.length) xs ys

theorem mergeFuel_nil_left (n : Nat) (ys : List Char) : mergeFuel n [] ys = ys := by
  cases n <;> rfl

theorem mergeFuel_nil_right (n : Nat) (xs : List Char) : mergeFuel n xs [] = xs := by
  cases n <;> cases xs <;> rfl

theorem mergeFuel_eq : ∀ (n m : Nat) (xs ys : List Char),
    xs.length + ys.length ≤ n → xs.length + ys.length ≤ m → mergeFuel n xs ys = mergeFuel m xs ys
  | _, _, [], _, _, _ => by rw [mergeFuel_nil_left, mergeFuel_nil_left]
  | _, _, _ :: _, [], _, _ => by rw [mergeFuel_nil_right, mergeFuel_nil_right]
  | 0, _, _ :: _, _ :: _, h, _ => by simp at h
  | _ + 1, 0, _ :: _, _ :: _, _, h => by simp at h
  | n + 1, m + 1, x :: xs, y :: ys, hn, hm => by
    simp only [List.length_cons] at hn hm
    unfold mergeFuel
    rw [mergeFuel_eq n m xs (y :: ys) (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega),
      mergeFuel_eq n m (x :: xs) ys (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega),
      mergeFuel_eq n m xs ys (by omega) (by omega)]

theorem mergeGo_nil_left (ys : List Char) : mergeGo [] ys = ys := mergeFuel_nil_left _ ys

theorem mergeGo_nil_right (xs : List Char) : mergeGo xs [] = xs := mergeFuel_nil_right _ xs

theorem mergeGo_cons (x y : Char) (xs ys : List Char) :
    mergeGo (x :: xs) (y :: ys) =
      if x.toNat < y.toNat then x :: mergeGo xs (y :: ys)
      else if y.toNat < x.toNat then y :: mergeGo (x :: xs) ys
      else x :: mergeGo xs ys := by
  have hlen : (x :: xs).length + (y :: ys).length = (xs.length + ys.length + 1) + 1 := by
    simp only [List.length_cons]; omega
  have h1 := mergeFuel_eq (xs.length + ys.length + 1) (xs.length + (y :: ys).length) xs (y :: ys)
    (by simp only [List.length_cons]; omega) (Nat.le_refl _)
  have h2 := mergeFuel_eq (xs.length + ys.length + 1) ((x :: xs).length + ys.length) (x :: xs) ys
    (by simp only [List.length_cons]; omega) (Nat.le_refl _)
  have h3 := mergeFuel_eq (xs.length + ys.length + 1) (xs.length + ys.length) xs ys
    (by omega) (Nat.le_refl _)
  unfold mergeGo
  rw [hlen, ← h1, ← h2, ← h3]
  rfl

theorem sorted_mergeGo : ∀ (xs ys : List Char) (lo : Nat),
    SortedFrom lo xs → SortedFrom lo ys → SortedFrom lo (mergeGo xs ys)
  | [], ys, _, _, hy => by simpa [mergeGo_nil_left] using hy
  | x :: xs, [], _, hx, _ => by simpa [mergeGo_nil_right] using hx
  | x :: xs, y :: ys, lo, hx, hy => by
    rw [mergeGo_cons]
    by_cases hxy : x.toNat < y.toNat
    · simp only [hxy, ↓reduceIte]
      exact ⟨hx.1, sorted_mergeGo xs (y :: ys) x.toNat hx.2 ⟨hxy, hy.2⟩⟩
    · by_cases hyx : y.toNat < x.toNat
      · simp only [hxy, hyx, ↓reduceIte]
        exact ⟨hy.1, sorted_mergeGo (x :: xs) ys y.toNat ⟨hyx, hx.2⟩ hy.2⟩
      · simp only [hxy, hyx, ↓reduceIte]
        have heq : x.toNat = y.toNat := by omega
        exact ⟨hx.1, sorted_mergeGo xs ys x.toNat hx.2 (by rw [heq]; exact hy.2)⟩

theorem mem_mergeGo_left : ∀ (xs ys : List Char) (c : Char),
    c ∈ xs → c ∈ mergeGo xs ys
  | [], _, _, hc => by cases hc
  | x :: xs, [], _, hc => by simpa [mergeGo_nil_right] using hc
  | x :: xs, y :: ys, c, hc => by
    rw [mergeGo_cons]
    by_cases hxy : x.toNat < y.toNat
    · simp only [hxy, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.1 hc with rfl | hc'
      · exact Or.inl rfl
      · exact Or.inr (mem_mergeGo_left xs (y :: ys) c hc')
    · by_cases hyx : y.toNat < x.toNat
      · simp only [hxy, hyx, ↓reduceIte, List.mem_cons]
        exact Or.inr (mem_mergeGo_left (x :: xs) ys c hc)
      · simp only [hxy, hyx, ↓reduceIte, List.mem_cons]
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact Or.inl rfl
        · exact Or.inr (mem_mergeGo_left xs ys c hc')

theorem mem_mergeGo_right : ∀ (xs ys : List Char) (c : Char),
    c ∈ ys → c ∈ mergeGo xs ys
  | [], ys, _, hc => by simpa [mergeGo_nil_left] using hc
  | _ :: _, [], _, hc => by cases hc
  | x :: xs, y :: ys, c, hc => by
    rw [mergeGo_cons]
    by_cases hxy : x.toNat < y.toNat
    · simp only [hxy, ↓reduceIte, List.mem_cons]
      exact Or.inr (mem_mergeGo_right xs (y :: ys) c hc)
    · by_cases hyx : y.toNat < x.toNat
      · simp only [hxy, hyx, ↓reduceIte, List.mem_cons]
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact Or.inl rfl
        · exact Or.inr (mem_mergeGo_right (x :: xs) ys c hc')
      · simp only [hxy, hyx, ↓reduceIte, List.mem_cons]
        rcases List.mem_cons.1 hc with rfl | hc'
        · have heq : x = c := char_eq_of_toNat_eq (by omega)
          exact Or.inl heq.symm
        · exact Or.inr (mem_mergeGo_right xs ys c hc')

/-- Insert a positive `Char` into a sorted boundary list, deduplicating. -/
def insertChar (c : Char) : List Char → List Char
  | [] => [c]
  | b :: bs =>
    if c.toNat < b.toNat then c :: b :: bs
    else if b.toNat < c.toNat then b :: insertChar c bs
    else b :: bs

theorem sorted_insertChar (c : Char) : ∀ (bs : List Char) (lo : Nat),
    lo < c.toNat → SortedFrom lo bs → SortedFrom lo (insertChar c bs)
  | [], _, hlo, _ => ⟨hlo, trivial⟩
  | b :: bs, _, hlo, h => by
    unfold insertChar
    by_cases hcb : c.toNat < b.toNat
    · simp only [hcb, ↓reduceIte]; exact ⟨hlo, hcb, h.2⟩
    · by_cases hbc : b.toNat < c.toNat
      · simp only [hcb, hbc, ↓reduceIte]; exact ⟨h.1, sorted_insertChar c bs b.toNat hbc h.2⟩
      · simp only [hcb, hbc, ↓reduceIte]; exact h

theorem mem_insertChar (c x : Char) : ∀ (bs : List Char),
    x ∈ insertChar c bs ↔ x = c ∨ x ∈ bs
  | [] => by simp [insertChar]
  | b :: bs => by
    unfold insertChar
    by_cases hcb : c.toNat < b.toNat
    · simp [hcb]
    · by_cases hbc : b.toNat < c.toNat
      · simp only [hcb, hbc, ↓reduceIte, List.mem_cons, mem_insertChar c x bs]
        grind
      · have hce : c = b := char_eq_of_toNat_eq (by omega)
        subst hce
        simp [hcb]

/-- Smallest valid `Char` with code point `≥ n`, or `none` if `n ≥ 0x110000`. -/
def nextValidChar (n : Nat) : Option Char :=
  if n < 0xd800 then some (Char.ofNat n)
  else if n ≤ 0xdfff then some (Char.ofNat 0xe000)
  else if n < 0x110000 then some (Char.ofNat n)
  else none

theorem char_valid_toNat (c : Char) :
    c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := by
  exact c.valid

theorem toNat_ofNat_of_valid {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  simp [Char.ofNat, h, Char.ofNatAux, Char.toNat]

theorem nextValidChar_spec (n : Nat) (c : Char) :
    n ≤ c.toNat ↔ match nextValidChar n with
      | some b => b.toNat ≤ c.toNat
      | none => False := by
  have hc := char_valid_toNat c
  unfold nextValidChar
  by_cases h1 : n < 0xd800
  · simp only [h1, ↓reduceIte]
    rw [toNat_ofNat_of_valid (Or.inl h1)]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : n ≤ 0xdfff
    · simp only [h2, ↓reduceIte]
      have hv : (Char.ofNat 0xe000).toNat = 0xe000 := by decide
      rw [hv]
      omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : n < 0x110000
      · simp only [h3, ↓reduceIte]
        rw [toNat_ofNat_of_valid (Or.inr ⟨by omega, h3⟩)]
      · simp only [h3, ↓reduceIte]
        exact ⟨fun hle => by omega, False.elim⟩

end CharPartition

/-- A partition of all `Char` values into `bounds.length + 1` contiguous equivalence classes. -/
structure CharPartition where
  bounds : List Char
  valid : CharPartition.SortedFrom 0 bounds
  deriving DecidableEq, Repr

namespace CharPartition

/-- The trivial partition with 1 class containing all characters. -/
def trivial : CharPartition := ⟨[], True.intro⟩

def numClasses (p : CharPartition) : Nat := p.bounds.length + 1

def classify (p : CharPartition) (c : Char) : Nat := classifyGo p.bounds c.toNat

theorem classify_lt (p : CharPartition) (c : Char) : p.classify c < p.numClasses :=
  classifyGo_lt p.bounds c.toNat

def rep (p : CharPartition) (k : Nat) : Char := repGo p.bounds k

theorem classify_rep (p : CharPartition) (k : Nat) (hk : k < p.numClasses) :
    p.classify (p.rep k) = k :=
  classifyGo_repGo p.bounds 0 k p.valid hk (fun _ => rfl)

/-- Refinement (common coarsening) of two partitions. -/
def merge (p q : CharPartition) : CharPartition :=
  ⟨mergeGo p.bounds q.bounds, sorted_mergeGo p.bounds q.bounds 0 p.valid q.valid⟩

theorem mem_merge_left (p q : CharPartition) {c : Char} (h : c ∈ p.bounds) :
    c ∈ (p.merge q).bounds :=
  mem_mergeGo_left p.bounds q.bounds c h

theorem mem_merge_right (p q : CharPartition) {c : Char} (h : c ∈ q.bounds) :
    c ∈ (p.merge q).bounds :=
  mem_mergeGo_right p.bounds q.bounds c h

/-- If every boundary of `p` is in `q`, then `q`'s representative has the same `p`-class. -/
theorem classify_rep_of_subset (p q : CharPartition)
    (hsub : ∀ b ∈ p.bounds, b ∈ q.bounds) (c : Char) :
    p.classify (q.rep (q.classify c)) = p.classify c := by
  apply classifyGo_eq_of_same_side
  intro b hb
  exact (boundary_side_repGo q.bounds 0 c.toNat q.valid rfl b (hsub b hb)).symm

/-- The boundaries `bs`, numbered from `i`, whose number is accepted by `keep`. -/
def keepGo (keep : Nat → Bool) : Nat → List Char → List Char
  | _, [] => []
  | i, b :: bs => if keep i then b :: keepGo keep (i + 1) bs else keepGo keep (i + 1) bs

theorem sorted_keepGo (keep : Nat → Bool) : ∀ (bs : List Char) (i lo : Nat),
    SortedFrom lo bs → SortedFrom lo (keepGo keep i bs)
  | [], _, _, _ => True.intro
  | b :: bs, i, lo, h => by
    unfold keepGo
    split
    · exact ⟨h.1, sorted_keepGo keep bs (i + 1) b.toNat h.2⟩
    · exact (sorted_keepGo keep bs (i + 1) b.toNat h.2).mono (Nat.le_of_lt h.1)

theorem mem_of_mem_keepGo (keep : Nat → Bool) (c : Char) : ∀ (bs : List Char) (i : Nat),
    c ∈ keepGo keep i bs → c ∈ bs
  | [], _, h => h
  | b :: bs, i, h => by
    unfold keepGo at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_of_mem_keepGo keep c bs (i + 1) h)
    · exact List.mem_cons_of_mem _ (mem_of_mem_keepGo keep c bs (i + 1) h)

/-- The coarser partition with only the boundaries whose number is accepted by `keep`. The
    boundary number `i` separates the classes `i` and `i + 1`. -/
def coarsen (p : CharPartition) (keep : Nat → Bool) : CharPartition :=
  ⟨keepGo keep 0 p.bounds, sorted_keepGo keep p.bounds 0 0 p.valid⟩

theorem mem_of_mem_coarsen (p : CharPartition) (keep : Nat → Bool) {c : Char}
    (h : c ∈ (p.coarsen keep).bounds) : c ∈ p.bounds :=
  mem_of_mem_keepGo keep c p.bounds 0 h

/-- For each class of `p`, the class of its representative in `q`. -/
def classMap (p q : CharPartition) : Array Nat :=
  ((Char.ofNat 0 :: p.bounds).map q.classify).toArray

theorem getElem?_rep : ∀ (bs : List Char) (k : Nat), k < bs.length + 1 →
    (Char.ofNat 0 :: bs)[k]? = some (repGo bs k)
  | _, 0, _ => by simp [repGo]
  | [], _ + 1, h => by simp at h
  | _ :: _, 1, _ => rfl
  | b :: bs, k + 2, h => by
    have ih := getElem?_rep bs (k + 1) (by simp at h; omega)
    simpa [repGo] using ih

theorem classMap_getD (p q : CharPartition) (k : Nat) (hk : k < p.numClasses) :
    (p.classMap q).getD k 0 = q.classify (p.rep k) := by
  have h := getElem?_rep p.bounds k hk
  unfold classMap rep
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, h]
  rfl

/-- Build a partition from an arbitrary list of boundary characters (ignoring `\x00`). -/
def ofList (cs : List Char) : CharPartition :=
  cs.foldl (fun p c =>
    if h : 0 < c.toNat then ⟨insertChar c p.bounds, sorted_insertChar c p.bounds 0 h p.valid⟩
    else p) trivial

theorem mem_ofList_go (cs : List Char) (p : CharPartition) (c : Char) :
    c ∈ (cs.foldl (fun p x =>
      if h : 0 < x.toNat then ⟨insertChar x p.bounds, sorted_insertChar x p.bounds 0 h p.valid⟩
      else p) p).bounds ↔ c ∈ p.bounds ∨ (0 < c.toNat ∧ c ∈ cs) := by
  induction cs generalizing p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hx : 0 < x.toNat
    · simp only [hx, ↓reduceDIte, mem_insertChar, List.mem_cons]
      grind
    · simp only [hx, ↓reduceDIte, List.mem_cons]
      grind

theorem mem_ofList (cs : List Char) (c : Char) (hc : 0 < c.toNat) (hmem : c ∈ cs) :
    c ∈ (ofList cs).bounds := by
  unfold ofList
  rw [mem_ofList_go]
  exact Or.inr ⟨hc, hmem⟩

/-- Boundary characters needed to isolate a single code-point range `[lo, hi]`. -/
def rangeBounds (lo hi : Nat) : List Char :=
  (match nextValidChar lo with | some b => [b] | none => []) ++
  (match nextValidChar (hi + 1) with | some b => [b] | none => [])

/-- If `rangeBounds lo hi` are all in `p.bounds`, membership in `[lo, hi]` is class-invariant. -/
theorem range_invariant (p : CharPartition) (lo hi : Nat)
    (hsub : ∀ b ∈ rangeBounds lo hi, 0 < b.toNat → b ∈ p.bounds) (c : Char) :
    let r := p.rep (p.classify c)
    (lo ≤ r.toNat ∧ r.toNat ≤ hi) ↔ (lo ≤ c.toNat ∧ c.toNat ≤ hi) := by
  intro r
  have hle : ∀ n : Nat, (∀ b, nextValidChar n = some b → 0 < b.toNat → b ∈ p.bounds) →
      (n ≤ r.toNat ↔ n ≤ c.toNat) := by
    intro n hn
    rw [nextValidChar_spec n r, nextValidChar_spec n c]
    cases hnv : nextValidChar n with
    | none => exact Iff.rfl
    | some b =>
      by_cases hb0 : 0 < b.toNat
      · have hbm : b ∈ p.bounds := hn b hnv hb0
        have hs := boundary_side_repGo p.bounds 0 c.toNat p.valid rfl b hbm
        change c.toNat < b.toNat ↔ r.toNat < b.toNat at hs
        omega
      · have : b.toNat = 0 := by omega
        omega
  have hlo : lo ≤ r.toNat ↔ lo ≤ c.toNat := hle lo fun b hnv hb0 =>
    hsub b (by simp [rangeBounds, hnv]) hb0
  have hhi : hi + 1 ≤ r.toNat ↔ hi + 1 ≤ c.toNat := hle (hi + 1) fun b hnv hb0 =>
    hsub b (by simp [rangeBounds, hnv]) hb0
  omega

/-- Single-character isolation bounds. -/
def charBounds (c : Char) : List Char := rangeBounds c.toNat c.toNat

theorem char_invariant (p : CharPartition) (target c : Char)
    (hsub : ∀ b ∈ charBounds target, 0 < b.toNat → b ∈ p.bounds) :
    (p.rep (p.classify c) = target) ↔ (c = target) := by
  have h := range_invariant p target.toNat target.toNat hsub c
  simp only at h
  constructor
  · intro heq
    have h1 : target.toNat ≤ c.toNat ∧ c.toNat ≤ target.toNat :=
      h.1 (by rw [heq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
    exact char_eq_of_toNat_eq (by omega)
  · intro heq
    subst heq
    have h1 : c.toNat ≤ (p.rep (p.classify c)).toNat ∧
        (p.rep (p.classify c)).toNat ≤ c.toNat :=
      h.2 ⟨Nat.le_refl _, Nat.le_refl _⟩
    exact char_eq_of_toNat_eq (by omega)

end CharPartition

/-! ## 2. Complete DFA and `SymSet` Instance -/

/-- `a.getD i d`, read through the list of the array. The value is the same (`aget_eq`); the Lean
    kernel evaluates it about 14 times faster than `Array.getD`, which matters when the engine
    `kernel` evaluates the checker. The compiled program keeps `Array.getD` (`aget_csimp`). -/
def aget {α : Type} (a : Array α) (i : Nat) (d : α) : α := a.toList.getD i d

/-- What the compiler runs for `aget`. -/
def agetImpl {α : Type} (a : Array α) (i : Nat) (d : α) : α := a.getD i d

theorem aget_eq {α : Type} (a : Array α) (i : Nat) (d : α) : aget a i d = a.getD i d := by
  simp [aget, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

@[csimp] theorem aget_csimp : @aget = @agetImpl := by
  funext α a i d
  exact aget_eq a i d


/-- A complete deterministic finite automaton over a `CharPartition`. -/
structure DFA where
  partition : CharPartition
  numStates : Nat
  start : Nat
  accept : Array Bool
  trans : Array (Array Nat)
  start_lt : start < numStates
  accept_size : accept.size = numStates
  trans_size : trans.size = numStates
  trans_row_size : ∀ s (hs : s < numStates),
    (trans[s]'(by rw [trans_size]; exact hs)).size = partition.numClasses
  trans_lt : ∀ s (hs : s < numStates) k (hk : k < partition.numClasses),
    (trans[s]'(by rw [trans_size]; exact hs))[k]'(by rw [trans_row_size s hs]; exact hk) < numStates

namespace DFA

/-- One transition step on class `k`. -/
def stepClass (d : DFA) (s : Nat) (hs : s < d.numStates) (k : Nat) (hk : k < d.partition.numClasses) :
    { s' : Nat // s' < d.numStates } :=
  ⟨(d.trans[s]'(by rw [d.trans_size]; exact hs))[k]'(by rw [d.trans_row_size s hs]; exact hk),
   d.trans_lt s hs k hk⟩

/-- One transition step on character `c`. -/
def step (d : DFA) (s : Nat) (hs : s < d.numStates) (c : Char) :
    { s' : Nat // s' < d.numStates } :=
  d.stepClass s hs (d.partition.classify c) (d.partition.classify_lt c)

theorem stepClass_eq (d : DFA) {s1 s2 k1 k2 : Nat}
    (hs1 : s1 < d.numStates) (hs2 : s2 < d.numStates)
    (hk1 : k1 < d.partition.numClasses) (hk2 : k2 < d.partition.numClasses)
    (hs : s1 = s2) (hk : k1 = k2) :
    (d.stepClass s1 hs1 k1 hk1).1 = (d.stepClass s2 hs2 k2 hk2).1 := by
  subst hs; subst hk; rfl

/-- Run the DFA from state `s` on word `w`. -/
def runFrom (d : DFA) (s : Nat) (hs : s < d.numStates) : List Char → { s' : Nat // s' < d.numStates }
  | [] => ⟨s, hs⟩
  | c :: cs =>
    let next := d.step s hs c
    d.runFrom next.1 next.2 cs

theorem runFrom_eq (d : DFA) {s1 s2 : Nat} (h1 : s1 < d.numStates) (h2 : s2 < d.numStates)
    (heq : s1 = s2) (w : List Char) :
    (d.runFrom s1 h1 w).1 = (d.runFrom s2 h2 w).1 := by
  subst heq; rfl

theorem runFrom_append (d : DFA) (s : Nat) (hs : s < d.numStates) (u v : List Char) :
    d.runFrom s hs (u ++ v) =
      let mid := d.runFrom s hs u
      d.runFrom mid.1 mid.2 v := by
  induction u generalizing s hs with
  | nil => rfl
  | cons c cs ih => exact ih _ _

/-- Whether `d` accepts word `w`. -/
def accepts (d : DFA) (w : List Char) : Bool :=
  let fin := d.runFrom d.start d.start_lt w
  d.accept[fin.1]'(by rw [d.accept_size]; exact fin.2)

theorem accepts_eq_of_runFrom (d : DFA) (w : List Char) {s : Nat} (hs : s < d.numStates)
    (h : (d.runFrom d.start d.start_lt w).1 = s) :
    d.accepts w = d.accept[s]'(by rw [d.accept_size]; exact hs) := by
  unfold accepts
  have h1 : ∀ (fin : { s' : Nat // s' < d.numStates }), fin.1 = s →
      d.accept[fin.1]'(by rw [d.accept_size]; exact fin.2) =
      d.accept[s]'(by rw [d.accept_size]; exact hs) := by
    rintro ⟨v, hv⟩ rfl; rfl
  exact h1 _ h

/-- Convenience wrapper for `String`. -/
def acceptsString (d : DFA) (s : String) : Bool := d.accepts s.toList

/-- Language membership (`Prop`). -/
def mem (d : DFA) (w : List Char) : Prop := d.accepts w = true

/-- Executable membership check. -/
def contains (d : DFA) (w : List Char) : Bool := d.accepts w

theorem contains_iff (d : DFA) (w : List Char) : d.contains w = true ↔ d.mem w := Iff.rfl

/-! ### Boolean operations -/

/-- Constant DFA accepting either everything (`b = true`) or nothing (`b = false`). -/
def const (b : Bool) : DFA where
  partition := CharPartition.trivial
  numStates := 1
  start := 0
  accept := #[b]
  trans := #[#[0]]
  start_lt := by decide
  accept_size := rfl
  trans_size := rfl
  trans_row_size s hs := by
    have : s = 0 := by omega
    subst this; rfl
  trans_lt s hs k hk := by
    have hs0 : s = 0 := by omega
    have hk0 : k = 0 := by simp [CharPartition.numClasses, CharPartition.trivial] at hk; omega
    subst hs0; subst hk0; simp

def empty : DFA := const false
def univ : DFA := const true

theorem runFrom_const (b : Bool) (s : Nat) (hs : s < (const b).numStates) (w : List Char) :
    ((const b).runFrom s hs w).1 = 0 := by
  induction w generalizing s hs with
  | nil =>
    change s = 0
    have : s < 1 := hs
    omega
  | cons c cs ih => exact ih _ _

theorem accepts_const (b : Bool) (w : List Char) : (const b).accepts w = b := by
  rw [accepts_eq_of_runFrom (const b) w (const b).start_lt (runFrom_const b 0 _ w)]
  rfl

theorem mem_empty (w : List Char) : ¬ empty.mem w := by
  simp [mem, empty, accepts_const]

theorem mem_univ (w : List Char) : univ.mem w := by
  simp [mem, univ, accepts_const]

/-- Complement of a DFA (flips accepting states in place). -/
def compl (d : DFA) : DFA where
  partition := d.partition
  numStates := d.numStates
  start := d.start
  accept := d.accept.map (! ·)
  trans := d.trans
  start_lt := d.start_lt
  accept_size := by simp [d.accept_size]
  trans_size := d.trans_size
  trans_row_size := d.trans_row_size
  trans_lt := d.trans_lt

theorem runFrom_compl (d : DFA) (s : Nat) (hs : s < d.numStates) (w : List Char) :
    (d.compl.runFrom s hs w).1 = (d.runFrom s hs w).1 := by
  induction w generalizing s hs with
  | nil => rfl
  | cons c cs ih => exact ih _ _

theorem accepts_compl (d : DFA) (w : List Char) : d.compl.accepts w = !d.accepts w := by
  have h := runFrom_compl d d.start d.start_lt w
  rw [accepts_eq_of_runFrom d.compl w (d.runFrom d.start d.start_lt w).2 h]
  simp [compl, accepts]

theorem mem_compl (d : DFA) (w : List Char) : d.compl.mem w ↔ ¬ d.mem w := by
  simp [mem, accepts_compl]

/-- Product construction parameterized by any boolean connective `op`. -/
def product (op : Bool → Bool → Bool) (d1 d2 : DFA) : DFA :=
  let p := CharPartition.merge d1.partition d2.partition
  let n1 := d1.numStates
  let n2 := d2.numStates
  have hn1 : 0 < n1 := Nat.lt_of_le_of_lt (Nat.zero_le _) d1.start_lt
  have hn2 : 0 < n2 := Nat.lt_of_le_of_lt (Nat.zero_le _) d2.start_lt
  { partition := p
    numStates := n1 * n2
    start := d1.start * n2 + d2.start
    accept := Array.ofFn fun (s : Fin (n1 * n2)) =>
      let s1 := s.1 / n2
      let s2 := s.1 % n2
      have hs1 : s1 < n1 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq s.2 (Nat.mul_comm n1 n2))
      have hs2 : s2 < n2 := Nat.mod_lt _ hn2
      op (d1.accept[s1]'(by rw [d1.accept_size]; exact hs1))
         (d2.accept[s2]'(by rw [d2.accept_size]; exact hs2))
    trans := Array.ofFn fun (s : Fin (n1 * n2)) =>
      let s1 := s.1 / n2
      let s2 := s.1 % n2
      have hs1 : s1 < n1 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq s.2 (Nat.mul_comm n1 n2))
      have hs2 : s2 < n2 := Nat.mod_lt _ hn2
      Array.ofFn fun (k : Fin p.numClasses) =>
        let r := p.rep k.1
        let t1 := (d1.step s1 hs1 r).1
        let t2 := (d2.step s2 hs2 r).1
        t1 * n2 + t2
    start_lt := by
      have h1 : d1.start + 1 ≤ n1 := d1.start_lt
      have h2 : d2.start < n2 := d2.start_lt
      calc d1.start * n2 + d2.start
          < d1.start * n2 + n2 := Nat.add_lt_add_left h2 _
        _ = (d1.start + 1) * n2 := by rw [Nat.succ_mul]
        _ ≤ n1 * n2 := Nat.mul_le_mul_right n2 h1
    accept_size := by simp
    trans_size := by simp
    trans_row_size s hs := by simp
    trans_lt s hs k hk := by
      simp only [Array.getElem_ofFn]
      let s1 := s / n2
      let s2 := s % n2
      have hs1 : s1 < n1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hs)
      have hs2 : s2 < n2 := Nat.mod_lt _ hn2
      have ht1 : (d1.step s1 hs1 (p.rep k)).1 < n1 := (d1.step s1 hs1 (p.rep k)).2
      have ht2 : (d2.step s2 hs2 (p.rep k)).1 < n2 := (d2.step s2 hs2 (p.rep k)).2
      calc (d1.step s1 hs1 (p.rep k)).1 * n2 + (d2.step s2 hs2 (p.rep k)).1
          < (d1.step s1 hs1 (p.rep k)).1 * n2 + n2 := Nat.add_lt_add_left ht2 _
        _ = ((d1.step s1 hs1 (p.rep k)).1 + 1) * n2 := by rw [Nat.succ_mul]
        _ ≤ n1 * n2 := Nat.mul_le_mul_right n2 ht1 }

theorem pair_lt_mul {n1 n2 s1 s2 : Nat} (h1 : s1 < n1) (h2 : s2 < n2) :
    s1 * n2 + s2 < n1 * n2 := by
  calc s1 * n2 + s2
      < s1 * n2 + n2 := Nat.add_lt_add_left h2 _
    _ = (s1 + 1) * n2 := by rw [Nat.succ_mul]
    _ ≤ n1 * n2 := Nat.mul_le_mul_right n2 h1

theorem step_product (op : Bool → Bool → Bool) (d1 d2 : DFA)
    (s1 : Nat) (hs1 : s1 < d1.numStates) (s2 : Nat) (hs2 : s2 < d2.numStates)
    (hs : s1 * d2.numStates + s2 < (product op d1 d2).numStates) (c : Char) :
    ((product op d1 d2).step (s1 * d2.numStates + s2) hs c).1 =
      (d1.step s1 hs1 c).1 * d2.numStates + (d2.step s2 hs2 c).1 := by
  have hn2 : 0 < d2.numStates := Nat.lt_of_le_of_lt (Nat.zero_le _) d2.start_lt
  have hdiv : (s1 * d2.numStates + s2) / d2.numStates = s1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hn2, Nat.div_eq_of_lt hs2, Nat.add_zero]
  have hmod : (s1 * d2.numStates + s2) % d2.numStates = s2 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs2]
  simp only [step, stepClass, product, Array.getElem_ofFn]
  let p := CharPartition.merge d1.partition d2.partition
  have hcl1 : d1.partition.classify (p.rep (p.classify c)) = d1.partition.classify c :=
    CharPartition.classify_rep_of_subset d1.partition p (fun _ h => CharPartition.mem_merge_left _ _ h) c
  have hcl2 : d2.partition.classify (p.rep (p.classify c)) = d2.partition.classify c :=
    CharPartition.classify_rep_of_subset d2.partition p (fun _ h => CharPartition.mem_merge_right _ _ h) c
  have he1 : (d1.stepClass ((s1 * d2.numStates + s2) / d2.numStates)
      (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hs (Nat.mul_comm d1.numStates d2.numStates)))
      (d1.partition.classify (p.rep (p.classify c)))
      (d1.partition.classify_lt _)).1 =
      (d1.stepClass s1 hs1 (d1.partition.classify c) (d1.partition.classify_lt c)).1 :=
    d1.stepClass_eq _ _ _ _ hdiv hcl1
  have he2 : (d2.stepClass ((s1 * d2.numStates + s2) % d2.numStates)
      (Nat.mod_lt _ hn2)
      (d2.partition.classify (p.rep (p.classify c)))
      (d2.partition.classify_lt _)).1 =
      (d2.stepClass s2 hs2 (d2.partition.classify c) (d2.partition.classify_lt c)).1 :=
    d2.stepClass_eq _ _ _ _ hmod hcl2
  simp only [stepClass] at he1 he2
  exact congr (congrArg (fun a b => a * d2.numStates + b) he1) he2

theorem runFrom_product (op : Bool → Bool → Bool) (d1 d2 : DFA)
    (s1 : Nat) (hs1 : s1 < d1.numStates) (s2 : Nat) (hs2 : s2 < d2.numStates)
    (hs : s1 * d2.numStates + s2 < (product op d1 d2).numStates) (w : List Char) :
    ((product op d1 d2).runFrom (s1 * d2.numStates + s2) hs w).1 =
      (d1.runFrom s1 hs1 w).1 * d2.numStates + (d2.runFrom s2 hs2 w).1 := by
  induction w generalizing s1 hs1 s2 hs2 hs with
  | nil => rfl
  | cons c cs ih =>
    unfold runFrom
    have hstep := step_product op d1 d2 s1 hs1 s2 hs2 hs c
    have hlt : (d1.step s1 hs1 c).1 * d2.numStates + (d2.step s2 hs2 c).1 <
        (product op d1 d2).numStates :=
      pair_lt_mul (d1.step s1 hs1 c).2 (d2.step s2 hs2 c).2
    rw [runFrom_eq (product op d1 d2) _ hlt hstep cs]
    exact ih _ (d1.step s1 hs1 c).2 _ (d2.step s2 hs2 c).2 hlt

theorem accepts_product (op : Bool → Bool → Bool) (d1 d2 : DFA) (w : List Char) :
    (product op d1 d2).accepts w = op (d1.accepts w) (d2.accepts w) := by
  have hn2 : 0 < d2.numStates := Nat.lt_of_le_of_lt (Nat.zero_le _) d2.start_lt
  have hrun := runFrom_product op d1 d2 d1.start d1.start_lt d2.start d2.start_lt
    (product op d1 d2).start_lt w
  have hr1 := (d1.runFrom d1.start d1.start_lt w).2
  have hr2 := (d2.runFrom d2.start d2.start_lt w).2
  have hlt : (d1.runFrom d1.start d1.start_lt w).1 * d2.numStates +
      (d2.runFrom d2.start d2.start_lt w).1 < (product op d1 d2).numStates :=
    pair_lt_mul hr1 hr2
  rw [accepts_eq_of_runFrom (product op d1 d2) w hlt hrun]
  have hdiv : ((d1.runFrom d1.start d1.start_lt w).1 * d2.numStates +
      (d2.runFrom d2.start d2.start_lt w).1) / d2.numStates =
      (d1.runFrom d1.start d1.start_lt w).1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hn2, Nat.div_eq_of_lt hr2, Nat.add_zero]
  have hmod : ((d1.runFrom d1.start d1.start_lt w).1 * d2.numStates +
      (d2.runFrom d2.start d2.start_lt w).1) % d2.numStates =
      (d2.runFrom d2.start d2.start_lt w).1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2]
  simp only [product, Array.getElem_ofFn, hdiv, hmod, accepts]

private def allLtAux (i n : Nat) (p : Nat → Bool) : Bool :=
  if _h : i < n then
    if p i then allLtAux (i + 1) n p else false
  else
    true
termination_by n - i

private theorem allLtAux_eq_true_iff (i n : Nat) (p : Nat → Bool) :
    allLtAux i n p = true ↔ ∀ j, i ≤ j → j < n → p j = true := by
  unfold allLtAux
  split
  · next hlt =>
    cases hpi : p i with
    | false =>
      simp only [ite_false, Bool.false_eq_true, false_iff]
      intro h
      have := h i (Nat.le_refl _) hlt
      rw [hpi] at this
      exact Bool.false_ne_true this
    | true =>
      simp only [ite_true]
      rw [allLtAux_eq_true_iff (i + 1) n p]
      constructor
      · intro h j hij hjn
        by_cases heq : j = i
        · subst heq; exact hpi
        · exact h j (by omega) hjn
      · intro h j hj1 hjn
        exact h j (by omega) hjn
  · next hge =>
    simp only [true_iff]
    intro j hij hjn
    omega
termination_by n - i

/-- Check that `f` is a valid state homomorphism from `d'` into `d` sharing `d.partition`. -/
def checkSim (d d' : DFA) (f : Array Nat) (hp : d'.partition = d.partition) : Bool :=
  if hsz : f.size = d'.numStates then
    allLtAux 0 d'.numStates (fun i =>
      if hi : i < d'.numStates then
        let s := f[i]'(by rw [hsz]; exact hi)
        if hs : s < d.numStates then
          (d'.accept[i]'(by rw [d'.accept_size]; exact hi) ==
            d.accept[s]'(by rw [d.accept_size]; exact hs)) &&
          allLtAux 0 d.partition.numClasses (fun k =>
            if hk : k < d.partition.numClasses then
              let hk' : k < d'.partition.numClasses := by rw [hp]; exact hk
              let nxt' := (d'.trans[i]'(by rw [d'.trans_size]; exact hi))[k]'(by
                rw [d'.trans_row_size i hi]; exact hk')
              let hn' : nxt' < d'.numStates := d'.trans_lt i hi k hk'
              let nxt := (d.trans[s]'(by rw [d.trans_size]; exact hs))[k]'(by
                rw [d.trans_row_size s hs]; exact hk)
              f[nxt']'(by rw [hsz]; exact hn') == nxt
            else true)
        else false
      else true) &&
    (f[d'.start]'(by rw [hsz]; exact d'.start_lt) == d.start)
  else false

theorem accepts_eq_of_checkSim (d d' : DFA) (f : Array Nat) (hp : d'.partition = d.partition)
    (hsim : checkSim d d' f hp = true) (w : List Char) :
    d'.accepts w = d.accepts w := by
  cases d with
  | mk p1 n1 st1 acc1 tr1 hst1 hacc1 htr1 htrr1 htrl1 =>
  cases d' with
  | mk p2 n2 st2 acc2 tr2 hst2 hacc2 htr2 htrr2 htrl2 =>
  dsimp only at hp
  cases hp
  let d1 : DFA := ⟨p1, n1, st1, acc1, tr1, hst1, hacc1, htr1, htrr1, htrl1⟩
  let d2 : DFA := ⟨p1, n2, st2, acc2, tr2, hst2, hacc2, htr2, htrr2, htrl2⟩
  change d2.accepts w = d1.accepts w
  change checkSim d1 d2 f rfl = true at hsim
  unfold checkSim at hsim
  split at hsim
  · next hsz =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hsim
    rcases hsim with ⟨hall, hstart⟩
    rw [allLtAux_eq_true_iff] at hall
    have hinv : ∀ (w : List Char) (i : Nat) (hi : i < d2.numStates),
        ∃ (hs : (f[i]'(by rw [hsz]; exact hi)) < d1.numStates),
          f[(d2.runFrom i hi w).1]'(by rw [hsz]; exact (d2.runFrom i hi w).2) =
            (d1.runFrom (f[i]'(by rw [hsz]; exact hi)) hs w).1 := by
      intro w
      induction w with
      | nil =>
        intro i hi
        have hstep := hall i (Nat.zero_le _) hi
        simp only [hi, dite_true] at hstep
        split at hstep
        · next hs => exact ⟨hs, rfl⟩
        · simp at hstep
      | cons c cs ih =>
        intro i hi
        have hstep := hall i (Nat.zero_le _) hi
        simp only [hi, dite_true] at hstep
        split at hstep
        · next hs =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hstep
          rcases hstep with ⟨_, htrans⟩
          rw [allLtAux_eq_true_iff] at htrans
          let k := d1.partition.classify c
          have hk : k < d1.partition.numClasses := d1.partition.classify_lt c
          have htk := htrans k (Nat.zero_le _) hk
          simp only [hk, dite_true, beq_iff_eq] at htk
          have hstep_eq :
              f[(d2.step i hi c).1]'(by rw [hsz]; exact (d2.step i hi c).2) =
                (d1.step (f[i]'(by rw [hsz]; exact hi)) hs c).1 := htk
          obtain ⟨hs', hrun⟩ := ih (d2.step i hi c).1 (d2.step i hi c).2
          refine ⟨hs, ?_⟩
          simp only [runFrom]
          rw [hrun]
          have hsub : ∀ (a b : Nat) (ha : a < d1.numStates) (hb : b < d1.numStates), a = b →
              (d1.runFrom a ha cs).1 = (d1.runFrom b hb cs).1 := by
            intro a b ha hb hab; subst hab; rfl
          exact hsub _ _ hs' _ hstep_eq
        · simp at hstep
    obtain ⟨hs0, hrun0⟩ := hinv w d2.start d2.start_lt
    have hfinal := hall (d2.runFrom d2.start d2.start_lt w).1 (Nat.zero_le _)
      (d2.runFrom d2.start d2.start_lt w).2
    simp only [(d2.runFrom d2.start d2.start_lt w).2, dite_true] at hfinal
    split at hfinal
    · next hsf =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hfinal
      rw [accepts, hfinal.1, accepts]
      have hsub : ∀ (a b : Nat) (ha : a < d1.numStates) (hb : b < d1.numStates), a = b →
          (d1.runFrom a ha w).1 = (d1.runFrom b hb w).1 := by
        intro a b ha hb hab; subst hab; rfl
      have hfin_eq : f[(d2.runFrom d2.start d2.start_lt w).1]'(by
            rw [hsz]; exact (d2.runFrom d2.start d2.start_lt w).2) =
          (d1.runFrom d1.start d1.start_lt w).1 := by
        rw [hrun0]
        exact hsub _ _ hs0 d1.start_lt hstart
      simp only [hfin_eq]
    · simp at hfinal
  · simp at hsim

/-- Total BFS collecting reachable states of `d` starting from `d.start`. -/
private def pruneBFS (d : DFA) : Array Nat × Array Nat := Id.run do
  let n := d.numStates
  let mut newOfOld : Array Nat := Array.replicate n n
  let mut oldOfNew : Array Nat := #[d.start]
  newOfOld := newOfOld.set! d.start 0
  let mut head : Nat := 0
  for _ in [:n] do
    if head < oldOfNew.size then
      let s := oldOfNew[head]!
      head := head + 1
      if hs : s < d.numStates then
        let row := d.trans[s]'(by rw [d.trans_size]; exact hs)
        for k in [:d.partition.numClasses] do
          let nxt := row[k]!
          if nxt < n && newOfOld[nxt]! == n then
            let idx := oldOfNew.size
            newOfOld := newOfOld.set! nxt idx
            oldOfNew := oldOfNew.push nxt
  return (oldOfNew, newOfOld)

/-- Keep only states reachable from `d.start`, verified via `checkSim`. -/
def pruneReachable (d : DFA) : DFA :=
  let (oldOfNew, newOfOld) := pruneBFS d
  let m := oldOfNew.size
  if hm : 0 < m then
    let cand : DFA :=
      { partition := d.partition
        numStates := m
        start := 0
        accept := Array.ofFn fun (i : Fin m) =>
          let s := oldOfNew[i.1]
          if hs : s < d.numStates then d.accept[s]'(by rw [d.accept_size]; exact hs) else false
        trans := Array.ofFn fun (i : Fin m) =>
          Array.ofFn fun (k : Fin d.partition.numClasses) =>
            let s := oldOfNew[i.1]
            if hs : s < d.numStates then
              let nxt := (d.trans[s]'(by rw [d.trans_size]; exact hs))[k.1]'(by
                rw [d.trans_row_size s hs]; exact k.2)
              let j := newOfOld.getD nxt 0
              if j < m then j else 0
            else 0
        start_lt := hm
        accept_size := by simp
        trans_size := by simp
        trans_row_size s hs := by simp
        trans_lt s hs k hk := by
          simp only [Array.getElem_ofFn]
          split
          · split <;> omega
          · exact hm }
    if checkSim d cand oldOfNew rfl then cand else d
  else d

theorem accepts_pruneReachable (d : DFA) (w : List Char) :
    d.pruneReachable.accepts w = d.accepts w := by
  unfold pruneReachable
  dsimp only
  split
  · split
    · next hsim => exact accepts_eq_of_checkSim _ _ _ _ hsim w
    · rfl
  · rfl

/-- Collapse a DFA whose states are all non-accepting (or all accepting) to 1 state. -/
def collapseConst (d : DFA) : DFA :=
  if allLtAux 0 d.numStates (fun i =>
      if hi : i < d.numStates then !d.accept[i]'(by rw [d.accept_size]; exact hi) else true) then
    DFA.empty
  else if allLtAux 0 d.numStates (fun i =>
      if hi : i < d.numStates then d.accept[i]'(by rw [d.accept_size]; exact hi) else true) then
    DFA.univ
  else
    d

theorem accepts_collapseConst (d : DFA) (w : List Char) :
    d.collapseConst.accepts w = d.accepts w := by
  unfold collapseConst
  split
  · next hall =>
    rw [allLtAux_eq_true_iff] at hall
    have hrun := hall (d.runFrom d.start d.start_lt w).1 (Nat.zero_le _)
      (d.runFrom d.start d.start_lt w).2
    simp only [(d.runFrom d.start d.start_lt w).2, dite_true, Bool.not_eq_true'] at hrun
    rw [DFA.empty, accepts_const, accepts, hrun]
  · split
    · next hall =>
      rw [allLtAux_eq_true_iff] at hall
      have hrun := hall (d.runFrom d.start d.start_lt w).1 (Nat.zero_le _)
        (d.runFrom d.start d.start_lt w).2
      simp only [(d.runFrom d.start d.start_lt w).2, dite_true] at hrun
      rw [DFA.univ, accepts_const, accepts, hrun]
    · rfl

/-! ### Combination of two automata

`combine op d1 d2` builds the automaton of `op (w ∈ d1) (w ∈ d2)` from the reachable pairs of states
only. The search (`Search`) numbers the pairs, merges the states and the classes of characters that
it finds equivalent, and proposes a small automaton. Nothing is proved about the search:
`checkCombine` validates its result, in a time linear in the number of transitions of the pairs, and
`accepts_combine` relies on this check only. -/

/-- `p i` for every `i < n`. -/
@[specialize] def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allBelow n p

theorem allBelow_iff : ∀ (n : Nat) (p : Nat → Bool),
    allBelow n p = true ↔ ∀ i, i < n → p i = true
  | 0, p => by simp [allBelow]
  | n + 1, p => by
    unfold allBelow
    rw [Bool.and_eq_true, allBelow_iff n p]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h2 i hi
      · exact h1
    · exact fun h => ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The successor of state `s` for the class `k`, for any numbers. -/
def next (d : DFA) (s k : Nat) : Nat := aget (aget d.trans s #[]) k 0

/-- Whether state `s` is accepting, for any number. -/
def acc (d : DFA) (s : Nat) : Bool := aget d.accept s false

/-- Whether the word is accepted from state `s`. -/
def langAt (d : DFA) : Nat → List Char → Bool
  | s, [] => d.acc s
  | s, c :: cs => d.langAt (d.next s (d.partition.classify c)) cs

theorem next_eq_stepClass (d : DFA) (s : Nat) (hs : s < d.numStates) (k : Nat)
    (hk : k < d.partition.numClasses) : d.next s k = (d.stepClass s hs k hk).1 := by
  have h1 : s < d.trans.size := by rw [d.trans_size]; exact hs
  have h2 : k < (d.trans[s]'h1).size := by rw [d.trans_row_size s hs]; exact hk
  simp [next, aget_eq, stepClass, Array.getD, h1, h2]

theorem langAt_eq_runFrom (d : DFA) : ∀ (w : List Char) (s : Nat) (hs : s < d.numStates),
    d.langAt s w = d.accept[(d.runFrom s hs w).1]'(by
      rw [d.accept_size]; exact (d.runFrom s hs w).2)
  | [], s, hs => by
    have h : s < d.accept.size := by rw [d.accept_size]; exact hs
    simp [langAt, acc, aget_eq, runFrom, Array.getD, h]
  | c :: cs, s, hs => by
    unfold langAt
    rw [next_eq_stepClass d s hs _ (d.partition.classify_lt c)]
    exact langAt_eq_runFrom d cs _ _

theorem accepts_eq_langAt (d : DFA) (w : List Char) : d.accepts w = d.langAt d.start w :=
  (langAt_eq_runFrom d w d.start d.start_lt).symm

/-- Every transition of state `s` goes back to `s`. -/
def isTrap (d : DFA) (s : Nat) : Bool := allBelow d.partition.numClasses fun k => d.next s k == s

theorem langAt_trap (d : DFA) (s : Nat) (h : d.isTrap s = true) : ∀ w, d.langAt s w = d.acc s
  | [] => rfl
  | c :: cs => by
    unfold langAt
    rw [beq_iff_eq.1 ((allBelow_iff _ _).1 h _ (d.partition.classify_lt c))]
    exact langAt_trap d s h cs

/-- For each state, whether it is a trap whose answer decides the result of `op`. -/
def deciding (d : DFA) (op : Bool → Bool → Bool) : Array Bool :=
  (Array.range d.numStates).map fun s =>
    op (d.acc s) true == op (d.acc s) false && d.isTrap s

theorem deciding_spec (d : DFA) (op : Bool → Bool → Bool) (s : Nat)
    (h : (d.deciding op).getD s false = true) (w : List Char) (x y : Bool) :
    op (d.langAt s w) x = op (d.langAt s w) y := by
  unfold deciding at h
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map] at h
  by_cases hs : s < d.numStates
  · rw [Array.getElem?_range, ite_eq_left hs] at h
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at h
    rw [langAt_trap d s h.2]
    cases x <;> cases y <;> first | rfl | exact h.1 | exact h.1.symm
  · rw [Array.getElem?_range, ite_eq_right hs] at h
    simp at h

/-- A pair with the same result as `(a, b)`. When one state decides the result, the other one is
    replaced by `0`. -/
@[inline] def normPair (sinks1 sinks2 : Array Bool) (a b : Nat) : Nat × Nat :=
  if aget sinks1 a false then (a, 0) else if aget sinks2 b false then (0, b) else (a, b)

theorem normPair_spec (op : Bool → Bool → Bool) (d1 d2 : DFA) (a b : Nat) (w : List Char) :
    op (d1.langAt (normPair (d1.deciding op) (d2.deciding fun x y => op y x) a b).1 w)
        (d2.langAt (normPair (d1.deciding op) (d2.deciding fun x y => op y x) a b).2 w) =
      op (d1.langAt a w) (d2.langAt b w) := by
  unfold normPair
  split
  · next h => exact deciding_spec d1 op a (by rwa [aget_eq] at h) w _ _
  · split
    · next h => exact deciding_spec d2 (fun x y => op y x) b (by rwa [aget_eq] at h) w _ _
    · rfl

/-- What the search finds: the pairs of states, the number of the successor of each pair for each
    class of the merged partition, and the state of the result that stands for each pair. -/
structure Found where
  pairs : Array (Nat × Nat)
  trans : Array (Array Nat)
  block : Array Nat

/-- Certificate: `cand` simulates the reachable pairs of states of `d1` and `d2`. -/
def checkCombine (op : Bool → Bool → Bool) (d1 d2 cand : DFA) (p : CharPartition)
    (cls1 cls2 : Array Nat) (sinks1 sinks2 : Array Bool) (f : Found) : Bool :=
  let cls := p.classMap cand.partition
  (decide (f.pairs[0]? = some (normPair sinks1 sinks2 d1.start d2.start)) &&
    aget f.block 0 0 == cand.start) &&
  allBelow f.pairs.size fun i =>
    let s := aget f.pairs i (0, 0)
    let q := aget f.block i 0
    let row := aget f.trans i #[]
    let row1 := aget d1.trans s.1 #[]
    let row2 := aget d2.trans s.2 #[]
    let rowc := aget cand.trans q #[]
    (cand.acc q == op (d1.acc s.1) (d2.acc s.2)) &&
    allBelow p.numClasses fun k =>
      let j := aget row k 0
      let t := normPair sinks1 sinks2 (aget row1 (aget cls1 k 0) 0) (aget row2 (aget cls2 k 0) 0)
      let u := aget f.pairs j (0, 0)
      (decide (j < f.pairs.size) && (u.1 == t.1 && u.2 == t.2)) &&
        aget f.block j 0 == aget rowc (aget cls k 0) 0

theorem accepts_of_checkCombine (op : Bool → Bool → Bool) (d1 d2 cand : DFA) (f : Found)
    (hsub : ∀ b ∈ cand.partition.bounds, b ∈ (d1.partition.merge d2.partition).bounds)
    (h : checkCombine op d1 d2 cand (d1.partition.merge d2.partition)
      ((d1.partition.merge d2.partition).classMap d1.partition)
      ((d1.partition.merge d2.partition).classMap d2.partition)
      (d1.deciding op) (d2.deciding fun x y => op y x) f = true) (w : List Char) :
    cand.accepts w = op (d1.accepts w) (d2.accepts w) := by
  unfold checkCombine at h
  simp only [aget_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allBelow_iff] at h
  obtain ⟨⟨hstart, hblock⟩, hall⟩ := h
  have hinv : ∀ (w : List Char) (i : Nat), i < f.pairs.size →
      cand.langAt (f.block.getD i 0) w =
        op (d1.langAt (f.pairs.getD i (0, 0)).1 w) (d2.langAt (f.pairs.getD i (0, 0)).2 w) := by
    intro w
    induction w with
    | nil => exact fun i hi => (hall i hi).1
    | cons c cs ih =>
      intro i hi
      let p := d1.partition.merge d2.partition
      have hk : p.classify c < p.numClasses := p.classify_lt c
      obtain ⟨⟨hj, h1, h2⟩, hb⟩ := (hall i hi).2 (p.classify c) hk
      rw [CharPartition.classMap_getD p _ _ hk,
        CharPartition.classify_rep_of_subset cand.partition p hsub c] at hb
      rw [CharPartition.classMap_getD p _ _ hk, CharPartition.classMap_getD p _ _ hk,
        CharPartition.classify_rep_of_subset d1.partition p
          (fun _ h => CharPartition.mem_merge_left _ _ h) c,
        CharPartition.classify_rep_of_subset d2.partition p
          (fun _ h => CharPartition.mem_merge_right _ _ h) c] at h1 h2
      have ih' := ih _ hj
      rw [hb, h1, h2, normPair_spec op d1 d2 _ _ cs] at ih'
      simp only [langAt, next, aget_eq]
      exact ih'
  have h0 : 0 < f.pairs.size := by
    rcases Nat.eq_zero_or_pos f.pairs.size with h0 | h0
    · rw [Array.getElem?_eq_none (by omega)] at hstart; cases hstart
    · exact h0
  have hp0 : f.pairs.getD 0 (0, 0) =
      normPair (d1.deciding op) (d2.deciding fun x y => op y x) d1.start d2.start := by
    rw [Array.getD_eq_getD_getElem?, hstart]; rfl
  rw [accepts_eq_langAt, accepts_eq_langAt, accepts_eq_langAt, ← hblock, hinv w 0 h0, hp0]
  exact normPair_spec op d1 d2 _ _ w

namespace Search

/-- A hash table from numbers to numbers. The bucket of a key is its remainder. -/
abbrev Table := Array (List (Nat × Nat))

@[inline] def find (t : Table) (key : Nat) : Option Nat := (aget t (key % t.size) []).lookup key

@[inline] def insert (t : Table) (key value : Nat) : Table :=
  t.modify (key % t.size) fun l => (key, value) :: l

/-- The successors of a pair for the classes from `k`, `succ` being the successor for one class.
    New pairs are numbered. `last` is the previous successor and `lastIdx` its number. -/
@[specialize] def row (n2 : Nat) (succ : Nat → Nat × Nat) : Nat → Nat → Nat × Nat → Nat →
    Table → Array (Nat × Nat) → Array Nat → Table × Array (Nat × Nat) × Array Nat
  | 0, _, _, _, table, pairs, out => (table, pairs, out)
  | rem + 1, k, last, lastIdx, table, pairs, out =>
    let t := succ k
    if t.1 == last.1 && t.2 == last.2 then
      row n2 succ rem (k + 1) last lastIdx table pairs (out.push lastIdx)
    else
      let key := t.1 * n2 + t.2
      match find table key with
      | some j => row n2 succ rem (k + 1) t j table pairs (out.push j)
      | none =>
        let j := pairs.size
        row n2 succ rem (k + 1) t j (insert table key j) (pairs.push t) (out.push j)

/-- Breadth-first search of the pairs, from the pair number `i`. -/
def explore (d1 d2 : DFA) (nc : Nat) (cls1 cls2 : Array Nat) (sinks1 sinks2 : Array Bool) :
    Nat → Nat → Table → Array (Nat × Nat) → Array (Array Nat) →
    Array (Nat × Nat) × Array (Array Nat)
  | 0, _, _, pairs, trans => (pairs, trans)
  | fuel + 1, i, table, pairs, trans =>
    match pairs[i]? with
    | none => (pairs, trans)
    | some s =>
      let row1 := aget d1.trans s.1 #[]
      let row2 := aget d2.trans s.2 #[]
      let succ := fun k =>
        normPair sinks1 sinks2 (aget row1 (aget cls1 k 0) 0) (aget row2 (aget cls2 k 0) 0)
      let (table, pairs, out) := row d2.numStates succ nc 0 (d1.numStates, 0) 0 table pairs #[]
      explore d1 d2 nc cls1 cls2 sinks1 sinks2 fuel (i + 1) table pairs (trans.push out)

/-- The columns that differ from the previous one in some row. -/
def columns (rows : Array (Array Nat)) (nc : Nat) : Array Nat :=
  (Array.range nc).filter fun k =>
    k == 0 || rows.any fun r => aget r k 0 != aget r (k - 1) 0

/-- Numbers the distinct keys in the order of their first position. Returns the number of the key
    at each position, and the first position of each key. -/
def number (keys : Array Nat) : Array Nat × Array Nat :=
  let init : Table × Array Nat × Array Nat := (Array.replicate (keys.size + 1) [], #[], #[])
  let out := keys.foldl (fun (table, ids, firsts) key =>
    match find table key with
    | some j => (table, ids.push j, firsts)
    | none =>
      let j := firsts.size
      let i := ids.size
      (insert table key j, ids.push j, firsts.push i)) init
  out.2

/-- Partition refinement. The new block of a state is determined by a hash of its block and of the
    blocks of its successors; if two different keys had the same hash, the final check would fail.
    The constants keep the numbers below `2 ^ 63`. -/
def refine (rows : Array (Array Nat)) : Nat → Array Nat × Array Nat → Array Nat × Array Nat
  | 0, blocks => blocks
  | fuel + 1, blocks =>
    if blocks.2.size == rows.size then blocks
    else
      let keys := (Array.range rows.size).map fun i =>
        (aget rows i #[]).foldl (fun h j => (h * 2097143 + aget blocks.1 j 0 + 1) % 1099511627689)
          (aget blocks.1 i 0)
      let blocks' := number keys
      if blocks'.2.size == blocks.2.size then blocks else refine rows fuel blocks'

end Search

/-- The automaton with `m` states, the first one being the start. Transitions out of range go
    to the start. -/
def ofTable (p : CharPartition) (m : Nat) (hm : 0 < m) (accept : Nat → Bool)
    (trans : Nat → Nat → Nat) : DFA where
  partition := p
  numStates := m
  start := 0
  accept := Array.ofFn fun i : Fin m => accept i.1
  trans := Array.ofFn fun i : Fin m => Array.ofFn fun k : Fin p.numClasses =>
    if trans i.1 k.1 < m then trans i.1 k.1 else 0
  start_lt := hm
  accept_size := by simp
  trans_size := by simp
  trans_row_size s hs := by simp
  trans_lt s hs k hk := by
    simp only [Array.getElem_ofFn]
    split
    · assumption
    · exact hm

/-- The automaton of `op (w ∈ d1) (w ∈ d2)`. -/
def combine (op : Bool → Bool → Bool) (d1 d2 : DFA) : DFA :=
  let p := d1.partition.merge d2.partition
  let nc := p.numClasses
  let cls1 := p.classMap d1.partition
  let cls2 := p.classMap d2.partition
  let sinks1 := d1.deciding op
  let sinks2 := d2.deciding fun x y => op y x
  let n1 := d1.numStates
  let n2 := d2.numStates
  let first := normPair sinks1 sinks2 d1.start d2.start
  let table := Search.insert (Array.replicate (min (n1 * n2) (16 * (n1 + n2))) [])
    (first.1 * n2 + first.2) 0
  let found := Search.explore d1 d2 nc cls1 cls2 sinks1 sinks2 (n1 * n2) 0 table #[first] #[]
  let pairs := found.1
  let trans := found.2
  let cols := Search.columns trans nc
  let rows := trans.map fun r => cols.map fun k => aget r k 0
  let blocks := Search.refine rows pairs.size (Search.number (pairs.map fun s =>
    if op (d1.acc s.1) (d2.acc s.2) then 1 else 0))
  let small := blocks.2.map fun i => (aget rows i #[]).map fun j => aget blocks.1 j 0
  let cols' := Search.columns small cols.size
  let kept := cols'.foldl (fun marks k => marks.set! (aget cols k 0) true) (Array.replicate nc false)
  let q := p.coarsen fun i => aget kept (i + 1) false
  if hm : 0 < blocks.2.size then
    let cand := ofTable q blocks.2.size hm
      (fun i => let s := aget pairs (aget blocks.2 i 0) (0, 0); op (d1.acc s.1) (d2.acc s.2))
      (fun i k => aget (aget small i #[]) (aget cols' k 0) 0)
    if checkCombine op d1 d2 cand p cls1 cls2 sinks1 sinks2 ⟨pairs, trans, blocks.1⟩ then cand
    else collapseConst (pruneReachable (product op d1 d2))
  else collapseConst (pruneReachable (product op d1 d2))

theorem accepts_combine (op : Bool → Bool → Bool) (d1 d2 : DFA) (w : List Char) :
    (combine op d1 d2).accepts w = op (d1.accepts w) (d2.accepts w) := by
  unfold combine
  dsimp only
  split
  · split
    · next h =>
      exact accepts_of_checkCombine op d1 d2 _ _
        (fun _ hb => CharPartition.mem_of_mem_coarsen _ _ hb) h w
    · rw [accepts_collapseConst, accepts_pruneReachable, accepts_product]
  · rw [accepts_collapseConst, accepts_pruneReachable, accepts_product]

/-- The same language without the states that are unreachable or equivalent to another one, and
    without the boundaries that separate nothing. -/
def prune (d : DFA) : DFA := combine (fun a _ => a) d univ

theorem accepts_prune (d : DFA) (w : List Char) : d.prune.accepts w = d.accepts w :=
  accepts_combine _ d univ w

private theorem accepts_of_numStates_eq_one (d : DFA) (h1 : d.numStates = 1) (w : List Char) :
    d.accepts w = d.accept[0]'(by rw [d.accept_size, h1]; exact Nat.zero_lt_one) := by
  have hlt := (d.runFrom d.start d.start_lt w).2
  have h0 : (d.runFrom d.start d.start_lt w).1 = 0 := by omega
  simp [accepts, h0]

/-- An automaton with one state accepts every word or none. -/
theorem accepts_of_one (d : DFA) (h : d.numStates = 1) (w : List Char) : d.accepts w = d.accepts [] := by
  rw [accepts_of_numStates_eq_one d h w, accepts_of_numStates_eq_one d h []]

def inter (d1 d2 : DFA) : DFA :=
  if h1 : d1.numStates = 1 then
    if d1.accept[0]'(by rw [d1.accept_size, h1]; exact Nat.zero_lt_one) then d2 else DFA.empty
  else if h2 : d2.numStates = 1 then
    if d2.accept[0]'(by rw [d2.accept_size, h2]; exact Nat.zero_lt_one) then d1 else DFA.empty
  else
    combine (· && ·) d1 d2

def union (d1 d2 : DFA) : DFA :=
  if h1 : d1.numStates = 1 then
    if d1.accept[0]'(by rw [d1.accept_size, h1]; exact Nat.zero_lt_one) then DFA.univ else d2
  else if h2 : d2.numStates = 1 then
    if d2.accept[0]'(by rw [d2.accept_size, h2]; exact Nat.zero_lt_one) then DFA.univ else d1
  else
    combine (· || ·) d1 d2

def diff (d1 d2 : DFA) : DFA :=
  if h1 : d1.numStates = 1 then
    if d1.accept[0]'(by rw [d1.accept_size, h1]; exact Nat.zero_lt_one) then d2.compl else DFA.empty
  else if h2 : d2.numStates = 1 then
    if d2.accept[0]'(by rw [d2.accept_size, h2]; exact Nat.zero_lt_one) then DFA.empty else d1
  else
    combine (fun a b => a && !b) d1 d2

theorem accepts_inter (d1 d2 : DFA) (w : List Char) :
    (d1.inter d2).accepts w = (d1.accepts w && d2.accepts w) := by
  unfold inter
  split
  · next h1 =>
    rw [accepts_of_numStates_eq_one d1 h1 w]
    split <;> simp_all [DFA.empty, accepts_const]
  · split
    · next h2 =>
      rw [accepts_of_numStates_eq_one d2 h2 w]
      split <;> simp_all [DFA.empty, accepts_const]
    · rw [accepts_combine]

theorem accepts_union (d1 d2 : DFA) (w : List Char) :
    (d1.union d2).accepts w = (d1.accepts w || d2.accepts w) := by
  unfold union
  split
  · next h1 =>
    rw [accepts_of_numStates_eq_one d1 h1 w]
    split <;> simp_all [DFA.univ, accepts_const]
  · split
    · next h2 =>
      rw [accepts_of_numStates_eq_one d2 h2 w]
      split <;> simp_all [DFA.univ, accepts_const]
    · rw [accepts_combine]

theorem accepts_diff (d1 d2 : DFA) (w : List Char) :
    (d1.diff d2).accepts w = (d1.accepts w && !d2.accepts w) := by
  unfold diff
  split
  · next h1 =>
    rw [accepts_of_numStates_eq_one d1 h1 w]
    split <;> simp_all [DFA.empty, accepts_const, accepts_compl]
  · split
    · next h2 =>
      rw [accepts_of_numStates_eq_one d2 h2 w]
      split <;> simp_all [DFA.empty, accepts_const]
    · rw [accepts_combine]

theorem mem_inter (d1 d2 : DFA) (w : List Char) : (d1.inter d2).mem w ↔ d1.mem w ∧ d2.mem w := by
  simp [mem, accepts_inter]

theorem mem_union (d1 d2 : DFA) (w : List Char) : (d1.union d2).mem w ↔ d1.mem w ∨ d2.mem w := by
  simp [mem, accepts_union]

theorem mem_diff (d1 d2 : DFA) (w : List Char) : (d1.diff d2).mem w ↔ d1.mem w ∧ ¬ d2.mem w := by
  simp [mem, accepts_diff]

/-! ### Shortest-word extraction (`choose`) and Emptiness (`isEmpty`) via BFS -/

/-- Number of `false` entries in a boolean array (termination measure for BFS). -/
def falseCount (arr : Array Bool) : Nat :=
  arr.foldl (fun acc b => if b then acc else acc + 1) 0

theorem falseCount_eq_countP (arr : Array Bool) :
    falseCount arr = arr.toList.countP (! ·) := by
  unfold falseCount
  rw [← Array.foldl_toList]
  suffices ∀ (l : List Bool) (acc : Nat),
      l.foldl (fun a b => if b then a else a + 1) acc = acc + l.countP (! ·) by
    simpa using this arr.toList 0
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    cases x <;> simp [ih] <;> omega

theorem falseCount_le_size (arr : Array Bool) : falseCount arr ≤ arr.size := by
  rw [falseCount_eq_countP]
  simpa using List.countP_le_length (p := (! ·)) (l := arr.toList)

theorem falseCount_set_true (arr : Array Bool) (i : Nat) (hi : i < arr.size)
    (hfalse : arr[i] = false) :
    falseCount (arr.set i true) + 1 = falseCount arr := by
  rw [falseCount_eq_countP, falseCount_eq_countP, Array.toList_set]
  have hi' : i < arr.toList.length := by simpa using hi
  have hf' : arr.toList[i] = false := by simpa using hfalse
  suffices ∀ (l : List Bool) (j : Nat) (hj : j < l.length),
      l[j] = false → (l.set j true).countP (! ·) + 1 = l.countP (! ·) by
    exact this arr.toList i hi' hf'
  intro l
  induction l with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj hxj
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hxj
      subst hxj
      simp [List.set]
    | succ j' =>
      simp only [List.getElem_cons_succ] at hxj
      have := ih j' (by simp at hj; omega) hxj
      cases x <;> simp [List.set] <;> omega

theorem falseCount_eq_zero_iff (arr : Array Bool) :
    falseCount arr = 0 ↔ ∀ i (hi : i < arr.size), arr[i] = true := by
  rw [falseCount_eq_countP, List.countP_eq_zero]
  constructor
  · intro h i hi
    have hmem : arr[i] ∈ arr.toList := by
      rw [← Array.getElem_toList (h := hi)]
      exact List.getElem_mem _
    have := h arr[i] hmem
    cases hb : arr[i]
    · simp [hb] at this
    · rfl
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have := h i (by simpa using hi)
    simp [this]

/-- Expand a single frontier entry `(s, revW)` across classes `numClasses - rem .. numClasses - 1`. -/
def expandState (d : DFA) (s : Nat) (hs : s < d.numStates) (revW : List Char) :
    Nat → Array Bool → List (Nat × List Char) → Array Bool × List (Nat × List Char)
  | 0, vis, acc => (vis, acc)
  | rem + 1, vis, acc =>
    let k := d.partition.numClasses - (rem + 1)
    if hk : k < d.partition.numClasses then
      let next := d.stepClass s hs k hk
      let c := d.partition.rep k
      if hvis : next.1 < vis.size then
        if vis[next.1] then
          expandState d s hs revW rem vis acc
        else
          expandState d s hs revW rem (vis.set next.1 true) ((next.1, c :: revW) :: acc)
      else
        expandState d s hs revW rem vis acc
    else
      expandState d s hs revW rem vis acc

/-- Expand an entire BFS frontier layer. -/
def expandFrontier (d : DFA) :
    List (Nat × List Char) → Array Bool → List (Nat × List Char) →
    Array Bool × List (Nat × List Char)
  | [], vis, acc => (vis, acc)
  | (s, revW) :: rest, vis, acc =>
    if hs : s < d.numStates then
      let (vis', acc') := expandState d s hs revW d.partition.numClasses vis acc
      expandFrontier d rest vis' acc'
    else
      expandFrontier d rest vis acc

/-- Find the first accepting entry in a frontier. -/
def findAccept (d : DFA) : List (Nat × List Char) → Option (List Char)
  | [] => none
  | (s, revW) :: rest =>
    if hs : s < d.numStates then
      if d.accept[s]'(by rw [d.accept_size]; exact hs) then
        some revW.reverse
      else
        findAccept d rest
    else
      findAccept d rest

/-- Layered BFS for shortest accepting word. -/
def bfs (d : DFA) : Nat → Array Bool → List (Nat × List Char) → Option (List Char)
  | _, _, [] => none
  | 0, _, frontier => findAccept d frontier
  | fuel + 1, vis, frontier =>
    match findAccept d frontier with
    | some w => some w
    | none =>
      let (vis', nextFrontier) := expandFrontier d frontier vis []
      bfs d fuel vis' nextFrontier.reverse

/-- Returns a shortest word accepted by `d`, or `none` if `d` is empty. -/
def choose (d : DFA) : Option (List Char) :=
  let vis := (Array.replicate d.numStates false).set d.start true (by simp [d.start_lt])
  bfs d d.numStates vis [(d.start, [])]

/-- Convenience wrapper returning `Option String`. -/
def chooseString (d : DFA) : Option String := d.choose.map String.ofList

/-- Whether `d` accepts no words at all. -/
def isEmpty (d : DFA) : Bool := d.choose.isNone

/-! ### Proofs for `choose` and `isEmpty` -/

/-- Every entry `(s, revW)` in `frontier` is a valid state reached by `revW.reverse`. -/
def FrontierValid (d : DFA) (frontier : List (Nat × List Char)) : Prop :=
  ∀ p ∈ frontier, ∃ _hs : p.1 < d.numStates, (d.runFrom d.start d.start_lt p.2.reverse).1 = p.1

theorem findAccept_some (d : DFA) (frontier : List (Nat × List Char)) (w : List Char)
    (hv : FrontierValid d frontier) (h : findAccept d frontier = some w) :
    d.accepts w = true := by
  induction frontier with
  | nil => simp [findAccept] at h
  | cons p rest ih =>
    obtain ⟨s, revW⟩ := p
    unfold findAccept at h
    split at h
    · next hs =>
      split at h
      · next hacc =>
        cases h
        obtain ⟨_, hrun⟩ := hv (s, revW) (List.mem_cons_self ..)
        rw [accepts_eq_of_runFrom d revW.reverse hs hrun]
        exact hacc
      · exact ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)) h
    · exact ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)) h

theorem findAccept_none (d : DFA) (frontier : List (Nat × List Char))
    (h : findAccept d frontier = none) :
    ∀ p ∈ frontier, ∀ hs : p.1 < d.numStates,
      d.accept[p.1]'(by rw [d.accept_size]; exact hs) = false := by
  induction frontier with
  | nil => intro p hp; cases hp
  | cons p rest ih =>
    obtain ⟨s, revW⟩ := p
    unfold findAccept at h
    split at h
    · next hs =>
      split at h
      · cases h
      · next hacc =>
        intro q hq hqs
        rcases List.mem_cons.1 hq with rfl | hq'
        · simpa using hacc
        · exact ih h q hq' hqs
    · next hs =>
      intro q hq hqs
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact absurd hqs hs
      · exact ih h q hq' hqs

/-- Combined specification of `expandState`. -/
theorem expandState_spec (d : DFA) (s : Nat) (hs : s < d.numStates) (revW : List Char)
    (hrun : (d.runFrom d.start d.start_lt revW.reverse).1 = s) :
    ∀ (rem : Nat) (_hrem : rem ≤ d.partition.numClasses)
      (vis : Array Bool) (hsize : vis.size = d.numStates)
      (acc : List (Nat × List Char)) (_hacc : FrontierValid d acc),
      let res := expandState d s hs revW rem vis acc
      ∃ (hsz : res.1.size = d.numStates),
        FrontierValid d res.2 ∧
        (∀ i (hi : i < d.numStates), vis[i]'(by rw [hsize]; exact hi) = true →
          res.1[i]'(by rw [hsz]; exact hi) = true) ∧
        (∀ i (hi : i < d.numStates), res.1[i]'(by rw [hsz]; exact hi) = true →
          vis[i]'(by rw [hsize]; exact hi) = true ∨ ∃ p ∈ res.2, p.1 = i) ∧
        (∀ p ∈ acc, p ∈ res.2) ∧
        (∀ k (hk : k < d.partition.numClasses), d.partition.numClasses - rem ≤ k →
          res.1[(d.stepClass s hs k hk).1]'(by rw [hsz]; exact (d.stepClass s hs k hk).2) = true) ∧
        falseCount res.1 + (res.2.length - acc.length) = falseCount vis ∧
        acc.length ≤ res.2.length := by
  intro rem
  induction rem with
  | zero =>
    intro hrem vis hsize acc hacc
    refine ⟨hsize, hacc, fun _ _ h => h, fun _ _ h => Or.inl h, fun _ h => h, ?_, by simp [expandState], Nat.le_refl _⟩
    intro k hk hge; omega
  | succ rem ih =>
    intro hrem vis hsize acc hacc
    let k0 := d.partition.numClasses - (rem + 1)
    have hk0 : k0 < d.partition.numClasses := by omega
    let next := d.stepClass s hs k0 hk0
    have hvis : next.1 < vis.size := by rw [hsize]; exact next.2
    have hexp : expandState d s hs revW (rem + 1) vis acc =
        if vis[next.1]'hvis then
          expandState d s hs revW rem vis acc
        else
          expandState d s hs revW rem (vis.set next.1 true) ((next.1, d.partition.rep k0 :: revW) :: acc) := by
      conv => lhs; unfold expandState
      rw [dite_eq_left hk0, dite_eq_left hvis]
    dsimp only
    rw [hexp]
    by_cases hseen : vis[next.1]'hvis = true
    · rw [ite_eq_left hseen]
      obtain ⟨hsz, hfv, hmono, hexact, hacc_sub, hcov, hfc, hlen⟩ := ih (by omega) vis hsize acc hacc
      refine ⟨hsz, hfv, hmono, hexact, hacc_sub, ?_, hfc, hlen⟩
      intro k hk hge
      by_cases hkeq : k = k0
      · subst hkeq; exact hmono next.1 next.2 hseen
      · exact hcov k hk (by omega)
    · have hfalse : vis[next.1]'hvis = false := by
        cases hb : vis[next.1]'hvis <;> simp_all
      rw [ite_eq_right hseen]
      have hsz1 : (vis.set next.1 true hvis).size = d.numStates := by simp [hsize]
      have hrun1 : (d.runFrom d.start d.start_lt (d.partition.rep k0 :: revW).reverse).1 = next.1 := by
        rw [List.reverse_cons, runFrom_append]
        have hmid := runFrom_eq d (d.runFrom d.start d.start_lt revW.reverse).2 hs hrun [d.partition.rep k0]
        rw [hmid]
        change (d.step s hs (d.partition.rep k0)).1 = next.1
        unfold step
        exact d.stepClass_eq hs hs (d.partition.classify_lt _) hk0 rfl (d.partition.classify_rep k0 hk0)
      have hacc1 : FrontierValid d ((next.1, d.partition.rep k0 :: revW) :: acc) := by
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact ⟨next.2, hrun1⟩
        · exact hacc p hp'
      obtain ⟨hsz, hfv, hmono, hexact, hacc_sub, hcov, hfc, hlen⟩ :=
        ih (by omega) (vis.set next.1 true hvis) hsz1 ((next.1, d.partition.rep k0 :: revW) :: acc) hacc1
      have hfc1 : falseCount (vis.set next.1 true hvis) + 1 = falseCount vis :=
        falseCount_set_true vis next.1 hvis hfalse
      refine ⟨hsz, hfv, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi hvi
        apply hmono i hi
        by_cases hieq : next.1 = i
        · subst hieq; simp
        · simpa [Array.getElem_set, hieq] using hvi
      · intro i hi hri
        rcases hexact i hi hri with hv1 | hex
        · by_cases hieq : next.1 = i
          · subst hieq
            exact Or.inr ⟨(next.1, d.partition.rep k0 :: revW), hacc_sub _ (List.mem_cons_self ..), rfl⟩
          · exact Or.inl (by simpa [Array.getElem_set, hieq] using hv1)
        · exact Or.inr hex
      · intro p hp
        exact hacc_sub p (List.mem_cons_of_mem _ hp)
      · intro k hk hge
        by_cases hkeq : k = k0
        · subst hkeq
          exact hmono next.1 next.2 (by simp)
        · exact hcov k hk (by omega)
      · simp only [List.length_cons] at hfc hlen
        omega
      · simp only [List.length_cons] at hlen; omega

/-- Combined specification of `expandFrontier`. -/
theorem expandFrontier_spec (d : DFA) :
    ∀ (frontier : List (Nat × List Char)) (_hf : FrontierValid d frontier)
      (vis : Array Bool) (hsize : vis.size = d.numStates)
      (acc : List (Nat × List Char)) (_hacc : FrontierValid d acc),
      let res := expandFrontier d frontier vis acc
      ∃ (hsz : res.1.size = d.numStates),
        FrontierValid d res.2 ∧
        (∀ i (hi : i < d.numStates), vis[i]'(by rw [hsize]; exact hi) = true →
          res.1[i]'(by rw [hsz]; exact hi) = true) ∧
        (∀ i (hi : i < d.numStates), res.1[i]'(by rw [hsz]; exact hi) = true →
          vis[i]'(by rw [hsize]; exact hi) = true ∨ ∃ p ∈ res.2, p.1 = i) ∧
        (∀ p ∈ acc, p ∈ res.2) ∧
        (∀ p ∈ frontier, ∀ (hs : p.1 < d.numStates) k (hk : k < d.partition.numClasses),
          res.1[(d.stepClass p.1 hs k hk).1]'(by rw [hsz]; exact (d.stepClass p.1 hs k hk).2) = true) ∧
        falseCount res.1 + (res.2.length - acc.length) = falseCount vis ∧
        acc.length ≤ res.2.length := by
  intro frontier
  induction frontier with
  | nil =>
    intro _ vis hsize acc hacc
    exact ⟨hsize, hacc, fun _ _ h => h, fun _ _ h => Or.inl h, fun _ h => h,
      fun _ hp => False.elim (by cases hp), by simp [expandFrontier], Nat.le_refl _⟩
  | cons p rest ih =>
    intro hf vis hsize acc hacc
    obtain ⟨s, revW⟩ := p
    obtain ⟨hs, hrun⟩ := hf (s, revW) (List.mem_cons_self ..)
    unfold expandFrontier
    simp only [hs, ↓reduceDIte]
    obtain ⟨hsz1, hfv1, hmono1, hexact1, hacc_sub1, hcov1, hfc1, hlen1⟩ :=
      expandState_spec d s hs revW hrun d.partition.numClasses (Nat.le_refl _) vis hsize acc hacc
    obtain ⟨hsz2, hfv2, hmono2, hexact2, hacc_sub2, hcov2, hfc2, hlen2⟩ :=
      ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))
        (expandState d s hs revW d.partition.numClasses vis acc).1 hsz1
        (expandState d s hs revW d.partition.numClasses vis acc).2 hfv1
    refine ⟨hsz2, hfv2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi hvi
      exact hmono2 i hi (hmono1 i hi hvi)
    · intro i hi hri
      rcases hexact2 i hi hri with hv1 | hex2
      · rcases hexact1 i hi hv1 with hv0 | ⟨q, hq1, hqi⟩
        · exact Or.inl hv0
        · exact Or.inr ⟨q, hacc_sub2 q hq1, hqi⟩
      · exact Or.inr hex2
    · intro q hq
      exact hacc_sub2 q (hacc_sub1 q hq)
    · intro q hq hqs k hk
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact hmono2 _ (d.stepClass s hs k hk).2 (hcov1 k hk (by omega))
      · exact hcov2 q hq' hqs k hk
    · omega
    · omega

/-- Invariant maintained across BFS layers. -/
structure BfsInv (d : DFA) (vis : Array Bool) (frontier : List (Nat × List Char)) : Prop where
  hsize : vis.size = d.numStates
  hstart : vis[d.start]'(by rw [hsize]; exact d.start_lt) = true
  hvalid : FrontierValid d frontier
  hclosed : ∀ s (hs : s < d.numStates),
    vis[s]'(by rw [hsize]; exact hs) = true →
    (∀ p ∈ frontier, p.1 ≠ s) →
    ∀ k (hk : k < d.partition.numClasses),
      vis[(d.stepClass s hs k hk).1]'(by rw [hsize]; exact (d.stepClass s hs k hk).2) = true
  hnoacc : ∀ s (hs : s < d.numStates),
    vis[s]'(by rw [hsize]; exact hs) = true →
    (∀ p ∈ frontier, p.1 ≠ s) →
    d.accept[s]'(by rw [d.accept_size]; exact hs) = false

theorem reachable_visited_of_closed (d : DFA) (vis : Array Bool) (hsize : vis.size = d.numStates)
    (hclosed : ∀ s (hs : s < d.numStates),
      vis[s]'(by rw [hsize]; exact hs) = true →
      ∀ k (hk : k < d.partition.numClasses),
        vis[(d.stepClass s hs k hk).1]'(by rw [hsize]; exact (d.stepClass s hs k hk).2) = true) :
    ∀ (w : List Char) (s : Nat) (hs : s < d.numStates),
      vis[s]'(by rw [hsize]; exact hs) = true →
      vis[(d.runFrom s hs w).1]'(by rw [hsize]; exact (d.runFrom s hs w).2) = true := by
  intro w
  induction w with
  | nil => intro s hs h; exact h
  | cons c cs ih =>
    intro s hs h
    unfold runFrom
    apply ih
    exact hclosed s hs h (d.partition.classify c) (d.partition.classify_lt c)

theorem bfs_sound (d : DFA) :
    ∀ (fuel : Nat) (vis : Array Bool) (frontier : List (Nat × List Char)) (w : List Char),
      BfsInv d vis frontier →
      bfs d fuel vis frontier = some w →
      d.accepts w = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis frontier w hinv h
    cases frontier with
    | nil => simp [bfs] at h
    | cons p rest =>
      simp only [bfs] at h
      exact findAccept_some d (p :: rest) w hinv.hvalid h
  | succ fuel ih =>
    intro vis frontier w hinv h
    cases frontier with
    | nil => simp [bfs] at h
    | cons p rest =>
      simp only [bfs] at h
      cases hfa : findAccept d (p :: rest) with
      | some w' =>
        rw [hfa] at h; cases h
        exact findAccept_some d (p :: rest) w hinv.hvalid hfa
      | none =>
        rw [hfa] at h
        obtain ⟨hsz', hfv', hmono, hexact, _, hcov, _, _⟩ :=
          expandFrontier_spec d (p :: rest) hinv.hvalid vis hinv.hsize [] (fun _ h => by cases h)
        have hnoacc_all : ∀ s (hs : s < d.numStates),
            vis[s]'(by rw [hinv.hsize]; exact hs) = true →
            d.accept[s]'(by rw [d.accept_size]; exact hs) = false := by
          intro s hs hvs
          by_cases hmem : ∃ q ∈ p :: rest, q.1 = s
          · obtain ⟨q, hq, rfl⟩ := hmem
            exact findAccept_none d (p :: rest) hfa q hq hs
          · exact hinv.hnoacc s hs hvs (fun q hq heq => hmem ⟨q, hq, heq⟩)
        have hinv' : BfsInv d (expandFrontier d (p :: rest) vis []).1
            (expandFrontier d (p :: rest) vis []).2.reverse :=
          { hsize := hsz'
            hstart := hmono d.start d.start_lt hinv.hstart
            hvalid := fun q hq => hfv' q (List.mem_reverse.1 hq)
            hclosed := by
              intro s hs hvs hnot k hk
              rcases hexact s hs hvs with hvs0 | ⟨q, hq, rfl⟩
              · by_cases hmem : ∃ q ∈ p :: rest, q.1 = s
                · obtain ⟨q, hq, rfl⟩ := hmem
                  exact hcov q hq hs k hk
                · exact hmono _ (d.stepClass s hs k hk).2
                    (hinv.hclosed s hs hvs0 (fun q hq heq => hmem ⟨q, hq, heq⟩) k hk)
              · exact absurd rfl (hnot q (List.mem_reverse.2 hq))
            hnoacc := by
              intro s hs hvs hnot
              rcases hexact s hs hvs with hvs0 | ⟨q, hq, rfl⟩
              · exact hnoacc_all s hs hvs0
              · exact absurd rfl (hnot q (List.mem_reverse.2 hq)) }
        exact ih _ _ w hinv' h

theorem bfs_complete (d : DFA) :
    ∀ (fuel : Nat) (vis : Array Bool) (frontier : List (Nat × List Char)),
      BfsInv d vis frontier →
      falseCount vis ≤ fuel →
      bfs d fuel vis frontier = none →
      ∀ w : List Char, d.accepts w = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis frontier hinv hfc h w
    cases frontier with
    | nil =>
      have hvis_w := reachable_visited_of_closed d vis hinv.hsize
        (fun s hs hvs => hinv.hclosed s hs hvs (fun _ hp => by cases hp))
        w d.start d.start_lt hinv.hstart
      exact hinv.hnoacc _ (d.runFrom d.start d.start_lt w).2 hvis_w (fun _ hp => by cases hp)
    | cons p rest =>
      simp only [bfs] at h
      have hfc0 : falseCount vis = 0 := by omega
      have hall_vis : ∀ s (hs : s < d.numStates), vis[s]'(by rw [hinv.hsize]; exact hs) = true := by
        intro s hs
        exact (falseCount_eq_zero_iff vis).1 hfc0 s (by rw [hinv.hsize]; exact hs)
      let fin := d.runFrom d.start d.start_lt w
      by_cases hmem : ∃ q ∈ p :: rest, q.1 = fin.1
      · obtain ⟨q, hq, hqe⟩ := hmem
        have := findAccept_none d (p :: rest) h q hq (by rw [hqe]; exact fin.2)
        unfold accepts
        simpa [fin, hqe] using this
      · exact hinv.hnoacc fin.1 fin.2 (hall_vis fin.1 fin.2) (fun q hq heq => hmem ⟨q, hq, heq⟩)
  | succ fuel ih =>
    intro vis frontier hinv hfc h w
    cases frontier with
    | nil =>
      have hvis_w := reachable_visited_of_closed d vis hinv.hsize
        (fun s hs hvs => hinv.hclosed s hs hvs (fun _ hp => by cases hp))
        w d.start d.start_lt hinv.hstart
      exact hinv.hnoacc _ (d.runFrom d.start d.start_lt w).2 hvis_w (fun _ hp => by cases hp)
    | cons p rest =>
      simp only [bfs] at h
      cases hfa : findAccept d (p :: rest) with
      | some w' => rw [hfa] at h; cases h
      | none =>
        rw [hfa] at h
        obtain ⟨hsz', hfv', hmono, hexact, _, hcov, hfc', _⟩ :=
          expandFrontier_spec d (p :: rest) hinv.hvalid vis hinv.hsize [] (fun _ h => by cases h)
        have hnoacc_all : ∀ s (hs : s < d.numStates),
            vis[s]'(by rw [hinv.hsize]; exact hs) = true →
            d.accept[s]'(by rw [d.accept_size]; exact hs) = false := by
          intro s hs hvs
          by_cases hmem : ∃ q ∈ p :: rest, q.1 = s
          · obtain ⟨q, hq, rfl⟩ := hmem
            exact findAccept_none d (p :: rest) hfa q hq hs
          · exact hinv.hnoacc s hs hvs (fun q hq heq => hmem ⟨q, hq, heq⟩)
        have hinv' : BfsInv d (expandFrontier d (p :: rest) vis []).1
            (expandFrontier d (p :: rest) vis []).2.reverse :=
          { hsize := hsz'
            hstart := hmono d.start d.start_lt hinv.hstart
            hvalid := fun q hq => hfv' q (List.mem_reverse.1 hq)
            hclosed := by
              intro s hs hvs hnot k hk
              rcases hexact s hs hvs with hvs0 | ⟨q, hq, rfl⟩
              · by_cases hmem : ∃ q ∈ p :: rest, q.1 = s
                · obtain ⟨q, hq, rfl⟩ := hmem
                  exact hcov q hq hs k hk
                · exact hmono _ (d.stepClass s hs k hk).2
                    (hinv.hclosed s hs hvs0 (fun q hq heq => hmem ⟨q, hq, heq⟩) k hk)
              · exact absurd rfl (hnot q (List.mem_reverse.2 hq))
            hnoacc := by
              intro s hs hvs hnot
              rcases hexact s hs hvs with hvs0 | ⟨q, hq, rfl⟩
              · exact hnoacc_all s hs hvs0
              · exact absurd rfl (hnot q (List.mem_reverse.2 hq)) }
        cases hres2 : (expandFrontier d (p :: rest) vis []).2 with
        | nil =>
          have hvis_w := reachable_visited_of_closed d _ hinv'.hsize
            (fun s hs hvs => hinv'.hclosed s hs hvs (fun _ hp => by simp [hres2] at hp))
            w d.start d.start_lt hinv'.hstart
          exact hinv'.hnoacc _ (d.runFrom d.start d.start_lt w).2 hvis_w
            (fun _ hp => by simp [hres2] at hp)
        | cons q qs =>
          have hfc_next : falseCount (expandFrontier d (p :: rest) vis []).1 ≤ fuel := by
            rw [hres2] at hfc'
            simp only [List.length_cons, List.length_nil, Nat.sub_zero] at hfc'
            omega
          exact ih _ _ hinv' hfc_next h w

theorem init_bfsInv (d : DFA) :
    BfsInv d ((Array.replicate d.numStates false).set d.start true (by simp [d.start_lt]))
      [(d.start, [])] where
  hsize := by simp
  hstart := by simp
  hvalid := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨d.start_lt, rfl⟩
  hclosed := by
    intro s hs hvs hnot
    have hne : d.start ≠ s := hnot (d.start, []) (List.mem_singleton.2 rfl)
    simp [Array.getElem_set, hne] at hvs
  hnoacc := by
    intro s hs hvs hnot
    have hne : d.start ≠ s := hnot (d.start, []) (List.mem_singleton.2 rfl)
    simp [Array.getElem_set, hne] at hvs

theorem choose_mem (d : DFA) (w : List Char) (h : d.choose = some w) : d.mem w :=
  bfs_sound d d.numStates _ [(d.start, [])] w (init_bfsInv d) h

theorem choose_none_iff (d : DFA) : d.choose = none ↔ d.isEmpty = true := by
  unfold isEmpty
  cases d.choose <;> simp

theorem isEmpty_iff (d : DFA) : d.isEmpty = true ↔ ∀ w : List Char, ¬ d.mem w := by
  rw [← choose_none_iff]
  constructor
  · intro h w hmem
    have hfc : falseCount ((Array.replicate d.numStates false).set d.start true (by simp [d.start_lt])) ≤
        d.numStates := by
      have := falseCount_le_size ((Array.replicate d.numStates false).set d.start true (by simp [d.start_lt]))
      simpa using this
    have hf := bfs_complete d d.numStates _ [(d.start, [])] (init_bfsInv d) hfc h w
    exact absurd hmem (by simp [mem, hf])
  · intro h
    cases hc : d.choose with
    | none => rfl
    | some w => exact absurd (choose_mem d w hc) (h w)

instance : SymSet DFA (List Char) where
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

/-! ## 3. Verified Path Constructors (`exactPath`, `prefixPath`) -/

/-- Collect character-isolating boundaries for a list of characters. -/
def stringBounds (cs : List Char) : List Char :=
  cs.flatMap CharPartition.charBounds

theorem mem_stringBounds (cs : List Char) (c : Char) (hc : c ∈ cs) (b : Char)
    (hb : b ∈ CharPartition.charBounds c) : b ∈ stringBounds cs := by
  unfold stringBounds
  exact List.mem_flatMap.2 ⟨c, hc, hb⟩

/-- Direct DFA for an exact string (matching `w = s.toList`). -/
def exactPath (s : String) : DFA :=
  let cs := s.toList
  let n := cs.length
  let p := CharPartition.ofList (stringBounds cs)
  let dead := n + 1
  { partition := p
    numStates := n + 2
    start := 0
    accept := Array.ofFn fun (i : Fin (n + 2)) => decide (i.1 = n)
    trans := Array.ofFn fun (i : Fin (n + 2)) =>
      Array.ofFn fun (k : Fin p.numClasses) =>
        if h : i.1 < n then
          if p.rep k.1 = cs[i.1]'h then i.1 + 1 else dead
        else
          dead
    start_lt := by omega
    accept_size := by simp
    trans_size := by simp
    trans_row_size i hi := by simp
    trans_lt i hi k hk := by
      simp only [Array.getElem_ofFn]
      split
      · split <;> omega
      · omega }

theorem runFrom_exactPath_dead (s : String) (w : List Char) :
    ((exactPath s).runFrom (s.toList.length + 1) (by simp [exactPath]) w).1 = s.toList.length + 1 := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    simp only [runFrom]
    have hstep : ((exactPath s).step (s.toList.length + 1) (by simp [exactPath]) c).1 =
        s.toList.length + 1 := by
      simp only [step, stepClass, exactPath, Array.getElem_ofFn]
      rw [dite_eq_right (by omega)]
    rw [runFrom_eq (exactPath s) _ (by simp [exactPath]) hstep cs]
    exact ih

theorem runFrom_exactPath (s : String) :
    ∀ (i : Nat) (hi : i ≤ s.toList.length) (w : List Char),
      ((exactPath s).runFrom i (by simp [exactPath]; omega) w).1 = s.toList.length ↔
        w = s.toList.drop i := by
  intro i hi w
  induction w generalizing i hi with
  | nil =>
    simp only [runFrom, List.nil_eq, List.drop_eq_nil_iff]
    omega
  | cons c cs ih =>
    simp only [runFrom]
    by_cases hlt : i < s.toList.length
    · let target := s.toList[i]'hlt
      have hsub : ∀ b ∈ CharPartition.charBounds target, 0 < b.toNat →
          b ∈ (exactPath s).partition.bounds := by
        intro b hb hb0
        exact CharPartition.mem_ofList _ b hb0 (mem_stringBounds s.toList target (List.getElem_mem hlt) b hb)
      have hinv := CharPartition.char_invariant (exactPath s).partition target c hsub
      by_cases hceq : c = target
      · have hrep : (exactPath s).partition.rep ((exactPath s).partition.classify c) = target := hinv.2 hceq
        have hstep : ((exactPath s).step i (by simp [exactPath]; omega) c).1 = i + 1 := by
          simp only [step, stepClass, exactPath, Array.getElem_ofFn]
          rw [dite_eq_left hlt]
          exact ite_eq_left hrep
        rw [runFrom_eq (exactPath s) _ (by simp [exactPath]; omega) hstep cs, ih (i + 1) (by omega)]
        rw [List.drop_eq_getElem_cons hlt]
        simp only [target, hceq, List.cons.injEq, true_and]
      · have hrep : (exactPath s).partition.rep ((exactPath s).partition.classify c) ≠ target :=
          fun h => hceq (hinv.1 h)
        have hstep : ((exactPath s).step i (by simp [exactPath]; omega) c).1 = s.toList.length + 1 := by
          simp only [step, stepClass, exactPath, Array.getElem_ofFn]
          rw [dite_eq_left hlt]
          exact ite_eq_right hrep
        rw [runFrom_eq (exactPath s) _ (by simp [exactPath]) hstep cs, runFrom_exactPath_dead]
        rw [List.drop_eq_getElem_cons hlt]
        exact ⟨fun h => by omega, fun h => absurd (List.cons.inj h).1 hceq⟩
    · have hieq : i = s.toList.length := by omega
      subst hieq
      have hstep : ((exactPath s).step s.toList.length (by simp [exactPath]) c).1 =
          s.toList.length + 1 := by
        simp only [step, stepClass, exactPath, Array.getElem_ofFn]
        rw [dite_eq_right (by omega)]
      rw [runFrom_eq (exactPath s) _ (by simp [exactPath]) hstep cs, runFrom_exactPath_dead]
      simp

theorem accepts_exactPath (s : String) (w : List Char) :
    (exactPath s).accepts w = true ↔ w = s.toList := by
  unfold accepts
  have h := runFrom_exactPath s 0 (Nat.zero_le _) w
  simp only [List.drop_zero] at h
  simp only [exactPath, Array.getElem_ofFn, decide_eq_true_eq]
  exact h

/-- Direct DFA for a prefix language (matching `p.toList <+: w`). -/
def prefixPath (pref : String) : DFA :=
  let cs := pref.toList
  let n := cs.length
  let p := CharPartition.ofList (stringBounds cs)
  let dead := n + 1
  { partition := p
    numStates := n + 2
    start := 0
    accept := Array.ofFn fun (i : Fin (n + 2)) => decide (i.1 = n)
    trans := Array.ofFn fun (i : Fin (n + 2)) =>
      Array.ofFn fun (k : Fin p.numClasses) =>
        if h : i.1 < n then
          if p.rep k.1 = cs[i.1]'h then i.1 + 1 else dead
        else if i.1 = n then
          n
        else
          dead
    start_lt := by omega
    accept_size := by simp
    trans_size := by simp
    trans_row_size i hi := by simp
    trans_lt i hi k hk := by
      simp only [Array.getElem_ofFn]
      split
      · split <;> omega
      · split <;> omega }

theorem runFrom_prefixPath_dead (pref : String) (w : List Char) :
    ((prefixPath pref).runFrom (pref.toList.length + 1) (by simp [prefixPath]) w).1 =
      pref.toList.length + 1 := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    simp only [runFrom]
    have hstep : ((prefixPath pref).step (pref.toList.length + 1) (by simp [prefixPath]) c).1 =
        pref.toList.length + 1 := by
      simp only [step, stepClass, prefixPath, Array.getElem_ofFn]
      rw [dite_eq_right (by omega), ite_eq_right (by omega)]
    rw [runFrom_eq (prefixPath pref) _ (by simp [prefixPath]) hstep cs]
    exact ih

theorem runFrom_prefixPath_accept (pref : String) (w : List Char) :
    ((prefixPath pref).runFrom pref.toList.length (by simp [prefixPath]) w).1 =
      pref.toList.length := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    simp only [runFrom]
    have hstep : ((prefixPath pref).step pref.toList.length (by simp [prefixPath]) c).1 =
        pref.toList.length := by
      simp only [step, stepClass, prefixPath, Array.getElem_ofFn]
      rw [dite_eq_right (by omega)]
      simp
    rw [runFrom_eq (prefixPath pref) _ (by simp [prefixPath]) hstep cs]
    exact ih

theorem runFrom_prefixPath (pref : String) :
    ∀ (i : Nat) (hi : i ≤ pref.toList.length) (w : List Char),
      ((prefixPath pref).runFrom i (by simp [prefixPath]; omega) w).1 = pref.toList.length ↔
        List.isPrefixOf (pref.toList.drop i) w = true := by
  intro i hi w
  induction w generalizing i hi with
  | nil =>
    simp only [runFrom]
    by_cases hlt : i < pref.toList.length
    · rw [List.drop_eq_getElem_cons hlt]
      simp only [List.isPrefixOf, Bool.false_eq_true]
      exact ⟨fun h => by omega, False.elim⟩
    · have hieq : i = pref.toList.length := by omega
      subst hieq; simp
  | cons c cs ih =>
    simp only [runFrom]
    by_cases hlt : i < pref.toList.length
    · let target := pref.toList[i]'hlt
      have hsub : ∀ b ∈ CharPartition.charBounds target, 0 < b.toNat →
          b ∈ (prefixPath pref).partition.bounds := by
        intro b hb hb0
        exact CharPartition.mem_ofList _ b hb0 (mem_stringBounds pref.toList target (List.getElem_mem hlt) b hb)
      have hinv := CharPartition.char_invariant (prefixPath pref).partition target c hsub
      by_cases hceq : c = target
      · have hrep : (prefixPath pref).partition.rep ((prefixPath pref).partition.classify c) = target :=
          hinv.2 hceq
        have hstep : ((prefixPath pref).step i (by simp [prefixPath]; omega) c).1 = i + 1 := by
          simp only [step, stepClass, prefixPath, Array.getElem_ofFn]
          rw [dite_eq_left hlt]
          exact ite_eq_left hrep
        rw [runFrom_eq (prefixPath pref) _ (by simp [prefixPath]; omega) hstep cs, ih (i + 1) (by omega)]
        rw [List.drop_eq_getElem_cons hlt]
        simp [target, hceq, List.isPrefixOf]
      · have hrep : (prefixPath pref).partition.rep ((prefixPath pref).partition.classify c) ≠ target :=
          fun h => hceq (hinv.1 h)
        have hstep : ((prefixPath pref).step i (by simp [prefixPath]; omega) c).1 =
            pref.toList.length + 1 := by
          simp only [step, stepClass, prefixPath, Array.getElem_ofFn]
          rw [dite_eq_left hlt]
          exact ite_eq_right hrep
        rw [runFrom_eq (prefixPath pref) _ (by simp [prefixPath]) hstep cs, runFrom_prefixPath_dead]
        rw [List.drop_eq_getElem_cons hlt]
        have hne : (target == c) = false := by
          cases hb : (target == c)
          · rfl
          · exact absurd (eq_of_beq hb).symm hceq
        simp [target, hne, List.isPrefixOf]
    · have hieq : i = pref.toList.length := by omega
      subst hieq
      have hstep : ((prefixPath pref).step pref.toList.length (by simp [prefixPath]) c).1 =
          pref.toList.length := by
        simp only [step, stepClass, prefixPath, Array.getElem_ofFn]
        rw [dite_eq_right (by omega)]
        simp
      rw [runFrom_eq (prefixPath pref) _ (by simp [prefixPath]) hstep cs, runFrom_prefixPath_accept]
      simp

theorem accepts_prefixPath (pref : String) (w : List Char) :
    (prefixPath pref).accepts w = true ↔ List.isPrefixOf pref.toList w = true := by
  unfold accepts
  have h := runFrom_prefixPath pref 0 (Nat.zero_le _) w
  simp only [List.drop_zero] at h
  simp only [prefixPath, Array.getElem_ofFn, decide_eq_true_eq]
  exact h

end DFA

/-! ## 4. Epsilon-Free NFA Algebra and Certified Powerset Construction -/

/-- An epsilon-free NFA over a `CharPartition`. -/
structure NFA where
  partition : CharPartition
  numStates : Nat
  start : List Nat
  accept : Array Bool
  trans : Array (Array (List Nat))
  start_lt : ∀ s ∈ start, s < numStates
  accept_size : accept.size = numStates
  trans_size : trans.size = numStates
  trans_row_size : ∀ s (hs : s < numStates),
    (trans[s]'(by rw [trans_size]; exact hs)).size = partition.numClasses
  trans_lt : ∀ s (hs : s < numStates) k (hk : k < partition.numClasses),
    ∀ t ∈ (trans[s]'(by rw [trans_size]; exact hs))[k]'(by rw [trans_row_size s hs]; exact hk),
      t < numStates

namespace NFA

def step (n : NFA) (s : Nat) (hs : s < n.numStates) (k : Nat) (hk : k < n.partition.numClasses) :
    List Nat :=
  (n.trans[s]'(by rw [n.trans_size]; exact hs))[k]'(by rw [n.trans_row_size s hs]; exact hk)

/-- Acceptance from state `s` on word `w` (`Prop`). -/
def AcceptsFrom (n : NFA) : Nat → List Char → Prop
  | s, [] => ∃ hs : s < n.numStates, n.accept[s]'(by rw [n.accept_size]; exact hs) = true
  | s, c :: cs => ∃ hs : s < n.numStates,
      ∃ t ∈ n.step s hs (n.partition.classify c) (n.partition.classify_lt c),
        n.AcceptsFrom t cs

/-- Language acceptance (`Prop`). -/
def Accepts (n : NFA) (w : List Char) : Prop :=
  ∃ s ∈ n.start, n.AcceptsFrom s w

/-- `k`-fold concatenation of `n`'s language. -/
def AcceptsPow (n : NFA) : Nat → List Char → Prop
  | 0, w => w = []
  | k + 1, w => ∃ u v, w = u ++ v ∧ n.Accepts u ∧ n.AcceptsPow k v

theorem AcceptsPow_add (n : NFA) (a b : Nat) (w : List Char) :
    n.AcceptsPow (a + b) w ↔ ∃ u v, w = u ++ v ∧ n.AcceptsPow a u ∧ n.AcceptsPow b v := by
  induction a generalizing w with
  | zero =>
    simp only [Nat.zero_add, AcceptsPow]
    constructor
    · intro h; exact ⟨[], w, rfl, rfl, h⟩
    · rintro ⟨_, v, rfl, rfl, hv⟩; exact hv
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [AcceptsPow]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      obtain ⟨v1, v2, rfl, hv1, hv2⟩ := (ih v).1 hv
      exact ⟨u ++ v1, v2, by simp [List.append_assoc], ⟨u, v1, rfl, hu, hv1⟩, hv2⟩
    · rintro ⟨u, v, rfl, ⟨u1, u2, rfl, hu1, hu2⟩, hv⟩
      exact ⟨u1, u2 ++ v, by simp [List.append_assoc], hu1, (ih _).2 ⟨u2, v, rfl, hu2, hv⟩⟩

/-! ### Executable State-Set Simulation -/

def markList (arr : Array Bool) (xs : List Nat) : Array Bool :=
  xs.foldl (fun a i => if h : i < a.size then a.set i true h else a) arr

theorem markList_size (arr : Array Bool) (xs : List Nat) : (markList arr xs).size = arr.size := by
  unfold markList
  induction xs generalizing arr with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split <;> simp

theorem markList_getElem (arr : Array Bool) (xs : List Nat) (i : Nat) (hi : i < arr.size) :
    (markList arr xs)[i]'(by rw [markList_size]; exact hi) = true ↔
      arr[i]'hi = true ∨ i ∈ xs := by
  unfold markList
  induction xs generalizing arr with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hx : x < arr.size
    · simp only [dite_eq_left hx]
      have hi' : i < (arr.set x true hx).size := by simpa using hi
      rw [ih (arr.set x true hx) hi']
      by_cases heq : x = i
      · subst heq; simp
      · simp [Array.getElem_set, heq, List.mem_cons]
        exact ⟨by rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h),
               by rintro (h | rfl | h); exact Or.inl h; exact absurd rfl heq; exact Or.inr h⟩
    · simp only [dite_eq_right hx]
      rw [ih arr hi]
      have hne : i ≠ x := fun h => hx (h ▸ hi)
      simp [List.mem_cons, hne]

def initSet (n : NFA) : Array Bool :=
  markList (Array.replicate n.numStates false) n.start

theorem initSet_size (n : NFA) : n.initSet.size = n.numStates := by
  simp [initSet, markList_size]

theorem initSet_getElem (n : NFA) (i : Nat) (hi : i < n.numStates) :
    n.initSet[i]'(by rw [initSet_size]; exact hi) = true ↔ i ∈ n.start := by
  unfold initSet
  rw [markList_getElem _ _ i (by simp [hi])]
  simp

def stepSetGo (n : NFA) (S : Array Bool) (k : Nat) (hk : k < n.partition.numClasses) :
    Nat → Array Bool → Array Bool
  | 0, acc => acc
  | s + 1, acc =>
    let acc' :=
      if hs : s < n.numStates then
        if hS : s < S.size then
          if S[s]'hS then markList acc (n.step s hs k hk) else acc
        else acc
      else acc
    stepSetGo n S k hk s acc'

def stepSet (n : NFA) (S : Array Bool) (k : Nat) (hk : k < n.partition.numClasses) : Array Bool :=
  stepSetGo n S k hk n.numStates (Array.replicate n.numStates false)

theorem stepSetGo_size (n : NFA) (S : Array Bool) (k : Nat) (hk : k < n.partition.numClasses) :
    ∀ (m : Nat) (acc : Array Bool), (stepSetGo n S k hk m acc).size = acc.size
  | 0, _ => rfl
  | s + 1, acc => by
    unfold stepSetGo
    rw [stepSetGo_size n S k hk s]
    split
    · split
      · split
        · exact markList_size _ _
        · rfl
      · rfl
    · rfl

theorem stepSet_size (n : NFA) (S : Array Bool) (k : Nat) (hk : k < n.partition.numClasses) :
    (n.stepSet S k hk).size = n.numStates := by
  simp [stepSet, stepSetGo_size]

theorem stepSetGo_getElem (n : NFA) (S : Array Bool) (hS : S.size = n.numStates)
    (k : Nat) (hk : k < n.partition.numClasses) :
    ∀ (m : Nat) (hm : m ≤ n.numStates) (acc : Array Bool) (hacc : acc.size = n.numStates)
      (t : Nat) (ht : t < n.numStates),
      (stepSetGo n S k hk m acc)[t]'(by rw [stepSetGo_size, hacc]; exact ht) = true ↔
        acc[t]'(by rw [hacc]; exact ht) = true ∨
        ∃ s, ∃ hs : s < m, S[s]'(by rw [hS]; omega) = true ∧
          t ∈ n.step s (by omega) k hk := by
  intro m
  induction m with
  | zero =>
    intro _ acc hacc t ht
    simp [stepSetGo]
  | succ s ih =>
    intro hm acc hacc t ht
    have hs : s < n.numStates := by omega
    have hsS : s < S.size := by rw [hS]; exact hs
    have hstep : stepSetGo n S k hk (s + 1) acc =
        stepSetGo n S k hk s (if S[s]'hsS then markList acc (n.step s hs k hk) else acc) := by
      conv => lhs; unfold stepSetGo
      rw [dite_eq_left hs, dite_eq_left hsS]
    have hget : (stepSetGo n S k hk (s + 1) acc)[t]'(by rw [stepSetGo_size, hacc]; exact ht) =
        (stepSetGo n S k hk s (if S[s]'hsS then markList acc (n.step s hs k hk) else acc))[t]'(by
          rw [stepSetGo_size]; split <;> simp [markList_size, hacc, ht]) := by
      congr 1
    rw [hget]
    by_cases hSs : S[s]'hsS = true
    · have hget2 : (stepSetGo n S k hk s (if S[s]'hsS then markList acc (n.step s hs k hk) else acc))[t]'(by
          rw [stepSetGo_size]; split <;> simp [markList_size, hacc, ht]) =
          (stepSetGo n S k hk s (markList acc (n.step s hs k hk)))[t]'(by
            rw [stepSetGo_size, markList_size, hacc]; exact ht) := by
        congr 1; exact congrArg (stepSetGo n S k hk s) (ite_eq_left hSs)
      rw [hget2]
      have hacc' : (markList acc (n.step s hs k hk)).size = n.numStates := by
        rw [markList_size, hacc]
      rw [ih (by omega) _ hacc' t ht, markList_getElem _ _ t (by rw [hacc]; exact ht)]
      constructor
      · rintro ((ha | hmem) | ⟨s', hs', hSs', hmem⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨s, Nat.lt_succ_self s, hSs, hmem⟩
        · exact Or.inr ⟨s', Nat.lt_succ_of_lt hs', hSs', hmem⟩
      · rintro (ha | ⟨s', hs', hSs', hmem⟩)
        · exact Or.inl (Or.inl ha)
        · by_cases heq : s' = s
          · subst heq; exact Or.inl (Or.inr hmem)
          · exact Or.inr ⟨s', by omega, hSs', hmem⟩
    · have hget2 : (stepSetGo n S k hk s (if S[s]'hsS then markList acc (n.step s hs k hk) else acc))[t]'(by
          rw [stepSetGo_size]; split <;> simp [markList_size, hacc, ht]) =
          (stepSetGo n S k hk s acc)[t]'(by rw [stepSetGo_size, hacc]; exact ht) := by
        congr 1; exact congrArg (stepSetGo n S k hk s) (ite_eq_right hSs)
      rw [hget2, ih (by omega) acc hacc t ht]
      constructor
      · rintro (ha | ⟨s', hs', hSs', hmem⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨s', Nat.lt_succ_of_lt hs', hSs', hmem⟩
      · rintro (ha | ⟨s', hs', hSs', hmem⟩)
        · exact Or.inl ha
        · by_cases heq : s' = s
          · subst heq; exact absurd hSs' hSs
          · exact Or.inr ⟨s', by omega, hSs', hmem⟩

theorem stepSet_getElem (n : NFA) (S : Array Bool) (hS : S.size = n.numStates)
    (k : Nat) (hk : k < n.partition.numClasses) (t : Nat) (ht : t < n.numStates) :
    (n.stepSet S k hk)[t]'(by rw [stepSet_size]; exact ht) = true ↔
      ∃ s, ∃ hs : s < n.numStates, S[s]'(by rw [hS]; exact hs) = true ∧ t ∈ n.step s hs k hk := by
  unfold stepSet
  rw [stepSetGo_getElem n S hS k hk n.numStates (Nat.le_refl _) _ (by simp) t ht]
  simp

def anyAcceptGo (n : NFA) (S : Array Bool) : Nat → Bool
  | 0 => false
  | s + 1 =>
    let hit :=
      if hs : s < n.numStates then
        if hS : s < S.size then
          S[s]'hS && n.accept[s]'(by rw [n.accept_size]; exact hs)
        else false
      else false
    hit || anyAcceptGo n S s

def anyAccept (n : NFA) (S : Array Bool) : Bool :=
  anyAcceptGo n S n.numStates

theorem anyAcceptGo_iff (n : NFA) (S : Array Bool) (hS : S.size = n.numStates) :
    ∀ (m : Nat) (hm : m ≤ n.numStates),
      anyAcceptGo n S m = true ↔
        ∃ s, ∃ hs : s < m,
          S[s]'(by rw [hS]; omega) = true ∧ n.accept[s]'(by rw [n.accept_size]; omega) = true := by
  intro m
  induction m with
  | zero => intro _; simp [anyAcceptGo]
  | succ s ih =>
    intro hm
    have hs : s < n.numStates := by omega
    have hsS : s < S.size := by rw [hS]; exact hs
    unfold anyAcceptGo
    simp only [dite_eq_left hs, dite_eq_left hsS, Bool.or_eq_true, Bool.and_eq_true]
    rw [ih (by omega)]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨s', hs', h1, h2⟩)
      · exact ⟨s, Nat.lt_succ_self s, h1, h2⟩
      · exact ⟨s', Nat.lt_succ_of_lt hs', h1, h2⟩
    · rintro ⟨s', hs', h1, h2⟩
      by_cases heq : s' = s
      · subst heq; exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨s', by omega, h1, h2⟩

theorem anyAccept_iff (n : NFA) (S : Array Bool) (hS : S.size = n.numStates) :
    n.anyAccept S = true ↔
      ∃ s, ∃ hs : s < n.numStates,
        S[s]'(by rw [hS]; exact hs) = true ∧ n.accept[s]'(by rw [n.accept_size]; exact hs) = true :=
  anyAcceptGo_iff n S hS n.numStates (Nat.le_refl _)

def runSet (n : NFA) (S : Array Bool) : List Char → Array Bool
  | [] => S
  | c :: cs => n.runSet (n.stepSet S (n.partition.classify c) (n.partition.classify_lt c)) cs

theorem runSet_size (n : NFA) (S : Array Bool) (hS : S.size = n.numStates) (w : List Char) :
    (n.runSet S w).size = n.numStates := by
  induction w generalizing S hS with
  | nil => exact hS
  | cons c cs ih => exact ih _ (stepSet_size n S _ _)

theorem anyAccept_runSet_iff (n : NFA) (w : List Char) :
    ∀ (S : Array Bool) (hS : S.size = n.numStates),
      n.anyAccept (n.runSet S w) = true ↔
        ∃ s, ∃ hs : s < n.numStates, S[s]'(by rw [hS]; exact hs) = true ∧ n.AcceptsFrom s w := by
  induction w with
  | nil =>
    intro S hS
    simp only [runSet, AcceptsFrom]
    rw [anyAccept_iff n S hS]
    constructor
    · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, hs, h1, hs, h2⟩
    · rintro ⟨s, hs, h1, _, h2⟩; exact ⟨s, hs, h1, h2⟩
  | cons c cs ih =>
    intro S hS
    unfold runSet
    rw [ih _ (stepSet_size n S _ _)]
    constructor
    · rintro ⟨t, ht, hstep, hacc⟩
      obtain ⟨s, hs, hSs, hmem⟩ := (stepSet_getElem n S hS _ _ t ht).1 hstep
      exact ⟨s, hs, hSs, hs, t, hmem, hacc⟩
    · rintro ⟨s, hs, hSs, _, t, hmem, hacc⟩
      have ht : t < n.numStates := n.trans_lt s hs (n.partition.classify c) (n.partition.classify_lt c) t hmem
      exact ⟨t, ht, (stepSet_getElem n S hS (n.partition.classify c) (n.partition.classify_lt c) t ht).2 ⟨s, hs, hSs, hmem⟩, hacc⟩

theorem anyAccept_runSet_init_iff (n : NFA) (w : List Char) :
    n.anyAccept (n.runSet n.initSet w) = true ↔ n.Accepts w := by
  rw [anyAccept_runSet_iff n w n.initSet (initSet_size n)]
  unfold Accepts
  constructor
  · rintro ⟨s, hs, hinit, hacc⟩
    exact ⟨s, (initSet_getElem n s hs).1 hinit, hacc⟩
  · rintro ⟨s, hs_mem, hacc⟩
    have hs : s < n.numStates := n.start_lt s hs_mem
    exact ⟨s, hs, (initSet_getElem n s hs).2 hs_mem, hacc⟩

/-! ### Certified Powerset Construction (`NFA.toDFA`) -/

def findStateIdx (states : Array (Array Bool)) (target : Array Bool) : Option Nat :=
  let rec go : Nat → Option Nat
    | 0 => none
    | i + 1 =>
      let idx := states.size - (i + 1)
      if h : idx < states.size then
        if states[idx]'h == target then some idx else go i
      else go i
  go states.size

/-- Build one row of DFA transitions for state `S`, extending `states` as needed. -/
def buildRow (n : NFA) (maxStates : Nat) (S : Array Bool) :
    Nat → Array (Array Bool) → Array Nat → Option (Array (Array Bool) × Array Nat)
  | 0, states, row => some (states, row)
  | rem + 1, states, row =>
    let k := n.partition.numClasses - (rem + 1)
    if hk : k < n.partition.numClasses then
      let S' := n.stepSet S k hk
      match findStateIdx states S' with
      | some j => buildRow n maxStates S rem states (row.push j)
      | none =>
        if states.size < maxStates then
          let j := states.size
          buildRow n maxStates S rem (states.push S') (row.push j)
        else
          none
    else
      none

/-- BFS powerset loop bounded by `fuel`. -/
def powersetLoop (n : NFA) (maxStates : Nat) :
    Nat → Nat → Array (Array Bool) → Array (Array Nat) →
    Option (Array (Array Bool) × Array (Array Nat))
  | 0, nextIdx, states, trans =>
    if nextIdx == states.size then some (states, trans) else none
  | fuel + 1, nextIdx, states, trans =>
    if h : nextIdx < states.size then
      match buildRow n maxStates (states[nextIdx]'h) n.partition.numClasses states #[] with
      | none => none
      | some (states', row) =>
        powersetLoop n maxStates fuel (nextIdx + 1) states' (trans.push row)
    else
      some (states, trans)

/-- Boolean certificate checking that `(d, states)` is a bisimulation of `n`. -/
def checkBisim (n : NFA) (d : DFA) (states : Array (Array Bool)) : Bool :=
  decide (states.size = d.numStates) &&
  (List.range d.numStates).all (fun i =>
    if hi : i < states.size then
      decide (states[i].size = n.numStates) &&
      (if hd : i < d.numStates then
        decide (d.accept[i]'(by rw [d.accept_size]; exact hd) = n.anyAccept states[i]) &&
        (List.range n.partition.numClasses).all (fun k =>
          if hk : k < n.partition.numClasses then
            if hdk : k < d.partition.numClasses then
              let j := (d.stepClass i hd k hdk).1
              if hj : j < states.size then
                decide (states[j] = n.stepSet states[i] k hk)
              else false
            else false
          else true)
      else false)
    else false) &&
  (if h0 : d.start < states.size then decide (states[d.start] = n.initSet) else false)

/-- Check that raw `trans` array forms a valid `DFA` over `n.partition`. -/
def mkCheckedDFA (p : CharPartition) (accept : Array Bool) (trans : Array (Array Nat)) : Option DFA :=
  let numStates := accept.size
  if hpos : 0 < numStates then
    if hts : trans.size = numStates then
      if hrows : ∀ (s : Fin numStates),
          (trans[s.1]'(by rw [hts]; exact s.2)).size = p.numClasses then
        if hlt : ∀ (s : Fin numStates) (k : Fin p.numClasses),
            (trans[s.1]'(by rw [hts]; exact s.2))[k.1]'(by rw [hrows s]; exact k.2) < numStates then
          some {
            partition := p
            numStates := numStates
            start := 0
            accept := accept
            trans := trans
            start_lt := hpos
            accept_size := rfl
            trans_size := hts
            trans_row_size := fun s hs => hrows ⟨s, hs⟩
            trans_lt := fun s hs k hk => hlt ⟨s, hs⟩ ⟨k, hk⟩
          }
        else none
      else none
    else none
  else none

/-- Certified powerset construction: converts `n` to an equivalent `DFA` if within `maxStates`. -/
def toDFA (n : NFA) (maxStates : Nat := 4096) : Option DFA :=
  match powersetLoop n maxStates maxStates 0 #[n.initSet] #[] with
  | none => none
  | some (states, trans) =>
    let accept := states.map n.anyAccept
    match mkCheckedDFA n.partition accept trans with
    | none => none
    | some d =>
      if checkBisim n d states then some d else none

theorem mkCheckedDFA_partition (p : CharPartition) (accept : Array Bool)
    (trans : Array (Array Nat)) (d : DFA)
    (h : mkCheckedDFA p accept trans = some d) : d.partition = p := by
  unfold mkCheckedDFA at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · cases h
    · cases h
  · cases h

theorem checkBisim_sound (n : NFA) (d : DFA) (states : Array (Array Bool))
    (hp : d.partition = n.partition) (hcheck : checkBisim n d states = true) :
    ∀ w : List Char, d.accepts w = true ↔ n.Accepts w := by
  cases d with
  | mk dp dnum dstart dacc dtrans hds hda hdt hdrow hdlt =>
    dsimp only at hp
    subst hp
    unfold checkBisim at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcheck
    obtain ⟨⟨hsz, hall⟩, hstart⟩ := hcheck
    have hstart_lt : dstart < states.size := by rw [hsz]; exact hds
    simp only [dite_eq_left hstart_lt, decide_eq_true_eq] at hstart
    let d : DFA := ⟨n.partition, dnum, dstart, dacc, dtrans, hds, hda, hdt, hdrow, hdlt⟩
    have hinv : ∀ (w : List Char) (i : Nat) (hi : i < dnum),
        states[(d.runFrom i hi w).1]'(by rw [hsz]; exact (d.runFrom i hi w).2) =
          n.runSet (states[i]'(by rw [hsz]; exact hi)) w := by
      intro w
      induction w with
      | nil => intro i hi; rfl
      | cons c cs ih =>
        intro i hi
        simp only [DFA.runFrom, runSet]
        rw [ih]
        congr 1
        have hi_st : i < states.size := by rw [hsz]; exact hi
        have hi_all := hall i hi
        rw [dite_eq_left hi_st] at hi_all
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi_all
        have hi_d := hi_all.2
        rw [dite_eq_left hi] at hi_d
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hi_d
        have hk_all := hi_d.2 (n.partition.classify c) (n.partition.classify_lt c)
        have hj_lt : (d.stepClass i hi (n.partition.classify c) (n.partition.classify_lt c)).1 < states.size := by
          rw [hsz]; exact (d.stepClass i hi _ _).2
        rw [dite_eq_left (n.partition.classify_lt c), dite_eq_left (n.partition.classify_lt c),
          dite_eq_left hj_lt] at hk_all
        simpa [d, DFA.step] using hk_all
    intro w
    rw [← anyAccept_runSet_init_iff n w]
    have hfin := hinv w dstart hds
    rw [hstart] at hfin
    let fin := d.runFrom dstart hds w
    have hf_st : fin.1 < states.size := by rw [hsz]; exact fin.2
    have hf_all := hall fin.1 fin.2
    rw [dite_eq_left hf_st] at hf_all
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf_all
    have hf_d := hf_all.2
    rw [dite_eq_left fin.2] at hf_d
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf_d
    change dacc[fin.1]'(by rw [hda]; exact fin.2) = true ↔ _
    rw [hf_d.1, hfin]

theorem toDFA_accepts (n : NFA) (maxStates : Nat) (d : DFA)
    (h : n.toDFA maxStates = some d) (w : List Char) :
    d.accepts w = true ↔ n.Accepts w := by
  unfold toDFA at h
  cases hpl : powersetLoop n maxStates maxStates 0 #[n.initSet] #[] with
  | none => rw [hpl] at h; cases h
  | some pair =>
    obtain ⟨states, trans⟩ := pair
    rw [hpl] at h
    dsimp only at h
    cases hmk : mkCheckedDFA n.partition (states.map n.anyAccept) trans with
    | none => rw [hmk] at h; cases h
    | some d' =>
      rw [hmk] at h
      dsimp only at h
      have hp : d'.partition = n.partition := mkCheckedDFA_partition _ _ _ _ hmk
      split at h
      · next hcb =>
        cases h
        exact checkBisim_sound n d states hp hcb w
      · cases h

/-! ### Epsilon-Free NFA Combinators -/

/-- NFA matching only the empty word `[]`. -/
def empty (p : CharPartition) : NFA where
  partition := p
  numStates := 1
  start := [0]
  accept := #[true]
  trans := #[Array.replicate p.numClasses []]
  start_lt s hs := by simp at hs; omega
  accept_size := rfl
  trans_size := rfl
  trans_row_size s hs := by
    have : s = 0 := by omega
    subst this; simp
  trans_lt s hs k hk t ht := by
    have hs0 : s = 0 := by omega
    subst hs0
    simp at ht

theorem Accepts_empty (p : CharPartition) (w : List Char) :
    (empty p).Accepts w ↔ w = [] := by
  cases w with
  | nil =>
    exact ⟨fun _ => rfl, fun _ => ⟨0, List.mem_cons_self .., Nat.zero_lt_one, rfl⟩⟩
  | cons c cs =>
    constructor
    · rintro ⟨s, hs, hlt, t, ht, _⟩
      simp only [empty, List.mem_singleton] at hs
      subst hs
      simp [step, empty] at ht
    · intro h; cases h

/-- NFA matching any single character whose class satisfies `pred`. -/
def charPred (p : CharPartition) (pred : Nat → Bool) : NFA where
  partition := p
  numStates := 2
  start := [0]
  accept := #[false, true]
  trans := #[Array.ofFn (fun (k : Fin p.numClasses) => if pred k.1 then [1] else []),
             Array.replicate p.numClasses []]
  start_lt s hs := by simp at hs; omega
  accept_size := rfl
  trans_size := rfl
  trans_row_size s hs := by
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> simp
  trans_lt s hs k hk t ht := by
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl
    · simp only [List.getElem_toArray] at ht
      by_cases hp : pred k = true
      · simp [hp] at ht; omega
      · simp [hp] at ht
    · simp at ht

theorem Accepts_charPred (p : CharPartition) (pred : Nat → Bool) (w : List Char) :
    (charPred p pred).Accepts w ↔ ∃ c, w = [c] ∧ pred (p.classify c) = true := by
  cases w with
  | nil =>
    constructor
    · rintro ⟨s, hs, hlt, hacc⟩
      simp only [charPred, List.mem_singleton] at hs
      subst hs; simp [charPred] at hacc
    · rintro ⟨_, h, _⟩; cases h
  | cons c cs =>
    cases cs with
    | nil =>
      constructor
      · rintro ⟨s, hs, _, t, ht, _, hacc⟩
        simp only [charPred, List.mem_singleton] at hs
        subst hs
        simp only [step, charPred] at ht
        simp only [List.getElem_toArray] at ht
        by_cases hp : pred (p.classify c) = true
        · exact ⟨c, rfl, hp⟩
        · simp [hp] at ht
      · rintro ⟨c', h, hp⟩
        cases h
        refine ⟨0, List.mem_cons_self .., by simp [charPred], 1, ?_, by simp [charPred], rfl⟩
        simp [step, charPred, hp]
    | cons c2 cs2 =>
      constructor
      · rintro ⟨s, hs, _, t, ht, _, t2, ht2, _⟩
        simp only [charPred, List.mem_singleton] at hs
        subst hs
        have hstep0 : (charPred p pred).step 0 (by simp [charPred]) (p.classify c) (p.classify_lt c) =
            if pred (p.classify c) then [1] else [] := by
          simp [step, charPred]
        change t ∈ (charPred p pred).step 0 _ (p.classify c) (p.classify_lt c) at ht
        rw [hstep0] at ht
        split at ht
        · simp at ht; subst ht
          simp [step, charPred] at ht2
        · simp at ht
      · rintro ⟨_, h, _⟩; cases h

/-- NFA matching all words (`Σ*`). -/
def anyStar (p : CharPartition) : NFA where
  partition := p
  numStates := 1
  start := [0]
  accept := #[true]
  trans := #[Array.replicate p.numClasses [0]]
  start_lt s hs := by simp at hs; omega
  accept_size := rfl
  trans_size := rfl
  trans_row_size s hs := by
    have : s = 0 := by omega
    subst this; simp
  trans_lt s hs k hk t ht := by
    have : s = 0 := by omega
    subst this; simp at ht; omega

theorem Accepts_anyStar (p : CharPartition) (w : List Char) :
    (anyStar p).Accepts w := by
  refine ⟨0, List.mem_cons_self .., ?_⟩
  induction w with
  | nil => exact ⟨Nat.zero_lt_one, rfl⟩
  | cons c cs ih =>
    exact ⟨Nat.zero_lt_one, 0, by simp [step, anyStar], ih⟩

/-- Union (alternation) of two NFAs sharing the same `CharPartition`. -/
def alt (n1 n2 : NFA) (hp : n1.partition = n2.partition) : NFA where
  partition := n1.partition
  numStates := n1.numStates + n2.numStates
  start := n1.start ++ n2.start.map (· + n1.numStates)
  accept := n1.accept ++ n2.accept
  trans := Array.ofFn fun (s : Fin (n1.numStates + n2.numStates)) =>
    if h : s.1 < n1.numStates then
      n1.trans[s.1]'(by rw [n1.trans_size]; exact h)
    else
      Array.ofFn fun (k : Fin n1.partition.numClasses) =>
        (n2.step (s.1 - n1.numStates) (by omega) k.1 (by rw [← hp]; exact k.2)).map (· + n1.numStates)
  start_lt s hs := by
    rcases List.mem_append.1 hs with h1 | h2
    · have := n1.start_lt s h1; omega
    · obtain ⟨s2, hs2, rfl⟩ := List.mem_map.1 h2
      have := n2.start_lt s2 hs2; omega
  accept_size := by simp [n1.accept_size, n2.accept_size]
  trans_size := by simp
  trans_row_size s hs := by
    simp only [Array.getElem_ofFn]
    split
    · next h => exact n1.trans_row_size s h
    · simp
  trans_lt s hs k hk t ht := by
    simp only [Array.getElem_ofFn] at ht
    split at ht
    · next h =>
      have := n1.trans_lt s h k hk t ht; omega
    · simp only [Array.getElem_ofFn, List.mem_map] at ht
      obtain ⟨t2, ht2, rfl⟩ := ht
      have := n2.trans_lt (s - n1.numStates) (by omega) k (by rw [← hp]; exact hk) t2 ht2
      omega

theorem AcceptsFrom_alt_left (n1 n2 : NFA) (hp : n1.partition = n2.partition) :
    ∀ (w : List Char) (s : Nat) (_hs : s < n1.numStates),
      (alt n1 n2 hp).AcceptsFrom s w ↔ n1.AcceptsFrom s w := by
  intro w
  induction w with
  | nil =>
    intro s hs
    simp only [AcceptsFrom, alt, Array.getElem_append_left (by rw [n1.accept_size]; exact hs)]
    exact ⟨fun ⟨_, h⟩ => ⟨hs, h⟩, fun ⟨_, h⟩ => ⟨by omega, h⟩⟩
  | cons c cs ih =>
    intro s hs
    simp only [AcceptsFrom]
    have hstep : (alt n1 n2 hp).step s (by simp [alt]; omega) ((alt n1 n2 hp).partition.classify c)
        ((alt n1 n2 hp).partition.classify_lt c) = n1.step s hs (n1.partition.classify c) (n1.partition.classify_lt c) := by
      simp [step, alt, hs]
    constructor
    · rintro ⟨_, t, ht, hacc⟩
      rw [hstep] at ht
      have hlt : t < n1.numStates := n1.trans_lt s hs (n1.partition.classify c) (n1.partition.classify_lt c) t ht
      exact ⟨hs, t, ht, (ih t hlt).1 hacc⟩
    · rintro ⟨_, t, ht, hacc⟩
      have hlt : t < n1.numStates := n1.trans_lt s hs (n1.partition.classify c) (n1.partition.classify_lt c) t ht
      exact ⟨by simp [alt]; omega, t, by rw [hstep]; exact ht, (ih t hlt).2 hacc⟩

theorem AcceptsFrom_alt_right (n1 n2 : NFA) (hp : n1.partition = n2.partition) :
    ∀ (w : List Char) (s : Nat) (_hs : s < n2.numStates),
      (alt n1 n2 hp).AcceptsFrom (s + n1.numStates) w ↔ n2.AcceptsFrom s w := by
  intro w
  induction w with
  | nil =>
    intro s hs
    simp only [AcceptsFrom, alt]
    have hge : n1.accept.size ≤ s + n1.numStates := by rw [n1.accept_size]; omega
    have hidx : s + n1.numStates - n1.accept.size = s := by rw [n1.accept_size]; omega
    constructor
    · rintro ⟨_, h⟩
      rw [Array.getElem_append_right hge] at h
      exact ⟨hs, by simpa [hidx] using h⟩
    · rintro ⟨_, h⟩
      refine ⟨by omega, ?_⟩
      rw [Array.getElem_append_right hge]
      simpa [hidx] using h
  | cons c cs ih =>
    intro s hs
    simp only [AcceptsFrom]
    have hstep : (alt n1 n2 hp).step (s + n1.numStates) (by simp [alt]; omega)
        ((alt n1 n2 hp).partition.classify c) ((alt n1 n2 hp).partition.classify_lt c) =
        (n2.step s hs (n2.partition.classify c) (n2.partition.classify_lt c)).map (· + n1.numStates) := by
      cases n1; cases n2; dsimp at hp; subst hp
      simp [step, alt, Nat.not_lt.2 (Nat.le_add_left _ _)]
    constructor
    · rintro ⟨_, t, ht, hacc⟩
      rw [hstep] at ht
      obtain ⟨t2, ht2, rfl⟩ := List.mem_map.1 ht
      have ht2_lt : t2 < n2.numStates := n2.trans_lt s hs (n2.partition.classify c) (n2.partition.classify_lt c) t2 ht2
      exact ⟨hs, t2, ht2, (ih t2 ht2_lt).1 hacc⟩
    · rintro ⟨_, t2, ht2, hacc⟩
      have ht2_lt : t2 < n2.numStates := n2.trans_lt s hs (n2.partition.classify c) (n2.partition.classify_lt c) t2 ht2
      exact ⟨by simp [alt]; omega, t2 + n1.numStates,
        by rw [hstep]; exact List.mem_map.2 ⟨t2, ht2, rfl⟩, (ih t2 ht2_lt).2 hacc⟩

theorem Accepts_alt (n1 n2 : NFA) (hp : n1.partition = n2.partition) (w : List Char) :
    (alt n1 n2 hp).Accepts w ↔ n1.Accepts w ∨ n2.Accepts w := by
  unfold Accepts
  simp only [alt, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨s, h1 | ⟨s2, hs2, rfl⟩, hacc⟩
    · exact Or.inl ⟨s, h1, (AcceptsFrom_alt_left n1 n2 hp w s (n1.start_lt s h1)).1 hacc⟩
    · exact Or.inr ⟨s2, hs2, (AcceptsFrom_alt_right n1 n2 hp w s2 (n2.start_lt s2 hs2)).1 hacc⟩
  · rintro (⟨s, hs, hacc⟩ | ⟨s2, hs2, hacc⟩)
    · exact ⟨s, Or.inl hs, (AcceptsFrom_alt_left n1 n2 hp w s (n1.start_lt s hs)).2 hacc⟩
    · exact ⟨s2 + n1.numStates, Or.inr ⟨s2, hs2, rfl⟩,
        (AcceptsFrom_alt_right n1 n2 hp w s2 (n2.start_lt s2 hs2)).2 hacc⟩

/-- Concatenation of two epsilon-free NFAs sharing the same `CharPartition`. -/
def seq (n1 n2 : NFA) (hp : n1.partition = n2.partition) : NFA :=
  let n1Null := n1.start.any fun s =>
    if hs : s < n1.numStates then n1.accept[s]'(by rw [n1.accept_size]; exact hs) else false
  { partition := n1.partition
    numStates := n1.numStates + n2.numStates
    start := n1.start ++ (if n1Null then n2.start.map (· + n1.numStates) else [])
    accept := Array.replicate n1.numStates false ++ n2.accept
    trans := Array.ofFn fun (s : Fin (n1.numStates + n2.numStates)) =>
      if h : s.1 < n1.numStates then
        Array.ofFn fun (k : Fin n1.partition.numClasses) =>
          let ts := n1.step s.1 h k.1 k.2
          let hitAcc := ts.any fun t =>
            if ht : t < n1.numStates then n1.accept[t]'(by rw [n1.accept_size]; exact ht) else false
          ts ++ (if hitAcc then n2.start.map (· + n1.numStates) else [])
      else
        Array.ofFn fun (k : Fin n1.partition.numClasses) =>
          (n2.step (s.1 - n1.numStates) (by omega) k.1 (by rw [← hp]; exact k.2)).map (· + n1.numStates)
    start_lt := by
      intro s hs
      rcases List.mem_append.1 hs with h1 | h2
      · have := n1.start_lt s h1; omega
      · split at h2
        · obtain ⟨s2, hs2, rfl⟩ := List.mem_map.1 h2
          have := n2.start_lt s2 hs2; omega
        · cases h2
    accept_size := by simp [n2.accept_size]
    trans_size := by simp
    trans_row_size := fun s hs => by
      simp only [Array.getElem_ofFn]
      split <;> simp
    trans_lt := by
      intro s hs k hk t ht
      simp only [Array.getElem_ofFn] at ht
      split at ht
      · next h =>
        simp only [Array.getElem_ofFn, List.mem_append] at ht
        rcases ht with ht1 | ht2
        · have := n1.trans_lt s h k hk t ht1; omega
        · split at ht2
          · obtain ⟨s2, hs2, rfl⟩ := List.mem_map.1 ht2
            have := n2.start_lt s2 hs2; omega
          · cases ht2
      · simp only [Array.getElem_ofFn, List.mem_map] at ht
        obtain ⟨t2, ht2, rfl⟩ := ht
        have := n2.trans_lt (s - n1.numStates) (by omega) k (by rw [← hp]; exact hk) t2 ht2
        omega }

theorem AcceptsFrom_seq_right (n1 n2 : NFA) (hp : n1.partition = n2.partition) :
    ∀ (w : List Char) (s : Nat) (_hs : s < n2.numStates),
      (seq n1 n2 hp).AcceptsFrom (s + n1.numStates) w ↔ n2.AcceptsFrom s w := by
  intro w
  induction w with
  | nil =>
    intro s hs
    simp only [AcceptsFrom, seq]
    have hge : (Array.replicate n1.numStates false).size ≤ s + n1.numStates := by simp
    have hidx : s + n1.numStates - (Array.replicate n1.numStates false).size = s := by simp
    constructor
    · rintro ⟨_, h⟩
      rw [Array.getElem_append_right hge] at h
      exact ⟨hs, by simpa [hidx] using h⟩
    · rintro ⟨_, h⟩
      refine ⟨by omega, ?_⟩
      rw [Array.getElem_append_right hge]
      simpa [hidx] using h
  | cons c cs ih =>
    intro s hs
    simp only [AcceptsFrom]
    have hstep : (seq n1 n2 hp).step (s + n1.numStates) (by simp [seq]; omega)
        ((seq n1 n2 hp).partition.classify c) ((seq n1 n2 hp).partition.classify_lt c) =
        (n2.step s hs (n2.partition.classify c) (n2.partition.classify_lt c)).map (· + n1.numStates) := by
      cases n1; cases n2; dsimp at hp; subst hp
      simp [step, seq, Nat.not_lt.2 (Nat.le_add_left _ _)]
    constructor
    · rintro ⟨_, t, ht, hacc⟩
      rw [hstep] at ht
      obtain ⟨t2, ht2, rfl⟩ := List.mem_map.1 ht
      have ht2_lt : t2 < n2.numStates := n2.trans_lt s hs (n2.partition.classify c) (n2.partition.classify_lt c) t2 ht2
      exact ⟨hs, t2, ht2, (ih t2 ht2_lt).1 hacc⟩
    · rintro ⟨_, t2, ht2, hacc⟩
      have ht2_lt : t2 < n2.numStates := n2.trans_lt s hs (n2.partition.classify c) (n2.partition.classify_lt c) t2 ht2
      exact ⟨by simp [seq]; omega, t2 + n1.numStates,
        by rw [hstep]; exact List.mem_map.2 ⟨t2, ht2, rfl⟩, (ih t2 ht2_lt).2 hacc⟩

theorem AcceptsFrom_seq_left (n1 n2 : NFA) (hp : n1.partition = n2.partition) :
    ∀ (w : List Char) (s : Nat) (_hs : s < n1.numStates),
      (seq n1 n2 hp).AcceptsFrom s w ↔
        ∃ u v, w = u ++ v ∧ u ≠ [] ∧ n1.AcceptsFrom s u ∧ n2.Accepts v := by
  intro w
  induction w with
  | nil =>
    intro s hs
    constructor
    · rintro ⟨_, hacc⟩
      simp only [seq, Array.getElem_append_left (show s < (Array.replicate n1.numStates false).size by simp [hs])] at hacc
      simp at hacc
    · rintro ⟨u, v, heq, hne, _, _⟩
      cases u with
      | nil => exact absurd rfl hne
      | cons _ _ => cases heq
  | cons c cs ih =>
    intro s hs
    simp only [AcceptsFrom]
    have hstep : (seq n1 n2 hp).step s (by simp [seq]; omega) ((seq n1 n2 hp).partition.classify c)
        ((seq n1 n2 hp).partition.classify_lt c) =
        let ts := n1.step s hs (n1.partition.classify c) (n1.partition.classify_lt c)
        let hitAcc := ts.any fun t =>
          if ht : t < n1.numStates then n1.accept[t]'(by rw [n1.accept_size]; exact ht) else false
        ts ++ (if hitAcc then n2.start.map (· + n1.numStates) else []) := by
      simp [step, seq, hs]
    constructor
    · rintro ⟨_, t, ht, hacc⟩
      rw [hstep] at ht
      rcases List.mem_append.1 ht with ht1 | ht2
      · have ht1_lt : t < n1.numStates := n1.trans_lt s hs (n1.partition.classify c) (n1.partition.classify_lt c) t ht1
        obtain ⟨u', v, rfl, _, hu', hv⟩ := (ih t ht1_lt).1 hacc
        exact ⟨c :: u', v, rfl, List.cons_ne_nil _ _, ⟨hs, t, ht1, hu'⟩, hv⟩
      · split at ht2
        · next hhit =>
          obtain ⟨s2, hs2, rfl⟩ := List.mem_map.1 ht2
          rw [List.any_eq_true] at hhit
          obtain ⟨t1, ht1, ht1acc⟩ := hhit
          have ht1_lt : t1 < n1.numStates := n1.trans_lt s hs (n1.partition.classify c) (n1.partition.classify_lt c) t1 ht1
          simp only [dite_eq_left ht1_lt] at ht1acc
          have hv : n2.Accepts cs := ⟨s2, hs2, (AcceptsFrom_seq_right n1 n2 hp cs s2 (n2.start_lt s2 hs2)).1 hacc⟩
          exact ⟨[c], cs, rfl, List.cons_ne_nil _ _, ⟨hs, t1, ht1, ht1_lt, ht1acc⟩, hv⟩
        · cases ht2
    · rintro ⟨u, v, heq, hne, hu, hv⟩
      cases u with
      | nil => exact absurd rfl hne
      | cons c' u' =>
        injection heq with hc hcs
        subst hc
        obtain ⟨_, t1, ht1, hu'⟩ := hu
        have ht1_lt : t1 < n1.numStates := n1.trans_lt s hs (n1.partition.classify c) (n1.partition.classify_lt c) t1 ht1
        cases u' with
        | nil =>
          subst hcs
          obtain ⟨_, ht1acc⟩ := hu'
          obtain ⟨s2, hs2, hs2acc⟩ := hv
          have hhit : (n1.step s hs (n1.partition.classify c) (n1.partition.classify_lt c)).any
              (fun t => if ht : t < n1.numStates then n1.accept[t]'(by rw [n1.accept_size]; exact ht) else false) = true :=
            List.any_eq_true.2 ⟨t1, ht1, by simp [ht1_lt, ht1acc]⟩
          refine ⟨by simp [seq]; omega, s2 + n1.numStates, ?_,
            (AcceptsFrom_seq_right n1 n2 hp cs s2 (n2.start_lt s2 hs2)).2 hs2acc⟩
          rw [hstep]
          exact List.mem_append.2 (Or.inr (by simp [hhit, hs2]))
        | cons c2 u2 =>
          subst hcs
          refine ⟨by simp [seq]; omega, t1, ?_,
            (ih t1 ht1_lt).2 ⟨c2 :: u2, v, rfl, List.cons_ne_nil _ _, hu', hv⟩⟩
          rw [hstep]
          exact List.mem_append.2 (Or.inl ht1)

theorem Accepts_seq (n1 n2 : NFA) (hp : n1.partition = n2.partition) (w : List Char) :
    (seq n1 n2 hp).Accepts w ↔ ∃ u v, w = u ++ v ∧ n1.Accepts u ∧ n2.Accepts v := by
  unfold Accepts
  have hnull : (n1.start.any fun s =>
      if hs : s < n1.numStates then n1.accept[s]'(by rw [n1.accept_size]; exact hs) else false) = true ↔
      n1.Accepts [] := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨s, hs, hacc⟩
      have hlt := n1.start_lt s hs
      simp only [dite_eq_left hlt] at hacc
      exact ⟨s, hs, hlt, hacc⟩
    · rintro ⟨s, hs, hlt, hacc⟩
      exact ⟨s, hs, by simp [hlt, hacc]⟩
  constructor
  · rintro ⟨s, hs, hacc⟩
    simp only [seq, List.mem_append] at hs
    rcases hs with hs1 | hs2
    · obtain ⟨u, v, rfl, _, hu, hv⟩ := (AcceptsFrom_seq_left n1 n2 hp w s (n1.start_lt s hs1)).1 hacc
      exact ⟨u, v, rfl, ⟨s, hs1, hu⟩, hv⟩
    · split at hs2
      · next hn =>
        obtain ⟨s2, hs2', rfl⟩ := List.mem_map.1 hs2
        exact ⟨[], w, rfl, hnull.1 hn, ⟨s2, hs2', (AcceptsFrom_seq_right n1 n2 hp w s2 (n2.start_lt s2 hs2')).1 hacc⟩⟩
      · cases hs2
  · rintro ⟨u, v, rfl, hu, hv⟩
    cases u with
    | nil =>
      have hn := hnull.2 hu
      obtain ⟨s2, hs2, hs2acc⟩ := hv
      refine ⟨s2 + n1.numStates, ?_, (AcceptsFrom_seq_right n1 n2 hp v s2 (n2.start_lt s2 hs2)).2 hs2acc⟩
      simp only [seq, List.mem_append]
      exact Or.inr (by simp [hn, hs2])
    | cons c u' =>
      obtain ⟨s1, hs1, hs1acc⟩ := hu
      refine ⟨s1, ?_, (AcceptsFrom_seq_left n1 n2 hp (c :: u' ++ v) s1 (n1.start_lt s1 hs1)).2
        ⟨c :: u', v, rfl, List.cons_ne_nil _ _, hs1acc, hv⟩⟩
      simp only [seq, List.mem_append]
      exact Or.inl hs1

/-- Kleene star of an epsilon-free NFA. -/
def star (n : NFA) : NFA where
  partition := n.partition
  numStates := n.numStates + 1
  start := 0 :: n.start.map (· + 1)
  accept := #[true] ++ n.accept
  trans := Array.ofFn fun (s : Fin (n.numStates + 1)) =>
    if h : s.1 = 0 then
      Array.replicate n.partition.numClasses []
    else
      Array.ofFn fun (k : Fin n.partition.numClasses) =>
        let ts := n.step (s.1 - 1) (by omega) k.1 k.2
        let hitAcc := ts.any fun t =>
          if ht : t < n.numStates then n.accept[t]'(by rw [n.accept_size]; exact ht) else false
        ts.map (· + 1) ++ (if hitAcc then n.start.map (· + 1) else [])
  start_lt s hs := by
    rcases List.mem_cons.1 hs with rfl | hs'
    · omega
    · obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 hs'
      have := n.start_lt s0 hs0; omega
  accept_size := by simp [n.accept_size, Nat.add_comm]
  trans_size := by simp
  trans_row_size s hs := by
    simp only [Array.getElem_ofFn]
    split <;> simp
  trans_lt s hs k hk t ht := by
    simp only [Array.getElem_ofFn] at ht
    split at ht
    · simp at ht
    · next hne =>
      simp only [Array.getElem_ofFn, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t0, ht0, rfl⟩ | ht2
      · have := n.trans_lt (s - 1) (by omega) k hk t0 ht0; omega
      · split at ht2
        · obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 ht2
          have := n.start_lt s0 hs0; omega
        · cases ht2

theorem AcceptsPow_split_nonempty (n : NFA) :
    ∀ (k : Nat) (w : List Char), w ≠ [] → n.AcceptsPow k w →
      ∃ u v k', w = u ++ v ∧ u ≠ [] ∧ n.Accepts u ∧ n.AcceptsPow k' v
  | 0, _, hne, h => absurd h hne
  | k + 1, w, hne, ⟨u, v, heq, hu, hv⟩ => by
    cases u with
    | nil =>
      simp only [List.nil_append] at heq
      subst heq
      exact AcceptsPow_split_nonempty n k w hne hv
    | cons c u' =>
      exact ⟨c :: u', v, k, heq, List.cons_ne_nil _ _, hu, hv⟩

theorem AcceptsFrom_star_nonzero (n : NFA) :
    ∀ (w : List Char) (s : Nat) (_hs : s < n.numStates),
      (star n).AcceptsFrom (s + 1) w ↔
        ∃ u v k, w = u ++ v ∧ n.AcceptsFrom s u ∧ n.AcceptsPow k v ∧ (k > 0 → u ≠ []) := by
  intro w
  induction w with
  | nil =>
    intro s hs
    simp only [AcceptsFrom, star]
    have hge : (#[true]).size ≤ s + 1 := by simp
    constructor
    · rintro ⟨_, hacc⟩
      rw [Array.getElem_append_right hge] at hacc
      have hacc' : n.accept[s]'(by rw [n.accept_size]; exact hs) = true := by simpa using hacc
      exact ⟨[], [], 0, rfl, ⟨hs, hacc'⟩, rfl, fun h => by omega⟩
    · rintro ⟨u, v, k, heq, hu, hv, hne⟩
      have hu0 : u = [] := by cases u <;> simp at heq; rfl
      subst hu0
      obtain ⟨_, hacc⟩ := hu
      refine ⟨by omega, ?_⟩
      rw [Array.getElem_append_right hge]
      simpa using hacc
  | cons c cs ih =>
    intro s hs
    simp only [AcceptsFrom]
    have hstep : (star n).step (s + 1) (by simp [star]; omega) ((star n).partition.classify c)
        ((star n).partition.classify_lt c) =
        let ts := n.step s hs (n.partition.classify c) (n.partition.classify_lt c)
        let hitAcc := ts.any fun t =>
          if ht : t < n.numStates then n.accept[t]'(by rw [n.accept_size]; exact ht) else false
        ts.map (· + 1) ++ (if hitAcc then n.start.map (· + 1) else []) := by
      simp [step, star]
    constructor
    · rintro ⟨_, t, ht, hacc⟩
      rw [hstep] at ht
      rcases List.mem_append.1 ht with ht1 | ht2
      · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht1
        have ht0_lt : t0 < n.numStates := n.trans_lt s hs (n.partition.classify c) (n.partition.classify_lt c) t0 ht0
        obtain ⟨u', v, k, rfl, hu', hv, _⟩ := (ih t0 ht0_lt).1 hacc
        exact ⟨c :: u', v, k, rfl, ⟨hs, t0, ht0, hu'⟩, hv, fun _ => List.cons_ne_nil _ _⟩
      · split at ht2
        · next hhit =>
          obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 ht2
          rw [List.any_eq_true] at hhit
          obtain ⟨t0, ht0, ht0acc⟩ := hhit
          have ht0_lt : t0 < n.numStates := n.trans_lt s hs (n.partition.classify c) (n.partition.classify_lt c) t0 ht0
          simp only [dite_eq_left ht0_lt] at ht0acc
          obtain ⟨u2, v2, k, rfl, hu2, hv2, _⟩ := (ih s0 (n.start_lt s0 hs0)).1 hacc
          exact ⟨[c], u2 ++ v2, k + 1, rfl, ⟨hs, t0, ht0, ht0_lt, ht0acc⟩,
            ⟨u2, v2, rfl, ⟨s0, hs0, hu2⟩, hv2⟩, fun _ => List.cons_ne_nil _ _⟩
        · cases ht2
    · rintro ⟨u, v, k, heq, hu, hv, hne⟩
      cases u with
      | nil =>
        have hk0 : k = 0 := by
          cases k with
          | zero => rfl
          | succ _ => exact absurd rfl (hne (Nat.succ_pos _))
        subst hk0
        simp only [AcceptsPow] at hv
        subst hv
        simp at heq
      | cons c' u' =>
        injection heq with hc hcs
        subst hc
        obtain ⟨_, t0, ht0, hu'⟩ := hu
        have ht0_lt : t0 < n.numStates := n.trans_lt s hs (n.partition.classify c) (n.partition.classify_lt c) t0 ht0
        cases u' with
        | nil =>
          subst hcs
          cases cs with
          | nil =>
            refine ⟨by simp [star]; omega, t0 + 1, ?_,
              (ih t0 ht0_lt).2 ⟨[], [], 0, rfl, hu', rfl, fun h => by omega⟩⟩
            rw [hstep]
            exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨t0, ht0, rfl⟩))
          | cons vc vs =>
            obtain ⟨_, ht0acc⟩ := hu'
            obtain ⟨u2, v2, k', hv_eq, hu2_ne, ⟨s0, hs0, hu2⟩, hv2⟩ :=
              AcceptsPow_split_nonempty n k (vc :: vs) (List.cons_ne_nil _ _) hv
            have hhit : (n.step s hs (n.partition.classify c) (n.partition.classify_lt c)).any
                (fun t => if ht : t < n.numStates then n.accept[t]'(by rw [n.accept_size]; exact ht) else false) = true :=
              List.any_eq_true.2 ⟨t0, ht0, by simp [ht0_lt, ht0acc]⟩
            refine ⟨by simp [star]; omega, s0 + 1, ?_,
              (ih s0 (n.start_lt s0 hs0)).2 ⟨u2, v2, k', hv_eq, hu2, hv2, fun _ => hu2_ne⟩⟩
            rw [hstep]
            exact List.mem_append.2 (Or.inr (by simp [hhit, hs0]))
        | cons c2 u2 =>
          subst hcs
          refine ⟨by simp [star]; omega, t0 + 1, ?_,
            (ih t0 ht0_lt).2 ⟨c2 :: u2, v, k, rfl, hu', hv, fun _ => List.cons_ne_nil _ _⟩⟩
          rw [hstep]
          exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨t0, ht0, rfl⟩))

theorem Accepts_star (n : NFA) (w : List Char) :
    (star n).Accepts w ↔ ∃ k, n.AcceptsPow k w := by
  cases w with
  | nil =>
    constructor
    · intro _; exact ⟨0, rfl⟩
    · intro _; exact ⟨0, List.mem_cons_self .., by simp [star], by simp [star]⟩
  | cons c cs =>
    constructor
    · rintro ⟨s, hs, hacc⟩
      rcases List.mem_cons.1 hs with rfl | hs'
      · obtain ⟨_, t, ht, _⟩ := hacc
        simp [step, star] at ht
      · obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 hs'
        obtain ⟨u, v, k, heq, hu, hv, _⟩ := (AcceptsFrom_star_nonzero n (c :: cs) s0 (n.start_lt s0 hs0)).1 hacc
        exact ⟨k + 1, u, v, heq, ⟨s0, hs0, hu⟩, hv⟩
    · rintro ⟨k, hk⟩
      obtain ⟨u, v, k', heq, hu_ne, ⟨s0, hs0, hu⟩, hv⟩ :=
        AcceptsPow_split_nonempty n k (c :: cs) (List.cons_ne_nil _ _) hk
      refine ⟨s0 + 1, List.mem_cons_of_mem _ (List.mem_map.2 ⟨s0, hs0, rfl⟩), ?_⟩
      exact (AcceptsFrom_star_nonzero n (c :: cs) s0 (n.start_lt s0 hs0)).2
        ⟨u, v, k', heq, hu, hv, fun _ => hu_ne⟩

/-- Exact `k`-fold repetition `n^k`, bundling its partition equality. -/
def repeatExactAux (n : NFA) : Nat → { m : NFA // m.partition = n.partition }
  | 0 => ⟨NFA.empty n.partition, rfl⟩
  | k + 1 =>
    let rest := repeatExactAux n k
    ⟨NFA.seq n rest.1 rest.2.symm, rfl⟩

def repeatExact (n : NFA) (k : Nat) : NFA := (repeatExactAux n k).1

theorem repeatExact_partition (n : NFA) (k : Nat) : (repeatExact n k).partition = n.partition :=
  (repeatExactAux n k).2

theorem Accepts_repeatExact (n : NFA) (k : Nat) (w : List Char) :
    (repeatExact n k).Accepts w ↔ n.AcceptsPow k w := by
  induction k generalizing w with
  | zero => exact Accepts_empty n.partition w
  | succ k ih =>
    change (NFA.seq n (repeatExact n k) (repeatExact_partition n k).symm).Accepts w ↔ _
    rw [Accepts_seq]
    simp only [AcceptsPow]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩; exact ⟨u, v, rfl, hu, (ih v).1 hv⟩
    · rintro ⟨u, v, rfl, hu, hv⟩; exact ⟨u, v, rfl, hu, (ih v).2 hv⟩

/-- Optional `0` to `k` repetitions `n^{0..k}`, bundling its partition equality. -/
def repeatUpToAux (n : NFA) : Nat → { m : NFA // m.partition = n.partition }
  | 0 => ⟨NFA.empty n.partition, rfl⟩
  | k + 1 =>
    let opt := NFA.alt (NFA.empty n.partition) n rfl
    let rest := repeatUpToAux n k
    ⟨NFA.seq opt rest.1 rest.2.symm, rfl⟩

def repeatUpTo (n : NFA) (k : Nat) : NFA := (repeatUpToAux n k).1

theorem repeatUpTo_partition (n : NFA) (k : Nat) : (repeatUpTo n k).partition = n.partition :=
  (repeatUpToAux n k).2

theorem Accepts_repeatUpTo (n : NFA) (k : Nat) (w : List Char) :
    (repeatUpTo n k).Accepts w ↔ ∃ j ≤ k, n.AcceptsPow j w := by
  induction k generalizing w with
  | zero =>
    change (NFA.empty n.partition).Accepts w ↔ _
    rw [Accepts_empty]
    constructor
    · intro rfl; exact ⟨0, Nat.le_refl _, rfl⟩
    · rintro ⟨j, hj, h⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact h
  | succ k ih =>
    have hseq := Accepts_seq (NFA.alt (NFA.empty n.partition) n rfl) (repeatUpTo n k)
      (repeatUpTo_partition n k).symm w
    change (NFA.seq (NFA.alt (NFA.empty n.partition) n rfl) (repeatUpTo n k)
      (repeatUpTo_partition n k).symm).Accepts w ↔ _
    rw [hseq]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      have hu' := (Accepts_alt (NFA.empty n.partition) n rfl u).1 hu
      obtain ⟨j, hj, hvj⟩ := (ih v).1 hv
      rcases hu' with hu0 | hu1
      · rw [Accepts_empty] at hu0; subst hu0
        exact ⟨j, by omega, hvj⟩
      · exact ⟨j + 1, by omega, u, v, rfl, hu1, hvj⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero =>
        simp only [AcceptsPow] at h; subst h
        exact ⟨[], [], rfl, (Accepts_alt (NFA.empty n.partition) n rfl []).2
          (Or.inl ((Accepts_empty n.partition []).2 rfl)),
          (ih []).2 ⟨0, Nat.zero_le _, rfl⟩⟩
      | succ j' =>
        obtain ⟨u, v, rfl, hu, hv⟩ := h
        exact ⟨u, v, rfl, (Accepts_alt (NFA.empty n.partition) n rfl u).2 (Or.inr hu),
          (ih v).2 ⟨j', by omega, hv⟩⟩

/-- General repetition matching `Regex.rep`: `min` mandatory rounds plus optional rounds. -/
def repeatRange (n : NFA) (min : Nat) (max : Option Nat) : NFA :=
  match max with
  | none => NFA.seq (repeatExact n min) (star n) (by rw [repeatExact_partition]; rfl)
  | some m => NFA.seq (repeatExact n min) (repeatUpTo n (m - min))
      (by rw [repeatExact_partition, repeatUpTo_partition])

theorem repeatRange_partition (n : NFA) (min : Nat) (max : Option Nat) :
    (repeatRange n min max).partition = n.partition := by
  cases max <;> simp [repeatRange, seq, repeatExact_partition]

theorem Accepts_repeatRange (n : NFA) (min : Nat) (max : Option Nat) (w : List Char) :
    (repeatRange n min max).Accepts w ↔
      ∃ k, min ≤ k ∧ (∀ m, max = some m → k ≤ Nat.max min m) ∧ n.AcceptsPow k w := by
  cases max with
  | none =>
    simp only [repeatRange]
    rw [Accepts_seq]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      rw [Accepts_repeatExact] at hu
      obtain ⟨j, hj⟩ := (Accepts_star n v).1 hv
      refine ⟨min + j, by omega, ?_, (AcceptsPow_add n min j _).2 ⟨u, v, rfl, hu, hj⟩⟩
      intro _ h; cases h
    · rintro ⟨k, hk, _, hpow⟩
      have hkeq : k = min + (k - min) := by omega
      rw [hkeq, AcceptsPow_add] at hpow
      obtain ⟨u, v, rfl, hu, hv⟩ := hpow
      exact ⟨u, v, rfl, (Accepts_repeatExact n min u).2 hu, (Accepts_star n v).2 ⟨k - min, hv⟩⟩
  | some m =>
    simp only [repeatRange]
    rw [Accepts_seq]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      rw [Accepts_repeatExact] at hu
      obtain ⟨j, hj, hvj⟩ := (Accepts_repeatUpTo n (m - min) v).1 hv
      refine ⟨min + j, by omega, ?_, (AcceptsPow_add n min j _).2 ⟨u, v, rfl, hu, hvj⟩⟩
      intro m' hm'; cases hm'; simp only [Nat.max_def]; split <;> omega
    · rintro ⟨k, hk, hmax, hpow⟩
      have hkm : k ≤ Nat.max min m := hmax m rfl
      have hkeq : k = min + (k - min) := by omega
      rw [hkeq, AcceptsPow_add] at hpow
      obtain ⟨u, v, rfl, hu, hv⟩ := hpow
      have hsub : k - min ≤ m - min := by simp only [Nat.max_def] at hkm; split at hkm <;> omega
      exact ⟨u, v, rfl, (Accepts_repeatExact n min u).2 hu,
        (Accepts_repeatUpTo n (m - min) v).2 ⟨k - min, hsub, hv⟩⟩

end NFA

/-! ## 5. Verified `Regex` Compiler (`ofRegex`) and Soundness -/

namespace RegexDFA

/-- Whether a `Regex` contains no `bol` (`^`) or `eol` (`$`) anchors. -/
def anchorFree : Regex → Bool
  | .empty => true
  | .lit _ => true
  | .cls _ _ => true
  | .bol => false
  | .eol => false
  | .seq a b => anchorFree a && anchorFree b
  | .alt a b => anchorFree a && anchorFree b
  | .rep r _ _ _ => anchorFree r
  | .group _ r => anchorFree r

/-- Single-character class predicate matching `Regex.run` for `.cls`. -/
def clsMatch (nocase negated : Bool) (ranges : List (Nat × Nat)) (c : Char) : Bool :=
  let found := Regex.inRanges ranges c.toNat || (nocase && Regex.inRanges ranges (Regex.swapCase c.toNat))
  found != negated

/-- `k`-fold concatenation of a word predicate `P`. -/
def PowPred (P : List Char → Prop) : Nat → List Char → Prop
  | 0, w => w = []
  | k + 1, w => ∃ u v, w = u ++ v ∧ P u ∧ PowPred P k v

theorem PowPred_split_nonempty {P : List Char → Prop} :
    ∀ (k : Nat) (w : List Char), w ≠ [] → PowPred P k w →
      ∃ u v k', w = u ++ v ∧ u ≠ [] ∧ P u ∧ k' < k ∧ PowPred P k' v
  | 0, _, hne, h => absurd h hne
  | k + 1, w, hne, ⟨u, v, heq, hu, hv⟩ => by
    cases u with
    | nil =>
      simp only [List.nil_append] at heq
      subst heq
      obtain ⟨u', v', k', heq', hu', hp', hlt, hv'⟩ := PowPred_split_nonempty k w hne hv
      exact ⟨u', v', k', heq', hu', hp', Nat.lt_succ_of_lt hlt, hv'⟩
    | cons c u' =>
      exact ⟨c :: u', v, k, heq, List.cons_ne_nil _ _, hu, Nat.lt_succ_self k, hv⟩

/-- Pure language semantics for anchor-free `Regex`. -/
def Matches (nocase : Bool) : Regex → List Char → Prop
  | .empty, w => w = []
  | .lit text, w => Regex.matchLit nocase text.toList w = some []
  | .cls negated ranges, w => ∃ c, w = [c] ∧ clsMatch nocase negated ranges c = true
  | .bol, _ => False
  | .eol, _ => False
  | .seq a b, w => ∃ u v, w = u ++ v ∧ Matches nocase a u ∧ Matches nocase b v
  | .alt a b, w => Matches nocase a w ∨ Matches nocase b w
  | .rep r min max _, w =>
      ∃ k, min ≤ k ∧ (∀ m, max = some m → k ≤ Nat.max min m) ∧ PowPred (Matches nocase r) k w
  | .group _ r, w => Matches nocase r w

/-! ### Linking `Regex.run` to `Matches` for Anchor-Free Regexes -/

theorem matchLit_append (nocase : Bool) :
    ∀ (pat v z : List Char),
      Regex.matchLit nocase pat (v ++ z) = some z ↔ Regex.matchLit nocase pat v = some []
  | [], v, z => by simp [Regex.matchLit]
  | c :: cs, [], z => by
    simp only [List.nil_append, Regex.matchLit]
    constructor
    · intro h
      cases z with
      | nil => simp [Regex.matchLit] at h
      | cons d zs =>
        simp only [Regex.matchLit] at h
        split at h
        · have hlen : ∀ (p s r : List Char), Regex.matchLit nocase p s = some r → r.length ≤ s.length := by
            intro p
            induction p with
            | nil => intro s r hr; simp [Regex.matchLit] at hr; subst hr; exact Nat.le_refl _
            | cons x xs ih =>
              intro s r hr
              cases s with
              | nil => simp [Regex.matchLit] at hr
              | cons y ys =>
                simp only [Regex.matchLit] at hr
                split at hr
                · have := ih ys r hr; simp; omega
                · cases hr
          have := hlen cs zs (d :: zs) h
          simp at this
          omega
        · cases h
    · intro h; cases h
  | c :: cs, d :: vs, z => by
    simp only [List.cons_append, Regex.matchLit]
    by_cases hcd : Regex.sameChar nocase c d = true
    · simp only [ite_eq_left hcd]
      exact matchLit_append nocase cs vs z
    · simp [hcd]

theorem matchLit_suffix (nocase : Bool) :
    ∀ (pat s z : List Char),
      Regex.matchLit nocase pat s = some z → ∃ v, s = v ++ z ∧ Regex.matchLit nocase pat v = some []
  | [], s, z, h => by simp [Regex.matchLit] at h; subst h; exact ⟨[], rfl, rfl⟩
  | c :: cs, [], _, h => by simp [Regex.matchLit] at h
  | c :: cs, d :: rest, z, h => by
    simp only [Regex.matchLit] at h
    by_cases hcd : Regex.sameChar nocase c d = true
    · rw [ite_eq_left hcd] at h
      obtain ⟨v, rfl, hv⟩ := matchLit_suffix nocase cs rest z h
      exact ⟨d :: v, rfl, by simp [Regex.matchLit, hcd, hv]⟩
    · rw [ite_eq_right hcd] at h; cases h

theorem iterate_iff (step : Regex.Pos → List Regex.Pos) (P : List Char → Prop)
    (hsound : ∀ (p q : Regex.Pos), q ∈ step p → ∃ u, p.rest = u ++ q.rest ∧ P u)
    (hcomp : ∀ (p : Regex.Pos) (u z : List Char), p.rest = u ++ z → P u → ∃ q ∈ step p, q.rest = z)
    (greedy : Bool) :
    ∀ (fuel min : Nat) (max : Option Nat) (p : Regex.Pos) (z : List Char),
      min + p.rest.length + 1 ≤ fuel →
      ((∃ q ∈ Regex.iterate step greedy fuel min max p, q.rest = z) ↔
        ∃ v, p.rest = v ++ z ∧
          ∃ k, min ≤ k ∧ (∀ m, max = some m → k ≤ Nat.max min m) ∧ PowPred P k v) := by
  intro fuel
  induction fuel with
  | zero => intro min _ p _ hfuel; omega
  | succ fuel ih =>
    intro min max p z hfuel
    cases min with
    | succ min' =>
      simp only [Regex.iterate, List.mem_flatMap]
      constructor
      · rintro ⟨q, ⟨p1, hp1, hq⟩, hqz⟩
        obtain ⟨u, hprest, hPu⟩ := hsound p p1 hp1
        have hlen : p1.rest.length ≤ p.rest.length := by rw [hprest]; simp
        obtain ⟨v1, hp1rest, k, hkmin, hkmax, hpow⟩ :=
          (ih min' (max.map (· - 1)) p1 z (by omega)).1 ⟨q, hq, hqz⟩
        refine ⟨u ++ v1, by rw [hprest, hp1rest, List.append_assoc], k + 1, by omega, ?_, u, v1, rfl, hPu, hpow⟩
        intro m hm
        have h1 := hkmax (m - 1) (by rw [hm]; rfl)
        simp only [Nat.max_def] at h1 ⊢
        split at h1 <;> split <;> omega
      · rintro ⟨v, hvrest, k, hkmin, hkmax, hpow⟩
        cases k with
        | zero => omega
        | succ k' =>
          obtain ⟨u, v1, rfl, hPu, hpow1⟩ := hpow
          obtain ⟨p1, hp1, hp1rest⟩ := hcomp p u (v1 ++ z) (by rw [hvrest, List.append_assoc]) hPu
          have hlen : p1.rest.length ≤ p.rest.length := by
            rw [hvrest, hp1rest]; simp
          have hmax' : ∀ m, max.map (· - 1) = some m → k' ≤ Nat.max min' m := by
            intro m hm
            cases max with
            | none => cases hm
            | some m0 =>
              simp only [Option.map_some, Option.some.injEq] at hm
              subst hm
              have h1 := hkmax m0 rfl
              simp only [Nat.max_def] at h1 ⊢
              split at h1 <;> split <;> omega
          obtain ⟨q, hq, hqz⟩ :=
            (ih min' (max.map (· - 1)) p1 z (by omega)).2 ⟨v1, hp1rest, k', by omega, hmax', hpow1⟩
          exact ⟨q, ⟨p1, hp1, hq⟩, hqz⟩
    | zero =>
      cases max with
      | some m =>
        cases m with
        | zero =>
          simp only [Regex.iterate, List.mem_singleton]
          constructor
          · rintro ⟨q, rfl, rfl⟩
            exact ⟨[], rfl, 0, Nat.le_refl _, fun m hm => by cases hm; simp, rfl⟩
          · rintro ⟨v, hvrest, k, _, hkmax, hpow⟩
            have hk0 : k = 0 := by have := hkmax 0 rfl; simp at this; omega
            subst hk0
            simp only [PowPred] at hpow; subst hpow
            exact ⟨p, rfl, by simpa using hvrest⟩
        | succ m' =>
          have hmem_greedy : ∀ (more : List Regex.Pos) (q : Regex.Pos),
              q ∈ (if greedy then more ++ [p] else p :: more) ↔ q = p ∨ q ∈ more := by
            intro more q
            cases greedy <;> simp [List.mem_append, List.mem_cons] <;> grind
          have hiter : Regex.iterate step greedy (fuel + 1) 0 (some (m' + 1)) p =
              let more := (step p).flatMap fun q =>
                if Nat.blt q.rest.length p.rest.length then
                  Regex.iterate step greedy fuel 0 ((some (m' + 1)).map (· - 1)) q
                else []
              if greedy then more ++ [p] else p :: more := rfl
          rw [hiter]
          constructor
          · rintro ⟨q, hq, hqz⟩
            rw [hmem_greedy] at hq
            rcases hq with rfl | hqmore
            · exact ⟨[], by rw [hqz]; simp, 0, Nat.zero_le _, fun _ hm => by cases hm; simp, rfl⟩
            · simp only [List.mem_flatMap] at hqmore
              obtain ⟨p1, hp1, hq1⟩ := hqmore
              by_cases hlt : p1.rest.length < p.rest.length
              · have hblt : Nat.blt p1.rest.length p.rest.length = true := by
                  simp [Nat.blt]; omega
                rw [ite_eq_left hblt] at hq1
                obtain ⟨u, hprest, hPu⟩ := hsound p p1 hp1
                obtain ⟨v1, hp1rest, k, _, hkmax, hpow⟩ :=
                  (ih 0 ((some (m' + 1)).map (· - 1)) p1 z (by omega)).1 ⟨q, hq1, hqz⟩
                refine ⟨u ++ v1, by rw [hprest, hp1rest, List.append_assoc], k + 1, Nat.zero_le _, ?_,
                  u, v1, rfl, hPu, hpow⟩
                intro m0 hm0; cases hm0
                have h1 := hkmax m' rfl
                simp at h1 ⊢; omega
              · have hblt : Nat.blt p1.rest.length p.rest.length = false := by
                  cases hb : Nat.blt p1.rest.length p.rest.length
                  · rfl
                  · simp [Nat.blt] at hb; omega
                simp [hblt] at hq1
          · rintro ⟨v, hvrest, k, _, hkmax, hpow⟩
            cases v with
            | nil =>
              refine ⟨p, (hmem_greedy _ p).2 (Or.inl rfl), by simpa using hvrest⟩
            | cons vc vs =>
              obtain ⟨u, v1, k', hveq, hune, hPu, hklt, hpow1⟩ :=
                PowPred_split_nonempty k (vc :: vs) (List.cons_ne_nil _ _) hpow
              obtain ⟨p1, hp1, hp1rest⟩ := hcomp p u (v1 ++ z) (by rw [hvrest, hveq, List.append_assoc]) hPu
              have hlt : p1.rest.length < p.rest.length := by
                rw [hvrest, hveq, hp1rest]
                cases u with
                | nil => exact absurd rfl hune
                | cons _ _ => simp; omega
              have hblt : Nat.blt p1.rest.length p.rest.length = true := by
                simp [Nat.blt]; omega
              have hkmax' : ∀ m0, (some (m' + 1)).map (· - 1) = some m0 → k' ≤ Nat.max 0 m0 := by
                intro m0 hm0
                simp only [Option.map_some, Option.some.injEq] at hm0
                have h1 := hkmax (m' + 1) rfl
                simp at h1 ⊢; omega
              obtain ⟨q, hq, hqz⟩ :=
                (ih 0 ((some (m' + 1)).map (· - 1)) p1 z (by omega)).2 ⟨v1, hp1rest, k', Nat.zero_le _, hkmax', hpow1⟩
              refine ⟨q, (hmem_greedy _ q).2 (Or.inr (List.mem_flatMap.2 ⟨p1, hp1, ?_⟩)), hqz⟩
              rw [ite_eq_left hblt]
              exact hq
      | none =>
        have hmem_greedy : ∀ (more : List Regex.Pos) (q : Regex.Pos),
            q ∈ (if greedy then more ++ [p] else p :: more) ↔ q = p ∨ q ∈ more := by
          intro more q
          cases greedy <;> simp [List.mem_append, List.mem_cons] <;> grind
        have hiter : Regex.iterate step greedy (fuel + 1) 0 none p =
            let more := (step p).flatMap fun q =>
              if Nat.blt q.rest.length p.rest.length then
                Regex.iterate step greedy fuel 0 none q
              else []
            if greedy then more ++ [p] else p :: more := rfl
        rw [hiter]
        constructor
        · rintro ⟨q, hq, hqz⟩
          rw [hmem_greedy] at hq
          rcases hq with rfl | hqmore
          · exact ⟨[], by rw [hqz]; simp, 0, Nat.zero_le _, fun _ h => False.elim (by cases h), rfl⟩
          · simp only [List.mem_flatMap] at hqmore
            obtain ⟨p1, hp1, hq1⟩ := hqmore
            by_cases hlt : p1.rest.length < p.rest.length
            · have hblt : Nat.blt p1.rest.length p.rest.length = true := by
                simp [Nat.blt]; omega
              rw [ite_eq_left hblt] at hq1
              obtain ⟨u, hprest, hPu⟩ := hsound p p1 hp1
              obtain ⟨v1, hp1rest, k, _, _, hpow⟩ :=
                (ih 0 none p1 z (by omega)).1 ⟨q, hq1, hqz⟩
              exact ⟨u ++ v1, by rw [hprest, hp1rest, List.append_assoc], k + 1, Nat.zero_le _,
                fun _ h => False.elim (by cases h), u, v1, rfl, hPu, hpow⟩
            · have hblt : Nat.blt p1.rest.length p.rest.length = false := by
                cases hb : Nat.blt p1.rest.length p.rest.length
                · rfl
                · simp [Nat.blt] at hb; omega
              simp [hblt] at hq1
        · rintro ⟨v, hvrest, k, _, _, hpow⟩
          cases v with
          | nil =>
            refine ⟨p, (hmem_greedy _ p).2 (Or.inl rfl), by simpa using hvrest⟩
          | cons vc vs =>
            obtain ⟨u, v1, k', hveq, hune, hPu, _, hpow1⟩ :=
              PowPred_split_nonempty k (vc :: vs) (List.cons_ne_nil _ _) hpow
            obtain ⟨p1, hp1, hp1rest⟩ := hcomp p u (v1 ++ z) (by rw [hvrest, hveq, List.append_assoc]) hPu
            have hlt : p1.rest.length < p.rest.length := by
              rw [hvrest, hveq, hp1rest]
              cases u with
              | nil => exact absurd rfl hune
              | cons _ _ => simp; omega
            have hblt : Nat.blt p1.rest.length p.rest.length = true := by
              simp [Nat.blt]; omega
            obtain ⟨q, hq, hqz⟩ :=
              (ih 0 none p1 z (by omega)).2 ⟨v1, hp1rest, k', Nat.zero_le _,
                fun _ h => False.elim (by cases h), hpow1⟩
            refine ⟨q, (hmem_greedy _ q).2 (Or.inr (List.mem_flatMap.2 ⟨p1, hp1, ?_⟩)), hqz⟩
            rw [ite_eq_left hblt]
            exact hq

theorem run_anchorFree_iff (nocase : Bool) :
    ∀ (r : Regex), anchorFree r = true →
      ∀ (p : Regex.Pos) (z : List Char),
        (∃ q ∈ Regex.run nocase r p, q.rest = z) ↔
          ∃ v, p.rest = v ++ z ∧ Matches nocase r v := by
  intro r
  induction r with
  | empty =>
    intro _ p z
    simp only [Regex.run, List.mem_singleton, Matches]
    constructor
    · rintro ⟨q, rfl, rfl⟩; exact ⟨[], rfl, rfl⟩
    · rintro ⟨_, h, rfl⟩; exact ⟨p, rfl, by simpa using h⟩
  | lit text =>
    intro _ p z
    simp only [Regex.run, Matches]
    cases htl : text.toList with
    | nil =>
      simp only [List.mem_singleton, Regex.matchLit]
      constructor
      · rintro ⟨q, rfl, rfl⟩; exact ⟨[], rfl, rfl⟩
      · rintro ⟨v, h, hv⟩; simp at hv; subst hv; exact ⟨p, rfl, by simpa using h⟩
    | cons c cs =>
      dsimp only
      constructor
      · rintro ⟨q, hq, hqz⟩
        cases hm : Regex.matchLit nocase (c :: cs) p.rest with
        | none => rw [hm] at hq; cases hq
        | some rest =>
          rw [hm] at hq
          simp only [List.mem_singleton] at hq
          subst hq; dsimp at hqz; subst hqz
          exact matchLit_suffix nocase (c :: cs) p.rest rest hm
      · rintro ⟨v, hvrest, hv⟩
        have hm := (matchLit_append nocase (c :: cs) v z).2 hv
        rw [← hvrest] at hm
        rw [hm]
        exact ⟨{ p with rest := z, atStart := false }, List.mem_singleton.2 rfl, rfl⟩
  | cls negated ranges =>
    intro _ p z
    simp only [Regex.run, Matches]
    cases hp : p.rest with
    | nil =>
      simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_exists, not_and]
      intro v hv c hc; subst hc; cases hv
    | cons c rest =>
      by_cases hm : clsMatch nocase negated ranges c = true
      · have hcond : ((Regex.inRanges ranges c.toNat ||
            (nocase && Regex.inRanges ranges (Regex.swapCase c.toNat))) != negated) = true := hm
        simp only [ite_eq_left hcond, List.mem_singleton]
        constructor
        · rintro ⟨q, rfl, hqz⟩; dsimp at hqz; subst hqz
          exact ⟨[c], rfl, c, rfl, hm⟩
        · rintro ⟨v, hvrest, c', rfl, _⟩
          injection hvrest with hc hr
          exact ⟨{ p with rest := rest, atStart := false }, rfl, by simpa using hr⟩
      · have hcond : ((Regex.inRanges ranges c.toNat ||
            (nocase && Regex.inRanges ranges (Regex.swapCase c.toNat))) != negated) = false := by
          cases hb : clsMatch nocase negated ranges c
          · exact hb
          · exact absurd hb hm
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_and, exists_false,
          false_iff, not_exists, not_and]
        intro v hvrest c' hvc' hc'
        subst hvc'
        injection hvrest with hc _
        subst hc
        exact absurd hc' hm
  | bol => intro h; simp [anchorFree] at h
  | eol => intro h; simp [anchorFree] at h
  | seq a b iha ihb =>
    intro haf p z
    simp only [anchorFree, Bool.and_eq_true] at haf
    simp only [Regex.run, List.mem_flatMap, Matches]
    constructor
    · rintro ⟨q, ⟨p1, hp1, hq⟩, hqz⟩
      obtain ⟨v1, hp1rest, ha⟩ := (iha haf.1 p p1.rest).1 ⟨p1, hp1, rfl⟩
      obtain ⟨v2, hp2rest, hb⟩ := (ihb haf.2 p1 z).1 ⟨q, hq, hqz⟩
      exact ⟨v1 ++ v2, by rw [hp1rest, hp2rest, List.append_assoc], v1, v2, rfl, ha, hb⟩
    · rintro ⟨v, hvrest, v1, v2, rfl, ha, hb⟩
      obtain ⟨p1, hp1, hp1rest⟩ := (iha haf.1 p (v2 ++ z)).2 ⟨v1, by rw [hvrest, List.append_assoc], ha⟩
      obtain ⟨q, hq, hqz⟩ := (ihb haf.2 p1 z).2 ⟨v2, hp1rest, hb⟩
      exact ⟨q, ⟨p1, hp1, hq⟩, hqz⟩
  | alt a b iha ihb =>
    intro haf p z
    simp only [anchorFree, Bool.and_eq_true] at haf
    simp only [Regex.run, List.mem_append, Matches]
    constructor
    · rintro ⟨q, hqa | hqb, hqz⟩
      · obtain ⟨v, hv, ha⟩ := (iha haf.1 p z).1 ⟨q, hqa, hqz⟩
        exact ⟨v, hv, Or.inl ha⟩
      · obtain ⟨v, hv, hb⟩ := (ihb haf.2 p z).1 ⟨q, hqb, hqz⟩
        exact ⟨v, hv, Or.inr hb⟩
    · rintro ⟨v, hv, ha | hb⟩
      · obtain ⟨q, hq, hqz⟩ := (iha haf.1 p z).2 ⟨v, hv, ha⟩
        exact ⟨q, Or.inl hq, hqz⟩
      · obtain ⟨q, hq, hqz⟩ := (ihb haf.2 p z).2 ⟨v, hv, hb⟩
        exact ⟨q, Or.inr hq, hqz⟩
  | rep r min max greedy ihr =>
    intro haf p z
    simp only [anchorFree] at haf
    simp only [Regex.run, Matches]
    exact iterate_iff (Regex.run nocase r) (Matches nocase r)
      (fun p1 q hq => (ihr haf p1 q.rest).1 ⟨q, hq, rfl⟩)
      (fun p1 u z' hp1 hu => (ihr haf p1 z').2 ⟨u, hp1, hu⟩)
      greedy (min + p.rest.length + 1) min max p z (Nat.le_refl _)
  | group _ r ihr =>
    intro haf p z
    simp only [anchorFree] at haf
    simp only [Regex.run, List.mem_map, Matches]
    constructor
    · rintro ⟨q, ⟨q0, hq0, rfl⟩, hqz⟩
      exact (ihr haf p z).1 ⟨q0, hq0, hqz⟩
    · intro h
      obtain ⟨q0, hq0, hqz⟩ := (ihr haf p z).2 h
      exact ⟨{ q0 with captures := _ }, ⟨q0, hq0, rfl⟩, hqz⟩

/-! ### Partition Bounds Collection for `Regex` -/

/-- Bounds needed for a single character, plus its swapped case if `nocase = true`. -/
def sameCharBounds (nocase : Bool) (c : Char) : List Char :=
  CharPartition.charBounds c ++
  if nocase then CharPartition.rangeBounds (Regex.swapCase c.toNat) (Regex.swapCase c.toNat) else []

/-- Bounds needed for a character range `(lo, hi)`, plus case-swapped sub-ranges if `nocase = true`. -/
def clsRangeBounds (nocase : Bool) (r : Nat × Nat) : List Char :=
  CharPartition.rangeBounds r.1 r.2 ++
  if nocase then
    -- Swapped image of `[r.1, r.2] ∩ [65, 90]` shifted by +32, and `[r.1, r.2] ∩ [97, 122]` shifted by -32,
    -- plus the ASCII letter interval boundaries themselves so `swapCase` is uniform per class.
    CharPartition.rangeBounds 65 90 ++
    CharPartition.rangeBounds 97 122 ++
    (if Nat.max r.1 65 ≤ Nat.min r.2 90 then
      CharPartition.rangeBounds (Nat.max r.1 65 + 32) (Nat.min r.2 90 + 32) else []) ++
    (if Nat.max r.1 97 ≤ Nat.min r.2 122 then
      CharPartition.rangeBounds (Nat.max r.1 97 - 32) (Nat.min r.2 122 - 32) else [])
  else []

/-- Collect all boundary characters needed for `r` so every character predicate is class-invariant. -/
def collectBounds (nocase : Bool) : Regex → List Char
  | .empty => []
  | .lit text => text.toList.flatMap (sameCharBounds nocase)
  | .cls _ ranges => ranges.flatMap (clsRangeBounds nocase)
  | .bol => []
  | .eol => CharPartition.charBounds '\n'
  | .seq a b => collectBounds nocase a ++ collectBounds nocase b
  | .alt a b => collectBounds nocase a ++ collectBounds nocase b
  | .rep r _ _ _ => collectBounds nocase r
  | .group _ r => collectBounds nocase r

theorem sameChar_invariant (p : CharPartition) (nocase : Bool) (target c : Char)
    (hsub : ∀ b ∈ sameCharBounds nocase target, 0 < b.toNat → b ∈ p.bounds) :
    Regex.sameChar nocase target (p.rep (p.classify c)) = Regex.sameChar nocase target c := by
  have h1 := CharPartition.range_invariant p target.toNat target.toNat
    (fun b hb hb0 => hsub b (List.mem_append.2 (Or.inl hb)) hb0) c
  simp only at h1
  cases nocase with
  | false =>
    simp only [Regex.sameChar, Bool.false_eq_true, ↓reduceIte]
    have hiff : target.toNat = (p.rep (p.classify c)).toNat ↔ target.toNat = c.toNat := by omega
    cases hb1 : Nat.beq target.toNat (p.rep (p.classify c)).toNat <;>
    cases hb2 : Nat.beq target.toNat c.toNat <;>
      simp_all [Nat.beq_eq]
  | true =>
    have h2 := CharPartition.range_invariant p (Regex.swapCase target.toNat) (Regex.swapCase target.toNat)
      (fun b hb hb0 => hsub b (List.mem_append.2 (Or.inr (by simpa using hb))) hb0) c
    simp only at h2
    have hlow : ∀ x y : Nat,
        Regex.lowerCode x = Regex.lowerCode y ↔ y = x ∨ y = Regex.swapCase x := by
      intro x y
      unfold Regex.lowerCode Regex.swapCase
      simp only [Nat.ble_eq, Bool.and_eq_true]
      repeat (split <;> try omega)
      all_goals omega
    have hiff : Regex.lowerCode target.toNat = Regex.lowerCode (p.rep (p.classify c)).toNat ↔
        Regex.lowerCode target.toNat = Regex.lowerCode c.toNat := by
      rw [hlow target.toNat (p.rep (p.classify c)).toNat, hlow target.toNat c.toNat]
      omega
    simp only [Regex.sameChar, ↓reduceIte]
    by_cases heq : Regex.lowerCode target.toNat = Regex.lowerCode c.toNat
    · have heq' : Regex.lowerCode target.toNat = Regex.lowerCode (p.rep (p.classify c)).toNat := hiff.2 heq
      rw [← heq', ← heq]
    · have heq' : Regex.lowerCode target.toNat ≠ Regex.lowerCode (p.rep (p.classify c)).toNat :=
        fun h => heq (hiff.1 h)
      have hb1 : Nat.beq (Regex.lowerCode target.toNat) (Regex.lowerCode (p.rep (p.classify c)).toNat) = false := by
        cases hb : Nat.beq (Regex.lowerCode target.toNat) (Regex.lowerCode (p.rep (p.classify c)).toNat)
        · rfl
        · rw [Nat.beq_eq] at hb; exact absurd hb heq'
      have hb2 : Nat.beq (Regex.lowerCode target.toNat) (Regex.lowerCode c.toNat) = false := by
        cases hb : Nat.beq (Regex.lowerCode target.toNat) (Regex.lowerCode c.toNat)
        · rfl
        · rw [Nat.beq_eq] at hb; exact absurd hb heq
      rw [hb1, hb2]

theorem inRanges_swapCase_invariant (p : CharPartition) (rng : Nat × Nat) (c : Char)
    (hsub : ∀ b ∈ clsRangeBounds true rng, 0 < b.toNat → b ∈ p.bounds) :
    (rng.1 ≤ Regex.swapCase (p.rep (p.classify c)).toNat ∧
     Regex.swapCase (p.rep (p.classify c)).toNat ≤ rng.2) ↔
    (rng.1 ≤ Regex.swapCase c.toNat ∧ Regex.swapCase c.toNat ≤ rng.2) := by
  have hOwn := CharPartition.range_invariant p rng.1 rng.2
    (fun b hb hb0 => hsub b (by simp [clsRangeBounds, hb]) hb0) c
  have hUp := CharPartition.range_invariant p 65 90
    (fun b hb hb0 => hsub b (by simp [clsRangeBounds, hb]) hb0) c
  have hLo := CharPartition.range_invariant p 97 122
    (fun b hb hb0 => hsub b (by simp [clsRangeBounds, hb]) hb0) c
  simp only at hOwn hUp hLo
  by_cases hcUp : 65 ≤ c.toNat ∧ c.toNat ≤ 90
  · have hrUp : 65 ≤ (p.rep (p.classify c)).toNat ∧ (p.rep (p.classify c)).toNat ≤ 90 := hUp.2 hcUp
    have hsc : Regex.swapCase c.toNat = c.toNat + 32 := by
      unfold Regex.swapCase; simp [Nat.ble_eq, hcUp.1, hcUp.2]
    have hsr : Regex.swapCase (p.rep (p.classify c)).toNat = (p.rep (p.classify c)).toNat + 32 := by
      unfold Regex.swapCase; simp [Nat.ble_eq, hrUp.1, hrUp.2]
    rw [hsc, hsr]
    by_cases hov : Nat.max rng.1 97 ≤ Nat.min rng.2 122
    · have hS := CharPartition.range_invariant p (Nat.max rng.1 97 - 32) (Nat.min rng.2 122 - 32)
        (fun b hb hb0 => hsub b (by simp [clsRangeBounds, hov, hb]) hb0) c
      simp only [Nat.max_def, Nat.min_def] at hS hov
      split at hS <;> split at hS <;> omega
    · simp only [Nat.max_def, Nat.min_def] at hov
      split at hov <;> split at hov <;> omega
  · by_cases hcLo : 97 ≤ c.toNat ∧ c.toNat ≤ 122
    · have hrLo : 97 ≤ (p.rep (p.classify c)).toNat ∧ (p.rep (p.classify c)).toNat ≤ 122 := hLo.2 hcLo
      have hsc : Regex.swapCase c.toNat = c.toNat - 32 := by
        unfold Regex.swapCase
        simp only [Nat.ble_eq, Bool.and_eq_true]
        rw [ite_eq_right hcUp, ite_eq_left hcLo]
      have hsr : Regex.swapCase (p.rep (p.classify c)).toNat = (p.rep (p.classify c)).toNat - 32 := by
        unfold Regex.swapCase
        have hnot : ¬ (65 ≤ (p.rep (p.classify c)).toNat ∧ (p.rep (p.classify c)).toNat ≤ 90) :=
          fun h => hcUp (hUp.1 h)
        simp only [Nat.ble_eq, Bool.and_eq_true]
        rw [ite_eq_right hnot, ite_eq_left hrLo]
      rw [hsc, hsr]
      by_cases hov : Nat.max rng.1 65 ≤ Nat.min rng.2 90
      · have hS := CharPartition.range_invariant p (Nat.max rng.1 65 + 32) (Nat.min rng.2 90 + 32)
          (fun b hb hb0 => hsub b (by simp [clsRangeBounds, hov, hb]) hb0) c
        simp only [Nat.max_def, Nat.min_def] at hS hov
        split at hS <;> split at hS <;> omega
      · simp only [Nat.max_def, Nat.min_def] at hov
        split at hov <;> split at hov <;> omega
    · have hrNotUp : ¬ (65 ≤ (p.rep (p.classify c)).toNat ∧ (p.rep (p.classify c)).toNat ≤ 90) :=
        fun h => hcUp (hUp.1 h)
      have hrNotLo : ¬ (97 ≤ (p.rep (p.classify c)).toNat ∧ (p.rep (p.classify c)).toNat ≤ 122) :=
        fun h => hcLo (hLo.1 h)
      have hsc : Regex.swapCase c.toNat = c.toNat := by
        unfold Regex.swapCase
        simp only [Nat.ble_eq, Bool.and_eq_true]
        rw [ite_eq_right hcUp, ite_eq_right hcLo]
      have hsr : Regex.swapCase (p.rep (p.classify c)).toNat = (p.rep (p.classify c)).toNat := by
        unfold Regex.swapCase
        simp only [Nat.ble_eq, Bool.and_eq_true]
        rw [ite_eq_right hrNotUp, ite_eq_right hrNotLo]
      rw [hsc, hsr]
      exact hOwn

theorem clsMatch_invariant (p : CharPartition) (nocase negated : Bool) (ranges : List (Nat × Nat)) (c : Char)
    (hsub : ∀ b ∈ ranges.flatMap (clsRangeBounds nocase), 0 < b.toNat → b ∈ p.bounds) :
    clsMatch nocase negated ranges (p.rep (p.classify c)) = clsMatch nocase negated ranges c := by
  let r := p.rep (p.classify c)
  have h1 : Regex.inRanges ranges r.toNat = Regex.inRanges ranges c.toNat := by
    suffices Regex.inRanges ranges r.toNat = true ↔ Regex.inRanges ranges c.toNat = true by
      cases hb1 : Regex.inRanges ranges r.toNat <;> cases hb2 : Regex.inRanges ranges c.toNat <;> simp_all
    simp only [Regex.inRanges, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq]
    constructor
    · rintro ⟨rng, hrng, hlo, hhi⟩
      have hinv := CharPartition.range_invariant p rng.1 rng.2
        (fun b hb hb0 => hsub b (List.mem_flatMap.2 ⟨rng, hrng, by simp [clsRangeBounds, hb]⟩) hb0) c
      exact ⟨rng, hrng, hinv.1 ⟨hlo, hhi⟩⟩
    · rintro ⟨rng, hrng, hlo, hhi⟩
      have hinv := CharPartition.range_invariant p rng.1 rng.2
        (fun b hb hb0 => hsub b (List.mem_flatMap.2 ⟨rng, hrng, by simp [clsRangeBounds, hb]⟩) hb0) c
      exact ⟨rng, hrng, hinv.2 ⟨hlo, hhi⟩⟩
  unfold clsMatch
  cases nocase with
  | false => simp [r, h1]
  | true =>
    have h2 : Regex.inRanges ranges (Regex.swapCase r.toNat) =
        Regex.inRanges ranges (Regex.swapCase c.toNat) := by
      suffices Regex.inRanges ranges (Regex.swapCase r.toNat) = true ↔
          Regex.inRanges ranges (Regex.swapCase c.toNat) = true by
        cases hb1 : Regex.inRanges ranges (Regex.swapCase r.toNat) <;>
        cases hb2 : Regex.inRanges ranges (Regex.swapCase c.toNat) <;> simp_all
      simp only [Regex.inRanges, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq]
      constructor
      · rintro ⟨rng, hrng, hlo, hhi⟩
        have hinv := inRanges_swapCase_invariant p rng c
          (fun b hb hb0 => hsub b (List.mem_flatMap.2 ⟨rng, hrng, hb⟩) hb0)
        exact ⟨rng, hrng, hinv.1 ⟨hlo, hhi⟩⟩
      · rintro ⟨rng, hrng, hlo, hhi⟩
        have hinv := inRanges_swapCase_invariant p rng c
          (fun b hb hb0 => hsub b (List.mem_flatMap.2 ⟨rng, hrng, hb⟩) hb0)
        exact ⟨rng, hrng, hinv.2 ⟨hlo, hhi⟩⟩
    simp [r, h1, h2]

/-! ### Compiling Anchor-Free `Regex` to `NFA` -/

/-- Compile a literal character list to an NFA over `p`. -/
def compileLit (nocase : Bool) (p : CharPartition) : List Char → { n : NFA // n.partition = p }
  | [] => ⟨NFA.empty p, rfl⟩
  | c :: cs =>
    let n1 := NFA.charPred p (fun k => Regex.sameChar nocase c (p.rep k))
    let rest := compileLit nocase p cs
    ⟨NFA.seq n1 rest.1 rest.2.symm, rfl⟩

theorem Accepts_compileLit (nocase : Bool) (p : CharPartition) :
    ∀ (cs : List Char),
      (∀ b ∈ cs.flatMap (sameCharBounds nocase), 0 < b.toNat → b ∈ p.bounds) →
      ∀ (w : List Char),
        (compileLit nocase p cs).1.Accepts w ↔ Regex.matchLit nocase cs w = some [] := by
  intro cs
  induction cs with
  | nil =>
    intro _ w
    change (NFA.empty p).Accepts w ↔ _
    rw [NFA.Accepts_empty]
    simp [Regex.matchLit]
  | cons c cs ih =>
    intro hsub w
    have hsub1 : ∀ b ∈ sameCharBounds nocase c, 0 < b.toNat → b ∈ p.bounds :=
      fun b hb hb0 => hsub b (List.mem_flatMap.2 ⟨c, List.mem_cons_self .., hb⟩) hb0
    have hsub2 : ∀ b ∈ cs.flatMap (sameCharBounds nocase), 0 < b.toNat → b ∈ p.bounds := by
      intro b hb hb0
      obtain ⟨x, hx, hbx⟩ := List.mem_flatMap.1 hb
      exact hsub b (List.mem_flatMap.2 ⟨x, List.mem_cons_of_mem _ hx, hbx⟩) hb0
    have hseq := NFA.Accepts_seq (NFA.charPred p (fun k => Regex.sameChar nocase c (p.rep k)))
      (compileLit nocase p cs).1 (compileLit nocase p cs).2.symm w
    change (NFA.seq (NFA.charPred p (fun k => Regex.sameChar nocase c (p.rep k)))
      (compileLit nocase p cs).1 (compileLit nocase p cs).2.symm).Accepts w ↔ _
    rw [hseq]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      obtain ⟨d, rfl, hd⟩ := (NFA.Accepts_charPred p _ u).1 hu
      rw [sameChar_invariant p nocase c d hsub1] at hd
      have hv' := (ih hsub2 v).1 hv
      simp [Regex.matchLit, hd, hv']
    · intro hm
      cases w with
      | nil => simp [Regex.matchLit] at hm
      | cons d ds =>
        simp only [Regex.matchLit] at hm
        by_cases hcd : Regex.sameChar nocase c d = true
        · rw [ite_eq_left hcd] at hm
          have hd : Regex.sameChar nocase c (p.rep (p.classify d)) = true := by
            rw [sameChar_invariant p nocase c d hsub1]; exact hcd
          exact ⟨[d], ds, rfl, (NFA.Accepts_charPred p _ [d]).2 ⟨d, rfl, hd⟩, (ih hsub2 ds).2 hm⟩
        · rw [ite_eq_right hcd] at hm; cases hm

/-- Compile an anchor-free `Regex` to an NFA over `p`. -/
def compileCore (nocase : Bool) (p : CharPartition) : Regex → { n : NFA // n.partition = p }
  | .empty => ⟨NFA.empty p, rfl⟩
  | .lit text => compileLit nocase p text.toList
  | .cls negated ranges => ⟨NFA.charPred p (fun k => clsMatch nocase negated ranges (p.rep k)), rfl⟩
  | .bol => ⟨NFA.empty p, rfl⟩
  | .eol => ⟨NFA.empty p, rfl⟩
  | .seq a b =>
    let na := compileCore nocase p a
    let nb := compileCore nocase p b
    ⟨NFA.seq na.1 nb.1 (na.2.trans nb.2.symm), na.2⟩
  | .alt a b =>
    let na := compileCore nocase p a
    let nb := compileCore nocase p b
    ⟨NFA.alt na.1 nb.1 (na.2.trans nb.2.symm), na.2⟩
  | .rep r min max _ =>
    let nr := compileCore nocase p r
    ⟨NFA.repeatRange nr.1 min max, by rw [NFA.repeatRange_partition, nr.2]⟩
  | .group _ r => compileCore nocase p r

theorem AcceptsPow_congr (n : NFA) (P : List Char → Prop)
    (heq : ∀ w, n.Accepts w ↔ P w) :
    ∀ k w, n.AcceptsPow k w ↔ PowPred P k w := by
  intro k
  induction k with
  | zero => intro w; rfl
  | succ k ih =>
    intro w
    simp only [NFA.AcceptsPow, PowPred]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩; exact ⟨u, v, rfl, (heq u).1 hu, (ih v).1 hv⟩
    · rintro ⟨u, v, rfl, hu, hv⟩; exact ⟨u, v, rfl, (heq u).2 hu, (ih v).2 hv⟩

theorem Accepts_compileCore (nocase : Bool) (p : CharPartition) :
    ∀ (r : Regex), anchorFree r = true →
      (∀ b ∈ collectBounds nocase r, 0 < b.toNat → b ∈ p.bounds) →
      ∀ (w : List Char), (compileCore nocase p r).1.Accepts w ↔ Matches nocase r w := by
  intro r
  induction r with
  | empty => intro _ _ w; exact NFA.Accepts_empty p w
  | lit text =>
    intro _ hsub w
    exact Accepts_compileLit nocase p text.toList hsub w
  | cls negated ranges =>
    intro _ hsub w
    change (NFA.charPred p _).Accepts w ↔ _
    rw [NFA.Accepts_charPred]
    simp only [Matches]
    constructor
    · rintro ⟨c, rfl, hc⟩
      rw [clsMatch_invariant p nocase negated ranges c hsub] at hc
      exact ⟨c, rfl, hc⟩
    · rintro ⟨c, rfl, hc⟩
      exact ⟨c, rfl, by rw [clsMatch_invariant p nocase negated ranges c hsub]; exact hc⟩
  | bol => intro h; simp [anchorFree] at h
  | eol => intro h; simp [anchorFree] at h
  | seq a b iha ihb =>
    intro haf hsub w
    simp only [anchorFree, Bool.and_eq_true] at haf
    have hsubA : ∀ b0 ∈ collectBounds nocase a, 0 < b0.toNat → b0 ∈ p.bounds :=
      fun b0 hb0 hb0pos => hsub b0 (List.mem_append.2 (Or.inl hb0)) hb0pos
    have hsubB : ∀ b0 ∈ collectBounds nocase b, 0 < b0.toNat → b0 ∈ p.bounds :=
      fun b0 hb0 hb0pos => hsub b0 (List.mem_append.2 (Or.inr hb0)) hb0pos
    change (NFA.seq (compileCore nocase p a).1 (compileCore nocase p b).1
      ((compileCore nocase p a).2.trans (compileCore nocase p b).2.symm)).Accepts w ↔ _
    rw [NFA.Accepts_seq]
    simp only [Matches]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      exact ⟨u, v, rfl, (iha haf.1 hsubA u).1 hu, (ihb haf.2 hsubB v).1 hv⟩
    · rintro ⟨u, v, rfl, hu, hv⟩
      exact ⟨u, v, rfl, (iha haf.1 hsubA u).2 hu, (ihb haf.2 hsubB v).2 hv⟩
  | alt a b iha ihb =>
    intro haf hsub w
    simp only [anchorFree, Bool.and_eq_true] at haf
    have hsubA : ∀ b0 ∈ collectBounds nocase a, 0 < b0.toNat → b0 ∈ p.bounds :=
      fun b0 hb0 hb0pos => hsub b0 (List.mem_append.2 (Or.inl hb0)) hb0pos
    have hsubB : ∀ b0 ∈ collectBounds nocase b, 0 < b0.toNat → b0 ∈ p.bounds :=
      fun b0 hb0 hb0pos => hsub b0 (List.mem_append.2 (Or.inr hb0)) hb0pos
    change (NFA.alt (compileCore nocase p a).1 (compileCore nocase p b).1
      ((compileCore nocase p a).2.trans (compileCore nocase p b).2.symm)).Accepts w ↔ _
    rw [NFA.Accepts_alt]
    simp only [Matches]
    rw [iha haf.1 hsubA w, ihb haf.2 hsubB w]
  | rep r min max greedy ihr =>
    intro haf hsub w
    simp only [anchorFree] at haf
    change (NFA.repeatRange (compileCore nocase p r).1 min max).Accepts w ↔ _
    rw [NFA.Accepts_repeatRange]
    simp only [Matches]
    have hpow := AcceptsPow_congr (compileCore nocase p r).1 (Matches nocase r) (ihr haf hsub)
    constructor
    · rintro ⟨k, hmin, hmax, hk⟩; exact ⟨k, hmin, hmax, (hpow k w).1 hk⟩
    · rintro ⟨k, hmin, hmax, hk⟩; exact ⟨k, hmin, hmax, (hpow k w).2 hk⟩
  | group _ r ihr =>
    intro haf hsub w
    exact ihr haf hsub w

/-! ### Anchor Peeling (`^` and `$`) and `Regex.test` Equivalence -/

/-- Peel a leading `^` (`bol`) anchor from the left spine of `seq` / `group`. -/
def peelBol : Regex → Bool × Regex
  | .bol => (true, .empty)
  | .group _ r => peelBol r
  | .seq a b =>
    let (hb, a') := peelBol a
    (hb, .seq a' b)
  | r => (false, r)

/-- Peel a trailing `$` (`eol`) anchor from the right spine of `seq` / `group`. -/
def peelEol : Regex → Bool × Regex
  | .eol => (true, .empty)
  | .group _ r => peelEol r
  | .seq a b =>
    let (he, b') := peelEol b
    (he, .seq a b')
  | r => (false, r)

theorem iterate_captures_irrel (step : Regex.Pos → List Regex.Pos)
    (hirrel : ∀ p1 p2 : Regex.Pos, p1.rest = p2.rest → p1.atStart = p2.atStart →
      ∀ q1 ∈ step p1, ∃ q2 ∈ step p2, q2.rest = q1.rest ∧ q2.atStart = q1.atStart)
    (greedy : Bool) :
    ∀ (fuel min : Nat) (max : Option Nat) (p1 p2 : Regex.Pos),
      p1.rest = p2.rest → p1.atStart = p2.atStart →
      ∀ q1 ∈ Regex.iterate step greedy fuel min max p1,
        ∃ q2 ∈ Regex.iterate step greedy fuel min max p2, q2.rest = q1.rest ∧ q2.atStart = q1.atStart := by
  intro fuel
  induction fuel with
  | zero =>
    intro min max p1 p2 hr ha q1 hq1
    cases min with
    | zero =>
      simp only [Regex.iterate, List.mem_singleton] at hq1 ⊢
      subst hq1; exact ⟨p2, rfl, hr.symm, ha.symm⟩
    | succ _ => simp [Regex.iterate] at hq1
  | succ fuel ih =>
    intro min max p1 p2 hr ha q1 hq1
    cases min with
    | succ min' =>
      simp only [Regex.iterate, List.mem_flatMap] at hq1 ⊢
      obtain ⟨m1, hm1, hq1'⟩ := hq1
      obtain ⟨m2, hm2, hmr, hma⟩ := hirrel p1 p2 hr ha m1 hm1
      obtain ⟨q2, hq2, hqr, hqa⟩ := ih min' (max.map (· - 1)) m1 m2 hmr.symm hma.symm q1 hq1'
      exact ⟨q2, ⟨m2, hm2, hq2⟩, hqr, hqa⟩
    | zero =>
      cases max with
      | some m =>
        cases m with
        | zero =>
          simp only [Regex.iterate, List.mem_singleton] at hq1 ⊢
          subst hq1; exact ⟨p2, rfl, hr.symm, ha.symm⟩
        | succ m' =>
          have hmem : ∀ (p : Regex.Pos) (more : List Regex.Pos) (q : Regex.Pos),
              q ∈ (if greedy then more ++ [p] else p :: more) ↔ q = p ∨ q ∈ more := by
            intro p more q; cases greedy <;> simp [List.mem_append, List.mem_cons] <;> grind
          have hiter : ∀ (p : Regex.Pos), Regex.iterate step greedy (fuel + 1) 0 (some (m' + 1)) p =
              let more := (step p).flatMap fun q =>
                if Nat.blt q.rest.length p.rest.length then
                  Regex.iterate step greedy fuel 0 ((some (m' + 1)).map (· - 1)) q
                else []
              if greedy then more ++ [p] else p :: more := fun _ => rfl
          rw [hiter p1] at hq1
          rw [hiter p2]
          rw [hmem] at hq1
          rcases hq1 with rfl | hmore
          · exact ⟨p2, (hmem ..).2 (Or.inl rfl), hr.symm, ha.symm⟩
          · simp only [List.mem_flatMap] at hmore
            obtain ⟨m1, hm1, hq1'⟩ := hmore
            by_cases hlt : Nat.blt m1.rest.length p1.rest.length = true
            · rw [ite_eq_left hlt] at hq1'
              obtain ⟨m2, hm2, hmr, hma⟩ := hirrel p1 p2 hr ha m1 hm1
              have hlt2 : Nat.blt m2.rest.length p2.rest.length = true := by
                rw [hmr, ← hr]; exact hlt
              obtain ⟨q2, hq2, hqr, hqa⟩ :=
                ih 0 ((some (m' + 1)).map (· - 1)) m1 m2 hmr.symm hma.symm q1 hq1'
              refine ⟨q2, (hmem ..).2 (Or.inr (List.mem_flatMap.2 ⟨m2, hm2, ?_⟩)), hqr, hqa⟩
              rw [ite_eq_left hlt2]; exact hq2
            · rw [ite_eq_right hlt] at hq1'; cases hq1'
      | none =>
        have hmem : ∀ (p : Regex.Pos) (more : List Regex.Pos) (q : Regex.Pos),
            q ∈ (if greedy then more ++ [p] else p :: more) ↔ q = p ∨ q ∈ more := by
          intro p more q; cases greedy <;> simp [List.mem_append, List.mem_cons] <;> grind
        have hiter : ∀ (p : Regex.Pos), Regex.iterate step greedy (fuel + 1) 0 none p =
            let more := (step p).flatMap fun q =>
              if Nat.blt q.rest.length p.rest.length then
                Regex.iterate step greedy fuel 0 none q
              else []
            if greedy then more ++ [p] else p :: more := fun _ => rfl
        rw [hiter p1] at hq1
        rw [hiter p2]
        rw [hmem] at hq1
        rcases hq1 with rfl | hmore
        · exact ⟨p2, (hmem ..).2 (Or.inl rfl), hr.symm, ha.symm⟩
        · simp only [List.mem_flatMap] at hmore
          obtain ⟨m1, hm1, hq1'⟩ := hmore
          by_cases hlt : Nat.blt m1.rest.length p1.rest.length = true
          · rw [ite_eq_left hlt] at hq1'
            obtain ⟨m2, hm2, hmr, hma⟩ := hirrel p1 p2 hr ha m1 hm1
            have hlt2 : Nat.blt m2.rest.length p2.rest.length = true := by
              rw [hmr, ← hr]; exact hlt
            obtain ⟨q2, hq2, hqr, hqa⟩ := ih 0 none m1 m2 hmr.symm hma.symm q1 hq1'
            refine ⟨q2, (hmem ..).2 (Or.inr (List.mem_flatMap.2 ⟨m2, hm2, ?_⟩)), hqr, hqa⟩
            rw [ite_eq_left hlt2]; exact hq2
          · rw [ite_eq_right hlt] at hq1'; cases hq1'

theorem run_captures_irrel (nocase : Bool) :
    ∀ (r : Regex) (p1 p2 : Regex.Pos),
      p1.rest = p2.rest → p1.atStart = p2.atStart →
      ∀ q1 ∈ Regex.run nocase r p1,
        ∃ q2 ∈ Regex.run nocase r p2, q2.rest = q1.rest ∧ q2.atStart = q1.atStart := by
  intro r
  induction r with
  | empty =>
    intro p1 p2 hr ha q1 hq1
    simp only [Regex.run, List.mem_singleton] at hq1 ⊢
    subst hq1; exact ⟨p2, rfl, hr.symm, ha.symm⟩
  | lit text =>
    intro p1 p2 hr ha q1 hq1
    simp only [Regex.run] at hq1 ⊢
    cases htl : text.toList with
    | nil =>
      rw [htl] at hq1; simp only [List.mem_singleton] at hq1 ⊢
      subst hq1; exact ⟨p2, rfl, hr.symm, ha.symm⟩
    | cons c cs =>
      rw [htl] at hq1; dsimp only at hq1 ⊢
      rw [hr] at hq1
      cases hm : Regex.matchLit nocase (c :: cs) p2.rest with
      | none => rw [hm] at hq1; cases hq1
      | some rest =>
        rw [hm] at hq1; simp only [List.mem_singleton] at hq1 ⊢
        subst hq1; exact ⟨{ p2 with rest := rest, atStart := false }, rfl, rfl, rfl⟩
  | cls negated ranges =>
    intro p1 p2 hr _ q1 hq1
    simp only [Regex.run] at hq1 ⊢
    rw [hr] at hq1
    cases hp2 : p2.rest with
    | nil => rw [hp2] at hq1; cases hq1
    | cons c rest =>
      rw [hp2] at hq1; dsimp only at hq1 ⊢
      split at hq1
      · next hc =>
        simp only [List.mem_singleton] at hq1
        subst hq1
        exact ⟨{ p2 with rest := rest, atStart := false }, by rw [ite_eq_left hc]; exact List.mem_singleton.2 rfl, rfl, rfl⟩
      · cases hq1
  | bol =>
    intro p1 p2 hr ha q1 hq1
    simp only [Regex.run] at hq1 ⊢
    rw [ha] at hq1
    split at hq1
    · next hc =>
      simp only [List.mem_singleton] at hq1
      subst hq1
      exact ⟨p2, by rw [ite_eq_left hc]; exact List.mem_singleton.2 rfl, hr.symm, ha.symm⟩
    · cases hq1
  | eol =>
    intro p1 p2 hr ha q1 hq1
    simp only [Regex.run] at hq1 ⊢
    rw [hr] at hq1
    cases hp2 : p2.rest with
    | nil =>
      rw [hp2] at hq1; simp only [List.mem_singleton] at hq1 ⊢
      subst hq1; exact ⟨p2, rfl, hr.symm, ha.symm⟩
    | cons c rest =>
      cases rest with
      | nil =>
        rw [hp2] at hq1; dsimp only at hq1 ⊢
        split at hq1
        · next hc =>
          simp only [List.mem_singleton] at hq1
          subst hq1
          exact ⟨p2, by rw [ite_eq_left hc]; exact List.mem_singleton.2 rfl, hr.symm, ha.symm⟩
        · cases hq1
      | cons _ _ => rw [hp2] at hq1; cases hq1
  | seq a b iha ihb =>
    intro p1 p2 hr ha q1 hq1
    simp only [Regex.run, List.mem_flatMap] at hq1 ⊢
    obtain ⟨m1, hm1, hq1'⟩ := hq1
    obtain ⟨m2, hm2, hmr, hma⟩ := iha p1 p2 hr ha m1 hm1
    obtain ⟨q2, hq2, hqr, hqa⟩ := ihb m1 m2 hmr.symm hma.symm q1 hq1'
    exact ⟨q2, ⟨m2, hm2, hq2⟩, hqr, hqa⟩
  | alt a b iha ihb =>
    intro p1 p2 hr ha q1 hq1
    simp only [Regex.run, List.mem_append] at hq1 ⊢
    rcases hq1 with hqa | hqb
    · obtain ⟨q2, hq2, hqr, hqa'⟩ := iha p1 p2 hr ha q1 hqa
      exact ⟨q2, Or.inl hq2, hqr, hqa'⟩
    · obtain ⟨q2, hq2, hqr, hqa'⟩ := ihb p1 p2 hr ha q1 hqb
      exact ⟨q2, Or.inr hq2, hqr, hqa'⟩
  | rep r min max greedy ihr =>
    intro p1 p2 hr ha q1 hq1
    simp only [Regex.run] at hq1 ⊢
    rw [hr] at hq1
    exact iterate_captures_irrel (Regex.run nocase r) ihr greedy
      (min + p2.rest.length + 1) min max p1 p2 hr ha q1 hq1
  | group _ r ihr =>
    intro p1 p2 hr ha q1 hq1
    simp only [Regex.run, List.mem_map] at hq1 ⊢
    obtain ⟨m1, hm1, rfl⟩ := hq1
    obtain ⟨m2, hm2, hmr, hma⟩ := ihr p1 p2 hr ha m1 hm1
    exact ⟨{ m2 with captures := _ }, ⟨m2, hm2, rfl⟩, hmr, hma⟩

theorem run_peelBol (nocase : Bool) :
    ∀ (r : Regex) (p : Regex.Pos) (z : List Char) (a : Bool),
      (∃ q ∈ Regex.run nocase r p, q.rest = z ∧ q.atStart = a) ↔
        (if (peelBol r).1 then p.atStart = true else True) ∧
        (∃ q ∈ Regex.run nocase (peelBol r).2 p, q.rest = z ∧ q.atStart = a) := by
  intro r
  induction r with
  | bol =>
    intro p z a
    simp only [peelBol, Regex.run, ↓reduceIte, List.mem_singleton]
    cases h : p.atStart <;> simp
  | group _ r ihr =>
    intro p z a
    simp only [peelBol, Regex.run, List.mem_map]
    constructor
    · rintro ⟨q, ⟨q0, hq0, rfl⟩, hqz, hqa⟩
      exact (ihr p z a).1 ⟨q0, hq0, hqz, hqa⟩
    · intro h
      obtain ⟨q0, hq0, hqz, hqa⟩ := (ihr p z a).2 h
      exact ⟨{ q0 with captures := _ }, ⟨q0, hq0, rfl⟩, hqz, hqa⟩
  | seq a b iha _ =>
    intro p z a'
    simp only [peelBol, Regex.run, List.mem_flatMap]
    constructor
    · rintro ⟨q, ⟨p1, hp1, hq⟩, hqz, hqa⟩
      obtain ⟨hb, p1', hp1', hp1'r, hp1'a⟩ := (iha p p1.rest p1.atStart).1 ⟨p1, hp1, rfl, rfl⟩
      obtain ⟨q', hq', hq'r, hq'a⟩ := run_captures_irrel nocase b p1 p1' hp1'r.symm hp1'a.symm q hq
      exact ⟨hb, q', ⟨p1', hp1', hq'⟩, hq'r.trans hqz, hq'a.trans hqa⟩
    · rintro ⟨hb, q', ⟨p1', hp1', hq'⟩, hq'z, hq'a⟩
      obtain ⟨p1, hp1, hp1r, hp1a⟩ := (iha p p1'.rest p1'.atStart).2 ⟨hb, p1', hp1', rfl, rfl⟩
      obtain ⟨q, hq, hqr, hqa⟩ := run_captures_irrel nocase b p1' p1 hp1r.symm hp1a.symm q' hq'
      exact ⟨q, ⟨p1, hp1, hq⟩, hqr.trans hq'z, hqa.trans hq'a⟩
  | empty | lit _ | cls _ _ | eol | alt _ _ | rep _ _ _ _ =>
    intro p z a; simp [peelBol]

theorem run_peelEol (nocase : Bool) :
    ∀ (r : Regex) (p : Regex.Pos) (z : List Char),
      (∃ q ∈ Regex.run nocase r p, q.rest = z) ↔
        (∃ q ∈ Regex.run nocase (peelEol r).2 p, q.rest = z) ∧
        (if (peelEol r).1 then z = [] ∨ z = ['\n'] else True) := by
  intro r
  induction r with
  | eol =>
    intro p z
    simp only [peelEol, Regex.run, ↓reduceIte, List.mem_singleton]
    have hnl : ∀ c : Char, Nat.beq c.toNat 10 = true ↔ c = '\n' := by
      intro c
      rw [Nat.beq_eq]
      constructor
      · intro h; exact CharPartition.char_eq_of_toNat_eq (by simpa using h)
      · intro h; subst h; rfl
    cases hp : p.rest with
    | nil =>
      simp only [List.mem_singleton]
      constructor
      · rintro ⟨q, rfl, rfl⟩; exact ⟨⟨q, rfl, rfl⟩, Or.inl hp⟩
      · rintro ⟨⟨q, rfl, hqz⟩, _⟩; exact ⟨q, rfl, hqz⟩
    | cons c rest =>
      cases rest with
      | nil =>
        by_cases hc : c = '\n'
        · subst hc
          have h10 : Nat.beq '\n'.toNat 10 = true := rfl
          simp only [h10, ↓reduceIte, List.mem_singleton]
          constructor
          · rintro ⟨q, rfl, rfl⟩; exact ⟨⟨q, rfl, rfl⟩, Or.inr hp⟩
          · rintro ⟨⟨q, rfl, hqz⟩, _⟩; exact ⟨q, rfl, hqz⟩
        · have h10 : Nat.beq c.toNat 10 = false := by
            cases hb : Nat.beq c.toNat 10
            · rfl
            · exact absurd ((hnl c).1 hb) hc
          simp only [h10, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_and, exists_false,
            false_iff, not_and]
          rintro ⟨q, rfl, rfl⟩ h
          rw [hp] at h
          rcases h with h1 | h2
          · cases h1
          · injection h2 with heq; exact hc heq
      | cons c2 rest2 =>
        simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
        rintro ⟨q, rfl, rfl⟩ h
        rw [hp] at h
        rcases h with h1 | h2
        · cases h1
        · cases h2
  | group _ r ihr =>
    intro p z
    simp only [peelEol, Regex.run, List.mem_map]
    constructor
    · rintro ⟨q, ⟨q0, hq0, rfl⟩, hqz⟩
      exact (ihr p z).1 ⟨q0, hq0, hqz⟩
    · intro h
      obtain ⟨q0, hq0, hqz⟩ := (ihr p z).2 h
      exact ⟨{ q0 with captures := _ }, ⟨q0, hq0, rfl⟩, hqz⟩
  | seq a b _ ihb =>
    intro p z
    simp only [peelEol, Regex.run, List.mem_flatMap]
    constructor
    · rintro ⟨q, ⟨p1, hp1, hq⟩, hqz⟩
      obtain ⟨⟨q', hq', hq'z⟩, heol⟩ := (ihb p1 z).1 ⟨q, hq, hqz⟩
      exact ⟨⟨q', ⟨p1, hp1, hq'⟩, hq'z⟩, heol⟩
    · rintro ⟨⟨q', ⟨p1, hp1, hq'⟩, hq'z⟩, heol⟩
      obtain ⟨q, hq, hqz⟩ := (ihb p1 z).2 ⟨⟨q', hq', hq'z⟩, heol⟩
      exact ⟨q, ⟨p1, hp1, hq⟩, hqz⟩
  | empty | lit _ | cls _ _ | bol | alt _ _ | rep _ _ _ _ =>
    intro p z; simp [peelEol]

theorem searchFrom_isSome_iff (nocase : Bool) (r : Regex) :
    ∀ (atStart : Bool) (w : List Char),
      (Regex.searchFrom nocase r atStart w).isSome = true ↔
        ∃ u s, w = u ++ s ∧ (Regex.run nocase r { rest := s, atStart := atStart && u.isEmpty }).isEmpty = false := by
  intro atStart w
  induction w generalizing atStart with
  | nil =>
    simp only [Regex.searchFrom, Option.isSome_map]
    cases hrun : Regex.run nocase r { rest := [], atStart := atStart } with
    | nil =>
      simp only [List.head?_nil, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro u s h
      have hu : u = [] := by cases u <;> simp at h; rfl
      have hs : s = [] := by subst hu; simpa using h.symm
      subst hu; subst hs
      simp [hrun]
    | cons q qs =>
      simp only [List.head?_cons, Option.isSome_some, true_iff]
      exact ⟨[], [], rfl, by simp [hrun]⟩
  | cons c cs ih =>
    unfold Regex.searchFrom
    cases hrun : Regex.run nocase r { rest := c :: cs, atStart := atStart } with
    | cons q qs =>
      simp only [List.head?_cons, Option.isSome_some, true_iff]
      exact ⟨[], c :: cs, rfl, by simp [hrun]⟩
    | nil =>
      simp only [List.head?_nil]
      rw [ih false]
      constructor
      · rintro ⟨u, s, rfl, hne⟩
        exact ⟨c :: u, s, rfl, by simpa using hne⟩
      · rintro ⟨u, s, heq, hne⟩
        cases u with
        | nil =>
          simp only [List.nil_append] at heq
          subst heq
          simp [hrun] at hne
        | cons c' u' =>
          injection heq with hc hcs
          exact ⟨u', s, hcs, by simpa using hne⟩

theorem test_alt (nocase : Bool) (a b : Regex) (s : String) :
    (Regex.alt a b).test nocase s = (a.test nocase s || b.test nocase s) := by
  suffices (Regex.alt a b).test nocase s = true ↔ (a.test nocase s || b.test nocase s) = true by
    cases h1 : (Regex.alt a b).test nocase s <;> cases h2 : (a.test nocase s || b.test nocase s) <;> simp_all
  simp only [Regex.test, Regex.search, Bool.or_eq_true, searchFrom_isSome_iff, Regex.run,
    List.isEmpty_eq_false_iff_exists_mem, List.mem_append]
  constructor
  · rintro ⟨u, rest, heq, q, hqa | hqb⟩
    · exact Or.inl ⟨u, rest, heq, q, hqa⟩
    · exact Or.inr ⟨u, rest, heq, q, hqb⟩
  · rintro (⟨u, rest, heq, q, hqa⟩ | ⟨u, rest, heq, q, hqb⟩)
    · exact ⟨u, rest, heq, q, Or.inl hqa⟩
    · exact ⟨u, rest, heq, q, Or.inr hqb⟩

theorem test_group (nocase : Bool) (idx : Nat) (r : Regex) (s : String) :
    (Regex.group idx r).test nocase s = r.test nocase s := by
  suffices (Regex.group idx r).test nocase s = true ↔ r.test nocase s = true by
    cases h1 : (Regex.group idx r).test nocase s <;> cases h2 : r.test nocase s <;> simp_all
  simp only [Regex.test, Regex.search, searchFrom_isSome_iff, Regex.run,
    List.isEmpty_eq_false_iff_exists_mem, List.mem_map]
  constructor
  · rintro ⟨u, rest, heq, _, q0, hq0, rfl⟩; exact ⟨u, rest, heq, q0, hq0⟩
  · rintro ⟨u, rest, heq, q0, hq0⟩; exact ⟨u, rest, heq, _, q0, hq0, rfl⟩

/-- NFA matching `ε | '\n'` (the PCRE `$` trailing suffix). -/
def eolSuffixNFA (p : CharPartition) : NFA :=
  NFA.alt (NFA.empty p) (NFA.charPred p (fun k => p.rep k == '\n')) rfl

theorem Accepts_eolSuffixNFA (p : CharPartition)
    (hnl : ∀ b ∈ CharPartition.charBounds '\n', 0 < b.toNat → b ∈ p.bounds)
    (w : List Char) :
    (eolSuffixNFA p).Accepts w ↔ w = [] ∨ w = ['\n'] := by
  have halt := NFA.Accepts_alt (NFA.empty p) (NFA.charPred p (fun k => p.rep k == '\n')) rfl w
  change (NFA.alt (NFA.empty p) (NFA.charPred p (fun k => p.rep k == '\n')) rfl).Accepts w ↔ _
  rw [halt, NFA.Accepts_empty, NFA.Accepts_charPred]
  constructor
  · rintro (rfl | ⟨c, rfl, hc⟩)
    · exact Or.inl rfl
    · have hceq : p.rep (p.classify c) = '\n' := eq_of_beq hc
      have hc' : c = '\n' := (CharPartition.char_invariant p '\n' c hnl).1 hceq
      subst hc'; exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · refine Or.inr ⟨'\n', rfl, ?_⟩
      have hrep : p.rep (p.classify '\n') = '\n' := (CharPartition.char_invariant p '\n' '\n' hnl).2 rfl
      simp [hrep]

/-- True when `r` can never match starting at `[]` or `['\n']` (every match consumes a non-newline first). -/
def noNewlinePrefix : Regex → Bool
  | .lit text =>
    match text.toList with
    | c :: _ => c.toNat != 10
    | [] => false
  | .cls negated ranges => Regex.inRanges ranges 10 == negated
  | .seq a _ => noNewlinePrefix a
  | .alt a b => noNewlinePrefix a && noNewlinePrefix b
  | .group _ inner => noNewlinePrefix inner
  | .rep inner (_ + 1) _ _ => noNewlinePrefix inner
  | _ => false

theorem run_eq_nil_of_noNewlinePrefix (nocase : Bool) (r : Regex) (h : noNewlinePrefix r = true)
    (p : Regex.Pos) (hrest : p.rest = [] ∨ p.rest = ['\n']) :
    Regex.run nocase r p = [] := by
  induction r with
  | lit text =>
    unfold noNewlinePrefix at h
    unfold Regex.run
    cases htl : text.toList with
    | nil => simp [htl] at h
    | cons c cs =>
      simp only [htl, bne_iff_ne, ne_eq] at h
      rcases hrest with hr | hr
      · simp [hr, Regex.matchLit]
      · have hne : Regex.sameChar nocase c '\n' = false := by
          unfold Regex.sameChar
          have hnl : ('\n' : Char).toNat = 10 := rfl
          have hlow10 : Regex.lowerCode 10 = 10 := by decide
          cases nocase with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hnl]
            cases hb : Nat.beq c.toNat 10 with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
          | true =>
            simp only [↓reduceIte, hnl, hlow10]
            unfold Regex.lowerCode
            split
            · cases hb : Nat.beq (c.toNat + 32) 10 with
              | false => rfl
              | true => have := Nat.eq_of_beq_eq_true hb; omega
            · cases hb : Nat.beq c.toNat 10 with
              | false => rfl
              | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
        simp [hr, Regex.matchLit, hne]
  | cls negated ranges =>
    unfold noNewlinePrefix at h
    unfold Regex.run
    rcases hrest with hr | hr
    · simp [hr]
    · have hsw : Regex.swapCase 10 = 10 := by decide
      have heq : Regex.inRanges ranges 10 = negated := eq_of_beq h
      simp [hr, show ('\n' : Char).toNat = 10 from rfl, hsw, heq]
  | seq a b iha _ =>
    unfold noNewlinePrefix at h
    simp [Regex.run, iha h]
  | alt a b iha ihb =>
    unfold noNewlinePrefix at h
    simp only [Bool.and_eq_true] at h
    simp [Regex.run, iha h.1, ihb h.2]
  | group _ inner ih =>
    unfold noNewlinePrefix at h
    simp [Regex.run, ih h]
  | rep inner min max greedy ih =>
    cases min with
    | zero => simp [noNewlinePrefix] at h
    | succ m =>
      unfold noNewlinePrefix at h
      simp only [Regex.run, Regex.iterate, ih h, List.flatMap_nil]
  | empty | bol | eol => simp [noNewlinePrefix] at h

/-- True when `r` has an `eol` anchor (`$`) followed by a pattern that requires a non-newline
    character (e.g., `$/`), making `r` unsatisfiable on every string. -/
def hasUnreachableAfterEol : Regex → Bool
  | .seq a b =>
    ((peelEol a).1 && noNewlinePrefix b) || hasUnreachableAfterEol a || hasUnreachableAfterEol b
  | .alt a b => hasUnreachableAfterEol a && hasUnreachableAfterEol b
  | .group _ inner => hasUnreachableAfterEol inner
  | .rep inner (_ + 1) _ _ => hasUnreachableAfterEol inner
  | _ => false

theorem run_eq_nil_of_hasUnreachableAfterEol (nocase : Bool) (r : Regex)
    (h : hasUnreachableAfterEol r = true) (p : Regex.Pos) :
    Regex.run nocase r p = [] := by
  induction r generalizing p with
  | seq a b iha ihb =>
    unfold hasUnreachableAfterEol at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    unfold Regex.run
    rcases h with (⟨heol, hnn⟩ | ha) | hb
    · rw [List.flatMap_eq_nil_iff]
      intro q hq
      have hpeel := (run_peelEol nocase a p q.rest).1 ⟨q, hq, rfl⟩
      have hrest : q.rest = [] ∨ q.rest = ['\n'] := by simpa [heol] using hpeel.2
      exact run_eq_nil_of_noNewlinePrefix nocase b hnn q hrest
    · simp [iha ha p]
    · rw [List.flatMap_eq_nil_iff]
      intro q _
      exact ihb hb q
  | alt a b iha ihb =>
    unfold hasUnreachableAfterEol at h
    simp only [Bool.and_eq_true] at h
    simp [Regex.run, iha h.1 p, ihb h.2 p]
  | group _ inner ih =>
    unfold hasUnreachableAfterEol at h
    simp [Regex.run, ih h p]
  | rep inner min max greedy ih =>
    cases min with
    | zero => simp [hasUnreachableAfterEol] at h
    | succ m =>
      unfold hasUnreachableAfterEol at h
      simp only [Regex.run, Regex.iterate, ih h p, List.flatMap_nil]
  | empty | lit _ | cls _ _ | bol | eol => simp [hasUnreachableAfterEol] at h

/-- Core compiler for a single branch (after handling top-level `alt`/`group`). -/
def ofRegexBranch (nocase : Bool) (r : Regex) (maxStates : Nat := 4096) : Option DFA :=
  let (hasBol, r1) := peelBol r
  let (hasEol, core) := peelEol r1
  if anchorFree core then
    let p := CharPartition.ofList (collectBounds nocase core ++ CharPartition.charBounds '\n')
    let nCore := compileCore nocase p core
    let nLeft : { n : NFA // n.partition = p } :=
      if hasBol then nCore
      else ⟨NFA.seq (NFA.anyStar p) nCore.1 nCore.2.symm, rfl⟩
    let nFull : NFA :=
      if hasEol then NFA.seq nLeft.1 (eolSuffixNFA p) nLeft.2
      else NFA.seq nLeft.1 (NFA.anyStar p) nLeft.2
    nFull.toDFA maxStates
  else if hasUnreachableAfterEol r then
    some DFA.empty
  else
    none

theorem ofRegexBranch_sound (nocase : Bool) (r : Regex) (maxStates : Nat) (d : DFA)
    (h : ofRegexBranch nocase r maxStates = some d) (s : String) :
    d.accepts s.toList = r.test nocase s := by
  suffices d.accepts s.toList = true ↔ r.test nocase s = true by
    cases h1 : d.accepts s.toList <;> cases h2 : r.test nocase s <;> simp_all
  unfold ofRegexBranch at h
  dsimp only at h
  split at h
  · next haf =>
    let p := CharPartition.ofList (collectBounds nocase (peelEol (peelBol r).2).2 ++ CharPartition.charBounds '\n')
    have hsubCore : ∀ b ∈ collectBounds nocase (peelEol (peelBol r).2).2, 0 < b.toNat → b ∈ p.bounds :=
      fun b hb hb0 => CharPartition.mem_ofList _ b hb0 (List.mem_append.2 (Or.inl hb))
    have hsubNl : ∀ b ∈ CharPartition.charBounds '\n', 0 < b.toNat → b ∈ p.bounds :=
      fun b hb hb0 => CharPartition.mem_ofList _ b hb0 (List.mem_append.2 (Or.inr hb))
    rw [NFA.toDFA_accepts _ maxStates d h s.toList]
    rw [Regex.test, Regex.search, searchFrom_isSome_iff]
    simp only [List.isEmpty_eq_false_iff_exists_mem]
    have hcore := Accepts_compileCore nocase p (peelEol (peelBol r).2).2 haf hsubCore
    have hrhs : (∃ u rest, s.toList = u ++ rest ∧
          ∃ q, q ∈ Regex.run nocase r { rest := rest, atStart := true && u.isEmpty }) ↔
        ∃ u v z, s.toList = u ++ v ++ z ∧
          (if (peelBol r).1 then u = [] else True) ∧
          Matches nocase (peelEol (peelBol r).2).2 v ∧
          (if (peelEol (peelBol r).2).1 then z = [] ∨ z = ['\n'] else True) := by
      constructor
      · rintro ⟨u, rest, hsr, q, hq⟩
        obtain ⟨hbol, q1, hq1, hq1r, _⟩ :=
          (run_peelBol nocase r { rest := rest, atStart := true && u.isEmpty } q.rest q.atStart).1
            ⟨q, hq, rfl, rfl⟩
        obtain ⟨⟨q2, hq2, hq2r⟩, heol⟩ :=
          (run_peelEol nocase (peelBol r).2 { rest := rest, atStart := true && u.isEmpty } q.rest).1
            ⟨q1, hq1, hq1r⟩
        obtain ⟨v, hrest, hmv⟩ :=
          (run_anchorFree_iff nocase (peelEol (peelBol r).2).2 haf
            { rest := rest, atStart := true && u.isEmpty } q.rest).1 ⟨q2, hq2, hq2r⟩
        dsimp only at hrest
        refine ⟨u, v, q.rest, ?_, ?_, hmv, heol⟩
        · rw [hsr, hrest, List.append_assoc]
        · cases hpb : (peelBol r).1 with
          | false => trivial
          | true =>
            simp only [hpb, ↓reduceIte, Bool.true_and, List.isEmpty_iff] at hbol
            exact hbol
      · rintro ⟨u, v, z, hsr, hbol, hmv, heol⟩
        have hbol' : if (peelBol r).1 then (true && u.isEmpty) = true else True := by
          cases hpb : (peelBol r).1 with
          | false => trivial
          | true => simp only [hpb, ↓reduceIte] at hbol; subst hbol; rfl
        obtain ⟨q2, hq2, hq2r⟩ :=
          (run_anchorFree_iff nocase (peelEol (peelBol r).2).2 haf
            { rest := v ++ z, atStart := true && u.isEmpty } z).2 ⟨v, rfl, hmv⟩
        obtain ⟨q1, hq1, hq1r⟩ :=
          (run_peelEol nocase (peelBol r).2 { rest := v ++ z, atStart := true && u.isEmpty } z).2
            ⟨⟨q2, hq2, hq2r⟩, heol⟩
        obtain ⟨q, hq, _, _⟩ :=
          (run_peelBol nocase r { rest := v ++ z, atStart := true && u.isEmpty } z q1.atStart).2
            ⟨hbol', q1, hq1, hq1r, rfl⟩
        exact ⟨u, v ++ z, by rw [hsr, List.append_assoc], q, hq⟩
    rw [hrhs]
    have hstarSeq : ∀ (uv : List Char),
        (NFA.seq (NFA.anyStar p) (compileCore nocase p (peelEol (peelBol r).2).2).1
          (compileCore nocase p (peelEol (peelBol r).2).2).2.symm).Accepts uv ↔
        ∃ u v, uv = u ++ v ∧ Matches nocase (peelEol (peelBol r).2).2 v := by
      intro uv
      have h1 := NFA.Accepts_seq (NFA.anyStar p) (compileCore nocase p (peelEol (peelBol r).2).2).1
        (compileCore nocase p (peelEol (peelBol r).2).2).2.symm uv
      rw [h1]
      constructor
      · rintro ⟨u, v, rfl, _, hv⟩; exact ⟨u, v, rfl, (hcore v).1 hv⟩
      · rintro ⟨u, v, rfl, hv⟩; exact ⟨u, v, rfl, NFA.Accepts_anyStar p u, (hcore v).2 hv⟩
    cases hpb : (peelBol r).1 <;> cases hpe : (peelEol (peelBol r).2).1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have houter := NFA.Accepts_seq
        (NFA.seq (NFA.anyStar p) (compileCore nocase p (peelEol (peelBol r).2).2).1
          (compileCore nocase p (peelEol (peelBol r).2).2).2.symm)
        (NFA.anyStar p) rfl s.toList
      rw [houter]
      constructor
      · rintro ⟨uv, z, h1, huv, _⟩
        obtain ⟨u, v, rfl, hv⟩ := (hstarSeq uv).1 huv
        exact ⟨u, v, z, h1, trivial, hv, trivial⟩
      · rintro ⟨u, v, z, h1, _, hv, _⟩
        exact ⟨u ++ v, z, h1, (hstarSeq (u ++ v)).2 ⟨u, v, rfl, hv⟩, NFA.Accepts_anyStar p z⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have houter := NFA.Accepts_seq
        (NFA.seq (NFA.anyStar p) (compileCore nocase p (peelEol (peelBol r).2).2).1
          (compileCore nocase p (peelEol (peelBol r).2).2).2.symm)
        (eolSuffixNFA p) rfl s.toList
      rw [houter]
      constructor
      · rintro ⟨uv, z, h1, huv, hz⟩
        obtain ⟨u, v, rfl, hv⟩ := (hstarSeq uv).1 huv
        exact ⟨u, v, z, h1, trivial, hv, (Accepts_eolSuffixNFA p hsubNl z).1 hz⟩
      · rintro ⟨u, v, z, h1, _, hv, hz⟩
        exact ⟨u ++ v, z, h1, (hstarSeq (u ++ v)).2 ⟨u, v, rfl, hv⟩, (Accepts_eolSuffixNFA p hsubNl z).2 hz⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have houter := NFA.Accepts_seq
        (compileCore nocase p (peelEol (peelBol r).2).2).1
        (NFA.anyStar p) (compileCore nocase p (peelEol (peelBol r).2).2).2 s.toList
      rw [houter]
      constructor
      · rintro ⟨v, z, h1, hv, _⟩
        exact ⟨[], v, z, by simpa using h1, rfl, (hcore v).1 hv, trivial⟩
      · rintro ⟨u, v, z, h1, rfl, hv, _⟩
        exact ⟨v, z, by simpa using h1, (hcore v).2 hv, NFA.Accepts_anyStar p z⟩
    · simp only [↓reduceIte]
      have houter := NFA.Accepts_seq
        (compileCore nocase p (peelEol (peelBol r).2).2).1
        (eolSuffixNFA p) (compileCore nocase p (peelEol (peelBol r).2).2).2 s.toList
      rw [houter]
      constructor
      · rintro ⟨v, z, h1, hv, hz⟩
        exact ⟨[], v, z, by simpa using h1, rfl, (hcore v).1 hv, (Accepts_eolSuffixNFA p hsubNl z).1 hz⟩
      · rintro ⟨u, v, z, h1, rfl, hv, hz⟩
        exact ⟨v, z, by simpa using h1, (hcore v).2 hv, (Accepts_eolSuffixNFA p hsubNl z).2 hz⟩
  · split at h
    · next hunr =>
      cases h
      rw [DFA.empty, DFA.accepts_const, Regex.test, Regex.search, searchFrom_isSome_iff]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨u, rest, _, hne⟩
      rw [run_eq_nil_of_hasUnreachableAfterEol nocase r hunr] at hne
      simp at hne
    · cases h

/-- Compile a `DiffProve.Regex` into a `DFA` with PCRE search semantics, taking apart only the
    alternations at the top. Returns `none` if an anchor (`^`/`$`) appears in an interior position
    or if the determinized DFA exceeds `maxStates`. -/
def ofRegexPlain (nocase : Bool) (r : Regex) (maxStates : Nat := 4096) : Option DFA :=
  match r with
  | .alt a b =>
    match ofRegexPlain nocase a maxStates, ofRegexPlain nocase b maxStates with
    | some da, some db => some (da.union db)
    | _, _ => none
  | .group _ inner => ofRegexPlain nocase inner maxStates
  | _ => ofRegexBranch nocase r maxStates

/-- Exact soundness theorem: whenever `ofRegexPlain nocase r = some d`, `d` decides `r.test nocase`
    on every string `s`. -/
theorem ofRegexPlain_sound (nocase : Bool) (r : Regex) (maxStates : Nat) (d : DFA)
    (h : ofRegexPlain nocase r maxStates = some d) (s : String) :
    d.accepts s.toList = r.test nocase s := by
  induction r generalizing d with
  | alt a b iha ihb =>
    unfold ofRegexPlain at h
    cases ha : ofRegexPlain nocase a maxStates with
    | none => rw [ha] at h; cases h
    | some da =>
      cases hb : ofRegexPlain nocase b maxStates with
      | none => rw [ha, hb] at h; cases h
      | some db =>
        rw [ha, hb] at h; cases h
        rw [DFA.accepts_union, iha da ha, ihb db hb, test_alt]
  | group idx inner ih =>
    unfold ofRegexPlain at h
    rw [ih d h, test_group]
  | empty | lit _ | cls _ _ | bol | eol | seq _ _ | rep _ _ _ _ =>
    exact ofRegexBranch_sound nocase _ maxStates d h s


/-! ### Anchors inside a pattern: one alternative per place of the anchor -/

/-- Alternatives of `r` with its alternations that hold an anchor taken apart, so that the anchors
    come to the edges where `ofRegexBranch` peels them: `\.php(?:$|/)` gives `\.php$` and
    `\.php/`. An alternation or a group without anchors stays whole. -/
def splitAnchors : Regex → List Regex
  | .alt a b => if anchorFree a && anchorFree b then [.alt a b] else splitAnchors a ++ splitAnchors b
  | .group i r => if anchorFree r then [.group i r] else splitAnchors r
  | .seq a b => (splitAnchors a).flatMap fun a' => (splitAnchors b).map fun b' => .seq a' b'
  | r => [r]

/-- The matches of `r` from a position end where the matches of its alternatives end. -/
theorem run_splitAnchors (nocase : Bool) :
    ∀ (r : Regex) (p : Regex.Pos) (rest : List Char) (atStart : Bool),
      (∃ q ∈ Regex.run nocase r p, q.rest = rest ∧ q.atStart = atStart) ↔
        ∃ r' ∈ splitAnchors r, ∃ q ∈ Regex.run nocase r' p, q.rest = rest ∧ q.atStart = atStart := by
  intro r
  induction r with
  | alt a b iha ihb =>
    intro p rest atStart
    unfold splitAnchors
    split
    · simp
    · simp only [Regex.run, List.mem_append]
      constructor
      · rintro ⟨q, hq | hq, h⟩
        · obtain ⟨r', hr', hq'⟩ := (iha p rest atStart).1 ⟨q, hq, h⟩
          exact ⟨r', Or.inl hr', hq'⟩
        · obtain ⟨r', hr', hq'⟩ := (ihb p rest atStart).1 ⟨q, hq, h⟩
          exact ⟨r', Or.inr hr', hq'⟩
      · rintro ⟨r', hr' | hr', hq'⟩
        · obtain ⟨q, hq, h⟩ := (iha p rest atStart).2 ⟨r', hr', hq'⟩
          exact ⟨q, Or.inl hq, h⟩
        · obtain ⟨q, hq, h⟩ := (ihb p rest atStart).2 ⟨r', hr', hq'⟩
          exact ⟨q, Or.inr hq, h⟩
  | group i r ih =>
    intro p rest atStart
    unfold splitAnchors
    split
    · simp
    · rw [← ih p rest atStart]
      simp only [Regex.run, List.mem_map]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
        exact ⟨q, hq, h⟩
      · rintro ⟨q, hq, h⟩
        exact ⟨_, ⟨q, hq, rfl⟩, h⟩
  | seq a b iha ihb =>
    intro p rest atStart
    constructor
    · rintro ⟨q, hq, h⟩
      simp only [Regex.run, List.mem_flatMap] at hq
      obtain ⟨m, hm, hq⟩ := hq
      obtain ⟨a', ha', m', hm', hmr, hma⟩ := (iha p m.rest m.atStart).1 ⟨m, hm, rfl, rfl⟩
      obtain ⟨q2, hq2, hq2r, hq2a⟩ := run_captures_irrel nocase b m m' hmr.symm hma.symm q hq
      obtain ⟨b', hb', q3, hq3, h3⟩ :=
        (ihb m' rest atStart).1 ⟨q2, hq2, hq2r.trans h.1, hq2a.trans h.2⟩
      refine ⟨.seq a' b', ?_, q3, ?_, h3⟩
      · simp only [splitAnchors, List.mem_flatMap, List.mem_map]
        exact ⟨a', ha', b', hb', rfl⟩
      · simp only [Regex.run, List.mem_flatMap]
        exact ⟨m', hm', hq3⟩
    · rintro ⟨r', hr', q, hq, h⟩
      simp only [splitAnchors, List.mem_flatMap, List.mem_map] at hr'
      obtain ⟨a', ha', b', hb', rfl⟩ := hr'
      simp only [Regex.run, List.mem_flatMap] at hq
      obtain ⟨m', hm', hq⟩ := hq
      obtain ⟨q2, hq2, h2⟩ := (ihb m' rest atStart).2 ⟨b', hb', q, hq, h⟩
      obtain ⟨m, hm, hmr, hma⟩ := (iha p m'.rest m'.atStart).2 ⟨a', ha', m', hm', rfl, rfl⟩
      obtain ⟨q3, hq3, hq3r, hq3a⟩ := run_captures_irrel nocase b m' m hmr.symm hma.symm q2 hq2
      refine ⟨q3, ?_, hq3r.trans h2.1, hq3a.trans h2.2⟩
      simp only [Regex.run, List.mem_flatMap]
      exact ⟨m, hm, hq3⟩
  | empty | lit _ | cls _ _ | bol | eol | rep _ _ _ _ =>
    intro p rest atStart
    simp [splitAnchors]

theorem test_splitAnchors (nocase : Bool) (r : Regex) (s : String) :
    r.test nocase s = (splitAnchors r).any (fun r' => r'.test nocase s) := by
  suffices r.test nocase s = true ↔ ∃ r' ∈ splitAnchors r, r'.test nocase s = true by
    rw [Bool.eq_iff_iff, this, List.any_eq_true]
  simp only [Regex.test, Regex.search, searchFrom_isSome_iff, List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨u, rest, heq, q, hq⟩
    obtain ⟨r', hr', q', hq', _⟩ := (run_splitAnchors nocase r _ q.rest q.atStart).1 ⟨q, hq, rfl, rfl⟩
    exact ⟨r', hr', u, rest, heq, q', hq'⟩
  · rintro ⟨r', hr', u, rest, heq, q', hq'⟩
    obtain ⟨q, hq, _⟩ := (run_splitAnchors nocase r _ q'.rest q'.atStart).2 ⟨r', hr', q', hq', rfl, rfl⟩
    exact ⟨u, rest, heq, q, hq⟩

/-- One automaton for the union of the alternatives, if each of them has one. -/
def ofRegexList (nocase : Bool) (maxStates : Nat) : List Regex → Option DFA
  | [] => some DFA.empty
  | r :: rs =>
    match ofRegexPlain nocase r maxStates, ofRegexList nocase maxStates rs with
    | some d, some e => some (d.union e)
    | _, _ => none

theorem ofRegexList_sound (nocase : Bool) (maxStates : Nat) :
    ∀ (rs : List Regex) (d : DFA), ofRegexList nocase maxStates rs = some d →
      ∀ s : String, d.accepts s.toList = rs.any (fun r => r.test nocase s) := by
  intro rs
  induction rs with
  | nil =>
    intro d h s
    simp only [ofRegexList, Option.some.injEq] at h
    subst h
    simp [DFA.empty, DFA.accepts_const]
  | cons r rs ih =>
    intro d h s
    simp only [ofRegexList] at h
    split at h
    · next d1 e h1 h2 =>
      cases h
      rw [DFA.accepts_union, ofRegexPlain_sound nocase r maxStates d1 h1 s, ih e h2 s, List.any_cons]
    · cases h

/-- Compile a `DiffProve.Regex` into a `DFA` with PCRE search semantics. An anchor inside the
    pattern is accepted when taking its alternations apart brings it to an edge. Returns `none`
    otherwise (`a^b`, `(?:a$)+`), or if an automaton exceeds `maxStates`. -/
def ofRegex (nocase : Bool) (r : Regex) (maxStates : Nat := 4096) : Option DFA :=
  match ofRegexPlain nocase r maxStates with
  | some d => some d
  | none => if anchorFree r then none else ofRegexList nocase maxStates (splitAnchors r)

/-- Exact soundness theorem: whenever `ofRegex nocase r = some d`, `d` decides `r.test nocase`
    on every string `s`. -/
theorem ofRegex_sound (nocase : Bool) (r : Regex) (maxStates : Nat) (d : DFA)
    (h : ofRegex nocase r maxStates = some d) (s : String) :
    d.accepts s.toList = r.test nocase s := by
  unfold ofRegex at h
  split at h
  · next d0 h0 =>
    cases h
    exact ofRegexPlain_sound nocase r maxStates _ h0 s
  · split at h
    · cases h
    · rw [ofRegexList_sound nocase maxStates _ d h s, ← test_splitAnchors]

end RegexDFA

namespace DFA

/-- Re-export `ofRegex` under `DFA` for ergonomic access. -/
def ofRegex (nocase : Bool) (r : Regex) (maxStates : Nat := 4096) : Option DFA :=
  RegexDFA.ofRegex nocase r maxStates

theorem ofRegex_sound (nocase : Bool) (r : Regex) (maxStates : Nat) (d : DFA)
    (h : DFA.ofRegex nocase r maxStates = some d) (s : String) :
    d.accepts s.toList = r.test nocase s :=
  RegexDFA.ofRegex_sound nocase r maxStates d h s

/-! ## 6. Compiling a deterministic machine with a decidable state type -/

/-- A deterministic machine that reads the classes of a partition. Its states can have any type;
    `Machine.toDFA` numbers the reachable ones. -/
structure Machine (S : Type) where
  partition : CharPartition
  start : S
  step : S → Nat → S
  accept : S → Bool

namespace Machine

variable {S : Type}

def run (m : Machine S) (s : S) : List Char → S
  | [] => s
  | c :: cs => run m (m.step s (m.partition.classify c)) cs

/-- The word is accepted by the machine. -/
def accepts (m : Machine S) (w : List Char) : Bool := m.accept (m.run m.start w)

variable [DecidableEq S]

/-- Successors of `s` for the last `rem` classes, new states being appended to `states`. -/
def row (m : Machine S) (s : S) : Nat → Array S → Array Nat → Array S × Array Nat
  | 0, states, acc => (states, acc)
  | rem + 1, states, acc =>
    let next := m.step s (m.partition.numClasses - (rem + 1))
    match states.findIdx? (fun t => decide (t = next)) with
    | some j => row m s rem states (acc.push j)
    | none => row m s rem (states.push next) (acc.push states.size)

def explore (m : Machine S) : Nat → Nat → Array S → Array (Array Nat) → Array S × Array (Array Nat)
  | 0, _, states, trans => (states, trans)
  | fuel + 1, i, states, trans =>
    match states[i]? with
    | none => (states, trans)
    | some s =>
      let next := m.row s m.partition.numClasses states #[]
      explore m fuel (i + 1) next.1 (trans.push next.2)

/-- Certificate: the state number `i` of `d` stands for `states[i]`. -/
def check (m : Machine S) (d : DFA) (states : Array S) : Bool :=
  (decide (d.partition = m.partition) && decide (states[d.start]? = some m.start)) &&
  (List.range d.numStates).all fun i =>
    match states[i]? with
    | none => false
    | some s =>
      decide (d.accept.getD i false = m.accept s) &&
      (List.range m.partition.numClasses).all fun k =>
        decide (states[(d.trans.getD i #[]).getD k 0]? = some (m.step s k))

/-- The automaton of the machine, or `none` if it has more than `maxStates` states. -/
def toDFA (m : Machine S) (maxStates : Nat := 4096) : Option DFA :=
  let found := m.explore maxStates 0 #[m.start] #[]
  match NFA.mkCheckedDFA m.partition (found.1.map m.accept) found.2 with
  | none => none
  | some d => if m.check d found.1 then some d.prune else none

omit [DecidableEq S] in
private theorem getD_of_lt {α : Type} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

private theorem trans_getD (d : DFA) (i : Nat) (hi : i < d.numStates) (k : Nat)
    (hk : k < d.partition.numClasses) :
    (d.trans.getD i #[]).getD k 0 = (d.stepClass i hi k hk).1 := by
  have h1 : i < d.trans.size := by rw [d.trans_size]; exact hi
  have h2 : k < (d.trans[i]'h1).size := by rw [d.trans_row_size i hi]; exact hk
  rw [getD_of_lt d.trans i #[] h1, getD_of_lt (d.trans[i]'h1) k 0 h2]
  rfl

theorem check_run (m : Machine S) (d : DFA) (states : Array S) (h : m.check d states = true) :
    ∀ (w : List Char) (i : Nat) (hi : i < d.numStates) (s : S), states[i]? = some s →
      states[(d.runFrom i hi w).1]? = some (m.run s w) := by
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp, _⟩, hall⟩ := h
  intro w
  induction w with
  | nil => intro i hi s hs; exact hs
  | cons c cs ih =>
    intro i hi s hs
    have hrow := hall i hi
    rw [hs] at hrow
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hrow
    have hk : d.partition.classify c < d.partition.numClasses := d.partition.classify_lt c
    have hstep := hrow.2 (d.partition.classify c) (by rw [← hp]; exact hk)
    rw [trans_getD d i hi _ hk] at hstep
    have hcl : m.partition.classify c = d.partition.classify c := by rw [hp]
    show states[(d.runFrom (d.step i hi c).1 (d.step i hi c).2 cs).1]? =
      some (m.run (m.step s (m.partition.classify c)) cs)
    rw [hcl]
    exact ih _ _ _ hstep

theorem toDFA_accepts (m : Machine S) (maxStates : Nat) (d : DFA)
    (h : m.toDFA maxStates = some d) (w : List Char) : d.accepts w = m.accepts w := by
  unfold toDFA at h
  dsimp only at h
  generalize (m.explore maxStates 0 #[m.start] #[]).1 = states at h
  generalize (m.explore maxStates 0 #[m.start] #[]).2 = trans at h
  split at h
  · cases h
  · next d' _ =>
    split at h
    · next hc =>
      injection h with h
      subst h
      rw [accepts_prune]
      have hrun := check_run m d' states hc w d'.start d'.start_lt m.start (by
        unfold check at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.1.2)
      have hfin := (d'.runFrom d'.start d'.start_lt w).2
      unfold check at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
      have hrow := hc.2 _ hfin
      rw [hrun] at hrow
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
      have hacc := hrow.1
      rw [getD_of_lt d'.accept _ false (by rw [d'.accept_size]; exact hfin)] at hacc
      exact hacc
    · cases h

end Machine

end DFA

/-! ## 7. Expressions over a request path

  A configuration builds names from the request path `w`: `$uri`, `/data$uri/index.html`, or an
  alias that drops the beginning of `w`. `PathExpr` describes them, and the automata below decide
  properties of their values: membership in a language (`DFA.preimage`) and equality of two of them
  (`DFA.textPaths`, and `DFA.dirPaths` up to trailing slashes). -/

/-- The suffix of `w` after `k` characters, or nothing. -/
def dropHole : Option Nat → List Char → List Char
  | none, _ => []
  | some k, w => w.drop k

/-- `pre`, then the path without its first characters, then `suf`. There is no path in the value
    if `hole` is `none`. -/
structure PathExpr where
  pre  : List Char
  hole : Option Nat
  suf  : List Char
  deriving DecidableEq, Repr

namespace PathExpr

def eval (e : PathExpr) (w : List Char) : List Char := e.pre ++ (dropHole e.hole w ++ e.suf)

/-- The path itself. -/
def path : PathExpr := ⟨[], some 0, []⟩

def const (text : List Char) : PathExpr := ⟨text, none, []⟩

theorem eval_path (w : List Char) : path.eval w = w := by simp [path, eval, dropHole]

theorem eval_const (text w : List Char) : (const text).eval w = text := by
  simp [const, eval, dropHole]

theorem eval_of_constant (e : PathExpr) (h : e.hole = none) (u w : List Char) :
    e.eval u = e.eval w := by
  simp [eval, h, dropHole]

/-- The text before the path, the whole text if there is no path. -/
def head (e : PathExpr) : List Char := if e.hole = none then e.pre ++ e.suf else e.pre

/-- The text after the path. -/
def tail (e : PathExpr) : List Char := if e.hole = none then [] else e.suf

theorem eval_head_tail (e : PathExpr) (w : List Char) :
    e.eval w = e.head ++ (dropHole e.hole w ++ e.tail) := by
  unfold eval head tail
  cases e.hole <;> simp [dropHole]

/-- Concatenation, if at most one of the two values contains the path. -/
def append (a b : PathExpr) : Option PathExpr :=
  if a.hole = none then some ⟨a.pre ++ (a.suf ++ b.pre), b.hole, b.suf⟩
  else if b.hole = none then some ⟨a.pre, a.hole, a.suf ++ (b.pre ++ b.suf)⟩
  else none

theorem eval_append (a b c : PathExpr) (h : a.append b = some c) (w : List Char) :
    c.eval w = a.eval w ++ b.eval w := by
  unfold append at h
  split at h
  · next ha =>
    injection h with h
    subst h
    simp [eval, ha, dropHole]
  · split at h
    · next hb =>
      injection h with h
      subst h
      simp [eval, hb, dropHole]
    · cases h

end PathExpr

/-- The text without its trailing slashes. -/
def trimSlashes : List Char → List Char
  | [] => []
  | c :: cs => if c = '/' ∧ trimSlashes cs = [] then [] else c :: trimSlashes cs

theorem trimSlashes_cons_inj (c : Char) (a b : List Char) :
    trimSlashes (c :: a) = trimSlashes (c :: b) ↔ trimSlashes a = trimSlashes b := by
  simp only [trimSlashes]
  by_cases ha : c = '/' ∧ trimSlashes a = []
  · by_cases hb : c = '/' ∧ trimSlashes b = []
    · rw [ite_eq_left ha, ite_eq_left hb]
      exact ⟨fun _ => ha.2.trans hb.2.symm, fun _ => rfl⟩
    · rw [ite_eq_left ha, ite_eq_right hb]
      exact ⟨fun h => (by cases h), fun h => absurd ⟨ha.1, h.symm.trans ha.2⟩ hb⟩
  · by_cases hb : c = '/' ∧ trimSlashes b = []
    · rw [ite_eq_right ha, ite_eq_left hb]
      exact ⟨fun h => (by cases h), fun h => absurd ⟨hb.1, h.trans hb.2⟩ ha⟩
    · rw [ite_eq_right ha, ite_eq_right hb]
      exact ⟨fun h => (List.cons.inj h).2, fun h => by rw [h]⟩

theorem trimSlashes_cons_ne {c d : Char} (h : c ≠ d) (a b : List Char) :
    trimSlashes (c :: a) ≠ trimSlashes (d :: b) := by
  intro he
  simp only [trimSlashes] at he
  by_cases h1 : c = '/' ∧ trimSlashes a = []
  · by_cases h2 : d = '/' ∧ trimSlashes b = []
    · exact h (h1.1.trans h2.1.symm)
    · rw [ite_eq_left h1, ite_eq_right h2] at he; cases he
  · by_cases h2 : d = '/' ∧ trimSlashes b = []
    · rw [ite_eq_right h1, ite_eq_left h2] at he; cases he
    · rw [ite_eq_right h1, ite_eq_right h2] at he
      exact h (List.cons.inj he).1

theorem count_trimSlashes {c : Char} (hc : c ≠ '/') (l : List Char) :
    (trimSlashes l).count c = l.count c := by
  induction l with
  | nil => rfl
  | cons d t ih =>
    simp only [trimSlashes]
    by_cases h : d = '/' ∧ trimSlashes t = []
    · have hne : d ≠ c := fun e => hc (e.symm.trans h.1)
      rw [ite_eq_left h, List.count_cons, ← ih, h.2]
      simp [hne]
    · rw [ite_eq_right h, List.count_cons, List.count_cons, ih]

theorem trimSlashes_append_eq_nil (x q : List Char) :
    trimSlashes (x ++ q) = [] ↔ (∀ c ∈ x, c = '/') ∧ trimSlashes q = [] := by
  induction x with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, trimSlashes, List.forall_mem_cons]
    by_cases h : a = '/' ∧ trimSlashes (t ++ q) = []
    · rw [ite_eq_left h]
      exact ⟨fun _ => ⟨⟨h.1, (ih.1 h.2).1⟩, (ih.1 h.2).2⟩, fun _ => rfl⟩
    · rw [ite_eq_right h]
      exact ⟨fun h' => (by cases h'), fun h' => absurd ⟨h'.1.1, ih.2 ⟨h'.1.2, h'.2⟩⟩ h⟩

theorem trimSlashes_snoc {c : Char} (hc : c ≠ '/') (a : List Char) :
    trimSlashes (a ++ [c]) = a ++ [c] := by
  induction a with
  | nil => simp [trimSlashes, hc]
  | cons d t ih =>
    simp only [List.cons_append, trimSlashes, ih]
    rw [ite_eq_right (by simp)]

namespace PathEq

/-- The two texts without their common beginning, or `none` if they differ before either ends. -/
def strip : List Char → List Char → Option (List Char × List Char)
  | [], y => some ([], y)
  | a :: x, [] => some (a :: x, [])
  | a :: x, b :: y => if a = b then strip x y else none

theorem strip_none : ∀ {x y : List Char}, strip x y = none → ∀ p q : List Char,
    trimSlashes (x ++ p) ≠ trimSlashes (y ++ q)
  | [], y, h, p, q => by simp [strip] at h
  | a :: x, [], h, p, q => by simp [strip] at h
  | a :: x, b :: y, h, p, q => by
    simp only [strip] at h
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl] at h
      intro he
      simp only [List.cons_append] at he
      exact strip_none h p q ((trimSlashes_cons_inj a _ _).1 he)
    · simp only [List.cons_append]
      exact trimSlashes_cons_ne hab _ _

theorem strip_some : ∀ {x y x' y' : List Char}, strip x y = some (x', y') →
    (x' = [] ∨ y' = []) ∧ (∀ c ∈ x', c ∈ x) ∧ (∀ c ∈ y', c ∈ y) ∧
    ∀ p q : List Char, (trimSlashes (x ++ p) = trimSlashes (y ++ q) ↔
      trimSlashes (x' ++ p) = trimSlashes (y' ++ q))
  | [], y, x', y', h => by
    simp only [strip] at h
    cases h
    exact ⟨Or.inl rfl, fun _ h => h, fun _ h => h, fun _ _ => Iff.rfl⟩
  | a :: x, [], x', y', h => by
    simp only [strip] at h
    cases h
    exact ⟨Or.inr rfl, fun _ h => h, fun _ h => h, fun _ _ => Iff.rfl⟩
  | a :: x, b :: y, x', y', h => by
    simp only [strip] at h
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl] at h
      obtain ⟨h1, h2, h3, h4⟩ := strip_some h
      refine ⟨h1, fun c hc => List.mem_cons_of_mem _ (h2 c hc),
        fun c hc => List.mem_cons_of_mem _ (h3 c hc), fun p q => ?_⟩
      simp only [List.cons_append]
      rw [trimSlashes_cons_inj]
      exact h4 p q
    · rw [ite_eq_right hab] at h; cases h

/-- What is left to compare: `x` and `y` are read and not matched yet, `skip1` and `skip2` are the
    numbers of characters still to drop. -/
structure State where
  skip1 : Option Nat
  skip2 : Option Nat
  x : List Char
  y : List Char
  deriving DecidableEq, Repr

/-- The two values are equal up to trailing slashes if the rest of the path is `u`. -/
def State.Holds (t1 t2 : List Char) (s : State) (u : List Char) : Prop :=
  trimSlashes (s.x ++ (dropHole s.skip1 u ++ t1)) = trimSlashes (s.y ++ (dropHole s.skip2 u ++ t2))

/-- The same for an optional state, `none` being a failure. -/
def Holds (t1 t2 : List Char) : Option State → List Char → Prop
  | none, _ => False
  | some s, u => s.Holds t1 t2 u

def allSlashes (l : List Char) : Bool := l.all fun c => decide (c = '/')

theorem allSlashes_iff (l : List Char) : allSlashes l = true ↔ ∀ c ∈ l, c = '/' := by
  simp [allSlashes]

/-- Removes what is already matched. Once one side is complete, the other one can only add
    trailing slashes, which are forgotten. -/
def settle (t1 t2 : List Char) (s : State) : Option State :=
  match strip s.x s.y with
  | none => none
  | some (x, y) =>
    if s.skip2 = none ∧ y = [] ∧ t2 = [] then
      if allSlashes x then some ⟨s.skip1, s.skip2, [], []⟩ else none
    else if s.skip1 = none ∧ x = [] ∧ t1 = [] then
      if allSlashes y then some ⟨s.skip1, s.skip2, [], []⟩ else none
    else some ⟨s.skip1, s.skip2, x, y⟩

theorem settle_holds (t1 t2 : List Char) (s : State) (u : List Char) :
    Holds t1 t2 (settle t1 t2 s) u ↔ s.Holds t1 t2 u := by
  obtain ⟨k1, k2, x0, y0⟩ := s
  unfold settle
  cases hs : strip x0 y0 with
  | none => exact ⟨False.elim, fun h => strip_none hs _ _ h⟩
  | some xy =>
    obtain ⟨x, y⟩ := xy
    obtain ⟨_, _, _, hiff⟩ := strip_some hs
    have hstart : State.Holds t1 t2 ⟨k1, k2, x0, y0⟩ u ↔ State.Holds t1 t2 ⟨k1, k2, x, y⟩ u :=
      hiff _ _
    rw [hstart]
    dsimp only
    by_cases h : k2 = none ∧ y = [] ∧ t2 = []
    · rw [ite_eq_left h]
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hnil : ∀ z : List Char, State.Holds t1 [] ⟨k1, none, z, []⟩ u ↔
          (∀ c ∈ z, c = '/') ∧ trimSlashes (dropHole k1 u ++ t1) = [] := fun z =>
        trimSlashes_append_eq_nil z _
      by_cases ha : allSlashes x = true
      · rw [ite_eq_left ha]
        show State.Holds t1 [] ⟨k1, none, [], []⟩ u ↔ _
        rw [hnil, hnil]
        exact ⟨fun h => ⟨(allSlashes_iff x).1 ha, h.2⟩, fun h => ⟨fun _ hc => (by cases hc), h.2⟩⟩
      · rw [ite_eq_right ha, hnil]
        exact ⟨False.elim, fun h => ha ((allSlashes_iff x).2 h.1)⟩
    · rw [ite_eq_right h]
      by_cases h' : k1 = none ∧ x = [] ∧ t1 = []
      · rw [ite_eq_left h']
        obtain ⟨rfl, rfl, rfl⟩ := h'
        have hnil : ∀ z : List Char, State.Holds [] t2 ⟨none, k2, [], z⟩ u ↔
            (∀ c ∈ z, c = '/') ∧ trimSlashes (dropHole k2 u ++ t2) = [] := fun z =>
          ⟨fun h => (trimSlashes_append_eq_nil z _).1 h.symm,
            fun h => ((trimSlashes_append_eq_nil z _).2 h).symm⟩
        by_cases ha : allSlashes y = true
        · rw [ite_eq_left ha]
          show State.Holds [] t2 ⟨none, k2, [], []⟩ u ↔ _
          rw [hnil, hnil]
          exact ⟨fun h => ⟨(allSlashes_iff y).1 ha, h.2⟩, fun h => ⟨fun _ hc => (by cases hc), h.2⟩⟩
        · rw [ite_eq_right ha, hnil]
          exact ⟨False.elim, fun h => ha ((allSlashes_iff y).2 h.1)⟩
      · rw [ite_eq_right h']
        exact Iff.rfl

/-- `x` occurs in the text. -/
def occurs (x : List Char) : List Char → Bool
  | [] => x.isEmpty
  | c :: cs => x.isPrefixOf (c :: cs) || occurs x cs

theorem occurs_append (x b : List Char) : ∀ a : List Char, occurs x (a ++ (x ++ b)) = true
  | [] => by
    cases h : x ++ b with
    | nil =>
      have hx : x = [] := (List.append_eq_nil_iff.1 h).1
      simp [occurs, hx]
    | cons c cs =>
      have hp : x.isPrefixOf (c :: cs) = true := by
        rw [List.isPrefixOf_iff_prefix, ← h]
        exact List.prefix_append _ _
      simp [occurs, hp]
  | c :: a => by simp [occurs, occurs_append x b a]

/-- If `x ++ u = u ++ t`, then `x` is a rotation of `t`, so it occurs in `t ++ t`. -/
theorem rotation (t x : List Char) : ∀ (n : Nat) (u : List Char), u.length ≤ n →
    x ++ u = u ++ t → ∃ a b, t ++ t = a ++ (x ++ b) := by
  intro n
  induction n with
  | zero =>
    intro u hn h
    have hu : u = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    subst hu
    simp only [List.append_nil, List.nil_append] at h
    exact ⟨[], t, by rw [h]; rfl⟩
  | succ n ih =>
    intro u hn h
    by_cases hx : x = []
    · exact ⟨[], t ++ t, by rw [hx]; rfl⟩
    · have hp1 : u <+: x ++ u := h ▸ List.prefix_append _ _
      have hp2 : x <+: x ++ u := List.prefix_append _ _
      rcases Nat.le_total u.length x.length with hle | hle
      · obtain ⟨v, rfl⟩ := List.prefix_of_prefix_length_le hp1 hp2 hle
        rw [List.append_assoc] at h
        have ht := List.append_cancel_left h
        exact ⟨v, u, by rw [← ht]; simp⟩
      · obtain ⟨v, rfl⟩ := List.prefix_of_prefix_length_le hp2 hp1 hle
        rw [List.append_assoc] at h
        have hv := List.append_cancel_left h
        have hpos : 0 < x.length := List.length_pos_iff.2 hx
        rw [List.length_append] at hn
        exact ih v (by omega) hv

/-- The text ends with a character that is not a slash. -/
def Solid (t : List Char) : Prop := t ≠ [] ∧ trimSlashes t = t

instance (t : List Char) : Decidable (Solid t) := inferInstanceAs (Decidable (_ ∧ _))

theorem trimSlashes_append_of_ne {t : List Char} (h : trimSlashes t ≠ []) :
    ∀ p : List Char, trimSlashes (p ++ t) = p ++ trimSlashes t
  | [] => rfl
  | c :: p => by
    have ih := trimSlashes_append_of_ne h p
    simp only [List.cons_append, trimSlashes]
    rw [ite_eq_right (fun hc => ?_), ih]
    rw [ih] at hc
    exact h (List.append_eq_nil_iff.1 hc.2).2

theorem Solid.append {t : List Char} (h : Solid t) (p : List Char) : trimSlashes (p ++ t) = p ++ t := by
  rw [trimSlashes_append_of_ne (by rw [h.2]; exact h.1), h.2]

theorem dropHole_suffix (k : Option Nat) (u : List Char) : ∃ v, v ++ dropHole k u = u := by
  cases k with
  | none => exact ⟨u, by simp [dropHole]⟩
  | some n => exact ⟨u.take n, List.take_append_drop n u⟩

/-- `x` is read in advance by a side that has nothing more to drop. The other side ends with `t2`,
    and `x` cannot be a part of what it adds. -/
def hopeless (k : Option Nat) (x y t1 t2 : List Char) : Bool :=
  decide (k = some 0 ∧ y = [] ∧ Solid t1 ∧ Solid t2) &&
    !(let t := t2.take (t2.length - t1.length); occurs x (t ++ t))

theorem hopeless_ne (k k' : Option Nat) (x y t1 t2 u : List Char)
    (h : hopeless k x y t1 t2 = true) :
    trimSlashes (x ++ (dropHole k u ++ t1)) ≠ trimSlashes (y ++ (dropHole k' u ++ t2)) := by
  unfold hopeless at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨rfl, rfl, h1, h2⟩, hocc⟩ := h
  intro he
  obtain ⟨v, hv⟩ := dropHole_suffix k' u
  generalize dropHole k' u = d at he hv
  have he' : (x ++ u) ++ t1 = d ++ t2 := by
    rw [← List.append_assoc, h1.append, List.nil_append, h2.append] at he
    simpa [dropHole] using he
  have hlen : t1.length ≤ t2.length := by
    have h3 := congrArg List.length he'
    have h4 := congrArg List.length hv
    simp only [List.length_append] at h3 h4
    omega
  have hs1 : t1 <:+ d ++ t2 := he' ▸ List.suffix_append _ _
  obtain ⟨t, rfl⟩ := List.suffix_of_suffix_length_le hs1 (List.suffix_append _ _) hlen
  have htake : (t ++ t1).take ((t ++ t1).length - t1.length) = t := by simp
  rw [htake] at hocc
  rw [← List.append_assoc] at he'
  have hrot : (x ++ v) ++ d = d ++ t := by
    have := List.append_cancel_right he'
    rw [← hv, ← List.append_assoc] at this
    exact this
  obtain ⟨a, b, hab⟩ := rotation t (x ++ v) d.length d (Nat.le_refl _) hrot
  rw [hab, List.append_assoc, occurs_append] at hocc
  cases hocc

/-- `settle`, without the states that cannot lead to equal values. -/
def reduce (t1 t2 : List Char) (s : State) : Option State :=
  match settle t1 t2 s with
  | none => none
  | some s =>
    if hopeless s.skip1 s.x s.y t1 t2 || hopeless s.skip2 s.y s.x t2 t1 then none else some s

theorem reduce_holds (t1 t2 : List Char) (s : State) (u : List Char) :
    Holds t1 t2 (reduce t1 t2 s) u ↔ s.Holds t1 t2 u := by
  rw [← settle_holds]
  unfold reduce
  cases settle t1 t2 s with
  | none => exact Iff.rfl
  | some s' =>
    dsimp only
    by_cases h : (hopeless s'.skip1 s'.x s'.y t1 t2 || hopeless s'.skip2 s'.y s'.x t2 t1) = true
    · rw [ite_eq_left h]
      refine ⟨False.elim, fun hs => ?_⟩
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact hopeless_ne _ _ _ _ _ _ u h hs
      · exact hopeless_ne _ _ _ _ _ _ u h (Eq.symm hs)
    · rw [ite_eq_right h]

/-- One of the two sides has nothing in advance, and the texts use the characters of `lits`. -/
def Inv (lits : List Char) (s : State) : Prop :=
  (s.x = [] ∨ s.y = []) ∧ (∀ c ∈ s.x, c ∈ lits) ∧ ∀ c ∈ s.y, c ∈ lits

theorem settle_inv (lits t1 t2 : List Char) (s s' : State) (hx : ∀ c ∈ s.x, c ∈ lits)
    (hy : ∀ c ∈ s.y, c ∈ lits) (h : settle t1 t2 s = some s') : Inv lits s' := by
  have hempty : ∀ k1 k2, Inv lits ⟨k1, k2, [], []⟩ := fun _ _ =>
    ⟨Or.inl rfl, fun _ hc => (by cases hc), fun _ hc => (by cases hc)⟩
  unfold settle at h
  cases hs : strip s.x s.y with
  | none => rw [hs] at h; cases h
  | some xy =>
    obtain ⟨x, y⟩ := xy
    obtain ⟨h1, h2, h3, _⟩ := strip_some hs
    rw [hs] at h
    dsimp only at h
    split at h
    · split at h
      · cases h; exact hempty _ _
      · cases h
    · split at h
      · split at h
        · cases h; exact hempty _ _
        · cases h
      · cases h
        exact ⟨h1, fun c hc => hx c (h2 c hc), fun c hc => hy c (h3 c hc)⟩

theorem reduce_inv (lits t1 t2 : List Char) (s s' : State) (hx : ∀ c ∈ s.x, c ∈ lits)
    (hy : ∀ c ∈ s.y, c ∈ lits) (h : reduce t1 t2 s = some s') : Inv lits s' := by
  unfold reduce at h
  cases hs : settle t1 t2 s with
  | none => rw [hs] at h; cases h
  | some s0 =>
    rw [hs] at h
    dsimp only at h
    split at h
    · cases h
    · cases h; exact settle_inv lits t1 t2 s _ hx hy hs

def decHole : Option Nat → Option Nat
  | none => none
  | some 0 => some 0
  | some (k + 1) => some k

def pushHole (k : Option Nat) (c : Char) (x : List Char) : List Char :=
  if k = some 0 then x ++ [c] else x

theorem push_drop (k : Option Nat) (c : Char) (u x t : List Char) :
    x ++ (dropHole k (c :: u) ++ t) = pushHole k c x ++ (dropHole (decHole k) u ++ t) := by
  match k with
  | none => simp [dropHole, pushHole, decHole]
  | some 0 => simp [dropHole, pushHole, decHole]
  | some (n + 1) => simp [dropHole, pushHole, decHole]

/-- The state after the character `c`, not simplified. -/
def State.next (s : State) (c : Char) : State :=
  ⟨decHole s.skip1, decHole s.skip2, pushHole s.skip1 c s.x, pushHole s.skip2 c s.y⟩

theorem next_holds (t1 t2 : List Char) (s : State) (c : Char) (u : List Char) :
    (s.next c).Holds t1 t2 u ↔ s.Holds t1 t2 (c :: u) := by
  unfold State.Holds State.next
  rw [push_drop s.skip1, push_drop s.skip2]

/-- The state after a character that is in none of the texts. It can only be matched with itself. -/
def State.other (s : State) : Option State :=
  if s.skip1 = some 0 ∧ s.skip2 = some 0 then
    if s.x = [] ∧ s.y = [] then some s else none
  else if s.skip1 = some 0 ∨ s.skip2 = some 0 then none
  else some ⟨decHole s.skip1, decHole s.skip2, s.x, s.y⟩

theorem count_dropHole_le (k : Option Nat) (hk : k ≠ some 0) (c : Char) (u : List Char) :
    (dropHole k (c :: u)).count c ≤ u.count c := by
  match k, hk with
  | none, _ => simp [dropHole]
  | some 0, hk => exact absurd rfl hk
  | some (n + 1), _ =>
    simp only [dropHole, List.drop_succ_cons]
    exact (List.drop_sublist n u).count_le c

theorem other_holds (lits t1 t2 : List Char) (s : State) (hinv : Inv lits s)
    (hslash : '/' ∈ lits) (h1 : ∀ c ∈ t1, c ∈ lits) (h2 : ∀ c ∈ t2, c ∈ lits)
    (c : Char) (hc : c ∉ lits) (u : List Char) :
    Holds t1 t2 s.other u ↔ s.Holds t1 t2 (c :: u) := by
  obtain ⟨k1, k2, x, y⟩ := s
  obtain ⟨hone, hx, hy⟩ := hinv
  dsimp only at hone hx hy
  have hcs : c ≠ '/' := fun e => hc (e ▸ hslash)
  have zero : ∀ l : List Char, (∀ d ∈ l, d ∈ lits) → l.count c = 0 := fun l hl =>
    List.count_eq_zero.2 fun hm => hc (hl c hm)
  unfold State.other
  dsimp only
  by_cases hboth : k1 = some 0 ∧ k2 = some 0
  · rw [ite_eq_left hboth]
    obtain ⟨rfl, rfl⟩ := hboth
    by_cases hxy : x = [] ∧ y = []
    · rw [ite_eq_left hxy]
      obtain ⟨rfl, rfl⟩ := hxy
      simp only [Holds, State.Holds, dropHole, List.nil_append, List.drop_zero, List.cons_append]
      exact (trimSlashes_cons_inj c _ _).symm
    · rw [ite_eq_right hxy]
      refine ⟨False.elim, fun h => ?_⟩
      unfold State.Holds at h
      simp only [dropHole, List.drop_zero, List.cons_append] at h
      cases x with
      | nil =>
        cases y with
        | nil => exact hxy ⟨rfl, rfl⟩
        | cons b y' =>
          have hb : c ≠ b := fun e => hc (e ▸ hy b (List.mem_cons_self ..))
          exact trimSlashes_cons_ne hb _ _ h
      | cons a x' =>
        cases y with
        | nil =>
          have ha : a ≠ c := fun e => hc (e ▸ hx a (List.mem_cons_self ..))
          exact trimSlashes_cons_ne ha _ _ h
        | cons b y' => rcases hone with h | h <;> cases h
  · rw [ite_eq_right hboth]
    by_cases hany : k1 = some 0 ∨ k2 = some 0
    · rw [ite_eq_left hany]
      refine ⟨False.elim, fun h => ?_⟩
      have hcount := congrArg (List.count c) h
      rw [count_trimSlashes hcs, count_trimSlashes hcs] at hcount
      simp only [List.count_append, zero x hx, zero y hy, zero t1 h1, zero t2 h2] at hcount
      have hself : (dropHole (some 0) (c :: u)).count c = u.count c + 1 := by simp [dropHole]
      by_cases hk1 : k1 = some 0
      · have hk2 : k2 ≠ some 0 := fun h => hboth ⟨hk1, h⟩
        have := count_dropHole_le k2 hk2 c u
        rw [hk1, hself] at hcount
        omega
      · have hk2 : k2 = some 0 := hany.resolve_left hk1
        have := count_dropHole_le k1 hk1 c u
        rw [hk2, hself] at hcount
        omega
    · rw [ite_eq_right hany, ← next_holds]
      have hk1 : k1 ≠ some 0 := fun h => hany (Or.inl h)
      have hk2 : k2 ≠ some 0 := fun h => hany (Or.inr h)
      simp only [Holds, State.next, pushHole, ite_eq_right hk1, ite_eq_right hk2]

theorem other_inv (lits : List Char) (s s' : State) (hinv : Inv lits s) (h : s.other = some s') :
    Inv lits s' := by
  unfold State.other at h
  split at h
  · split at h
    · cases h; exact hinv
    · cases h
  · split at h
    · cases h
    · cases h; exact hinv

def litsOf (e1 e2 : PathExpr) : List Char := '/' :: ((e1.pre ++ e1.suf) ++ (e2.pre ++ e2.suf))

/-- Reads the path and compares the two values up to trailing slashes. -/
def machine (e1 e2 : PathExpr) : DFA.Machine (Option State) :=
  let p := CharPartition.ofList (DFA.stringBounds (litsOf e1 e2))
  { partition := p
    start := reduce e1.tail e2.tail ⟨e1.hole, e2.hole, e1.head, e2.head⟩
    step := fun s k =>
      match s with
      | none => none
      | some s =>
        if p.rep k ∈ litsOf e1 e2 then reduce e1.tail e2.tail (s.next (p.rep k)) else s.other
    accept := fun s =>
      match s with
      | none => false
      | some s => decide (trimSlashes (s.x ++ e1.tail) = trimSlashes (s.y ++ e2.tail)) }

theorem head_lits (e : PathExpr) : ∀ c ∈ e.head, c ∈ e.pre ++ e.suf := by
  intro c hc
  unfold PathExpr.head at hc
  split at hc
  · exact hc
  · exact List.mem_append_left _ hc

theorem tail_lits (e : PathExpr) : ∀ c ∈ e.tail, c ∈ e.pre ++ e.suf := by
  intro c hc
  unfold PathExpr.tail at hc
  split at hc
  · cases hc
  · exact List.mem_append_right _ hc

theorem left_lits (e1 e2 : PathExpr) : ∀ c ∈ e1.pre ++ e1.suf, c ∈ litsOf e1 e2 := fun _ hc =>
  List.mem_cons_of_mem _ (List.mem_append_left _ hc)

theorem right_lits (e1 e2 : PathExpr) : ∀ c ∈ e2.pre ++ e2.suf, c ∈ litsOf e1 e2 := fun _ hc =>
  List.mem_cons_of_mem _ (List.mem_append_right _ hc)

theorem machine_run (e1 e2 : PathExpr) : ∀ (u : List Char) (s : Option State),
    (∀ st, s = some st → Inv (litsOf e1 e2) st) →
    ((machine e1 e2).accept ((machine e1 e2).run s u) = true ↔ Holds e1.tail e2.tail s u) := by
  intro u
  induction u with
  | nil =>
    intro s _
    cases s with
    | none => simp [DFA.Machine.run, machine, Holds]
    | some st =>
      have hnil : ∀ k : Option Nat, dropHole k [] = [] := by intro k; cases k <;> simp [dropHole]
      simp [DFA.Machine.run, machine, Holds, State.Holds, hnil]
  | cons c cs ih =>
    intro s hs
    have hrep : ∀ t ∈ litsOf e1 e2,
        ((machine e1 e2).partition.rep ((machine e1 e2).partition.classify c) = t ↔ c = t) :=
      fun t ht => CharPartition.char_invariant _ t c fun b hb h0 =>
        CharPartition.mem_ofList _ b h0 (DFA.mem_stringBounds _ t ht b hb)
    show (machine e1 e2).accept ((machine e1 e2).run ((machine e1 e2).step s
      ((machine e1 e2).partition.classify c)) cs) = true ↔ _
    cases s with
    | none => exact ih none (fun _ h => by cases h)
    | some st =>
      have hinv := hs st rfl
      by_cases hc : c ∈ litsOf e1 e2
      · have hr := (hrep c hc).2 rfl
        have hstep : (machine e1 e2).step (some st) ((machine e1 e2).partition.classify c) =
            reduce e1.tail e2.tail (st.next c) := by
          show (if (machine e1 e2).partition.rep ((machine e1 e2).partition.classify c) ∈ litsOf e1 e2
            then reduce e1.tail e2.tail
              (st.next ((machine e1 e2).partition.rep ((machine e1 e2).partition.classify c)))
            else st.other) = _
          rw [hr, ite_eq_left hc]
        have hpush : ∀ (k : Option Nat) (x : List Char), (∀ d ∈ x, d ∈ litsOf e1 e2) →
            ∀ d ∈ pushHole k c x, d ∈ litsOf e1 e2 := by
          intro k x hx d hd
          unfold pushHole at hd
          split at hd
          · rcases List.mem_append.1 hd with h | h
            · exact hx d h
            · rw [List.mem_singleton.1 h]; exact hc
          · exact hx d hd
        rw [hstep, ih _ (fun st' h => reduce_inv _ _ _ _ _ (hpush _ _ hinv.2.1)
          (hpush _ _ hinv.2.2) h), reduce_holds, next_holds]
        exact Iff.rfl
      · have hr : (machine e1 e2).partition.rep ((machine e1 e2).partition.classify c) ∉
            litsOf e1 e2 := fun hm => hc ((hrep _ hm).1 rfl ▸ hm)
        have hstep : (machine e1 e2).step (some st) ((machine e1 e2).partition.classify c) =
            st.other := by
          show (if (machine e1 e2).partition.rep ((machine e1 e2).partition.classify c) ∈ litsOf e1 e2
            then reduce e1.tail e2.tail
              (st.next ((machine e1 e2).partition.rep ((machine e1 e2).partition.classify c)))
            else st.other) = _
          rw [ite_eq_right hr]
        rw [hstep, ih _ (fun st' h => other_inv _ _ _ hinv h)]
        exact other_holds (litsOf e1 e2) _ _ st hinv (List.mem_cons_self ..)
          (fun d hd => left_lits e1 e2 d (tail_lits e1 d hd))
          (fun d hd => right_lits e1 e2 d (tail_lits e2 d hd)) c hc cs

theorem machine_accepts (e1 e2 : PathExpr) (w : List Char) :
    (machine e1 e2).accepts w = true ↔ trimSlashes (e1.eval w) = trimSlashes (e2.eval w) := by
  have hstart : ∀ st, (machine e1 e2).start = some st → Inv (litsOf e1 e2) st := fun st h =>
    reduce_inv _ _ _ _ _ (fun d hd => left_lits e1 e2 d (head_lits e1 d hd))
      (fun d hd => right_lits e1 e2 d (head_lits e2 d hd)) h
  unfold DFA.Machine.accepts
  rw [machine_run e1 e2 w _ hstart, PathExpr.eval_head_tail e1, PathExpr.eval_head_tail e2]
  exact reduce_holds _ _ _ _

end PathEq

namespace DFA

/-- The paths for which the two values are equal up to trailing slashes. -/
def sameDir (e1 e2 : PathExpr) : Option DFA := (PathEq.machine e1 e2).toDFA 1024

theorem sameDir_accepts (e1 e2 : PathExpr) (d : DFA) (h : sameDir e1 e2 = some d) (w : List Char) :
    d.accepts w = true ↔ trimSlashes (e1.eval w) = trimSlashes (e2.eval w) := by
  rw [Machine.toDFA_accepts _ _ d h w]
  exact PathEq.machine_accepts e1 e2 w

/-- The expression with one more character, which protects the trailing slashes. -/
def guarded (e : PathExpr) : PathExpr := { e with suf := e.suf ++ ['x'] }

theorem eval_guarded (e : PathExpr) (w : List Char) : (guarded e).eval w = e.eval w ++ ['x'] := by
  simp [guarded, PathExpr.eval]

/-- The paths for which the two values are equal. -/
def sameText (e1 e2 : PathExpr) : Option DFA := sameDir (guarded e1) (guarded e2)

theorem sameText_accepts (e1 e2 : PathExpr) (d : DFA) (h : sameText e1 e2 = some d)
    (w : List Char) : d.accepts w = true ↔ e1.eval w = e2.eval w := by
  rw [sameDir_accepts _ _ d h w, eval_guarded, eval_guarded,
    trimSlashes_snoc (by decide), trimSlashes_snoc (by decide)]
  exact ⟨fun h => List.append_cancel_right h, fun h => by rw [h]⟩

/-- The lengths of the two values can be equal, when both contain the path. -/
def lengthsMeet (a b : PathExpr) : Bool :=
  match a.hole, b.hole with
  | some i, some j =>
    let la := a.pre.length + a.suf.length
    let lb := b.pre.length + b.suf.length
    decide ((la ≤ lb ∧ lb + i ≤ la + j) ∨ (lb ≤ la ∧ la + j ≤ lb + i))
  | _, _ => true

theorem lengthsMeet_of_eq (a b : PathExpr) (w : List Char) (h : a.eval w = b.eval w) :
    lengthsMeet a b = true := by
  unfold lengthsMeet
  split
  · next i j hi hj =>
    have hlen := congrArg List.length h
    simp only [PathExpr.eval, hi, hj, dropHole, List.length_append, List.length_drop] at hlen
    simp only [decide_eq_true_eq]
    omega
  · rfl

/-- The constant text `c` can be a value of `e`. -/
def mayEqual (c : List Char) (e : PathExpr) : Bool := e.pre.isPrefixOf c && e.suf.isSuffixOf c

theorem mayEqual_of_eq (c : List Char) (e : PathExpr) (w : List Char) (h : c = e.eval w) :
    mayEqual c e = true := by
  unfold mayEqual
  rw [Bool.and_eq_true, List.isPrefixOf_iff_prefix, List.isSuffixOf_iff_suffix, h]
  refine ⟨List.prefix_append _ _, ?_⟩
  unfold PathExpr.eval
  rw [← List.append_assoc]
  exact List.suffix_append _ _

/-- `sameText`, after the cases that need no automaton. -/
def textPaths (a b : PathExpr) : Option DFA :=
  if a.hole = none ∧ b.hole = none then some (const (decide (a.eval [] = b.eval [])))
  else if a.hole = b.hole ∧ a.pre = b.pre then some (const (decide (a.suf = b.suf)))
  else if lengthsMeet a b = false then some (const false)
  else if a.hole = none ∧ mayEqual (a.eval []) b = false then some (const false)
  else if b.hole = none ∧ mayEqual (b.eval []) a = false then some (const false)
  else sameText a b

theorem textPaths_accepts (a b : PathExpr) (d : DFA) (h : textPaths a b = some d) (w : List Char) :
    d.accepts w = true ↔ a.eval w = b.eval w := by
  have never : (∀ _ : a.eval w = b.eval w, False) →
      ((const false).accepts w = true ↔ a.eval w = b.eval w) := fun hn => by
    rw [accepts_const]
    exact ⟨fun h => (by cases h), fun h => (hn h).elim⟩
  unfold textPaths at h
  split at h
  · next hc =>
    cases h
    rw [accepts_const, decide_eq_true_iff, a.eval_of_constant hc.1 [] w, b.eval_of_constant hc.2 [] w]
  · split at h
    · next hc =>
      cases h
      rw [accepts_const, decide_eq_true_iff]
      unfold PathExpr.eval
      rw [hc.1, hc.2]
      exact ⟨fun h => by rw [h], fun h => List.append_cancel_left (List.append_cancel_left h)⟩
    · split at h
      · next hc =>
        cases h
        exact never fun he => by rw [lengthsMeet_of_eq a b w he] at hc; cases hc
      · split at h
        · next hc =>
          cases h
          refine never fun he => ?_
          rw [mayEqual_of_eq _ b w ((a.eval_of_constant hc.1 [] w).trans he)] at hc
          cases hc.2
        · split at h
          · next hc =>
            cases h
            refine never fun he => ?_
            rw [mayEqual_of_eq _ a w ((b.eval_of_constant hc.1 [] w).trans he.symm)] at hc
            cases hc.2
          · exact sameText_accepts a b d h w

theorem trimSlashes_append_inj (a b : List Char) : ∀ x : List Char,
    trimSlashes (x ++ a) = trimSlashes (x ++ b) ↔ trimSlashes a = trimSlashes b
  | [] => Iff.rfl
  | c :: x => (trimSlashes_cons_inj c _ _).trans (trimSlashes_append_inj a b x)

/-- The expression followed by `m` slashes. -/
def withSlashes (e : PathExpr) (m : Nat) : PathExpr := { e with suf := e.suf ++ List.replicate m '/' }

theorem eval_withSlashes (e : PathExpr) (m : Nat) (w : List Char) :
    (withSlashes e m).eval w = e.eval w ++ List.replicate m '/' := by
  simp [withSlashes, PathExpr.eval]

theorem trimSlashes_replicate (p : List Char) (m : Nat) :
    trimSlashes (p ++ List.replicate m '/') = trimSlashes p := by
  have h : trimSlashes (List.replicate m '/') = trimSlashes [] := by
    have := (trimSlashes_append_eq_nil (List.replicate m '/') []).2
      ⟨fun c hc => List.eq_of_mem_replicate hc, rfl⟩
    rw [List.append_nil] at this
    exact this
  have := (trimSlashes_append_inj (List.replicate m '/') [] p).2 h
  rwa [List.append_nil] at this

theorem trimSlashes_split : ∀ l : List Char, ∃ m, l = trimSlashes l ++ List.replicate m '/'
  | [] => ⟨0, rfl⟩
  | c :: t => by
    obtain ⟨m, hm⟩ := trimSlashes_split t
    simp only [trimSlashes]
    by_cases h : c = '/' ∧ trimSlashes t = []
    · rw [ite_eq_left h]
      rw [h.2, List.nil_append] at hm
      exact ⟨m + 1, by rw [h.1, hm]; rfl⟩
    · rw [ite_eq_right h]
      exact ⟨m, by rw [List.cons_append, ← hm]⟩

/-- The paths for which one of the values is the other one followed by at most `n` slashes. -/
def slashPaths (a b : PathExpr) : Nat → Option DFA
  | 0 => textPaths a b
  | n + 1 =>
    match slashPaths a b n, textPaths a (withSlashes b (n + 1)), textPaths (withSlashes a (n + 1)) b with
    | some d, some d1, some d2 => some (d.union (d1.union d2))
    | _, _, _ => none

theorem slashPaths_accepts (a b : PathExpr) (w : List Char) : ∀ (n : Nat) (d : DFA),
    slashPaths a b n = some d → (d.accepts w = true ↔ ∃ m, m ≤ n ∧
      (a.eval w = b.eval w ++ List.replicate m '/' ∨ a.eval w ++ List.replicate m '/' = b.eval w))
  | 0, d, h => by
    rw [textPaths_accepts a b d h w]
    constructor
    · exact fun he => ⟨0, Nat.le_refl _, Or.inl (by rw [he]; simp)⟩
    · rintro ⟨m, hm, he⟩
      cases Nat.le_zero.1 hm
      simpa using he
  | n + 1, d, h => by
    simp only [slashPaths] at h
    split at h
    · next d0 d1 d2 h0 h1 h2 =>
      cases h
      have e0 := slashPaths_accepts a b w n d0 h0
      have e1 := textPaths_accepts _ _ d1 h1 w
      have e2 := textPaths_accepts _ _ d2 h2 w
      rw [eval_withSlashes] at e1 e2
      rw [accepts_union, accepts_union, Bool.or_eq_true, Bool.or_eq_true, e0, e1, e2]
      constructor
      · rintro (⟨m, hm, he⟩ | he | he)
        · exact ⟨m, Nat.le_succ_of_le hm, he⟩
        · exact ⟨n + 1, Nat.le_refl _, Or.inl he⟩
        · exact ⟨n + 1, Nat.le_refl _, Or.inr he⟩
      · rintro ⟨m, hm, he⟩
        rcases Nat.lt_or_ge n m with hlt | hge
        · have hmn : m = n + 1 := by omega
          subst hmn
          exact Or.inr he
        · exact Or.inl ⟨m, hge, he⟩
    · cases h

/-- More than the difference between the lengths of the two values. -/
def slashBound (a b : PathExpr) : Nat :=
  (a.pre.length + a.suf.length + b.hole.getD 0) + (b.pre.length + b.suf.length + a.hole.getD 0)

theorem slashes_iff (a b : PathExpr) (ha : a.hole ≠ none) (hb : b.hole ≠ none) (w : List Char) :
    (∃ m, m ≤ slashBound a b ∧
      (a.eval w = b.eval w ++ List.replicate m '/' ∨ a.eval w ++ List.replicate m '/' = b.eval w)) ↔
    trimSlashes (a.eval w) = trimSlashes (b.eval w) := by
  constructor
  · rintro ⟨m, _, h | h⟩
    · rw [h, trimSlashes_replicate]
    · rw [← h, trimSlashes_replicate]
  · intro h
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 ha
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hb
    have hla : (a.eval w).length = a.pre.length + (w.length - i + a.suf.length) := by
      simp [PathExpr.eval, hi, dropHole]
    have hlb : (b.eval w).length = b.pre.length + (w.length - j + b.suf.length) := by
      simp [PathExpr.eval, hj, dropHole]
    have hbound : slashBound a b =
        (a.pre.length + a.suf.length + j) + (b.pre.length + b.suf.length + i) := by
      simp [slashBound, hi, hj]
    obtain ⟨m, hm⟩ := trimSlashes_split (a.eval w)
    obtain ⟨n, hn⟩ := trimSlashes_split (b.eval w)
    rw [h] at hm
    generalize trimSlashes (b.eval w) = c at hm hn
    have hlm := congrArg List.length hm
    have hln := congrArg List.length hn
    simp only [List.length_append, List.length_replicate] at hlm hln
    rcases Nat.le_total n m with hle | hle
    · refine ⟨m - n, by omega, Or.inl ?_⟩
      rw [hm, hn, List.append_assoc, List.replicate_append_replicate, Nat.add_sub_cancel' hle]
    · refine ⟨n - m, by omega, Or.inr ?_⟩
      rw [hm, hn, List.append_assoc, List.replicate_append_replicate, Nat.add_sub_cancel' hle]

/-- The constant text `c` can be a value of `e` up to trailing slashes. -/
def mayEqualDir (c : List Char) (e : PathExpr) : Bool :=
  decide (trimSlashes e.suf = []) || (trimSlashes e.suf).isSuffixOf (trimSlashes c)

theorem mayEqualDir_of_eq (c : List Char) (e : PathExpr) (w : List Char)
    (h : trimSlashes c = trimSlashes (e.eval w)) : mayEqualDir c e = true := by
  unfold mayEqualDir
  by_cases hs : trimSlashes e.suf = []
  · simp [hs]
  · rw [Bool.or_eq_true, List.isSuffixOf_iff_suffix, h]
    refine Or.inr ?_
    unfold PathExpr.eval
    rw [← List.append_assoc, PathEq.trimSlashes_append_of_ne hs]
    exact List.suffix_append _ _

/-- `sameDir`, after the cases that need no automaton. If both values contain the path, they differ
    by a bounded number of slashes. -/
def dirPaths (a b : PathExpr) : Option DFA :=
  if a.hole = none ∧ b.hole = none then
    some (const (decide (trimSlashes (a.eval []) = trimSlashes (b.eval []))))
  else if a.hole = b.hole ∧ a.pre = b.pre then
    some (const (decide (trimSlashes a.suf = trimSlashes b.suf)))
  else if a.hole ≠ none ∧ b.hole ≠ none then slashPaths a b (slashBound a b)
  else if a.hole = none ∧ mayEqualDir (a.eval []) b = false then some (const false)
  else if b.hole = none ∧ mayEqualDir (b.eval []) a = false then some (const false)
  else sameDir a b

theorem dirPaths_accepts (a b : PathExpr) (d : DFA) (h : dirPaths a b = some d) (w : List Char) :
    d.accepts w = true ↔ trimSlashes (a.eval w) = trimSlashes (b.eval w) := by
  have never : (∀ _ : trimSlashes (a.eval w) = trimSlashes (b.eval w), False) →
      ((const false).accepts w = true ↔ trimSlashes (a.eval w) = trimSlashes (b.eval w)) :=
    fun hn => by
      rw [accepts_const]
      exact ⟨fun h => (by cases h), fun h => (hn h).elim⟩
  unfold dirPaths at h
  split at h
  · next hc =>
    cases h
    rw [accepts_const, decide_eq_true_iff, a.eval_of_constant hc.1 [] w, b.eval_of_constant hc.2 [] w]
  · split at h
    · next hc =>
      cases h
      rw [accepts_const, decide_eq_true_iff]
      unfold PathExpr.eval
      rw [hc.1, hc.2, trimSlashes_append_inj, trimSlashes_append_inj]
    · split at h
      · next hc => rw [slashPaths_accepts a b w _ d h, slashes_iff a b hc.1 hc.2 w]
      · split at h
        · next hc =>
          cases h
          refine never fun he => ?_
          rw [mayEqualDir_of_eq _ b w (by rw [a.eval_of_constant hc.1 [] w]; exact he)] at hc
          cases hc.2
        · split at h
          · next hc =>
            cases h
            refine never fun he => ?_
            rw [mayEqualDir_of_eq _ a w (by rw [b.eval_of_constant hc.1 [] w]; exact he.symm)] at hc
            cases hc.2
          · exact sameDir_accepts a b d h w

/-! ### Preimages -/

/-- A state of an automaton. -/
abbrev StateOf (d : DFA) : Type := { s : Nat // s < d.numStates }

def acceptsFrom (d : DFA) (q : StateOf d) (w : List Char) : Bool :=
  let fin := d.runFrom q.1 q.2 w
  d.accept[fin.1]'(by rw [d.accept_size]; exact fin.2)

/-- Drops the first characters of the path, then runs `d`. -/
def preimageMachine (d : DFA) (e : PathExpr) : Machine (Option Nat × StateOf d) where
  partition := d.partition
  start := (e.hole, d.runFrom d.start d.start_lt e.pre)
  step := fun s k =>
    match s.1 with
    | none => s
    | some 0 => (some 0, if hk : k < d.partition.numClasses then d.stepClass s.2.1 s.2.2 k hk else s.2)
    | some (n + 1) => (some n, s.2)
  accept := fun s => d.acceptsFrom s.2 e.suf

theorem preimageMachine_run (d : DFA) (e : PathExpr) : ∀ (u : List Char) (k : Option Nat)
    (q : StateOf d), ((preimageMachine d e).run (k, q) u).2 = d.runFrom q.1 q.2 (dropHole k u) := by
  intro u
  induction u with
  | nil => intro k q; cases k <;> simp [Machine.run, dropHole, runFrom]
  | cons c cs ih =>
    intro k q
    match k with
    | none => exact ih none q
    | some 0 =>
      have hstep : (preimageMachine d e).step (some 0, q) ((preimageMachine d e).partition.classify c) =
          (some 0, d.step q.1 q.2 c) := by
        show (some 0, if hk : d.partition.classify c < d.partition.numClasses then
          d.stepClass q.1 q.2 (d.partition.classify c) hk else q) = _
        rw [dite_eq_left (d.partition.classify_lt c)]
        rfl
      show ((preimageMachine d e).run ((preimageMachine d e).step (some 0, q)
        ((preimageMachine d e).partition.classify c)) cs).2 = _
      rw [hstep, ih]
      simp [dropHole, runFrom]
    | some (n + 1) => exact ih (some n) q

/-- The paths for which the value of `e` is accepted by `d`. -/
def preimage (d : DFA) (e : PathExpr) : Option DFA :=
  if e = PathExpr.path then some d else (preimageMachine d e).toDFA 65536

theorem preimage_accepts (d : DFA) (e : PathExpr) (d' : DFA) (h : d.preimage e = some d')
    (w : List Char) : d'.accepts w = d.accepts (e.eval w) := by
  unfold preimage at h
  split at h
  · next he =>
    injection h with h
    subst h
    rw [he, PathExpr.eval_path]
  · rw [Machine.toDFA_accepts _ _ d' h w]
    show d.acceptsFrom ((preimageMachine d e).run
      (e.hole, d.runFrom d.start d.start_lt e.pre) w).2 e.suf = d.acceptsFrom ⟨d.start, d.start_lt⟩ _
    rw [preimageMachine_run]
    unfold acceptsFrom PathExpr.eval
    simp only [runFrom_append]

/-! ### Languages of single conditions -/

/-- The texts that end with a slash. -/
def endsSlash : Option DFA :=
  let p := CharPartition.ofList (stringBounds ['/'])
  Machine.toDFA (S := Bool)
    { partition := p, start := false, step := fun _ k => decide (p.rep k = '/'), accept := id }

/-- The texts that contain the character `target`. -/
def containsChar (target : Char) : Option DFA :=
  let p := CharPartition.ofList (stringBounds [target])
  Machine.toDFA (S := Bool)
    { partition := p, start := false, step := fun s k => s || decide (p.rep k = target), accept := id }

/-- The texts of at least `n` characters. -/
def lengthAtLeast (n : Nat) : Option DFA :=
  Machine.toDFA (S := Nat)
    { partition := CharPartition.trivial, start := 0, step := fun s _ => min n (s + 1),
      accept := fun s => decide (n ≤ s) } (n + 2)

theorem rep_singleton (target c : Char) :
    let p := CharPartition.ofList (stringBounds [target])
    p.rep (p.classify c) = target ↔ c = target :=
  CharPartition.char_invariant _ target c fun b hb h0 =>
    CharPartition.mem_ofList _ b h0 (mem_stringBounds _ target (List.mem_singleton.2 rfl) b hb)

theorem endsSlash_accepts (d : DFA) (h : endsSlash = some d) (w : List Char) :
    d.accepts w = decide (w.getLast? = some '/') := by
  unfold endsSlash at h
  rw [Machine.toDFA_accepts _ _ d h w]
  unfold Machine.accepts
  dsimp only
  generalize hm : Machine.mk (CharPartition.ofList (stringBounds ['/'])) false
    (fun (_ : Bool) k => decide ((CharPartition.ofList (stringBounds ['/'])).rep k = '/')) id = m
  have hrun : ∀ (u : List Char) (b : Bool),
      m.run b u = match u.getLast? with | some c => decide (c = '/') | none => b := by
    intro u
    induction u with
    | nil => intro b; rfl
    | cons c cs ih =>
      intro b
      have hstep : m.step b (m.partition.classify c) = decide (c = '/') := by
        rw [← hm]
        exact decide_eq_decide.2 (rep_singleton '/' c)
      show m.run (m.step b (m.partition.classify c)) cs = _
      rw [hstep, ih, List.getLast?_cons]
      cases cs.getLast? <;> rfl
  show m.run false w = _
  rw [hrun]
  cases w.getLast? <;> simp

theorem containsChar_accepts (target : Char) (d : DFA) (h : containsChar target = some d)
    (w : List Char) : d.accepts w = decide (target ∈ w) := by
  unfold containsChar at h
  rw [Machine.toDFA_accepts _ _ d h w]
  unfold Machine.accepts
  dsimp only
  generalize hm : Machine.mk (CharPartition.ofList (stringBounds [target])) false
    (fun (s : Bool) k =>
      s || decide ((CharPartition.ofList (stringBounds [target])).rep k = target)) id = m
  have hrun : ∀ (u : List Char) (b : Bool), m.run b u = (b || decide (target ∈ u)) := by
    intro u
    induction u with
    | nil => intro b; simp [Machine.run]
    | cons c cs ih =>
      intro b
      have hstep : m.step b (m.partition.classify c) = (b || decide (c = target)) := by
        rw [← hm]
        exact congrArg (b || ·) (decide_eq_decide.2 (rep_singleton target c))
      show m.run (m.step b (m.partition.classify c)) cs = _
      rw [hstep, ih]
      by_cases hc : c = target
      · subst hc; simp
      · have hc' : ¬ target = c := fun e => hc e.symm
        simp [hc, hc']
  show m.run false w = _
  rw [hrun]
  simp

theorem lengthAtLeast_accepts (n : Nat) (d : DFA) (h : lengthAtLeast n = some d) (w : List Char) :
    d.accepts w = decide (n ≤ w.length) := by
  unfold lengthAtLeast at h
  rw [Machine.toDFA_accepts _ _ d h w]
  unfold Machine.accepts
  dsimp only
  generalize hm : Machine.mk CharPartition.trivial 0 (fun (s : Nat) (_ : Nat) => min n (s + 1))
    (fun s => decide (n ≤ s)) = m
  have hrun : ∀ (u : List Char) (s : Nat), (n ≤ m.run s u ↔ n ≤ s + u.length) := by
    intro u
    induction u with
    | nil => intro s; exact Iff.rfl
    | cons c cs ih =>
      intro s
      have hstep : m.step s (m.partition.classify c) = min n (s + 1) := by rw [← hm]
      show n ≤ m.run (m.step s (m.partition.classify c)) cs ↔ _
      rw [hstep, ih, List.length_cons]
      omega
  exact decide_eq_decide.2 (by rw [hrun]; simp)

end DFA

/-! ## 8. Texts without their end

  A capture such as `(.*)` stops before a newline. `Cut` describes the part of the path that is
  kept, and `UriExpr` is a `PathExpr` over this part. -/

theorem snoc_induction {P : List Char → Prop} (nil : P []) (snoc : ∀ u c, P u → P (u ++ [c])) :
    ∀ w, P w := by
  have h : ∀ r : List Char, P r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons c r ih => rw [List.reverse_cons]; exact snoc _ _ ih
  intro w
  have := h w.reverse
  rwa [List.reverse_reverse] at this

/-- The text without its final newline, if it has one. -/
def chopNewline (w : List Char) : List Char :=
  if w.getLast? = some '\n' then w.dropLast else w

theorem chopNewline_snoc (u : List Char) (c : Char) :
    chopNewline (u ++ [c]) = if c = '\n' then u else u ++ [c] := by
  simp [chopNewline]

theorem chopNewline_of_ne {w : List Char} (h : w.getLast? ≠ some '\n') : chopNewline w = w :=
  ite_eq_right h

/-- The text before the first newline. -/
def firstLine : List Char → List Char
  | [] => []
  | c :: cs => if c = '\n' then [] else c :: firstLine cs

theorem firstLine_append_of_not_mem {a : List Char} (b : List Char) (h : '\n' ∉ a) :
    firstLine (a ++ b) = a ++ firstLine b := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    rw [List.mem_cons, not_or] at h
    simp only [List.cons_append, firstLine]
    rw [ite_eq_right (fun e => h.1 e.symm), ih h.2]

theorem firstLine_append_of_mem {a : List Char} (b : List Char) (h : '\n' ∈ a) :
    firstLine (a ++ b) = firstLine a := by
  induction a with
  | nil => cases h
  | cons c a ih =>
    simp only [List.cons_append, firstLine]
    by_cases hc : c = '\n'
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc, ih ((List.mem_cons.1 h).resolve_left fun e => hc e.symm)]

theorem firstLine_of_not_mem {w : List Char} (h : '\n' ∉ w) : firstLine w = w := by
  have := firstLine_append_of_not_mem [] h
  simpa [firstLine] using this

theorem not_mem_firstLine : ∀ w : List Char, '\n' ∉ firstLine w
  | [] => by simp [firstLine]
  | c :: cs => by
    unfold firstLine
    by_cases hc : c = '\n'
    · rw [ite_eq_left hc]; simp
    · rw [ite_eq_right hc, List.mem_cons, not_or]
      exact ⟨fun e => hc e.symm, not_mem_firstLine cs⟩

theorem firstLine_prefix : ∀ w : List Char, firstLine w <+: w
  | [] => List.prefix_rfl
  | c :: cs => by
    unfold firstLine
    by_cases hc : c = '\n'
    · rw [ite_eq_left hc]; exact List.nil_prefix
    · rw [ite_eq_right hc]; exact (List.cons_prefix_cons).2 ⟨rfl, firstLine_prefix cs⟩

theorem firstLine_drop {w : List Char} {k : Nat} (h : '\n' ∉ w.take k) :
    firstLine (w.drop k) = (firstLine w).drop k := by
  rcases Nat.le_total k w.length with hk | hk
  · have hw : firstLine w = w.take k ++ firstLine (w.drop k) := by
      rw [← firstLine_append_of_not_mem _ h, List.take_append_drop]
    have hlen : (w.take k).length = k := by rw [List.length_take]; omega
    have hnil : (w.take k).drop k = [] := List.drop_eq_nil_of_le (Nat.le_of_eq hlen)
    rw [hw, List.drop_append_of_le_length (Nat.le_of_eq hlen.symm), hnil, List.nil_append]
  · rw [List.take_of_length_le hk] at h
    rw [firstLine_of_not_mem h, List.drop_eq_nil_of_le hk]
    rfl

inductive Cut where
  | all     -- the whole text
  | chop    -- without a final newline
  | line    -- up to the first newline
  deriving DecidableEq, Repr

namespace Cut

def apply : Cut → List Char → List Char
  | .all, w => w
  | .chop, w => chopNewline w
  | .line, w => firstLine w

/-- A cut of higher rank keeps at least as much. -/
def rank : Cut → Nat
  | .line => 0
  | .chop => 1
  | .all => 2

theorem apply_prefix (cut : Cut) (w : List Char) : cut.apply w <+: w := by
  cases cut with
  | all => exact List.prefix_rfl
  | line => exact firstLine_prefix w
  | chop =>
    show chopNewline w <+: w
    unfold chopNewline
    split
    · exact List.dropLast_prefix w
    · exact List.prefix_rfl

/-- If two cuts give different texts, the one that keeps more keeps more newlines. -/
theorem count_lt (a b : Cut) (hr : a.rank < b.rank) (w : List Char) (h : a.apply w ≠ b.apply w) :
    (a.apply w).count '\n' < (b.apply w).count '\n' := by
  have hline : ∀ u : List Char, firstLine u ≠ u → (firstLine w).count '\n' < u.count '\n' := by
    intro u hu
    rw [List.count_eq_zero.2 (not_mem_firstLine w), List.count_pos_iff]
    exact Classical.byContradiction fun hn => hu (firstLine_of_not_mem hn)
  cases a with
  | all => cases b <;> simp [rank] at hr
  | chop =>
    cases b with
    | line => simp [rank] at hr
    | chop => simp [rank] at hr
    | all =>
      revert h
      refine snoc_induction (P := fun w => chopNewline w ≠ w →
        (chopNewline w).count '\n' < w.count '\n') (fun h => absurd rfl h) (fun u c _ h => ?_) w
      rw [chopNewline_snoc] at h ⊢
      by_cases hc : c = '\n'
      · rw [ite_eq_left hc, hc]; simp
      · rw [ite_eq_right hc] at h; exact absurd rfl h
  | line =>
    cases b with
    | line => simp [rank] at hr
    | all => exact hline w h
    | chop =>
      refine hline (chopNewline w) fun he => h ?_
      show firstLine w = chopNewline w
      have hm : '\n' ∉ chopNewline w := he ▸ not_mem_firstLine _
      revert hm
      refine snoc_induction (P := fun w => '\n' ∉ chopNewline w → firstLine w = chopNewline w)
        (fun _ => rfl) (fun u c _ hm => ?_) w
      rw [chopNewline_snoc] at hm ⊢
      by_cases hc : c = '\n'
      · rw [ite_eq_left hc] at hm ⊢
        rw [hc, firstLine_append_of_not_mem _ hm]
        simp [firstLine]
      · rw [ite_eq_right hc] at hm ⊢
        exact firstLine_of_not_mem hm

end Cut

/-- `pre`, then the cut path without its first characters, then `suf`. -/
structure UriExpr where
  pre  : List Char
  hole : Option Nat
  suf  : List Char
  cut  : Cut := .all
  deriving DecidableEq, Repr

namespace UriExpr

/-- The same expression over a path that is already cut. -/
def plain (e : UriExpr) : PathExpr := ⟨e.pre, e.hole, e.suf⟩

def eval (e : UriExpr) (w : List Char) : List Char :=
  e.pre ++ (dropHole e.hole (e.cut.apply w) ++ e.suf)

theorem eval_plain (e : UriExpr) (w : List Char) : e.plain.eval (e.cut.apply w) = e.eval w := rfl

/-- The path itself. -/
def path : UriExpr := { pre := [], hole := some 0, suf := [] }

def const (text : List Char) : UriExpr := { pre := text, hole := none, suf := [] }

theorem eval_path (w : List Char) : path.eval w = w := by simp [path, eval, dropHole, Cut.apply]

theorem eval_const (text w : List Char) : (const text).eval w = text := by
  simp [const, eval, dropHole]

theorem eval_of_constant (e : UriExpr) (h : e.hole = none) (u w : List Char) :
    e.eval u = e.eval w := by
  simp [eval, h, dropHole]

/-- Concatenation, if at most one of the two values contains the path. -/
def append (a b : UriExpr) : Option UriExpr :=
  if a.hole = none then some ⟨a.pre ++ (a.suf ++ b.pre), b.hole, b.suf, b.cut⟩
  else if b.hole = none then some ⟨a.pre, a.hole, a.suf ++ (b.pre ++ b.suf), a.cut⟩
  else none

theorem eval_append (a b c : UriExpr) (h : a.append b = some c) (w : List Char) :
    c.eval w = a.eval w ++ b.eval w := by
  unfold append at h
  split at h
  · next ha =>
    injection h with h
    subst h
    simp [eval, ha, dropHole]
  · split at h
    · next hb =>
      injection h with h
      subst h
      simp [eval, hb, dropHole]
    · cases h

end UriExpr

namespace DFA

theorem Machine.run_snoc {S : Type} (m : Machine S) (c : Char) : ∀ (u : List Char) (s : S),
    m.run s (u ++ [c]) = m.step (m.run s u) (m.partition.classify c)
  | [], _ => rfl
  | d :: u, s => Machine.run_snoc m c u (m.step s (m.partition.classify d))

/-- The partition of `d`, where a newline is alone in its class. -/
def withNewline (p : CharPartition) : CharPartition :=
  p.merge (CharPartition.ofList (stringBounds ['\n']))

theorem rep_newline (p : CharPartition) (c : Char) :
    (withNewline p).rep ((withNewline p).classify c) = '\n' ↔ c = '\n' :=
  CharPartition.char_invariant _ '\n' c fun b hb h0 =>
    CharPartition.mem_merge_right _ _
      (CharPartition.mem_ofList _ b h0 (mem_stringBounds _ '\n' (List.mem_singleton.2 rfl) b hb))

theorem step_rep (d : DFA) (q : StateOf d) (c : Char) :
    d.step q.1 q.2 ((withNewline d.partition).rep ((withNewline d.partition).classify c)) =
      d.step q.1 q.2 c :=
  Subtype.ext (stepClass_eq d q.2 q.2 _ _ rfl
    (CharPartition.classify_rep_of_subset d.partition (withNewline d.partition)
      (fun _ hb => CharPartition.mem_merge_left _ _ hb) c))

theorem runFrom_snoc (d : DFA) (q : StateOf d) (u : List Char) (c : Char) :
    d.runFrom q.1 q.2 (u ++ [c]) =
      d.step (d.runFrom q.1 q.2 u).1 (d.runFrom q.1 q.2 u).2 c := by
  rw [runFrom_append]; rfl

/-- Reads `c`, without giving a newline to `d`. -/
def holdNewline (d : DFA) (q : StateOf d) (c : Char) : StateOf d × Bool :=
  if c = '\n' then (q, true) else (d.step q.1 q.2 c, false)

/-- One step of the machine below on the character `c`. -/
def cutStep (cut : Cut) (d : DFA) (s : StateOf d × Bool) (c : Char) : StateOf d × Bool :=
  match cut with
  | .all => (d.step s.1.1 s.1.2 c, false)
  | .line => if s.2 then s else holdNewline d s.1 c
  | .chop => holdNewline d (if s.2 then d.step s.1.1 s.1.2 '\n' else s.1) c

theorem cutStep_rep (cut : Cut) (d : DFA) (s : StateOf d × Bool) (c : Char) :
    cutStep cut d s ((withNewline d.partition).rep ((withNewline d.partition).classify c)) =
      cutStep cut d s c := by
  have hnl := rep_newline d.partition c
  cases cut with
  | all => simp only [cutStep, step_rep]
  | line => simp only [cutStep, holdNewline, step_rep, hnl]
  | chop => simp only [cutStep, holdNewline, step_rep, hnl]

/-- Reads a text and runs `d` on the cut text. The Boolean tells that a newline is held back
    (`chop`), or that the rest is ignored (`line`). -/
def cutMachine (cut : Cut) (d : DFA) : Machine (StateOf d × Bool) where
  partition := withNewline d.partition
  start := (⟨d.start, d.start_lt⟩, false)
  step := fun s k => cutStep cut d s ((withNewline d.partition).rep k)
  accept := fun s => d.acceptsFrom s.1 []

/-- What `cutMachine` remembers besides the state of `d`. -/
def cutFlag : Cut → List Char → Bool
  | .all, _ => false
  | .line, w => decide ('\n' ∈ w)
  | .chop, w => decide (w.getLast? = some '\n')

theorem cutMachine_run (cut : Cut) (d : DFA) (w : List Char) :
    (cutMachine cut d).run (cutMachine cut d).start w =
      (d.runFrom d.start d.start_lt (cut.apply w), cutFlag cut w) := by
  refine snoc_induction (P := fun w => (cutMachine cut d).run (cutMachine cut d).start w =
      (d.runFrom d.start d.start_lt (cut.apply w), cutFlag cut w)) ?_ (fun u c ih => ?_) w
  · cases cut <;> rfl
  · have hrun := fun u => runFrom_snoc d ⟨d.start, d.start_lt⟩ u c
    dsimp only at hrun
    rw [Machine.run_snoc, ih]
    show cutStep cut d _ ((withNewline d.partition).rep ((withNewline d.partition).classify c)) = _
    rw [cutStep_rep]
    cases cut with
    | all => exact Prod.ext (hrun u).symm rfl
    | line =>
      by_cases hu : '\n' ∈ u
      · rw [show cutFlag .line u = true from decide_eq_true hu,
          show cutFlag .line (u ++ [c]) = true from decide_eq_true (List.mem_append_left _ hu),
          show Cut.apply .line (u ++ [c]) = Cut.apply .line u from firstLine_append_of_mem _ hu]
        rfl
      · rw [show cutFlag .line u = false from decide_eq_false hu,
          show Cut.apply .line u = u from firstLine_of_not_mem hu]
        show (if c = '\n' then _ else _) = _
        by_cases hc : c = '\n'
        · have hcut : Cut.apply .line (u ++ ['\n']) = u := by
            show firstLine _ = u
            rw [firstLine_append_of_not_mem _ hu]
            simp [firstLine]
          rw [ite_eq_left hc, hc, hcut]
          exact Prod.ext rfl (by simp [cutFlag])
        · have hc' : ¬ '\n' = c := fun e => hc e.symm
          have hm : '\n' ∉ u ++ [c] := by simp [hu, hc']
          rw [ite_eq_right hc, show Cut.apply .line (u ++ [c]) = u ++ [c] from firstLine_of_not_mem hm,
            show cutFlag .line (u ++ [c]) = false from decide_eq_false hm, hrun]
    | chop =>
      have hq : (if cutFlag .chop u = true then
          d.step (d.runFrom d.start d.start_lt (Cut.apply .chop u)).1
            (d.runFrom d.start d.start_lt (Cut.apply .chop u)).2 '\n'
          else d.runFrom d.start d.start_lt (Cut.apply .chop u)) = d.runFrom d.start d.start_lt u := by
        by_cases hu : u.getLast? = some '\n'
        · rw [ite_eq_left (show cutFlag .chop u = true from decide_eq_true hu)]
          obtain ⟨v, rfl⟩ := List.getLast?_eq_some_iff.1 hu
          rw [show Cut.apply .chop (v ++ ['\n']) = v from
            (chopNewline_snoc v '\n').trans (ite_eq_left rfl)]
          exact (runFrom_snoc d ⟨d.start, d.start_lt⟩ v '\n').symm
        · rw [ite_eq_right (show ¬ cutFlag .chop u = true from fun h => hu (of_decide_eq_true h)),
            show Cut.apply .chop u = u from chopNewline_of_ne hu]
      show holdNewline d (if cutFlag .chop u = true then _ else _) c = _
      rw [hq, show Cut.apply .chop (u ++ [c]) = _ from chopNewline_snoc u c]
      unfold holdNewline
      by_cases hc : c = '\n'
      · rw [ite_eq_left hc, ite_eq_left hc]
        exact Prod.ext rfl (by simp [cutFlag, hc])
      · rw [ite_eq_right hc, ite_eq_right hc, hrun]
        exact Prod.ext rfl (by simp [cutFlag, hc])

/-- The paths whose cut is accepted by `d`. -/
def cutPreimage (cut : Cut) (d : DFA) : Option DFA :=
  if cut = .all ∨ d.numStates = 1 then some d else (cutMachine cut d).toDFA 65536

theorem cutPreimage_accepts (cut : Cut) (d d' : DFA) (h : cutPreimage cut d = some d')
    (w : List Char) : d'.accepts w = d.accepts (cut.apply w) := by
  unfold cutPreimage at h
  split at h
  · next hc =>
    cases h
    rcases hc with rfl | h1
    · rfl
    · rw [accepts_of_one d h1 w, accepts_of_one d h1 (cut.apply w)]
  · rw [Machine.toDFA_accepts _ _ d' h w]
    unfold Machine.accepts
    rw [cutMachine_run]
    rfl

/-- The texts without newline among their first `n` characters. -/
def cleanStart (n : Nat) : Option DFA :=
  Machine.toDFA (S := Nat × Bool)
    { partition := withNewline CharPartition.trivial, start := (n, true)
      step := fun s k =>
        match s.1 with
        | 0 => s
        | m + 1 => (m, s.2 && !decide ((withNewline CharPartition.trivial).rep k = '\n'))
      accept := fun s => s.2 } (2 * n + 4)

theorem cleanStart_accepts (n : Nat) (d : DFA) (h : cleanStart n = some d) (w : List Char) :
    d.accepts w = decide ('\n' ∉ w.take n) := by
  unfold cleanStart at h
  rw [Machine.toDFA_accepts _ _ d h w]
  unfold Machine.accepts
  dsimp only
  generalize hm : Machine.mk (withNewline CharPartition.trivial) (n, true) (fun (s : Nat × Bool) k =>
    match s.1 with
    | 0 => s
    | m + 1 => (m, s.2 && !decide ((withNewline CharPartition.trivial).rep k = '\n')))
    (fun s => s.2) = m
  have hrun : ∀ (u : List Char) (k : Nat) (b : Bool),
      (m.run (k, b) u).2 = (b && decide ('\n' ∉ u.take k)) := by
    intro u
    induction u with
    | nil => intro k b; simp [Machine.run]
    | cons c cs ih =>
      intro k b
      show (m.run (m.step (k, b) (m.partition.classify c)) cs).2 = _
      cases k with
      | zero =>
        have hstep : m.step (0, b) (m.partition.classify c) = (0, b) := by rw [← hm]
        rw [hstep, ih]
        simp
      | succ k =>
        have hstep : m.step (k + 1, b) (m.partition.classify c) = (k, b && !decide (c = '\n')) := by
          rw [← hm]
          exact congrArg (fun x => (k, b && !x)) (decide_eq_decide.2 (rep_newline _ c))
        rw [hstep, ih]
        by_cases hc : c = '\n'
        · simp [hc]
        · have hc' : ¬ '\n' = c := fun e => hc e.symm
          simp [hc, hc']
  rw [hrun, Bool.true_and]

/-- The texts that end with a newline. -/
def endsNewline : Option DFA :=
  Machine.toDFA (S := Bool)
    { partition := withNewline CharPartition.trivial, start := false
      step := fun _ k => decide ((withNewline CharPartition.trivial).rep k = '\n'), accept := id }

theorem endsNewline_accepts (d : DFA) (h : endsNewline = some d) (w : List Char) :
    d.accepts w = decide (w.getLast? = some '\n') := by
  unfold endsNewline at h
  rw [Machine.toDFA_accepts _ _ d h w]
  unfold Machine.accepts
  dsimp only
  refine snoc_induction (P := fun w => id (Machine.run _ false w) = decide (w.getLast? = some '\n'))
    rfl (fun u c _ => ?_) w
  rw [Machine.run_snoc]
  have hlast : (u ++ [c]).getLast? = some '\n' ↔ c = '\n' := by simp
  exact decide_eq_decide.2 ((rep_newline CharPartition.trivial c).trans hlast.symm)

/-- The paths for which the two cuts give the same text. -/
def sameCut (a b : Cut) : Option DFA :=
  if a = b then some univ
  else if a = .line ∨ b = .line then
    (containsChar '\n').bind fun d => (cutPreimage (if a = .line then b else a) d).map compl
  else endsNewline.map compl

theorem firstLine_eq_iff (cut : Cut) (w : List Char) (h : cut ≠ .line) :
    firstLine w = cut.apply w ↔ '\n' ∉ cut.apply w := by
  constructor
  · intro he; rw [← he]; exact not_mem_firstLine w
  · intro hn
    refine Classical.byContradiction fun hne => ?_
    have hr : Cut.rank .line < cut.rank := by cases cut <;> simp [Cut.rank] at h ⊢
    have := Cut.count_lt .line cut hr w hne
    rw [List.count_eq_zero.2 hn] at this
    omega

theorem chopNewline_eq_iff (w : List Char) : chopNewline w = w ↔ w.getLast? ≠ some '\n' := by
  refine ⟨fun h hl => ?_, chopNewline_of_ne⟩
  obtain ⟨v, rfl⟩ := List.getLast?_eq_some_iff.1 hl
  rw [chopNewline_snoc, ite_eq_left rfl] at h
  have := congrArg List.length h
  simp at this

theorem sameCut_accepts (a b : Cut) (d : DFA) (h : sameCut a b = some d) (w : List Char) :
    d.accepts w = true ↔ a.apply w = b.apply w := by
  unfold sameCut at h
  split at h
  · next hab => cases h; rw [hab]; simp [univ, accepts_const]
  · next hab =>
    split at h
    · next hl =>
      obtain ⟨d0, h0, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨d1, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [accepts_compl, cutPreimage_accepts _ _ _ h1, containsChar_accepts _ _ h0, Bool.not_eq_true',
        decide_eq_false_iff_not]
      by_cases ha : a = .line
      · subst ha
        rw [ite_eq_left rfl]
        exact (firstLine_eq_iff b w fun e => hab e.symm).symm
      · rw [ite_eq_right ha]
        cases hl.resolve_left ha
        exact (firstLine_eq_iff a w ha).symm.trans eq_comm
    · next hl =>
      obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [accepts_compl, endsNewline_accepts _ h0, Bool.not_eq_true', decide_eq_false_iff_not]
      rw [not_or] at hl
      have hchop := chopNewline_eq_iff w
      cases a with
      | line => exact absurd rfl hl.1
      | all =>
        cases b with
        | line => exact absurd rfl hl.2
        | all => exact absurd rfl hab
        | chop => exact hchop.symm.trans eq_comm
      | chop =>
        cases b with
        | line => exact absurd rfl hl.2
        | chop => exact absurd rfl hab
        | all => exact hchop.symm

/-- The number of characters at the beginning of the path that have to be free of newlines for
    `sameValues` to be exact. Without this condition the equality is not a regular language: one
    side could repeat what the other one has read before the newline. -/
def newlineGuard (a b : UriExpr) : Nat :=
  if a.hole = none ∨ b.hole = none ∨ a.cut = b.cut then 0
  else if a.cut.rank < b.cut.rank then b.hole.getD 0
  else a.hole.getD 0

/-- The paths for which two values are the same, `same` being the comparison for whole paths. When
    the cuts give different texts, the numbers of newlines are different. -/
def sameValues (same : PathExpr → PathExpr → Option DFA) (a b : UriExpr) : Option DFA :=
  if a.hole = none then (same a.plain b.plain).bind (cutPreimage b.cut)
  else if b.hole = none ∨ a.cut = b.cut then (same a.plain b.plain).bind (cutPreimage a.cut)
  else if '\n' ∈ (a.pre ++ a.suf) ++ (b.pre ++ b.suf) then none
  else
    match (same a.plain b.plain).bind (cutPreimage a.cut), sameCut a.cut b.cut with
    | some d, some agree => some (d.inter agree)
    | _, _ => none

theorem count_eval (e : UriExpr) (hpre : '\n' ∉ e.pre) (hsuf : '\n' ∉ e.suf) (w : List Char) :
    (e.eval w).count '\n' = (dropHole e.hole (e.cut.apply w)).count '\n' := by
  simp [UriExpr.eval, List.count_append, List.count_eq_zero.2 hpre, List.count_eq_zero.2 hsuf]

theorem count_eval_lt (a b : UriExpr) (ha : '\n' ∉ a.pre ∧ '\n' ∉ a.suf)
    (hb : '\n' ∉ b.pre ∧ '\n' ∉ b.suf) (k : Nat) (hk : b.hole = some k) (w : List Char)
    (hclean : '\n' ∉ w.take k) (hr : a.cut.rank < b.cut.rank) (hne : a.cut.apply w ≠ b.cut.apply w) :
    (a.eval w).count '\n' < (b.eval w).count '\n' := by
  rw [count_eval a ha.1 ha.2, count_eval b hb.1 hb.2, hk]
  have h1 : (dropHole a.hole (a.cut.apply w)).count '\n' ≤ (a.cut.apply w).count '\n' := by
    cases a.hole with
    | none => simp [dropHole]
    | some j => exact (List.drop_sublist _ _).count_le _
  have h2 : (dropHole (some k) (b.cut.apply w)).count '\n' = (b.cut.apply w).count '\n' := by
    have h3 : '\n' ∉ (b.cut.apply w).take k := fun hm =>
      hclean (by
        obtain ⟨t, ht⟩ := b.cut.apply_prefix w
        rw [← ht, List.take_append]
        exact List.mem_append_left _ hm)
    have h4 := congrArg (List.count '\n') (List.take_append_drop k (b.cut.apply w))
    rw [List.count_append, List.count_eq_zero.2 h3] at h4
    simpa [dropHole] using h4
  rw [h2]
  exact Nat.lt_of_le_of_lt h1 (Cut.count_lt _ _ hr w hne)

theorem sameValues_accepts (same : PathExpr → PathExpr → Option DFA) (f : List Char → List Char)
    (hcount : ∀ l, (f l).count '\n' = l.count '\n')
    (hsame : ∀ p q d, same p q = some d → ∀ u, d.accepts u = true ↔ f (p.eval u) = f (q.eval u))
    (a b : UriExpr) (d : DFA) (h : sameValues same a b = some d) (w : List Char)
    (hclean : '\n' ∉ w.take (newlineGuard a b)) :
    d.accepts w = true ↔ f (a.eval w) = f (b.eval w) := by
  unfold sameValues at h
  split at h
  · next ha =>
    obtain ⟨d0, h0, h1⟩ := Option.bind_eq_some_iff.1 h
    rw [cutPreimage_accepts _ _ _ h1, hsame _ _ _ h0, b.eval_plain,
      a.plain.eval_of_constant ha _ (a.cut.apply w), a.eval_plain]
  · next ha =>
    split at h
    · next hb =>
      obtain ⟨d0, h0, h1⟩ := Option.bind_eq_some_iff.1 h
      rw [cutPreimage_accepts _ _ _ h1, hsame _ _ _ h0, a.eval_plain]
      rcases hb with hb | hb
      · rw [b.plain.eval_of_constant hb _ (b.cut.apply w), b.eval_plain]
      · rw [hb, b.eval_plain]
    · next hb =>
      split at h
      · cases h
      · next hnl =>
        rw [not_or] at hb
        simp only [List.mem_append, not_or] at hnl
        split at h
        · next d1 agree h1 hagree =>
          cases h
          obtain ⟨d0, h0, h1⟩ := Option.bind_eq_some_iff.1 h1
          rw [accepts_inter, Bool.and_eq_true, cutPreimage_accepts _ _ _ h1, hsame _ _ _ h0,
            sameCut_accepts _ _ _ hagree, a.eval_plain]
          by_cases he : a.cut.apply w = b.cut.apply w
          · rw [he, b.eval_plain]; simp
          · refine ⟨fun h => absurd h.2 he, fun h => ?_⟩
            exfalso
            have hc := congrArg (List.count '\n') h
            rw [hcount, hcount] at hc
            obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 ha
            obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hb.1
            unfold newlineGuard at hclean
            rw [ite_eq_right (by simp [ha, hb.1, hb.2])] at hclean
            by_cases hr : a.cut.rank < b.cut.rank
            · rw [ite_eq_left hr, hj] at hclean
              have := count_eval_lt a b hnl.1 hnl.2 j hj w hclean hr he
              omega
            · rw [ite_eq_right hr, hi] at hclean
              have hr' : b.cut.rank < a.cut.rank := by
                have hne := hb.2
                revert hr hne
                cases a.cut <;> cases b.cut <;> simp [Cut.rank]
              have := count_eval_lt b a hnl.2 hnl.1 i hi w hclean hr' fun e => he e.symm
              omega
        · cases h

end DFA

/-! ## 9. Captures as a part of the subject

  For some patterns that start with `^`, the captures written one after the other, with the texts
  between them, are the subject without a fixed number of characters at the beginning and without
  its end (`Cut`). `captureShape` recognises these patterns: a literal text, then capturing groups
  and literal texts, then possibly `$`. `captureShape_search` states the result. -/

namespace Captures

open Regex (Pos run)
open RegexDFA (anchorFree clsMatch Matches PowPred run_anchorFree_iff)

theorem matchLit_exact : ∀ pat v : List Char, Regex.matchLit false pat v = some [] → v = pat
  | [], v, h => by simpa [Regex.matchLit] using h
  | _ :: _, [], h => by simp [Regex.matchLit] at h
  | c :: cs, d :: v, h => by
    simp only [Regex.matchLit] at h
    split at h
    · next hcd =>
      have hc : c = d := CharPartition.char_eq_of_toNat_eq (Nat.eq_of_beq_eq_true hcd)
      rw [hc, matchLit_exact cs v h]
    · cases h

/-! ### The first match -/

/-- The pattern without a final `$`, and whether there was one. -/
def splitEol : Regex → Bool × Regex
  | .eol => (true, .empty)
  | .seq a b => ((splitEol b).1, .seq a (splitEol b).2)
  | r => (false, r)

/-- A match can end before `rest`. -/
def canEnd (anchored : Bool) (rest : List Char) : Bool :=
  !anchored || decide (rest = [] ∨ rest = ['\n'])

theorem run_eol (p : Pos) : run false .eol p = if canEnd true p.rest then [p] else [] := by
  cases hp : p.rest with
  | nil => simp [run, hp, canEnd]
  | cons c t =>
    cases t with
    | nil =>
      have hc : Nat.beq c.toNat 10 = decide (c = '\n') := by
        by_cases h : c = '\n'
        · subst h; rfl
        · rw [decide_eq_false h]
          cases hb : Nat.beq c.toNat 10 with
          | false => rfl
          | true => exact absurd (CharPartition.char_eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb)) h
      simp [run, hp, canEnd, hc]
    | cons d t => simp [run, hp, canEnd]

theorem run_splitEol : ∀ (r : Regex) (p : Pos), run false r p =
    if (splitEol r).1 then (run false (splitEol r).2 p).flatMap (run false .eol)
    else run false (splitEol r).2 p := by
  intro r
  induction r with
  | eol => intro p; simp [splitEol, run]
  | seq a b _ ihb =>
    intro p
    have hb : run false b = fun q => if (splitEol b).1 then
        (run false (splitEol b).2 q).flatMap (run false .eol) else run false (splitEol b).2 q :=
      funext ihb
    show (run false a p).flatMap (run false b) = if (splitEol b).1 then
      ((run false a p).flatMap (run false (splitEol b).2)).flatMap (run false .eol)
      else (run false a p).flatMap (run false (splitEol b).2)
    rw [hb]
    cases (splitEol b).1 with
    | true => simp only [↓reduceIte, List.flatMap_assoc]
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
  | empty | lit _ | cls _ _ | bol | alt _ _ | rep _ _ _ _ | group _ _ => intro p; simp [splitEol]

theorem head_flatMap_ite {α : Type} (f : α → Bool) : ∀ l : List α,
    (l.flatMap fun x => if f x then [x] else []).head? = l.find? f
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.find?_cons]
    cases f x with
    | true => simp
    | false => simpa using head_flatMap_ite f l

/-- The first match is the first one of the pattern without `$` whose end is allowed. -/
theorem head_run (r : Regex) (p : Pos) : (run false r p).head? =
    (run false (splitEol r).2 p).find? fun q => canEnd (splitEol r).1 q.rest := by
  rw [run_splitEol]
  cases (splitEol r).1 with
  | true =>
    rw [ite_eq_left rfl, show run false .eol = _ from funext run_eol]
    exact head_flatMap_ite _ _
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    cases run false (splitEol r).2 p <;> simp [canEnd]

theorem find_flatMap {α : Type} (f : α → List α) (ok : α → Bool) (q : α) : ∀ l : List α,
    (l.flatMap f).find? ok = some q → ∃ x ∈ l, (f x).find? ok = some q
  | [], h => by simp at h
  | x :: l, h => by
    rw [List.flatMap_cons, List.find?_append] at h
    cases hx : (f x).find? ok with
    | some y =>
      rw [hx] at h
      exact ⟨x, List.mem_cons_self .., hx.trans h⟩
    | none =>
      rw [hx] at h
      obtain ⟨y, hy, hq⟩ := find_flatMap f ok q l h
      exact ⟨y, List.mem_cons_of_mem _ hy, hq⟩

theorem search_bol (r : Regex) (s : String) (captures : List (Nat × List Char))
    (h : (Regex.seq .bol r).search false s = some captures) :
    ∃ q, (run false r { rest := s.toList, atStart := true }).head? = some q ∧
      q.captures = captures := by
  have hlate : ∀ w : List Char, Regex.searchFrom false (.seq .bol r) false w = none := by
    intro w
    induction w with
    | nil => rfl
    | cons c w ih => exact ih
  have hstart : ∀ w : List Char, run false (.seq .bol r) { rest := w, atStart := true } =
      run false r { rest := w, atStart := true } := by
    intro w
    show [_].flatMap (run false r) = _
    simp
  unfold Regex.search at h
  cases hs : s.toList with
  | nil =>
    rw [hs] at h
    unfold Regex.searchFrom at h
    rw [hstart] at h
    exact Option.map_eq_some_iff.1 h
  | cons c w =>
    rw [hs] at h
    unfold Regex.searchFrom at h
    rw [hstart] at h
    split at h
    · next q hq => exact ⟨q, hq, Option.some.inj h⟩
    · rw [hlate] at h; cases h

/-! ### Captures -/

def noGroup : Regex → Bool
  | .seq a b | .alt a b => noGroup a && noGroup b
  | .rep r _ _ _ => noGroup r
  | .group _ _ => false
  | _ => true

theorem iterate_captures (step : Pos → List Pos)
    (hstep : ∀ p, ∀ q ∈ step p, q.captures = p.captures) (greedy : Bool) :
    ∀ (fuel min : Nat) (max : Option Nat) (p : Pos),
      ∀ q ∈ Regex.iterate step greedy fuel min max p, q.captures = p.captures := by
  intro fuel
  induction fuel with
  | zero =>
    intro min max p q hq
    cases min <;> simp [Regex.iterate] at hq
    rw [hq]
  | succ fuel ih =>
    intro min max p q hq
    have hmore : ∀ max', q ∈ (if greedy then
        ((step p).flatMap fun q => if Nat.blt q.rest.length p.rest.length then
          Regex.iterate step greedy fuel 0 max' q else []) ++ [p]
        else p :: ((step p).flatMap fun q => if Nat.blt q.rest.length p.rest.length then
          Regex.iterate step greedy fuel 0 max' q else [])) → q.captures = p.captures := by
      intro max' hq
      have hq' : q = p ∨ q ∈ (step p).flatMap fun q => if Nat.blt q.rest.length p.rest.length then
          Regex.iterate step greedy fuel 0 max' q else [] := by
        cases greedy with
        | true => exact (List.mem_append.1 hq).symm.imp List.mem_singleton.1 id
        | false => exact List.mem_cons.1 hq
      rcases hq' with rfl | hq'
      · rfl
      · obtain ⟨x, hx, hq'⟩ := List.mem_flatMap.1 hq'
        split at hq'
        · exact (ih _ _ _ _ hq').trans (hstep p x hx)
        · cases hq'
    cases min with
    | succ min =>
      obtain ⟨x, hx, hq⟩ := List.mem_flatMap.1 hq
      exact (ih _ _ _ _ hq).trans (hstep p x hx)
    | zero =>
      cases max with
      | none => exact hmore none hq
      | some m =>
        cases m with
        | zero => rw [List.mem_singleton.1 hq]
        | succ m => exact hmore _ hq

theorem run_noGroup : ∀ r : Regex, noGroup r = true →
    ∀ p, ∀ q ∈ run false r p, q.captures = p.captures := by
  intro r
  induction r with
  | empty => intro _ p q hq; rw [List.mem_singleton.1 hq]
  | lit text =>
    intro _ p q hq
    simp only [run] at hq
    split at hq
    · rw [List.mem_singleton.1 hq]
    · split at hq
      · rw [List.mem_singleton.1 hq]
      · cases hq
  | cls negated ranges =>
    intro _ p q hq
    simp only [run] at hq
    split at hq
    · cases hq
    · split at hq
      · rw [List.mem_singleton.1 hq]
      · cases hq
  | bol =>
    intro _ p q hq
    simp only [run] at hq
    split at hq
    · rw [List.mem_singleton.1 hq]
    · cases hq
  | eol =>
    intro _ p q hq
    rw [run_eol] at hq
    split at hq
    · rw [List.mem_singleton.1 hq]
    · cases hq
  | seq a b iha ihb =>
    intro h p q hq
    simp only [noGroup, Bool.and_eq_true] at h
    obtain ⟨x, hx, hq⟩ := List.mem_flatMap.1 hq
    exact (ihb h.2 x q hq).trans (iha h.1 p x hx)
  | alt a b iha ihb =>
    intro h p q hq
    simp only [noGroup, Bool.and_eq_true] at h
    exact (List.mem_append.1 hq).elim (iha h.1 p q) (ihb h.2 p q)
  | rep r min max greedy ih =>
    intro h p q hq
    exact iterate_captures _ (ih h) greedy _ _ _ p q hq
  | group i r _ => intro h; cases h

/-- A part of a pattern that is read from left to right. -/
inductive Piece where
  | text (t : String)
  | group (index : Nat)
  deriving DecidableEq, Repr

def pieces : Regex → Option (List Piece)
  | .empty => some []
  | .lit t => some [.text t]
  | .group i r => if noGroup r = true ∧ anchorFree r = true then some [.group i] else none
  | .seq a b =>
    match pieces a, pieces b with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none
  | _ => none

/-- The pieces read the text, with these captures. -/
inductive Reads : List Piece → List (Nat × List Char) → List Char → Prop where
  | nil : Reads [] [] []
  | text (t : String) {ps cs w} : Reads ps cs w → Reads (.text t :: ps) cs (t.toList ++ w)
  | group (i : Nat) (u : List Char) {ps cs w} : Reads ps cs w →
      Reads (.group i :: ps) ((i, u) :: cs) (u ++ w)

theorem Reads.append {ps cs w ps' cs' w'} (h : Reads ps cs w) (h' : Reads ps' cs' w') :
    Reads (ps ++ ps') (cs ++ cs') (w ++ w') := by
  induction h with
  | nil => exact h'
  | text t _ ih => rw [List.append_assoc]; exact .text t ih
  | group i u _ ih => rw [List.append_assoc]; exact .group i u ih

theorem run_lit (t : String) (p q : Pos) (h : q ∈ run false (.lit t) p) :
    p.rest = t.toList ++ q.rest ∧ q.captures = p.captures := by
  refine ⟨?_, run_noGroup (.lit t) rfl p q h⟩
  obtain ⟨v, hv, hm⟩ := (run_anchorFree_iff false (.lit t) rfl p q.rest).1 ⟨q, h, rfl⟩
  rw [hv, matchLit_exact _ _ hm]

theorem pieces_run : ∀ (r : Regex) (ps : List Piece), pieces r = some ps →
    ∀ p, ∀ q ∈ run false r p, ∃ cs w, Reads ps cs w ∧ p.rest = w ++ q.rest ∧
      q.captures = cs.reverse ++ p.captures := by
  intro r
  induction r with
  | empty =>
    intro ps h p q hq
    cases h
    rw [List.mem_singleton.1 hq]
    exact ⟨[], [], .nil, rfl, rfl⟩
  | lit t =>
    intro ps h p q hq
    cases h
    obtain ⟨h1, h2⟩ := run_lit t p q hq
    exact ⟨[], t.toList ++ [], .text t .nil, by rw [h1, List.append_nil], by simpa using h2⟩
  | group i r _ =>
    intro ps h p q hq
    simp only [pieces] at h
    split at h
    · next hr =>
      cases h
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
      obtain ⟨v, hv, _⟩ := (run_anchorFree_iff false r hr.2 p q0.rest).1 ⟨q0, hq0, rfl⟩
      refine ⟨[(i, v)], v ++ [], .group i v .nil, by rw [hv, List.append_nil], ?_⟩
      have htake : p.rest.take (p.rest.length - q0.rest.length) = v := by rw [hv]; simp
      show (i, p.rest.take (p.rest.length - q0.rest.length)) :: q0.captures = _
      rw [htake, run_noGroup r hr.1 p q0 hq0]
      rfl
    · cases h
  | seq a b iha ihb =>
    intro ps h p q hq
    simp only [pieces] at h
    split at h
    · next xs ys hxs hys =>
      cases h
      obtain ⟨x, hx, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨cs, w, h1, h2, h3⟩ := iha xs hxs p x hx
      obtain ⟨cs', w', h1', h2', h3'⟩ := ihb ys hys x q hq
      refine ⟨cs ++ cs', w ++ w', h1.append h1', by rw [h2, h2', List.append_assoc], ?_⟩
      rw [h3', h3, List.reverse_append, List.append_assoc]
    · cases h
  | cls _ _ | bol | eol | alt _ _ _ _ | rep _ _ _ _ _ => intro ps h; cases h

def groupsOf : List Piece → List Nat
  | [] => []
  | .text _ :: ps => groupsOf ps
  | .group i :: ps => i :: groupsOf ps

/-- The texts of the pieces, one after the other. -/
def piecesText (captures : List (Nat × List Char)) : List Piece → List Char
  | [] => []
  | .text t :: ps => t.toList ++ piecesText captures ps
  | .group i :: ps => (Regex.capture captures i).toList ++ piecesText captures ps

theorem Reads.groups {ps cs w} (h : Reads ps cs w) : cs.map (·.1) = groupsOf ps := by
  induction h with
  | nil => rfl
  | text t _ ih => exact ih
  | group i u _ ih => simp [groupsOf, ih]

theorem Reads.text_eq {ps cs w} (h : Reads ps cs w) (captures : List (Nat × List Char))
    (hc : ∀ c ∈ cs, Regex.capture captures c.1 = String.ofList c.2) : piecesText captures ps = w := by
  induction h with
  | nil => rfl
  | text t _ ih => simp only [piecesText]; rw [ih hc]
  | group i u _ ih =>
    rw [List.forall_mem_cons] at hc
    simp only [piecesText]
    rw [ih hc.2, hc.1, String.toList_ofList]

theorem capture_of_mem : ∀ (cs : List (Nat × List Char)), (cs.map (·.1)).Nodup →
    ∀ c ∈ cs, Regex.capture cs c.1 = String.ofList c.2
  | [], _, c, hc => by cases hc
  | d :: cs, hn, c, hc => by
    rw [List.map_cons, List.nodup_cons] at hn
    unfold Regex.capture
    rw [List.find?_cons]
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [Nat.beq_refl]
    · have hne : Nat.beq d.1 c.1 = false := by
        cases hb : Nat.beq d.1 c.1 with
        | false => rfl
        | true => exact absurd (List.mem_map.2 ⟨c, hc, (Nat.eq_of_beq_eq_true hb).symm⟩) hn.1
      rw [hne]
      exact capture_of_mem cs hn.2 c hc

/-! ### The end of the first match -/

def avoidsNewline : Regex → Bool
  | .lit t => !t.toList.contains '\n'
  | .cls negated ranges => !clsMatch false negated ranges '\n'
  | .seq a b | .alt a b => avoidsNewline a && avoidsNewline b
  | .rep r _ _ _ | .group _ r => avoidsNewline r
  | _ => true

theorem avoidsNewline_spec : ∀ r : Regex, avoidsNewline r = true → ∀ w, Matches false r w → '\n' ∉ w := by
  intro r
  induction r with
  | empty => intro _ w h; rw [show w = [] from h]; simp
  | lit t =>
    intro h w hw
    rw [matchLit_exact _ _ hw]
    simpa [avoidsNewline] using h
  | cls negated ranges =>
    intro h w hw
    obtain ⟨c, rfl, hc⟩ := hw
    intro hm
    rw [← List.mem_singleton.1 hm] at hc
    simp [avoidsNewline, hc] at h
  | bol => intro _ w h; cases h
  | eol => intro _ w h; cases h
  | seq a b iha ihb =>
    intro h w hw
    simp only [avoidsNewline, Bool.and_eq_true] at h
    obtain ⟨u, v, rfl, hu, hv⟩ := hw
    intro hm
    exact (List.mem_append.1 hm).elim (iha h.1 u hu) (ihb h.2 v hv)
  | alt a b iha ihb =>
    intro h w hw
    simp only [avoidsNewline, Bool.and_eq_true] at h
    exact hw.elim (iha h.1 w) (ihb h.2 w)
  | rep r min max greedy ih =>
    intro h w hw
    obtain ⟨k, h1, h2, hk⟩ := hw
    clear h1 h2
    induction k generalizing w with
    | zero => rw [show w = [] from hk]; simp
    | succ k ihk =>
      obtain ⟨u, v, rfl, hu, hv⟩ := hk
      intro hm
      exact (List.mem_append.1 hm).elim (ih h u hu) (ihk v hv)
  | group i r ih => intro h w hw; exact ih h w hw

/-- The pattern matches no empty text. -/
def consumes : Regex → Bool
  | .lit t => !t.toList.isEmpty
  | .cls _ _ => true
  | .seq a b => consumes a || consumes b
  | .alt a b => consumes a && consumes b
  | .rep r min _ _ => decide (0 < min) && consumes r
  | .group _ r => consumes r
  | _ => false

theorem consumes_spec : ∀ r : Regex, consumes r = true → ¬ Matches false r [] := by
  intro r
  induction r with
  | empty | bol | eol => intro h; cases h
  | lit t =>
    intro h hw
    have ht : t.toList = [] := (matchLit_exact _ _ hw).symm
    simp [consumes, ht] at h
  | cls negated ranges => rintro _ ⟨c, hc, _⟩; cases hc
  | seq a b iha ihb =>
    intro h hw
    obtain ⟨u, v, huv, hu, hv⟩ := hw
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 huv.symm
    simp only [consumes, Bool.or_eq_true] at h
    exact h.elim (fun h => iha h hu) (fun h => ihb h hv)
  | alt a b iha ihb =>
    intro h hw
    simp only [consumes, Bool.and_eq_true] at h
    exact hw.elim (iha h.1) (ihb h.2)
  | rep r min max greedy ih =>
    intro h hw
    simp only [consumes, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k, hk, _, hp⟩ := hw
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨u, v, huv, hu, _⟩ := hp
      obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.1 huv.symm
      exact ih h.2 hu
  | group i r ih => intro h hw; exact ih h hw

/-- The pattern matches no text that ends with a newline. -/
def endsClean : Regex → Bool
  | .lit t => decide (t.toList.getLast? ≠ some '\n')
  | .cls negated ranges => !clsMatch false negated ranges '\n'
  | .seq a b => endsClean b && (consumes b || endsClean a)
  | .alt a b => endsClean a && endsClean b
  | .rep r _ _ _ | .group _ r => endsClean r
  | _ => true

theorem getLast_append_ne {u v : List Char} (hu : v = [] → u.getLast? ≠ some '\n')
    (hv : v.getLast? ≠ some '\n') : (u ++ v).getLast? ≠ some '\n' := by
  cases v with
  | nil => simpa using hu rfl
  | cons c v =>
    rw [List.getLast?_append]
    cases h : (c :: v).getLast? with
    | none => simp at h
    | some d => rw [h] at hv; simpa using hv

theorem endsClean_spec : ∀ r : Regex, endsClean r = true →
    ∀ w, Matches false r w → w.getLast? ≠ some '\n' := by
  intro r
  induction r with
  | empty => intro _ w h; rw [show w = [] from h]; simp
  | lit t =>
    intro h w hw
    rw [matchLit_exact _ _ hw]
    exact of_decide_eq_true h
  | cls negated ranges =>
    intro h w hw
    obtain ⟨c, rfl, hc⟩ := hw
    intro hm
    rw [show c = '\n' by simpa using hm] at hc
    simp [endsClean, hc] at h
  | bol => intro _ w h; cases h
  | eol => intro _ w h; cases h
  | seq a b iha ihb =>
    intro h w hw
    simp only [endsClean, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨u, v, rfl, hu, hv⟩ := hw
    refine getLast_append_ne (fun he => ?_) (ihb h.1 v hv)
    subst he
    exact h.2.elim (fun hc => absurd hv (consumes_spec b hc)) fun ha => iha ha u hu
  | alt a b iha ihb =>
    intro h w hw
    simp only [endsClean, Bool.and_eq_true] at h
    exact hw.elim (iha h.1 w) (ihb h.2 w)
  | rep r min max greedy ih =>
    intro h w hw
    obtain ⟨k, h1, h2, hk⟩ := hw
    clear h1 h2
    induction k generalizing w with
    | zero => rw [show w = [] from hk]; simp
    | succ k ihk =>
      obtain ⟨u, v, rfl, hu, hv⟩ := hk
      exact getLast_append_ne (fun _ => ih h u hu) (ihk v hv)
  | group i r ih => intro h w hw; exact ih h w hw

/-- The class that the pattern repeats at its end, as many times as possible. -/
def lastStar : Regex → Option (Bool × List (Nat × Nat))
  | .rep (.cls negated ranges) _ none true => some (negated, ranges)
  | .group _ r => lastStar r
  | .seq a b => if b = .empty then lastStar a else lastStar b
  | _ => none

theorem find_iterate (negated : Bool) (ranges : List (Nat × Nat)) (ok : List Char → Bool) :
    ∀ (fuel min : Nat) (p q : Pos), min + p.rest.length + 1 ≤ fuel →
      (Regex.iterate (run false (.cls negated ranges)) true fuel min none p).find?
        (fun x => ok x.rest) = some q →
      ∀ u z, q.rest = u ++ z → u ≠ [] → (∀ c ∈ u, clsMatch false negated ranges c = true) →
        ok z = false := by
  have hcls := run_anchorFree_iff false (.cls negated ranges) rfl
  intro fuel
  induction fuel with
  | zero => intro min p q h; omega
  | succ fuel ih =>
    intro min p q hfuel h u z hq hu hc
    cases min with
    | succ min =>
      obtain ⟨x, hx, h⟩ := find_flatMap _ _ _ _ h
      obtain ⟨v, hv, _⟩ := (hcls p x.rest).1 ⟨x, hx, rfl⟩
      have hlen := congrArg List.length hv
      rw [List.length_append] at hlen
      exact ih min x q (by omega) h u z hq hu hc
    | zero =>
      have hiter : Regex.iterate (run false (.cls negated ranges)) true (fuel + 1) 0 none p =
          ((run false (.cls negated ranges) p).flatMap fun x =>
            if Nat.blt x.rest.length p.rest.length then
              Regex.iterate (run false (.cls negated ranges)) true fuel 0 none x else []) ++ [p] := rfl
      rw [hiter, List.find?_append] at h
      cases hmore : ((run false (.cls negated ranges) p).flatMap fun x =>
          if Nat.blt x.rest.length p.rest.length then
            Regex.iterate (run false (.cls negated ranges)) true fuel 0 none x else []).find?
          (fun x => ok x.rest) with
      | some y =>
        rw [hmore] at h
        cases h
        obtain ⟨x, hx, h⟩ := find_flatMap _ _ _ _ hmore
        split at h
        · next hlt =>
          have hlt' : x.rest.length < p.rest.length := Nat.le_of_ble_eq_true hlt
          exact ih 0 x _ (by omega) h u z hq hu hc
        · cases h
      | none =>
        rw [hmore] at h
        have hqp : q = p := by
          have h' : [p].find? (fun x => ok x.rest) = some q := h
          exact List.mem_singleton.1 (List.mem_of_find?_eq_some h')
        subst hqp
        cases u with
        | nil => exact absurd rfl hu
        | cons c u =>
          rw [List.forall_mem_cons] at hc
          obtain ⟨x, hx, hxr⟩ := (hcls q (u ++ z)).2 ⟨[c], hq, c, rfl, hc.1⟩
          have hlt : Nat.blt x.rest.length q.rest.length = true := by
            rw [hxr, hq]
            exact Nat.ble_eq_true_of_le (by simp)
          have hpow : ∀ u : List Char, (∀ c ∈ u, clsMatch false negated ranges c = true) →
              PowPred (Matches false (.cls negated ranges)) u.length u := by
            intro u hu
            induction u with
            | nil => rfl
            | cons c u ihu =>
              rw [List.forall_mem_cons] at hu
              exact ⟨[c], u, rfl, ⟨c, rfl, hu.1⟩, ihu hu.2⟩
          have hlen := congrArg List.length hq
          simp only [List.cons_append, List.length_cons] at hlen
          obtain ⟨y, hy, hyr⟩ := (RegexDFA.iterate_iff (run false (.cls negated ranges))
            (Matches false (.cls negated ranges)) (fun p q hq => (hcls p q.rest).1 ⟨q, hq, rfl⟩)
            (fun p u z hp hu => (hcls p z).2 ⟨u, hp, hu⟩) true fuel 0 none x z
            (by rw [hxr]; omega)).2
            ⟨u, hxr, u.length, Nat.zero_le _, fun _ h => (by cases h), hpow u hc.2⟩
          have := List.find?_eq_none.1 hmore y (List.mem_flatMap.2 ⟨x, hx, by
            rw [ite_eq_left hlt]; exact hy⟩)
          rw [hyr] at this
          exact Bool.eq_false_iff.2 this

/-- The first match that can end stops as late as possible. -/
theorem find_lastStar (ok : List Char → Bool) : ∀ (r : Regex) (negated : Bool)
    (ranges : List (Nat × Nat)), lastStar r = some (negated, ranges) → ∀ p q,
      (run false r p).find? (fun x => ok x.rest) = some q →
      ∀ u z, q.rest = u ++ z → u ≠ [] → (∀ c ∈ u, clsMatch false negated ranges c = true) →
        ok z = false := by
  intro r
  induction r with
  | rep r min max greedy _ =>
    intro negated ranges h p q hq
    unfold lastStar at h
    split at h
    · next heq =>
      cases h
      cases heq
      exact find_iterate negated ranges ok _ min p q (Nat.le_refl _) hq
    · next heq => cases heq
    · next heq => cases heq
    · cases h
  | group i r ih =>
    intro negated ranges h p q hq
    have hq' : ((run false r p).map fun x => ({ x with
        captures := (i, p.rest.take (p.rest.length - x.rest.length)) :: x.captures } : Pos)).find?
          (fun x => ok x.rest) = some q := hq
    rw [List.find?_map] at hq'
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hq'
    exact ih negated ranges h p x hx
  | seq a b iha ihb =>
    intro negated ranges h p q hq
    obtain ⟨x, hx, hb⟩ := find_flatMap _ _ _ _ (show
      ((run false a p).flatMap (run false b)).find? (fun x => ok x.rest) = some q from hq)
    simp only [lastStar] at h
    split at h
    · next he =>
      subst he
      have hq' : ((run false a p).flatMap (run false .empty)).find? (fun x => ok x.rest) = some q := hq
      rw [show (run false a p).flatMap (run false .empty) = run false a p from List.flatMap_singleton' _] at hq'
      exact iha negated ranges h p q hq'
    · exact ihb negated ranges h x q hb
  | empty | lit _ | cls _ _ | bol | eol | alt _ _ _ _ => intro negated ranges h; cases h

/-- The part of the text at its beginning that the first match reads, when it is a `Cut`. -/
def endCut (anchored : Bool) (r : Regex) : Option Cut :=
  if anchored then
    if endsClean r then some .chop
    else
      match lastStar r with
      | some (negated, ranges) => if clsMatch false negated ranges '\n' then some .all else none
      | none => none
  else if avoidsNewline r = true ∧ lastStar r = some (true, [(10, 10)]) then some .line
  else none

theorem endCut_spec (anchored : Bool) (r : Regex) (cut : Cut) (h : endCut anchored r = some cut)
    (p q : Pos) (hq : (run false r p).find? (fun x => canEnd anchored x.rest) = some q)
    (v : List Char) (hv : p.rest = v ++ q.rest) (hm : Matches false r v) : v = cut.apply p.rest := by
  unfold endCut at h
  have hend := List.find?_some hq
  split at h
  · next ha =>
    subst ha
    have hend' : q.rest = [] ∨ q.rest = ['\n'] := by simpa [canEnd] using hend
    split at h
    · next hc =>
      cases h
      have hlast := endsClean_spec r hc v hm
      show v = chopNewline p.rest
      rw [hv]
      rcases hend' with he | he
      · rw [he, List.append_nil, chopNewline_of_ne hlast]
      · rw [he, chopNewline_snoc, ite_eq_left rfl]
    · split at h
      · next negated ranges hs =>
        split at h
        · next hnl =>
          cases h
          show v = p.rest
          rcases hend' with he | he
          · rw [hv, he, List.append_nil]
          · have := find_lastStar (canEnd true) r negated ranges hs p q hq ['\n'] [] he (by simp)
              (by simpa using hnl)
            simp [canEnd] at this
        · cases h
      · cases h
  · next ha =>
    split at h
    · next hc =>
      cases h
      have hclean := avoidsNewline_spec r hc.1 v hm
      show v = firstLine p.rest
      rw [hv, firstLine_append_of_not_mem _ hclean]
      cases hr : q.rest with
      | nil => simp [firstLine]
      | cons c t =>
        by_cases hcn : c = '\n'
        · simp [firstLine, hcn]
        · have hmatch : clsMatch false true [(10, 10)] c = true := by
            have hne : ¬ c.toNat = 10 := fun e => hcn (CharPartition.char_eq_of_toNat_eq e)
            cases hb : clsMatch false true [(10, 10)] c with
            | true => rfl
            | false =>
              simp only [clsMatch, Regex.inRanges, List.any_cons, List.any_nil, Bool.or_false,
                Bool.false_and, bne_eq_false_iff_eq, Bool.and_eq_true] at hb
              exact absurd (Nat.le_antisymm (Nat.le_of_ble_eq_true hb.2) (Nat.le_of_ble_eq_true hb.1)) hne
          have := find_lastStar (canEnd anchored) r true [(10, 10)] hc.2 p q hq [c] t hr (by simp)
            (by simpa using hmatch)
          rw [Bool.eq_false_iff.2 ha] at this
          cases this
    · cases h

/-! ### Recognised patterns -/

structure CaptureShape where
  skip  : Nat           -- length of the text before the first group
  cut   : Cut
  parts : List Piece    -- the groups and the texts between them
  deriving DecidableEq, Repr

def splitLit : Regex → List Char × Regex
  | .seq (.lit t) r => (t.toList, r)
  | r => ([], r)

theorem splitLit_run (r : Regex) (ok : Pos → Bool) (p q : Pos)
    (h : (run false r p).find? ok = some q) :
    ∃ x : Pos, p.rest = (splitLit r).1 ++ x.rest ∧ x.captures = p.captures ∧
      (run false (splitLit r).2 x).find? ok = some q := by
  unfold splitLit
  split
  · next t r =>
    obtain ⟨x, hx, h⟩ := find_flatMap _ _ _ _ (show
      ((run false (.lit t) p).flatMap (run false r)).find? ok = some q from h)
    obtain ⟨h1, h2⟩ := run_lit t p x hx
    exact ⟨x, h1, h2, h⟩
  · exact ⟨p, rfl, rfl, h⟩

/-- `^`, a literal text, then groups and literal texts, then possibly `$`. -/
def captureShape : Regex → Option CaptureShape
  | .seq .bol r =>
    let split := splitEol r
    let lead := splitLit split.2
    match pieces lead.2 with
    | none => none
    | some parts =>
      if (groupsOf parts).Nodup ∧ anchorFree lead.2 = true then
        (endCut split.1 lead.2).map fun cut => ⟨lead.1.length, cut, parts⟩
      else none
  | _ => none

/-- When the pattern matches, the groups and the texts between them are the subject without its
    first characters and without its end. -/
theorem captureShape_search (r : Regex) (shape : CaptureShape) (h : captureShape r = some shape)
    (s : String) (captures : List (Nat × List Char)) (hs : r.search false s = some captures) :
    piecesText captures shape.parts = shape.cut.apply (s.toList.drop shape.skip) := by
  unfold captureShape at h
  split at h
  · next r =>
    dsimp only at h
    split at h
    · cases h
    · next parts hparts =>
      split at h
      · next hok =>
        obtain ⟨cut, hcut, rfl⟩ := Option.map_eq_some_iff.1 h
        dsimp only
        obtain ⟨q, hq, rfl⟩ := search_bol r s captures hs
        rw [head_run] at hq
        obtain ⟨x, hx, hxc, hq⟩ := splitLit_run _ _ _ _ hq
        have hmem := List.mem_of_find?_eq_some hq
        obtain ⟨cs, w, hreads, hw, hc⟩ := pieces_run _ _ hparts x q hmem
        obtain ⟨v, hv, hm⟩ := (run_anchorFree_iff false _ hok.2 x q.rest).1 ⟨q, hmem, rfl⟩
        have hvw : v = w := List.append_cancel_right (hv.symm.trans hw)
        subst hvw
        have hdrop : s.toList.drop (splitLit (splitEol r).2).1.length = x.rest := by
          rw [show s.toList = _ from hx]; simp
        rw [hdrop, ← endCut_spec _ _ _ hcut x q hq v hv hm]
        refine hreads.text_eq _ fun c hcm => ?_
        rw [hc, hxc, List.append_nil]
        refine capture_of_mem _ ?_ c (List.mem_reverse.2 hcm)
        rw [List.map_reverse, hreads.groups]
        exact (List.reverse_perm _).nodup_iff.2 hok.1
      · cases h
  · cases h

end Captures

end DiffProve

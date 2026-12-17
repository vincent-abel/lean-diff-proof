/-
  DiffProve.NginxCert
  -------------------
  Second brick of the certificate for the `kernel` engine: the winner of the Nginx location
  selection, read from a checked product of the location automata (`DiffProve.ProductCert`).

  The cost of the kernel on the Nginx configurations is the box splits of `prepareNginx`
  (docs/diffprove-check.md): each split on the path of a location is a `DFA.combine` (`inter` or
  `diff`) of the path of the box with the automaton of the question. The product of the location
  automata removes the combinations: `ProductCert.check_sound` gives, for every path, the state of
  every component, hence the acceptance of every component at its state in the product state, hence
  the first component that accepts — the winner of the location selection.

  This file states the per-path lemma and its pieces:
    - `ProductCert.firstLabelGo` reads the label of the first component that accepts a word, from
      a product state; `firstLabelGo_spec` states that this is the winner of `SymSet.firstMatch`
      over the guards, when the acceptances are read from the product state; `firstMatch_read`
      instantiates it with a checked certificate (`ProductCert.accepts_read`);
    - `ProductCert.firstMatch_congr`: two guard lists that agree pointwise — the acceptances on a
      word and the labels — have the same winner;
    - `ProductCert.retab` retabulates an automaton over a coarser partition, the tables as plain
      lists as the producer of the certificate emits them (`product_cert.retabulate`);
      `retab_accepts` states that the language does not change, so the retabulated components of a
      certificate decide the guards they are built from;
    - `NginxCert.selectLocation_read`: the winner of `Http.selectLocation` — the location selection
      of `Http.evalServers`, by `NginxSym.locationGuards_select` — is read from the product state
      of the path, with no automaton combination;
    - `NginxCert.evalNginx_read`: the outcome of `Http.evalNginx` on a configuration whose
      locations are all direct is read from the product state — the winner, handled by
      `LocationBlock.handle`, or `404` when no location is selected;
    - `NginxCert.evalServers_read`: the same reading for a list of servers sharing one product —
      the producer numbers the components of every server one after the other
      (`ProductCert.concat`), the guards of a server are its slice from its offset
      (`ProductCert.serverOffset`, `ProductCert.serverSlice`) — the outcome of `Http.evalServers`
      on every request: the null byte refusal, the unmodelled server outside the list, and the
      winner of the server's slice handled by `LocationBlock.handle`;
    - `NginxCert.cellOutcome_read`: the outcome read per product state and per dimensions —
      `cellOutcome ps c i rest` is the winner of the server `rest.server` at the product state `i`,
      handled with the dimensions `rest` other than the path (`requestOfDims`), which
      `handle_dims_congr` shows is all `LocationBlock.handle` reads; so the outcome of
      `Http.evalServers` on every request without a null byte in its path is read from the product
      state where its path ends and from its dimensions, with no automaton combination;
    - `NginxCert.ngDecides_read`: an obligation `Intent.NgDecides` — every valid request of a set
      gets an outcome of `allowed` — is checked per cell: a check of every cell (product state ×
      dimensions, the states of a checked certificate being finite and `ProductCert.runFrom_lt`
      keeping a run in them) that the requests of the cell are in the set only when its outcome is
      covered gives the obligation.
-/

import DiffProve.ProductCert
import DiffProve.NginxSym
import DiffProve.Intent

namespace DiffProve

open DiffProve.Http (LocationBlock selectLocation evalNginx evalServers hasNullByte
  HttpRequest HttpOutcome)

namespace ProductCert

/-! ### The winner read from a product state -/

/-- The label of the first component that accepts a word, read from a product state: the components
    are the pairs of `ds`, in order; the component at position `k` (counted from `start`) is tested
    at its state in `states[i]` (`stateAt c i (start + k)`); `deflt` when none accepts. Plain lists
    and `Nat` numbers: no combination, no search. -/
def firstLabelGo {β : Type} (c : ProductCert) (i : Nat) :
    Nat → List (DFA × β) → β → β
  | _, [], deflt => deflt
  | start, (d, l) :: gs, deflt =>
      if d.acc (stateAt c i start) then l else firstLabelGo c i (start + 1) gs deflt

/-- **The winner read from a product state.** When the acceptance of every component of `ds` on `w`
    is read at its state in the product state `i` (`stateAt c i (start + k)`), the winner of
    `SymSet.firstMatch` — the label of the first component that accepts — is what `firstLabelGo`
    reads from `i`. -/
theorem firstLabelGo_spec {β : Type} {c : ProductCert} {i : Nat} {w : List Char} :
    ∀ (ds : List (DFA × β)) (start : Nat) (deflt : β),
      (∀ (k : Nat) (hk : k < ds.length),
        ds[k].1.accepts w = ds[k].1.acc (stateAt c i (start + k))) →
      SymSet.firstMatch ds deflt w = firstLabelGo c i start ds deflt := by
  intro ds
  induction ds with
  | nil => intro start deflt _; rfl
  | cons hd tl ih =>
    intro start deflt h
    obtain ⟨d, l⟩ := hd
    have h0 : d.accepts w = d.acc (stateAt c i start) := by
      have := h 0 (by simp)
      simpa using this
    show (if d.accepts w then l else SymSet.firstMatch tl deflt w) =
      (if d.acc (stateAt c i start) then l else firstLabelGo c i (start + 1) tl deflt)
    rw [h0]
    split
    · rfl
    · refine ih (start + 1) deflt fun k hk => ?_
      have h1 := h (k + 1) (by simp only [List.length_cons]; omega)
      have heq : start + (k + 1) = start + 1 + k := by omega
      rw [heq] at h1
      simpa using h1

/-- **The winner of a checked product.** If the product of the components of `ds` is checked, then
    the winner of `SymSet.firstMatch` over `ds` — the label of the first component that accepts —
    is read from the product state where the run of the certificate on `w` ends. -/
theorem firstMatch_read {β : Type} {ds : List (DFA × β)} {c : ProductCert}
    (h : ProductCert.check (ds.map Prod.fst) c = true) (w : List Char) (deflt : β) :
    SymSet.firstMatch ds deflt w = firstLabelGo c (ProductCert.runFrom c 0 w) 0 ds deflt := by
  obtain ⟨i2, _, hr, hacc⟩ := accepts_read h w
  have hlen : (ds.map Prod.fst).length = ds.length := List.length_map ..
  have hspec : SymSet.firstMatch ds deflt w = firstLabelGo c i2 0 ds deflt := by
    refine firstLabelGo_spec ds 0 deflt (fun k hk => ?_)
    have h1 := hacc k (by rw [hlen]; exact hk)
    have h2 : (ds.map Prod.fst)[k] = (ds[k]).1 :=
      List.getElem_map (f := Prod.fst) (h := by rw [hlen]; exact hk)
    rw [h2] at h1
    simpa using h1
  rw [hspec, ← hr]

/-- Two guard lists that agree pointwise — the acceptances on `w` and the labels — have the same
    winner. -/
theorem firstMatch_congr {β : Type} {w : List Char} :
    ∀ (gs ps : List (DFA × β)) (deflt : β), (hlen : gs.length = ps.length) →
      (∀ (j : Nat) (hj : j < gs.length),
        gs[j].1.accepts w = (ps[j]'(by rw [← hlen]; exact hj)).1.accepts w ∧
        gs[j].2 = (ps[j]'(by rw [← hlen]; exact hj)).2) →
      SymSet.firstMatch gs deflt w = SymSet.firstMatch ps deflt w := by
  intro gs
  induction gs with
  | nil =>
    intro ps deflt hlen _
    cases ps with
    | nil => rfl
    | cons _ _ => simp at hlen <;> omega
  | cons hd tl ih =>
    intro ps deflt hlen h
    cases ps with
    | nil => simp at hlen <;> omega
    | cons hd' tl' =>
      obtain ⟨d, l⟩ := hd
      obtain ⟨d', l'⟩ := hd'
      have h0 := h 0 (by simp)
      show (if d.accepts w then l else SymSet.firstMatch tl deflt w) =
        (if d'.accepts w then l' else SymSet.firstMatch tl' deflt w)
      have ha : d.accepts w = d'.accepts w := by simpa using h0.1
      have hl : l = l' := by simpa using h0.2
      rw [ha, hl]
      split
      · rfl
      · refine ih tl' deflt ?_ ?_
        · simp only [List.length_cons] at hlen ⊢; omega
        · intro k hk
          have h1 := h (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
          simpa using h1

/-! ### Retabulation over a coarser partition -/

/-- The retabulation of an automaton over a partition `m` that is coarser than its own: the same
    states, numbered as in the original, the start state `0`, the acceptances `accept` and the
    transitions `trans`, indexed by the classes of `m`. Plain lists, as the producer of the
    certificate emits them (`product_cert.retabulate`). -/
def retab (m : CharPartition) (n : Nat) (hn : 0 < n) (accept : List Bool)
    (trans : List (List Nat)) : DFA :=
  DFA.ofTable m n hn (fun i => accept.getD i false) (fun i k => (trans.getD i []).getD k 0)

/-- **The retabulation keeps the language.** `d` is an automaton over `d.partition`, every boundary
    of which is a boundary of `m` (`hsub`, a plain list check); `accept` and `trans` are its tables
    read over `m`: the acceptance of state `s` is `accept.getD s false`, and the successor of `s` on
    class `k` of `m` is the successor of `s` on the class of the representative of `k` in
    `d.partition` (`CharPartition.classify_rep_of_subset`). The retabulation accepts the same
    words. The hypotheses are plain tables of numbers, checked by the kernel. -/
theorem retab_accepts (d : DFA) (m : CharPartition)
    (hsub : (d.partition.bounds.all fun b => decide (b ∈ m.bounds)) = true)
    (n : Nat) (hn : 0 < n) (hnum : d.numStates = n) (hstart : d.start = 0)
    (accept : List Bool) (trans : List (List Nat))
    (hacc : (List.range n).all fun i => decide (d.acc i = accept.getD i false))
    (htr : (List.range n).all fun s =>
      (List.range m.numClasses).all fun k =>
        decide (d.next s (d.partition.classify (m.rep k)) = (trans.getD s []).getD k 0))
    (hrange : (List.range n).all fun s =>
      (List.range m.numClasses).all fun k => decide ((trans.getD s []).getD k 0 < n))
    (w : List Char) :
    (retab m n hn accept trans).accepts w = d.accepts w := by
  let r : DFA := retab m n hn accept trans
  show r.accepts w = d.accepts w
  have hrn : r.numStates = n := rfl
  have hr0 : r.start = 0 := rfl
  -- the acceptances agree
  have hacc' : ∀ (s : Nat), s < n → r.acc s = d.acc s := by
    intro s hs
    have h2 : d.acc s = accept.getD s false :=
      of_decide_eq_true (List.all_eq_true.1 hacc s (List.mem_range.2 hs))
    have hsize : s < r.numStates := by rw [hrn]; exact hs
    have hacc_def : r.accept = Array.ofFn (fun i : Fin n => accept.getD i.1 false) := rfl
    have h3 : r.acc s = accept.getD s false := by
      simp only [acc_eq_getElem hsize, hacc_def, Array.getElem_ofFn]
    exact h3.trans h2.symm
  -- the successors of `d` stay in its states
  have dnext_lt : ∀ (s k : Nat), s < d.numStates → k < d.partition.numClasses →
      d.next s k < d.numStates := by
    intro s k hs hk
    have h := (d.stepClass s hs k hk).2
    rw [DFA.next_eq_stepClass d s hs k hk]
    exact h
  -- the successors of the retabulation, read through its tables
  have htrans_def : r.trans = Array.ofFn (fun i : Fin n =>
      Array.ofFn (fun k : Fin m.numClasses =>
        if (trans.getD i.val []).getD k.val 0 < n
        then (trans.getD i.val []).getD k.val 0 else 0)) := rfl
  have hnext : ∀ (s k : Nat), s < n → k < m.numClasses →
      r.next s k = d.next s (d.partition.classify (m.rep k)) := by
    intro s k hs hk
    have hlt : (trans.getD s []).getD k 0 < n :=
      of_decide_eq_true
        (List.all_eq_true.1 (List.all_eq_true.1 hrange s (List.mem_range.2 hs))
          k (List.mem_range.2 hk))
    have htrv : d.next s (d.partition.classify (m.rep k)) = (trans.getD s []).getD k 0 :=
      of_decide_eq_true
        (List.all_eq_true.1 (List.all_eq_true.1 htr s (List.mem_range.2 hs))
          k (List.mem_range.2 hk))
    have hs' : s < r.numStates := by rw [hrn]; exact hs
    calc r.next s k
        = (r.stepClass s hs' k hk).1 := DFA.next_eq_stepClass r s hs' k hk
      _ = if (trans.getD s []).getD k 0 < n then (trans.getD s []).getD k 0 else 0 := by
            simp only [DFA.stepClass, htrans_def, Array.getElem_ofFn]
      _ = (trans.getD s []).getD k 0 := ite_eq_left hlt
      _ = d.next s (d.partition.classify (m.rep k)) := htrv.symm
  -- the language, by induction on the word
  have hlang : ∀ (u : List Char) (s : Nat), s < n → r.langAt s u = d.langAt s u := by
    intro u
    induction u with
    | nil =>
      intro s hs
      show r.acc s = d.acc s
      exact hacc' s hs
    | cons ch cs ih =>
      intro s hs
      show r.langAt (r.next s (m.classify ch)) cs
        = d.langAt (d.next s (d.partition.classify ch)) cs
      have hsub' : ∀ b ∈ d.partition.bounds, b ∈ m.bounds :=
        fun b hb => of_decide_eq_true (List.all_eq_true.1 hsub b hb)
      have hstep : r.next s (m.classify ch) = d.next s (d.partition.classify ch) := by
        rw [hnext s (m.classify ch) hs (m.classify_lt ch)]
        congr 1
        exact CharPartition.classify_rep_of_subset d.partition m hsub' ch
      have hbound : d.next s (d.partition.classify ch) < n := by
        rw [← hnum]
        exact dnext_lt s (d.partition.classify ch) (by rw [hnum]; exact hs)
          (d.partition.classify_lt ch)
      rw [hstep]
      exact ih _ hbound
  rw [DFA.accepts_eq_langAt, DFA.accepts_eq_langAt, hr0, hstart]
  exact hlang w 0 hn

/-! ### The components of several servers: one product, per-server slices -/

/-- The concatenation of the lists of components of several servers, in order: the producer of
    the certificate of an intent with `changes` numbers the components of every server — and the
    path automata of the regions — one after the other, so that one product serves them all. -/
def concat {α : Type} : List (List α) → List α
  | [] => []
  | l :: rest => l ++ concat rest

theorem concat_nil {α : Type} : concat ([] : List (List α)) = [] := rfl

theorem concat_cons {α : Type} (l : List α) (rest : List (List α)) :
    concat (l :: rest) = l ++ concat rest := rfl

theorem concat_append {α : Type} (l₁ l₂ : List (List α)) :
    concat (l₁ ++ l₂) = concat l₁ ++ concat l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, concat_cons, concat_cons, ih, List.append_assoc]

/-- The index at which the components of the server `s` start in the concatenation: the number
    of components of the servers before it. -/
def serverOffset {α : Type} (ps : List (List α)) (s : Nat) : Nat := (concat (ps.take s)).length

/-- The components of the server `s`, as the producer keeps them; they sit in the concatenation at
    the flat indices that start at `serverOffset ps s`. -/
def serverSlice {α : Type} (ps : List (List α)) (s : Nat) : List α := ps.getD s []

/-- The head of the drop of the list of components of the servers after `s`. -/
private theorem drop_eq_cons_getD {α : Type} : ∀ (l : List (List α)) (s : Nat),
    s < l.length → l.drop s = (l.getD s []) :: l.drop (s + 1) := by
  intro l
  induction l with
  | nil => intro s hs; exact absurd hs (by simp)
  | cons a rest ih =>
    intro s hs
    cases s with
    | zero => simp [List.getD_cons_zero]
    | succ s' =>
      have hs' : s' < rest.length := by
        have h := hs
        simp only [List.length_cons] at h
        omega
      rw [show List.drop (s' + 1) (a :: rest) = List.drop s' rest from rfl,
          List.getD_cons_succ,
          show List.drop (s' + 1 + 1) (a :: rest) = List.drop (s' + 1) rest from rfl,
          ih s' hs']

/-- The index of the component `j` of the server `s` in the concatenation is in range. -/
private theorem offset_lt_concat_length {α : Type} (l : List (List α)) (s j : Nat)
    (hs : s < l.length) (hj : j < (l.getD s []).length) :
    (concat (l.take s)).length + j < (concat l).length := by
  have hsplit : concat l = concat (l.take s) ++ concat (l.drop s) := by
    rw [← concat_append, List.take_append_drop]
  have hlen2 : j < (concat (l.drop s)).length := by
    rw [drop_eq_cons_getD l s hs, concat_cons, List.length_append]
    exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
  have hlenEq : (concat l).length = (concat (l.take s)).length + (concat (l.drop s)).length := by
    rw [hsplit, List.length_append]
  omega

/-- **The component of the server `s` in the concatenation.** The component `j` of the server `s`
    is at the flat index `(concat (take s l)).length + j`. -/
private theorem getElem_concat_offset {α : Type} : ∀ (l : List (List α)) (s j : Nat),
    (hj : j < (l.getD s []).length) →
    (hlen : (concat (l.take s)).length + j < (concat l).length) →
    (concat l)[(concat (l.take s)).length + j] = (l.getD s [])[j] := by
  intro l
  induction l with
  | nil => intro s j hj _; exact absurd hj (by simp)
  | cons a rest ih =>
    intro s j hj hlen
    cases s with
    | zero =>
      have hj' : j < a.length := by
        have h := hj
        rwa [List.getD_cons_zero] at h
      have hlen' : j < (a ++ concat rest).length := by
        have h := hlen
        simp only [List.take_zero, concat_nil, List.length_nil, Nat.zero_add, concat_cons,
          List.length_append] at h ⊢
        exact h
      simp only [List.take_zero, concat_nil, List.length_nil, Nat.zero_add, concat_cons,
        List.getD_cons_zero]
      exact List.getElem_append_left hj'
    | succ s' =>
      have hj' : j < (rest.getD s' []).length := by
        rw [← List.getD_cons_succ]
        exact hj
      have hlen' : (concat (rest.take s')).length + j < (concat rest).length := by
        have h := hlen
        simp only [List.take_succ_cons, concat_cons, List.length_append] at h
        omega
      simp only [List.take_succ_cons, concat_cons, List.length_append, List.getD_cons_succ]
      rw [List.getElem_append_right (by omega) (h₂ := by
        rw [List.length_append]
        omega)]
      simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
      exact ih s' j hj' hlen'

end ProductCert

namespace Interval

/-- Whether `n > m` is the same for every `n` of the interval: the lower end is above `m`, or the
    interval is bounded above and does not reach above `m`. -/
def gtSide (i : Interval) (m : Nat) : Bool :=
  match i.hi with
  | none => decide (m < i.lo)
  | some h => decide (m < i.lo) == decide (m < h)

/-- **The body verdict is constant on the interval.** -/
theorem gtSide_spec (i : Interval) (m : Nat) (h : i.gtSide m = true)
    (n n' : Nat) (hn : i.contains n = true) (hn' : i.contains n' = true) :
    decide (n > m) = decide (n' > m) := by
  simp only [Interval.contains, Bool.and_eq_true, decide_eq_true_eq] at hn hn'
  obtain ⟨hn1, hnb⟩ := hn
  obtain ⟨hn1', hnb'⟩ := hn'
  cases hhi : i.hi with
  | none =>
    simp only [Interval.gtSide, hhi, decide_eq_true_eq] at h
    have h1 : n > m := by omega
    have h2 : n' > m := by omega
    simp [h1, h2]
  | some hi =>
    simp only [Interval.gtSide, hhi] at h
    simp only [belowTop, hhi, decide_eq_true_eq] at hnb hnb'
    by_cases hml : m < i.lo
    · have h1 : n > m := by omega
      have h2 : n' > m := by omega
      simp [h1, h2]
    · have him : hi ≤ m := by
        by_cases h' : m < hi
        · have hd : (decide (m < i.lo) == decide (m < hi)) = false := by
            simp [hml, h']
          rw [hd] at h
          cases h
        · omega
      have h1 : ¬(n > m) := by omega
      have h2 : ¬(n' > m) := by omega
      simp [h1, h2]

/-- Whether the range test `a ≤ n ∧ n ≤ b` is the same for every `n` of the interval: the
    interval is inside the range, or disjoint from it. -/
def coversSide (i : Interval) (a b : Nat) : Bool :=
  match i.hi with
  | none => decide (b < i.lo)
  | some h => decide (a ≤ i.lo ∧ h ≤ b) || decide (h < a) || decide (b < i.lo)

/-- **The address verdict of one rule is constant on the interval.** -/
theorem coversSide_spec (i : Interval) (a b : Nat) (h : i.coversSide a b = true)
    (n n' : Nat) (hn : i.contains n = true) (hn' : i.contains n' = true) :
    ((decide (a ≤ n) && decide (n ≤ b)) = true) ↔
      ((decide (a ≤ n') && decide (n' ≤ b)) = true) := by
  simp only [Interval.contains, Bool.and_eq_true, decide_eq_true_eq] at hn hn'
  obtain ⟨hn1, hnb⟩ := hn
  obtain ⟨hn1', hnb'⟩ := hn'
  cases hhi : i.hi with
  | none =>
    simp only [Interval.coversSide, hhi, decide_eq_true_eq] at h
    have h1 : ¬(n ≤ b) := by omega
    have h2 : ¬(n' ≤ b) := by omega
    simp [h1, h2]
  | some hi =>
    simp only [Interval.coversSide, hhi] at h
    simp only [belowTop, hhi, decide_eq_true_eq] at hnb hnb'
    by_cases hin : a ≤ i.lo ∧ hi ≤ b
    · obtain ⟨ha, hb⟩ := hin
      have h1 : a ≤ n := by omega
      have h2 : n ≤ b := by omega
      have h3 : a ≤ n' := by omega
      have h4 : n' ≤ b := by omega
      simp [h1, h2, h3, h4]
    · by_cases hla : hi < a
      · have h1 : ¬(a ≤ n) := by omega
        have h2 : ¬(a ≤ n') := by omega
        simp [h1, h2]
      · have hzb : b < i.lo := by
          by_cases hzb' : b < i.lo
          · exact hzb'
          · have hd : (decide (a ≤ i.lo ∧ hi ≤ b) || decide (hi < a) || decide (b < i.lo)) = false := by
              simp [hin, hla, hzb']
            rw [hd] at h
            cases h
        have h1 : ¬(n ≤ b) := by omega
        have h2 : ¬(n' ≤ b) := by omega
        simp [h1, h2]

/-- **The address verdict is constant on the interval.** -/
theorem addressAllowed_const (i : Interval) (rules : List Http.AccessRule)
    (h : rules.all (fun r => match r.range with
          | none => true
          | some (a, b) => i.coversSide a b) = true)
    (n n' : Nat) (hn : i.contains n = true) (hn' : i.contains n' = true) :
    Http.addressAllowed n rules = Http.addressAllowed n' rules := by
  induction rules generalizing n n' with
  | nil => rfl
  | cons r rest ih =>
    have hrest : rest.all (fun r => match r.range with
        | none => true
        | some (a, b) => i.coversSide a b) = true :=
      List.all_eq_true.2 fun x hx => List.all_eq_true.1 h x (List.mem_cons_of_mem _ hx)
    have hrc : (match r.range with
        | none => true
        | some (a, b) => i.coversSide a b) = true :=
      List.all_eq_true.1 h r (List.mem_cons_self ..)
    have hc : (r.covers n = true) ↔ (r.covers n' = true) := by
      cases hrr : r.range with
      | none =>
        simp [Http.AccessRule.covers, hrr]
      | some ab =>
        cases ab with
        | mk a b =>
          have hcs : i.coversSide a b = true := by
            simp only [hrr] at hrc
            exact hrc
          simp only [Http.AccessRule.covers, hrr]
          exact Interval.coversSide_spec i a b hcs n n' hn hn'
    show (if r.covers n then some r.allow else Http.addressAllowed n rest) =
      (if r.covers n' then some r.allow else Http.addressAllowed n' rest)
    by_cases hcn : r.covers n = true
    · have hcn' : r.covers n' = true := hc.mp hcn
      simp [hcn, hcn']
    · have hcn' : ¬(r.covers n' = true) := fun h => hcn (hc.mpr h)
      simp [hcn, hcn']
      exact ih hrest n n' hn hn'

/-- Whether the server interval is one index of the list, or entirely outside it. -/
def serverSide (i : Interval) (count : Nat) : Bool :=
  if i.lo < count then
    match i.hi with
    | none => false
    | some hv => decide (hv = i.lo)
  else true

/-- **The server branch is constant on the interval.** -/
theorem serverSide_spec (i : Interval) (count : Nat) (h : i.serverSide count = true)
    (n n' : Nat) (hn : i.contains n = true) (hn' : i.contains n' = true) :
    (n < count ↔ n' < count) ∧ (n < count → n = n') := by
  cases i with
  | mk lo hi =>
    simp only [Interval.contains, Bool.and_eq_true, decide_eq_true_eq] at hn hn'
    obtain ⟨hn1, hnb⟩ := hn
    obtain ⟨hn1', hnb'⟩ := hn'
    simp only [Interval.serverSide] at h
    by_cases hlo : lo < count
    · simp [hlo] at h
      cases hi with
      | none => cases h
      | some hv =>
        simp only [decide_eq_true_eq] at h
        simp only [belowTop] at hnb hnb'
        have hnl : n = lo := by
          simp only [decide_eq_true_eq] at hnb
          omega
        have hnl' : n' = lo := by
          simp only [decide_eq_true_eq] at hnb'
          omega
        constructor
        · constructor <;> intro hlt <;> omega
        · intro _; omega
    · have hge : count ≤ lo := by omega
      constructor
      · constructor <;> intro hlt <;> omega
      · intro hlt; omega

end Interval

namespace NginxCert

/-- **The per-path lemma.** For the locations of a server whose selection guards are all automata
    (`NginxSym.dfaGuards (NginxSym.locationGuards locs) = some gs`), and a checked product `c` of
    components `ps` that decide the guards (`hlang`: the same acceptances on every word and the
    same labels), the winner of `Http.selectLocation` on a path — the location selection of
    `Http.evalServers` — is read from the product state where the run of the certificate on the
    path ends: the label of the first component that accepts. No automaton combination. -/
theorem selectLocation_read {locs : List LocationBlock}
    {gs ps : List (DFA × Option LocationBlock)} {c : ProductCert}
    (hcheck : ProductCert.check (ps.map Prod.fst) c = true)
    (hguards : NginxSym.dfaGuards (NginxSym.locationGuards locs) = some gs)
    (hlen : gs.length = ps.length)
    (hlang : ∀ (j : Nat) (hj : j < gs.length) (x : List Char),
      gs[j].1.accepts x = ps[j].1.accepts x ∧ gs[j].2 = ps[j].2)
    (path : String) (rx : Nat → Bool) :
    selectLocation locs path rx =
      ProductCert.firstLabelGo c (ProductCert.runFrom c 0 path.toList) 0 ps none := by
  have hfm : SymSet.firstMatch gs none path.toList = SymSet.firstMatch ps none path.toList :=
    ProductCert.firstMatch_congr gs ps none hlen (fun j hj => hlang j hj path.toList)
  rw [← NginxSym.locationGuards_select,
      ← (NginxSym.dfaGuards_first path rx (NginxSym.locationGuards locs) gs hguards),
      hfm, ProductCert.firstMatch_read hcheck path.toList none]

/-- **The outcome read from the product state.** For a server whose locations are all direct
    (`hdirect`) and whose selection guards are all automata (`hguards`), the outcome of
    `Http.evalNginx` on every request is read from the product state where the run of the checked
    certificate `c` on the path of the request ends: the location the first component that accepts
    names (`ProductCert.firstLabelGo`), handled by `LocationBlock.handle`, and the status `404` when
    no location is selected. The bridge `hlang` relates the components `ps` to the guards `gs`.
    No automaton combination. -/
theorem evalNginx_read {locs : List LocationBlock}
    {gs ps : List (DFA × Option LocationBlock)} {c : ProductCert}
    (hcheck : ProductCert.check (ps.map Prod.fst) c = true)
    (hguards : NginxSym.dfaGuards (NginxSym.locationGuards locs) = some gs)
    (hlen : gs.length = ps.length)
    (hlang : ∀ (j : Nat) (hj : j < gs.length) (x : List Char),
      gs[j].1.accepts x = ps[j].1.accepts x ∧ gs[j].2 = ps[j].2)
    (hdirect : locs.all LocationBlock.isDirect = true)
    (r : HttpRequest) :
    evalNginx locs r =
      match ProductCert.firstLabelGo c (ProductCert.runFrom c 0 r.path.toList) 0 ps none with
      | none => HttpOutcome.status 404
      | some loc => loc.handle r := by
  rw [Http.evalNginx_direct locs r hdirect]
  unfold Http.evalDirect
  rw [selectLocation_read hcheck hguards hlen hlang r.path r.regex]
  rfl

/-! ### The reading of several servers: one checked product, per-server slices -/

/-- **The winner of a server, read from the shared product.** The certificate is the product of
    the components of all the servers, concatenated in order (`ProductCert.concat`); the components
    of the server `s` are its own list (`ProductCert.serverSlice ps s`), at the flat indices that
    start at its offset (`ProductCert.serverOffset ps s`). For the locations of that server, the
    guards (`hguards`) bridged to the components (`hlen`, `hlang`), the winner of
    `Http.selectLocation` on a path is read from the product state where the run of the certificate
    on the path ends. No automaton combination. -/
theorem selectLocation_slice_read {servers : List (List LocationBlock)}
    {gs ps : List (List (DFA × Option LocationBlock))} {c : ProductCert}
    (hcheck : ProductCert.check ((ProductCert.concat ps).map Prod.fst) c = true)
    (hguards : ∀ s < servers.length,
      NginxSym.dfaGuards (NginxSym.locationGuards (servers.getD s [])) = some (gs.getD s []))
    (hpslen : ps.length = servers.length)
    (hlen : ∀ s < servers.length,
      (gs.getD s []).length = (ProductCert.serverSlice ps s).length)
    (hlang : ∀ (s : Nat) (hs : s < servers.length) (j : Nat) (hj : j < (gs.getD s []).length)
      (x : List Char),
      (gs.getD s [])[j].1.accepts x =
        ((ProductCert.serverSlice ps s)[j]'(by rw [← hlen s hs]; exact hj)).1.accepts x ∧
      (gs.getD s [])[j].2 = ((ProductCert.serverSlice ps s)[j]'(by rw [← hlen s hs]; exact hj)).2)
    (s : Nat) (hs : s < servers.length) (path : String) (rx : Nat → Bool) :
    selectLocation (servers.getD s []) path rx =
      ProductCert.firstLabelGo c (ProductCert.runFrom c 0 path.toList)
        (ProductCert.serverOffset ps s) (ProductCert.serverSlice ps s) none := by
  obtain ⟨i, _hi, hr, hacc⟩ := ProductCert.accepts_read hcheck path.toList
  have haccRead : ∀ (k : Nat) (hk : k < (ProductCert.serverSlice ps s).length),
      (ProductCert.serverSlice ps s)[k].1.accepts path.toList =
        (ProductCert.serverSlice ps s)[k].1.acc
          (ProductCert.stateAt c i (ProductCert.serverOffset ps s + k)) := by
    intro k hk
    -- the acceptance of the component `k` of the server, read at the flat index `offset + k`
    have hs' : s < ps.length := by rw [hpslen]; exact hs
    have hjk : k < (ps.getD s []).length := hk
    have hrange : ProductCert.serverOffset ps s + k < (ProductCert.concat ps).length :=
      ProductCert.offset_lt_concat_length ps s k hs' hjk
    have hrangeMap : ProductCert.serverOffset ps s + k
        < ((ProductCert.concat ps).map Prod.fst).length := by
      rw [List.length_map]; exact hrange
    have hE : (ProductCert.concat ps)[ProductCert.serverOffset ps s + k]
        = (ps.getD s [])[k] :=
      ProductCert.getElem_concat_offset ps s k hjk hrange
    have hinst := hacc (ProductCert.serverOffset ps s + k) hrangeMap
    have hmap : ((ProductCert.concat ps).map Prod.fst)[ProductCert.serverOffset ps s + k]
        = ((ProductCert.concat ps)[ProductCert.serverOffset ps s + k]).1 :=
      List.getElem_map (f := Prod.fst) (h := hrangeMap)
    rw [hmap, hE] at hinst
    exact hinst
  have hspec : SymSet.firstMatch (ProductCert.serverSlice ps s) none path.toList =
      ProductCert.firstLabelGo c i (ProductCert.serverOffset ps s) (ProductCert.serverSlice ps s) none :=
    ProductCert.firstLabelGo_spec (ProductCert.serverSlice ps s) (ProductCert.serverOffset ps s)
      none haccRead
  calc selectLocation (servers.getD s []) path rx
      = SymSet.firstMatch (gs.getD s []) none path.toList := by
        rw [← NginxSym.locationGuards_select (servers.getD s []) path rx,
          ← NginxSym.dfaGuards_first path rx (NginxSym.locationGuards (servers.getD s []))
            (gs.getD s []) (hguards s hs)]
    _ = SymSet.firstMatch (ProductCert.serverSlice ps s) none path.toList :=
        ProductCert.firstMatch_congr (gs.getD s []) (ProductCert.serverSlice ps s) none (hlen s hs)
          (fun j hj => hlang s hs j hj path.toList)
    _ = ProductCert.firstLabelGo c i (ProductCert.serverOffset ps s) (ProductCert.serverSlice ps s) none := hspec
    _ = ProductCert.firstLabelGo c (ProductCert.runFrom c 0 path.toList)
          (ProductCert.serverOffset ps s) (ProductCert.serverSlice ps s) none := by rw [hr]

/-- **The outcome of a server read from the shared product.** As `evalNginx_read`, for the server
    `s` of a list of servers whose components form one checked product. -/
theorem evalNginx_slice_read {servers : List (List LocationBlock)}
    {gs ps : List (List (DFA × Option LocationBlock))} {c : ProductCert}
    (hcheck : ProductCert.check ((ProductCert.concat ps).map Prod.fst) c = true)
    (hguards : ∀ s < servers.length,
      NginxSym.dfaGuards (NginxSym.locationGuards (servers.getD s [])) = some (gs.getD s []))
    (hpslen : ps.length = servers.length)
    (hlen : ∀ s < servers.length,
      (gs.getD s []).length = (ProductCert.serverSlice ps s).length)
    (hlang : ∀ (s : Nat) (hs : s < servers.length) (j : Nat) (hj : j < (gs.getD s []).length)
      (x : List Char),
      (gs.getD s [])[j].1.accepts x =
        ((ProductCert.serverSlice ps s)[j]'(by rw [← hlen s hs]; exact hj)).1.accepts x ∧
      (gs.getD s [])[j].2 = ((ProductCert.serverSlice ps s)[j]'(by rw [← hlen s hs]; exact hj)).2)
    (hdirect : ∀ s < servers.length, (servers.getD s []).all LocationBlock.isDirect = true)
    (s : Nat) (hs : s < servers.length) (r : HttpRequest) :
    evalNginx (servers.getD s []) r =
      match ProductCert.firstLabelGo c (ProductCert.runFrom c 0 r.path.toList)
          (ProductCert.serverOffset ps s) (ProductCert.serverSlice ps s) none with
      | none => HttpOutcome.status 404
      | some loc => loc.handle r := by
  rw [Http.evalNginx_direct (servers.getD s []) r (hdirect s hs)]
  unfold Http.evalDirect
  rw [selectLocation_slice_read hcheck hguards hpslen hlen hlang s hs r.path r.regex]
  rfl

/-- **The outcome read from the shared product.** For a list of servers whose locations are all
    direct and whose selection guards are all automata, bridged to the components of one checked
    product `c` (the components of every server, concatenated in order), the outcome of
    `Http.evalServers` on every request is read from the product state where the run of the
    certificate on the path of the request ends: the null byte refusal, the unmodelled server
    outside the list, and, for a server in it, the winner of its slice of the product handled by
    `LocationBlock.handle` (`404` when no location is selected). No automaton combination. -/
theorem evalServers_read {servers : List (List LocationBlock)}
    {gs ps : List (List (DFA × Option LocationBlock))} {c : ProductCert}
    (hcheck : ProductCert.check ((ProductCert.concat ps).map Prod.fst) c = true)
    (hguards : ∀ s < servers.length,
      NginxSym.dfaGuards (NginxSym.locationGuards (servers.getD s [])) = some (gs.getD s []))
    (hpslen : ps.length = servers.length)
    (hlen : ∀ s < servers.length,
      (gs.getD s []).length = (ProductCert.serverSlice ps s).length)
    (hlang : ∀ (s : Nat) (hs : s < servers.length) (j : Nat) (hj : j < (gs.getD s []).length)
      (x : List Char),
      (gs.getD s [])[j].1.accepts x =
        ((ProductCert.serverSlice ps s)[j]'(by rw [← hlen s hs]; exact hj)).1.accepts x ∧
      (gs.getD s [])[j].2 = ((ProductCert.serverSlice ps s)[j]'(by rw [← hlen s hs]; exact hj)).2)
    (hdirect : ∀ s < servers.length, (servers.getD s []).all LocationBlock.isDirect = true)
    (r : HttpRequest) :
    evalServers servers r =
      if hasNullByte r.path then HttpOutcome.status 400
      else match servers[r.server]? with
        | none => HttpOutcome.unmodeled 0
        | some _locs =>
          match ProductCert.firstLabelGo c (ProductCert.runFrom c 0 r.path.toList)
              (ProductCert.serverOffset ps r.server) (ProductCert.serverSlice ps r.server) none with
          | none => HttpOutcome.status 404
          | some loc => loc.handle r := by
  have hread : ∀ (s : Nat) (hs : s < servers.length),
      evalNginx (servers.getD s []) r =
        match ProductCert.firstLabelGo c (ProductCert.runFrom c 0 r.path.toList)
            (ProductCert.serverOffset ps s) (ProductCert.serverSlice ps s) none with
        | none => HttpOutcome.status 404
        | some loc => loc.handle r :=
    fun s hs => evalNginx_slice_read hcheck hguards hpslen hlen hlang hdirect s hs r
  simp only [Http.evalServers]
  by_cases hnb : hasNullByte r.path
  · rw [if_pos hnb, if_pos hnb]
  · rw [if_neg hnb, if_neg hnb]
    cases h : servers[r.server]? with
    | none => rfl
    | some locs =>
      obtain ⟨hlt, hloc⟩ := List.getElem?_eq_some_iff.1 h
      have hgetD : locs = servers.getD r.server [] := by
        rw [← hloc]
        exact List.getElem_eq_getD []
      rw [hgetD]
      exact hread r.server hlt

/-! ### The outcome read per product state and per dimension -/

/-- The dimensions of a request other than the path, read by name: `NginxSym.RequestCore.rest`,
    the method, the body size, the content length, the credentials, the client address and the
    server. -/
def restMethod (rest : NginxSym.RestTuple) : Http.Method := rest.1

def restBodySize (rest : NginxSym.RestTuple) : Nat := rest.2.1

def restHasCL (rest : NginxSym.RestTuple) : Bool := rest.2.2.1

def restHasAuth (rest : NginxSym.RestTuple) : Bool := rest.2.2.2.1

def restAddr (rest : NginxSym.RestTuple) : Nat := rest.2.2.2.2.1

def restServer (rest : NginxSym.RestTuple) : Nat := rest.2.2.2.2.2

theorem restMethod_of (r : HttpRequest) :
    restMethod (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) = r.method := rfl

theorem restBodySize_of (r : HttpRequest) :
    restBodySize (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) = r.bodySize := rfl

theorem restHasCL_of (r : HttpRequest) :
    restHasCL (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) = r.hasContentLength := rfl

theorem restHasAuth_of (r : HttpRequest) :
    restHasAuth (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) = r.hasAuth := rfl

theorem restAddr_of (r : HttpRequest) :
    restAddr (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) = r.world.clientAddr := rfl

theorem restServer_of (r : HttpRequest) :
    restServer (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) = r.server := rfl

/-- A request assembled from the dimensions other than the path: the empty path, an environment
    that answers nothing, and the default `World` with the client address of `rest`.
    `LocationBlock.handle` reads neither the path nor the environment beyond `clientAddr`, so the
    outcome a winning location gives depends only on these dimensions (`handle_dims_congr`). -/
def requestOfDims (rest : NginxSym.RestTuple) : HttpRequest where
  path := ""
  method := restMethod rest
  bodySize := restBodySize rest
  hasAuth := restHasAuth rest
  hasContentLength := restHasCL rest
  env := {
    regex := fun _ => false
    server := restServer rest
    world := {
      clientAddr := restAddr rest
      fileExists := fun _ => false
      dirExists := fun _ => false
      requestUri := "/"
      regexAt := fun _ _ => false
    }
  }

/-- **The outcome of the winner depends only on the dimensions of the request.** Two requests with
    the same method, body size, content length, credentials and client address get the same outcome
    from every location: `LocationBlock.handle` reads nothing else of the request. -/
theorem handle_dims_congr (loc : LocationBlock) (r r' : HttpRequest)
    (hm : r.method = r'.method) (hb : r.bodySize = r'.bodySize)
    (hc : r.hasContentLength = r'.hasContentLength) (ha : r.hasAuth = r'.hasAuth)
    (ad : r.world.clientAddr = r'.world.clientAddr) :
    loc.handle r = loc.handle r' := by
  have key : loc.refusal r r.method = loc.refusal r' r'.method := by
    unfold LocationBlock.refusal
    by_cases hle : loc.limitExcept = none
    · simp only [hle, ad, ha]
    · obtain ⟨l, hl⟩ := Option.ne_none_iff_exists.mp hle
      simp only [← hl]
      have hnm : l.methods.contains r.method.name = l.methods.contains r'.method.name := by
        rw [show r.method.name = r'.method.name from congrArg Http.Method.name hm]
      simp only [hnm, ad, ha]
  unfold LocationBlock.handle
  rw [hc, hb, key, hm]

/-- **The outcome read from a product state and the dimensions of a request.** The winner of the
    server `restServer rest` at the product state `i` — the first component of its slice that
    accepts the path — handled with the dimensions `rest`, or `404` when no location is selected,
    or the outcome `unmodeled` of the server outside the list. No automaton combination, no path. -/
def cellOutcome (ps : List (List (DFA × Option LocationBlock))) (c : ProductCert) (i : Nat)
    (rest : NginxSym.RestTuple) : HttpOutcome :=
  if restServer rest < ps.length then
    match ProductCert.firstLabelGo c i (ProductCert.serverOffset ps (restServer rest))
        (ProductCert.serverSlice ps (restServer rest)) none with
    | none => HttpOutcome.status 404
    | some loc => loc.handle (requestOfDims rest)
  else HttpOutcome.unmodeled 0

/-- **The outcome read per product state and per dimensions.** For a list of servers whose
    components form one checked product, the outcome of `Http.evalServers` on every request whose
    path has no null byte — every request that a client can send (`Cli.Sendable_no_null`) — is what
    `cellOutcome` reads from the product state where the run of the certificate on the path ends
    and from the dimensions of the request other than the path (`handle_dims_congr`). No automaton
    combination. -/
theorem cellOutcome_read {servers : List (List LocationBlock)}
    {gs ps : List (List (DFA × Option LocationBlock))} {c : ProductCert}
    (hcheck : ProductCert.check ((ProductCert.concat ps).map Prod.fst) c = true)
    (hguards : ∀ s < servers.length,
      NginxSym.dfaGuards (NginxSym.locationGuards (servers.getD s [])) = some (gs.getD s []))
    (hpslen : ps.length = servers.length)
    (hlen : ∀ s < servers.length,
      (gs.getD s []).length = (ProductCert.serverSlice ps s).length)
    (hlang : ∀ (s : Nat) (hs : s < servers.length) (j : Nat) (hj : j < (gs.getD s []).length)
      (x : List Char),
      (gs.getD s [])[j].1.accepts x =
        ((ProductCert.serverSlice ps s)[j]'(by rw [← hlen s hs]; exact hj)).1.accepts x ∧
      (gs.getD s [])[j].2 = ((ProductCert.serverSlice ps s)[j]'(by rw [← hlen s hs]; exact hj)).2)
    (hdirect : ∀ s < servers.length, (servers.getD s []).all LocationBlock.isDirect = true)
    (r : HttpRequest) (hnb : hasNullByte r.path = false) (i : Nat)
    (hi : ProductCert.runFrom c 0 r.path.toList = i) :
    evalServers servers r =
      cellOutcome ps c i (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) := by
  have hnbT : ¬(hasNullByte r.path = true) := fun h => by rw [h] at hnb; cases hnb
  have hread := evalServers_read hcheck hguards hpslen hlen hlang hdirect r
  rw [if_neg hnbT] at hread
  have hrestS : restServer (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) = r.server :=
    restServer_of r
  cases h : servers[r.server]? with
  | none =>
    have hle : servers.length ≤ r.server := by
      refine Classical.byContradiction fun hlt => ?_
      have hs : servers[r.server]? = some servers[r.server] :=
        List.getElem?_eq_getElem (by omega)
      rw [hs] at h
      cases h
    have hsel : ¬(restServer (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) < ps.length) := by
      rw [hrestS, hpslen]
      omega
    rw [h] at hread
    rw [hread]
    unfold cellOutcome
    rw [if_neg hsel]
  | some locs =>
    obtain ⟨hlt, hloc⟩ := List.getElem?_eq_some_iff.1 h
    rw [hi] at hread
    have hsel : r.server < ps.length := by rw [hpslen]; exact hlt
    rw [h] at hread
    rw [hread]
    unfold cellOutcome
    rw [hrestS, if_pos hsel]
    cases hfl : ProductCert.firstLabelGo c i (ProductCert.serverOffset ps r.server)
        (ProductCert.serverSlice ps r.server) none with
    | none => rfl
    | some loc =>
      show loc.handle r = loc.handle (requestOfDims
        (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)))
      exact handle_dims_congr loc r
        (requestOfDims (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)))
        rfl rfl rfl rfl rfl

/-! ### An obligation read per cell -/

/-- **The obligation read per cell.** An obligation `Intent.NgDecides` — every valid request of the
    set `set` gets an outcome of `allowed` from `Http.evalServers servers` — is checked per cell:
    a product state `i` and the dimensions `rest` of a request other than the path. The states of a
    checked certificate are finite and a run stays in them (`ProductCert.runFrom_lt`), and the
    outcome of every request without a null byte in its path is read from its cell
    (`cellOutcome_read`); so a check of every cell — that the valid requests of the cell are in
    `set` only when its outcome covers `allowed` — gives the obligation. No automaton combination. -/
theorem ngDecides_read {valid : HttpRequest → Prop} {servers : List (List LocationBlock)}
    {gs ps : List (List (DFA × Option LocationBlock))} {c : ProductCert}
    (hcheck : ProductCert.check ((ProductCert.concat ps).map Prod.fst) c = true)
    (hguards : ∀ s < servers.length,
      NginxSym.dfaGuards (NginxSym.locationGuards (servers.getD s [])) = some (gs.getD s []))
    (hpslen : ps.length = servers.length)
    (hlen : ∀ s < servers.length,
      (gs.getD s []).length = (ProductCert.serverSlice ps s).length)
    (hlang : ∀ (s : Nat) (hs : s < servers.length) (j : Nat) (hj : j < (gs.getD s []).length)
      (x : List Char),
      (gs.getD s [])[j].1.accepts x =
        ((ProductCert.serverSlice ps s)[j]'(by rw [← hlen s hs]; exact hj)).1.accepts x ∧
      (gs.getD s [])[j].2 = ((ProductCert.serverSlice ps s)[j]'(by rw [← hlen s hs]; exact hj)).2)
    (hdirect : ∀ s < servers.length, (servers.getD s []).all LocationBlock.isDirect = true)
    (hnb : ∀ r, valid r → hasNullByte r.path = false)
    (set : NginxSym.HttpReqSet) (allowed : List Intent.NgAnswer)
    (hcells : ∀ (i : Nat) (rest : NginxSym.RestTuple), i < c.states.length →
      (∀ (r : HttpRequest), valid r →
        NginxSym.RequestCore.rest (NginxSym.RequestCore.of r) = rest →
        ProductCert.runFrom c 0 r.path.toList = i →
        Intent.ReqMem set r →
        Intent.coversAny allowed (cellOutcome ps c i rest) = true)) :
    Intent.NgDecides valid (Http.evalServers servers) set allowed := by
  intro r hv hmem
  have hrun : ProductCert.runFrom c 0 r.path.toList < c.states.length :=
    ProductCert.runFrom_lt hcheck r.path.toList 0 (ProductCert.check_nonempty hcheck)
  have hread : evalServers servers r =
      cellOutcome ps c (ProductCert.runFrom c 0 r.path.toList)
        (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) :=
    cellOutcome_read hcheck hguards hpslen hlen hlang hdirect r (hnb r hv) _ rfl
  rw [hread]
  exact hcells _ _ hrun r hv rfl rfl hmem

/-! ### Dimension cells: a finite enumeration of the dimensions of a request -/

/-- The methods the model knows by name. -/
def allMethods : List Http.Method :=
  [.GET, .POST, .PUT, .DELETE, .HEAD, .OPTIONS, .PATCH]

/-- **One dimension cell**: a class of the dimensions of a request other than the path
    (`NginxSym.RestTuple`) — the class of the method (a finite or cofinite set of methods), the
    interval of the body size, the content length, the credentials, the interval of the client
    address and the interval of the server. The enumeration of the producer of the certificate
    splits the dimensions at the values the configuration reads, so that the outcome reading
    `cellOutcome` is constant on a cell. -/
structure DimCell where
  /-- The class of the method. -/
  method   : FinCofin Http.Method
  /-- The class of the body size: `bodyLo ≤ bodySize`, and `bodySize ≤ bodyHi` when there is one. -/
  bodyLo   : Nat
  bodyHi   : Option Nat
  /-- The class of the content length. -/
  hasCL    : Bool
  /-- The class of the credentials. -/
  hasAuth  : Bool
  /-- The class of the client address. -/
  addrLo   : Nat
  addrHi   : Option Nat
  /-- The class of the server: one index, or the indices from `serverLo` on. -/
  serverLo : Nat
  serverHi : Option Nat

namespace DimCell

def bodyInterval (cell : DimCell) : Interval := ⟨cell.bodyLo, cell.bodyHi⟩
def addrInterval (cell : DimCell) : Interval := ⟨cell.addrLo, cell.addrHi⟩
def serverInterval (cell : DimCell) : Interval := ⟨cell.serverLo, cell.serverHi⟩

/-- The dimensions `rest` of a request are in the cell. -/
def mem (cell : DimCell) (rest : NginxSym.RestTuple) : Prop :=
  cell.method.mem rest.1 ∧
  (cell.bodyInterval.contains rest.2.1 = true ∧
  (cell.hasCL = rest.2.2.1 ∧
  (cell.hasAuth = rest.2.2.2.1 ∧
  (cell.addrInterval.contains rest.2.2.2.2.1 = true ∧
   cell.serverInterval.contains rest.2.2.2.2.2 = true))))

/-- The test of `mem`, decided by the kernel on concrete cells and dimensions. -/
def contains (cell : DimCell) (rest : NginxSym.RestTuple) : Bool :=
  cell.method.contains rest.1 &&
  (cell.bodyInterval.contains rest.2.1 &&
  (decide (cell.hasCL = rest.2.2.1) &&
  (decide (cell.hasAuth = rest.2.2.2.1) &&
  (cell.addrInterval.contains rest.2.2.2.2.1 &&
   cell.serverInterval.contains rest.2.2.2.2.2))))

theorem contains_iff (cell : DimCell) (rest : NginxSym.RestTuple) :
    cell.contains rest = true ↔ cell.mem rest := by
  simp only [contains, mem, Bool.and_eq_true, decide_eq_true_eq, FinCofin.contains_iff]

/-- A cell of the parts, one per dimension. -/
def ofParts (fm : FinCofin Http.Method) (body : Interval) (hcl : Bool) (hauth : Bool)
    (addr : Interval) (srv : Interval) : DimCell :=
  { method := fm, bodyLo := body.lo, bodyHi := body.hi, hasCL := hcl, hasAuth := hauth,
    addrLo := addr.lo, addrHi := addr.hi, serverLo := srv.lo, serverHi := srv.hi }

end DimCell

/-! #### The enumeration: a cross product of the classes of each dimension -/

/-- Whether the consecutive intervals of a list follow one after the other: the upper end of each
    interval is bounded and the lower end of the next is the one that follows it. -/
def intervalsPairs : List Interval → Bool
  | [] => true
  | [_] => true
  | i :: j :: rest =>
      (match i.hi with
       | none => false
       | some h => decide (j.lo = h + 1)) &&
        intervalsPairs (j :: rest)

/-- The upper end of the last interval of a nonempty list, as `none` for the empty list. -/
def lastHi : List Interval → Option (Option Nat)
  | [] => none
  | [i] => some i.hi
  | _ :: rest => lastHi rest

/-- Whether the last interval of the list has no upper end. -/
def intervalsLast (l : List Interval) : Bool :=
  match lastHi l with
  | none => false
  | some hi => match hi with
    | none => true
    | some _ => false

/-- Whether the list of intervals tiles `[0, ∞)`: the first interval starts at 0, the
    consecutive ones follow one after the other without a gap, and the last is unbounded above.
    A decidable check on the emitted list; `intervalsCover_spec` gives its meaning. -/
def intervalsCover (l : List Interval) : Bool :=
  match l with
  | [] => false
  | i :: rest => decide (i.lo = 0) && (intervalsPairs l && intervalsLast l)

/-- The intervals of a tiling list that starts at `start` cover every number at or above it. -/
theorem tiled_covers : ∀ (start : Nat) (i : Interval) (rest : List Interval),
    i.lo = start →
    intervalsPairs (i :: rest) = true →
    intervalsLast (i :: rest) = true →
    ∀ (n : Nat), start ≤ n → ∃ j ∈ (i :: rest), j.contains n = true := by
  intro start i rest
  induction rest generalizing start i with
  | nil =>
    intro hlo hpairs hlast n hn
    have hi : i.hi = none := by
      cases h : i.hi with
      | none => rfl
      | some v =>
        simp only [intervalsLast, lastHi, h] at hlast
        cases hlast
    refine ⟨i, List.mem_cons_self .., ?_⟩
    have hc : i.contains n = (decide (i.lo ≤ n) && belowTop n i.hi) := rfl
    rw [hc, hi]
    simp only [belowTop, decide_eq_true_eq, Bool.and_true]
    omega
  | cons j rest' ih =>
    intro hlo hpairs hlast n hn
    have hlast' : intervalsLast (j :: rest') = true := hlast
    cases h : i.hi with
    | none =>
      simp only [intervalsPairs, h] at hpairs
      cases hpairs
    | some v =>
      simp only [intervalsPairs, h, decide_eq_true_eq, Bool.and_eq_true] at hpairs
      obtain ⟨hj, hpairs'⟩ := hpairs
      have hlast'' : intervalsLast (j :: rest') = true := hlast
      by_cases hn' : n ≤ v
      · refine ⟨i, List.mem_cons_self .., ?_⟩
        have hc : i.contains n = (decide (i.lo ≤ n) && belowTop n i.hi) := rfl
        rw [hc, h]
        simp only [belowTop, Bool.and_eq_true, decide_eq_true_eq]
        omega
      · have hstart : j.lo ≤ n := by omega
        obtain ⟨k, hk, hk'⟩ := ih j.lo j rfl hpairs' hlast'' n hstart
        exact ⟨k, List.mem_cons_of_mem _ hk, hk'⟩

/-- A number of a tiling list is in one of its intervals. -/
theorem intervalsCover_spec : ∀ (l : List Interval), intervalsCover l = true →
    ∀ (n : Nat), ∃ i ∈ l, i.contains n = true := by
  intro l h n
  cases l with
  | nil => cases h
  | cons i rest =>
    simp only [intervalsCover, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨hlo, hpairs, hlast⟩ := h
    exact tiled_covers 0 i rest hlo hpairs hlast n (by omega)

/-- Whether the list of method cells covers every method, given the names `M` of the methods the
    configuration mentions in its `limit_except` lists: the seven known methods and the `other` of
    each name of `M` are singleton cells, and one cofinite cell excludes them all — so every
    method is in one of them. A decidable check; `methodCellsCover_spec` gives its meaning. -/
def methodCellsCover (fms : List (FinCofin Http.Method)) (M : List String) : Bool :=
  (allMethods.all fun c => fms.any (· = FinCofin.fin [c])) &&
    ((M.all fun name => fms.any (· = FinCofin.fin [Http.Method.other name])) &&
      fms.any (· = FinCofin.cofin (allMethods ++ M.map Http.Method.other)))

theorem methodCellsCover_spec (fms : List (FinCofin Http.Method)) (M : List String)
    (h : methodCellsCover fms M = true) (m : Http.Method) : ∃ fm ∈ fms, fm.mem m := by
  simp only [methodCellsCover, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hknown, hothers, hcofin⟩ := h
  have knownCell : ∀ c ∈ allMethods, ∃ fm ∈ fms, fm.mem c := by
    intro c hc
    obtain ⟨x, hx, hx'⟩ := hknown c hc
    have hxeq : x = FinCofin.fin [c] := of_decide_eq_true hx'
    refine ⟨x, hx, ?_⟩
    rw [hxeq]
    simp [FinCofin.mem]
  cases m with
  | other name =>
    by_cases hn : name ∈ M
    · obtain ⟨x, hx, hx'⟩ := hothers name hn
      have hxeq : x = FinCofin.fin [Http.Method.other name] := of_decide_eq_true hx'
      refine ⟨x, hx, ?_⟩
      rw [hxeq]
      simp [FinCofin.mem]
    · obtain ⟨x, hx, hx'⟩ := hcofin
      have hxeq : x = FinCofin.cofin (allMethods ++ M.map Http.Method.other) :=
        of_decide_eq_true hx'
      refine ⟨x, hx, ?_⟩
      rw [hxeq]
      simp only [FinCofin.mem]
      intro hc
      rcases List.mem_append.1 hc with hc | hc
      · exact absurd hc (by simp [allMethods, List.mem_cons])
      · obtain ⟨name', hn', heq⟩ := List.mem_map.1 hc
        have : name' = name := Http.Method.other.inj heq
        subst this
        exact hn hn'
  | GET => exact knownCell .GET (by simp [allMethods])
  | POST => exact knownCell .POST (by simp [allMethods])
  | PUT => exact knownCell .PUT (by simp [allMethods])
  | DELETE => exact knownCell .DELETE (by simp [allMethods])
  | HEAD => exact knownCell .HEAD (by simp [allMethods])
  | OPTIONS => exact knownCell .OPTIONS (by simp [allMethods])
  | PATCH => exact knownCell .PATCH (by simp [allMethods])

/-- A boolean of a list holding it. -/
theorem boolMem : ∀ (l : List Bool) (b : Bool), b ∈ l → ∃ x ∈ l, x = b := by
  intro l
  induction l with
  | nil => intro b h; cases h
  | cons a t ih =>
    intro b h
    simp only [List.mem_cons] at h
    rcases h with hb | h
    · exact ⟨a, List.mem_cons_self .., hb.symm⟩
    · obtain ⟨x, hx, hx'⟩ := ih b h
      exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩

/-- Whether the list holds both booleans. -/
def boolsCover (l : List Bool) : Bool := decide (true ∈ l) && decide (false ∈ l)

theorem boolsCover_spec : ∀ (l : List Bool), boolsCover l = true →
    ∀ (b : Bool), ∃ x ∈ l, x = b := by
  intro l h b
  simp only [boolsCover, decide_eq_true_eq, Bool.and_eq_true] at h
  cases b
  · exact boolMem l false h.2
  · exact boolMem l true h.1

/-- The cross product of the classes of the six dimensions: one cell per combination. -/
def crossProduct (fms : List (FinCofin Http.Method)) (bodys : List Interval) (hcls : List Bool)
    (hauths : List Bool) (addrs : List Interval) (svrs : List Interval) : List DimCell :=
  fms.flatMap fun fm =>
    bodys.flatMap fun b =>
      hcls.flatMap fun h =>
        hauths.flatMap fun a =>
          addrs.flatMap fun ad =>
            svrs.map fun s => DimCell.ofParts fm b h a ad s

theorem mem_crossProduct {fms : List (FinCofin Http.Method)} {bodys : List Interval}
    {hcls : List Bool} {hauths : List Bool} {addrs : List Interval} {svrs : List Interval}
    {fm : FinCofin Http.Method} {b : Interval} {h : Bool} {a : Bool} {ad : Interval}
    {s : Interval}
    (hfm : fm ∈ fms) (hb : b ∈ bodys) (hh : h ∈ hcls) (ha : a ∈ hauths) (had : ad ∈ addrs)
    (hs : s ∈ svrs) :
    DimCell.ofParts fm b h a ad s ∈ crossProduct fms bodys hcls hauths addrs svrs := by
  simp only [crossProduct]
  exact List.mem_flatMap.2 ⟨fm, hfm, List.mem_flatMap.2 ⟨b, hb,
    List.mem_flatMap.2 ⟨h, hh, List.mem_flatMap.2 ⟨a, ha,
      List.mem_flatMap.2 ⟨ad, had, List.mem_map.2 ⟨s, hs, rfl⟩⟩⟩⟩⟩⟩

/-- **The enumeration covers every request.** When the classes of each dimension cover it — the
    method cells over `allMethods` and the names `M`, the interval lists tiling `[0, ∞)`, the
    boolean lists holding both values — then every `rest` is in one cell of the cross product. -/
theorem crossProduct_cover {fms : List (FinCofin Http.Method)} {bodys : List Interval}
    {hcls : List Bool} {hauths : List Bool} {addrs : List Interval} {svrs : List Interval}
    (hfm : ∀ m : Http.Method, ∃ fm ∈ fms, fm.mem m)
    (hb : ∀ n : Nat, ∃ b ∈ bodys, b.contains n = true)
    (hc : ∀ x : Bool, ∃ h ∈ hcls, h = x)
    (ha : ∀ x : Bool, ∃ h ∈ hauths, h = x)
    (hd : ∀ n : Nat, ∃ b ∈ addrs, b.contains n = true)
    (hs : ∀ n : Nat, ∃ b ∈ svrs, b.contains n = true)
    (rest : NginxSym.RestTuple) :
    ∃ cell ∈ crossProduct fms bodys hcls hauths addrs svrs, cell.mem rest := by
  obtain ⟨fm, hfm, hfm'⟩ := hfm rest.1
  obtain ⟨b, hb', hb''⟩ := hb rest.2.1
  obtain ⟨h, hh, hh'⟩ := hc rest.2.2.1
  obtain ⟨a, ha, ha'⟩ := ha rest.2.2.2.1
  obtain ⟨ad, had, had'⟩ := hd rest.2.2.2.2.1
  obtain ⟨s, hsx, hs'⟩ := hs rest.2.2.2.2.2
  refine ⟨DimCell.ofParts fm b h a ad s,
    mem_crossProduct hfm hb' hh ha had hsx, ?_⟩
  show fm.mem rest.1 ∧
    (b.contains rest.2.1 = true ∧
    (h = rest.2.2.1 ∧
    (a = rest.2.2.2.1 ∧
    (ad.contains rest.2.2.2.2.1 = true ∧ s.contains rest.2.2.2.2.2 = true))))
  exact ⟨hfm', hb'', hh', ha', had', hs'⟩


/-- The locations whose labels the components of `ps` carry: the winning location of a cell is
    one of them, and the checks of the enumeration are about what `LocationBlock.handle` reads of
    them. -/
def cellLocs (ps : List (List (DFA × Option LocationBlock))) : List LocationBlock :=
  (ps.flatMap id).filterMap Prod.snd

/-- The `limit_except` method lists of the configuration. -/
def cellMethodLists (ps : List (List (DFA × Option LocationBlock))) : List (List String) :=
  (cellLocs ps).flatMap fun loc => match loc.limitExcept with
    | some l => [l.methods]
    | none => []

/-- The body limits of the configuration: the `maxBodyBytes` of every location. -/
def cellBodyLimits (ps : List (List (DFA × Option LocationBlock))) : List Nat :=
  (cellLocs ps).filterMap (fun loc => loc.maxBodyBytes)

/-- The ranges of the access rules of the configuration, of the locations and of their
    `limit_except`. -/
def cellRuleRanges (ps : List (List (DFA × Option LocationBlock))) : List (Nat × Nat) :=
  (cellLocs ps).flatMap fun loc =>
    loc.rules.filterMap (fun r => r.range) ++
    (match loc.limitExcept with
     | some l => l.rules.filterMap (fun r => r.range)
     | none => [])

/-- **The method class is constant on the behavior `handle` reads of the method.** -/
def methodCellConst (cell : DimCell) (lists : List (List String)) : Bool :=
  match cell.method with
  | .fin xs => xs.all fun m => xs.all fun m' =>
      decide (m.canRead = m'.canRead) &&
      (lists.all fun L => decide (L.contains m.name = L.contains m'.name))
  | .cofin xs =>
      (allMethods.all fun c => decide (c ∈ xs)) &&
      (lists.all fun L => L.all fun name => decide (Http.Method.other name ∈ xs))

private theorem contains_eq_false_of_not_mem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (a : α), a ∉ l → l.contains a = false := by
  intro l
  induction l with
  | nil => intro a _; rfl
  | cons b t ih =>
    intro a h
    rw [List.contains_cons]
    have hnb : (a == b) = false := by
      rw [← Bool.not_eq_true, beq_iff_eq]
      intro hab
      exact h (by rw [hab]; exact List.mem_cons_self)
    rw [hnb, Bool.false_or]
    exact ih a (fun ht => h (List.mem_cons_of_mem b ht))

theorem methodCellConst_spec (cell : DimCell) (lists : List (List String))
    (h : methodCellConst cell lists = true) (m m' : Http.Method)
    (hm : cell.method.mem m) (hm' : cell.method.mem m') :
    m.canRead = m'.canRead ∧ ∀ L ∈ lists, L.contains m.name = L.contains m'.name := by
  revert hm hm'
  cases hcell : cell.method with
  | fin xs =>
    intro hm hm'
    simp only [FinCofin.mem] at hm hm'
    simp only [methodCellConst, hcell] at h
    have hp := List.all_eq_true.1 (List.all_eq_true.1 h m hm) m' hm'
    simp only [Bool.and_eq_true] at hp
    obtain ⟨hcr, hlists⟩ := hp
    exact ⟨of_decide_eq_true hcr,
      fun L hL => of_decide_eq_true (List.all_eq_true.1 hlists L hL)⟩
  | cofin xs =>
    intro hm hm'
    simp only [FinCofin.mem] at hm hm'
    simp only [methodCellConst, hcell, Bool.and_eq_true] at h
    obtain ⟨hstd, hlists⟩ := h
    have hsub : ∀ c ∈ allMethods, c ∈ xs :=
      fun c hc => of_decide_eq_true (List.all_eq_true.1 hstd c hc)
    have hlists' : ∀ L ∈ lists, ∀ name, name ∈ L → Http.Method.other name ∈ xs :=
      fun L hL name hn =>
        of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 hlists L hL) name hn)
    have hc : m.canRead = false := by
      cases m with
      | other name => rfl
      | GET => exact absurd (hsub .GET (by simp [allMethods])) hm
      | POST => exact absurd (hsub .POST (by simp [allMethods])) hm
      | PUT => exact absurd (hsub .PUT (by simp [allMethods])) hm
      | DELETE => exact absurd (hsub .DELETE (by simp [allMethods])) hm
      | HEAD => exact absurd (hsub .HEAD (by simp [allMethods])) hm
      | OPTIONS => exact absurd (hsub .OPTIONS (by simp [allMethods])) hm
      | PATCH => exact absurd (hsub .PATCH (by simp [allMethods])) hm
    have hc' : m'.canRead = false := by
      cases m' with
      | other name => rfl
      | GET => exact absurd (hsub .GET (by simp [allMethods])) hm'
      | POST => exact absurd (hsub .POST (by simp [allMethods])) hm'
      | PUT => exact absurd (hsub .PUT (by simp [allMethods])) hm'
      | DELETE => exact absurd (hsub .DELETE (by simp [allMethods])) hm'
      | HEAD => exact absurd (hsub .HEAD (by simp [allMethods])) hm'
      | OPTIONS => exact absurd (hsub .OPTIONS (by simp [allMethods])) hm'
      | PATCH => exact absurd (hsub .PATCH (by simp [allMethods])) hm'
    constructor
    · rw [hc, hc']
    · intro L hL
      obtain ⟨name, rfl⟩ : ∃ name, m = Http.Method.other name := by
        cases m with
        | other name => exact ⟨name, rfl⟩
        | GET => exact absurd (hsub .GET (by simp [allMethods])) hm
        | POST => exact absurd (hsub .POST (by simp [allMethods])) hm
        | PUT => exact absurd (hsub .PUT (by simp [allMethods])) hm
        | DELETE => exact absurd (hsub .DELETE (by simp [allMethods])) hm
        | HEAD => exact absurd (hsub .HEAD (by simp [allMethods])) hm
        | OPTIONS => exact absurd (hsub .OPTIONS (by simp [allMethods])) hm
        | PATCH => exact absurd (hsub .PATCH (by simp [allMethods])) hm
      obtain ⟨name', rfl⟩ : ∃ name', m' = Http.Method.other name' := by
        cases m' with
        | other name => exact ⟨name, rfl⟩
        | GET => exact absurd (hsub .GET (by simp [allMethods])) hm'
        | POST => exact absurd (hsub .POST (by simp [allMethods])) hm'
        | PUT => exact absurd (hsub .PUT (by simp [allMethods])) hm'
        | DELETE => exact absurd (hsub .DELETE (by simp [allMethods])) hm'
        | HEAD => exact absurd (hsub .HEAD (by simp [allMethods])) hm'
        | OPTIONS => exact absurd (hsub .OPTIONS (by simp [allMethods])) hm'
        | PATCH => exact absurd (hsub .PATCH (by simp [allMethods])) hm'
      have hnm : name ∉ L := fun hnL => hm (hlists' L hL name hnL)
      have hnm' : name' ∉ L := fun hnL => hm' (hlists' L hL name' hnL)
      show L.contains name = L.contains name'
      rw [contains_eq_false_of_not_mem L name hnm,
        contains_eq_false_of_not_mem L name' hnm']

/-- **The cell is constant for the outcome reading.** The method class agrees on the behavior
    `LocationBlock.handle` reads of the method over the `limit_except` lists of the configuration,
    the body interval does not straddle a body limit, the address interval does not straddle a
    rule range, and the server interval is one index of the list or entirely outside it. The
    check is decidable on the emitted cell and the components. -/
def cellConstPs (ps : List (List (DFA × Option LocationBlock))) (cell : DimCell) : Bool :=
  methodCellConst cell (cellMethodLists ps) &&
    ((cellBodyLimits ps).all (fun m => cell.bodyInterval.gtSide m) &&
     ((cellRuleRanges ps).all (fun p => cell.addrInterval.coversSide p.1 p.2) &&
      cell.serverInterval.serverSide ps.length))

/-- The label of the winner is the label of one of the components. -/
theorem firstLabelGo_label (c : ProductCert) (i : Nat) :
    ∀ (ds : List (DFA × Option LocationBlock)) (start : Nat) (l : LocationBlock),
      ProductCert.firstLabelGo c i start ds none = some l →
      ∃ (d : DFA), (d, some l) ∈ ds := by
  intro ds
  induction ds with
  | nil => intro start l h; cases h
  | cons hd tl ih =>
    intro start l h
    obtain ⟨d, lbl⟩ := hd
    simp only [ProductCert.firstLabelGo] at h
    split at h
    · refine ⟨d, ?_⟩
      rw [← h]
      exact List.mem_cons_self ..
    · obtain ⟨d', hd'⟩ := ih (start + 1) l h
      exact ⟨d', List.mem_cons_of_mem _ hd'⟩

/-- The components of a server are components of the concatenation. -/
private theorem slice_mem_flatMap {ps : List (List (DFA × Option LocationBlock))}
    {s : Nat} (hs : s < ps.length) {x : DFA × Option LocationBlock}
    (hx : x ∈ ps.getD s []) : x ∈ ps.flatMap id := by
  have hgetd : ps.getD s [] ∈ ps := by
    have hge : ps[s] = ps.getD s [] :=
      List.getElem_eq_getD (l := ps) (i := s) (h := by omega) (fallback := [])
    rw [← hge]
    exact List.getElem_mem (by omega)
  exact List.mem_flatMap.2 ⟨ps.getD s [], hgetd, hx⟩

/-- **The outcome of a location depends on the request only through what the cell splits.** -/
theorem handle_rest_congr (loc : LocationBlock) (rest rest' : NginxSym.RestTuple)
    (hcl : restHasCL rest = restHasCL rest')
    (hauth : restHasAuth rest = restHasAuth rest')
    (hbody : Http.exceedsLimit (restBodySize rest) loc.maxBodyBytes =
        Http.exceedsLimit (restBodySize rest') loc.maxBodyBytes)
    (haddr : Http.addressAllowed (restAddr rest) loc.rules =
        Http.addressAllowed (restAddr rest') loc.rules)
    (haddrl : ∀ l, loc.limitExcept = some l →
        Http.addressAllowed (restAddr rest) l.rules = Http.addressAllowed (restAddr rest') l.rules)
    (hcan : (restMethod rest).canRead = (restMethod rest').canRead)
    (hlim : ∀ l, loc.limitExcept = some l →
        l.methods.contains (restMethod rest).name = l.methods.contains (restMethod rest').name) :
    loc.handle (requestOfDims rest) = loc.handle (requestOfDims rest') := by
  have key : loc.refusal (requestOfDims rest) (requestOfDims rest).method =
      loc.refusal (requestOfDims rest') (requestOfDims rest').method := by
    unfold LocationBlock.refusal
    have hc1 : (requestOfDims rest).world.clientAddr = restAddr rest := rfl
    have ha1 : (requestOfDims rest).hasAuth = restHasAuth rest := rfl
    have hm1 : (requestOfDims rest).method = restMethod rest := rfl
    have hc2 : (requestOfDims rest').world.clientAddr = restAddr rest' := rfl
    have ha2 : (requestOfDims rest').hasAuth = restHasAuth rest' := rfl
    have hm2 : (requestOfDims rest').method = restMethod rest' := rfl
    rw [hc1, ha1, hm1, hc2, ha2, hm2]
    by_cases hle : loc.limitExcept = none
    · simp only [hle, haddr, hauth]
    · obtain ⟨l, hl⟩ := Option.ne_none_iff_exists.mp hle
      simp only [← hl]
      have hnm := hlim l hl.symm
      have hadr := haddrl l hl.symm
      simp only [hnm, haddr, hadr, hauth]
  have hc3 : (requestOfDims rest).hasContentLength = restHasCL rest := rfl
  have hc4 : (requestOfDims rest').hasContentLength = restHasCL rest' := rfl
  have hb1 : (requestOfDims rest).bodySize = restBodySize rest := rfl
  have hb2 : (requestOfDims rest').bodySize = restBodySize rest' := rfl
  have hm3 : (requestOfDims rest).method = restMethod rest := rfl
  have hm4 : (requestOfDims rest').method = restMethod rest' := rfl
  unfold LocationBlock.handle
  rw [hc3, hc4, hb1, hb2, hcl, hbody, key, hm3, hm4, hcan]

/-- **The outcome reading is constant on a cell.** Two tuples of dimensions of the cell give the
    same outcome of `cellOutcome` at the product state `i`. -/
theorem cellOutcome_congr {ps : List (List (DFA × Option LocationBlock))} {c : ProductCert}
    (i : Nat) (cell : DimCell) (rest rest' : NginxSym.RestTuple)
    (hconst : cellConstPs ps cell = true)
    (hmem : cell.mem rest) (hmem' : cell.mem rest') :
    cellOutcome ps c i rest = cellOutcome ps c i rest' := by
  simp only [cellConstPs, Bool.and_eq_true] at hconst
  obtain ⟨hmeth, hbody, haddr, hsrv⟩ := hconst
  obtain ⟨hmethmem, hbodymem, hclmem, hauthmem, hadrmem, hsrvmem⟩ := hmem
  obtain ⟨hmethmem', hbodymem', hclmem', hauthmem', hadrmem', hsrvmem'⟩ := hmem'
  have hsrvspec := Interval.serverSide_spec cell.serverInterval ps.length hsrv
    (restServer rest) (restServer rest') hsrvmem hsrvmem'
  by_cases hsel : restServer rest < ps.length
  · have hsel' : restServer rest' < ps.length := hsrvspec.1.mp hsel
    have hseq : restServer rest = restServer rest' := hsrvspec.2 hsel
    unfold cellOutcome
    rw [if_pos hsel, if_pos hsel', ← hseq]
    cases hfl : ProductCert.firstLabelGo c i (ProductCert.serverOffset ps (restServer rest))
        (ProductCert.serverSlice ps (restServer rest)) none with
    | none => rfl
    | some loc =>
      have hloc : loc ∈ cellLocs ps := by
        obtain ⟨d, hd⟩ := firstLabelGo_label c i
          (ProductCert.serverSlice ps (restServer rest))
          (ProductCert.serverOffset ps (restServer rest)) loc hfl
        have hflat : (d, some loc) ∈ ps.flatMap id := by
          have hsl : ProductCert.serverSlice ps (restServer rest) = ps.getD (restServer rest) [] := rfl
          rw [hsl] at hd
          exact slice_mem_flatMap hsel hd
        exact List.mem_filterMap.2 ⟨(d, some loc), hflat, rfl⟩
      apply handle_rest_congr loc
      · exact hclmem.symm.trans hclmem'
      · exact hauthmem.symm.trans hauthmem'
      · cases hmb : loc.maxBodyBytes with  -- hbody
        | none => rfl
        | some m =>
          have hlim : m ∈ cellBodyLimits ps := List.mem_filterMap.2 ⟨loc, hloc, hmb⟩
          have hgt : cell.bodyInterval.gtSide m = true := List.all_eq_true.1 hbody m hlim
          simp only [Http.exceedsLimit]
          exact Interval.gtSide_spec cell.bodyInterval m hgt (restBodySize rest)
            (restBodySize rest') hbodymem hbodymem'
      · apply Interval.addressAllowed_const cell.addrInterval loc.rules
        · apply List.all_eq_true.2
          intro r hr
          cases hrr : r.range with
          | none => rfl
          | some ab =>
            have hper : ab ∈ (loc.rules.filterMap (fun r => r.range)) ++
                (match loc.limitExcept with
                 | some l => l.rules.filterMap (fun r => r.range)
                 | none => []) :=
              List.mem_append.2 (Or.inl (List.mem_filterMap.2 ⟨r, hr, hrr⟩))
            exact List.all_eq_true.1 haddr ab (List.mem_flatMap.2 ⟨loc, hloc, hper⟩)
        · exact hadrmem
        · exact hadrmem'
      · intro l hl
        apply Interval.addressAllowed_const cell.addrInterval l.rules
        · apply List.all_eq_true.2
          intro r hr
          cases hrr : r.range with
          | none => rfl
          | some ab =>
            have hper : ab ∈ (loc.rules.filterMap (fun r => r.range)) ++
                (match loc.limitExcept with
                 | some l' => l'.rules.filterMap (fun r => r.range)
                 | none => []) := by
              apply List.mem_append.2
              apply Or.inr
              rw [hl]
              exact List.mem_filterMap.2 ⟨r, hr, hrr⟩
            exact List.all_eq_true.1 haddr ab (List.mem_flatMap.2 ⟨loc, hloc, hper⟩)
        · exact hadrmem
        · exact hadrmem'
      · exact (methodCellConst_spec cell (cellMethodLists ps) hmeth (restMethod rest)
            (restMethod rest') hmethmem hmethmem').1
      · intro l hl
        have hlist : l.methods ∈ cellMethodLists ps :=
          List.mem_flatMap.2 ⟨loc, hloc, by simp [hl]⟩
        exact (methodCellConst_spec cell (cellMethodLists ps) hmeth (restMethod rest)
          (restMethod rest') hmethmem hmethmem').2 (l.methods) hlist
  · have hsel' : ¬(restServer rest' < ps.length) := fun h => hsel (hsrvspec.1.mpr h)
    unfold cellOutcome
    rw [if_neg hsel, if_neg hsel']

/-- **The obligation from the verdicts per cell.** An obligation `Intent.NgDecides` — every valid
    request of the set `set` gets an outcome of `allowed` from `Http.evalServers servers` — is
    checked per cell of the enumeration: a cell whose verdict is that its outcome covers `allowed`
    is done, and a cell no valid request of the set is in with dimensions of it at the product
    state has no request to check (its disjunct). The outcome of every request is read from its
    cell (`cellOutcome_read`), a run stays in the states of a checked certificate
    (`ProductCert.runFrom_lt`), and the cells cover every dimensions tuple (`hcover`). No
    automaton combination. -/
theorem ngDecides_cells {valid : HttpRequest → Prop} {servers : List (List LocationBlock)}
    {gs ps : List (List (DFA × Option LocationBlock))} {c : ProductCert}
    (hcheck : ProductCert.check ((ProductCert.concat ps).map Prod.fst) c = true)
    (hguards : ∀ s < servers.length,
      NginxSym.dfaGuards (NginxSym.locationGuards (servers.getD s [])) = some (gs.getD s []))
    (hpslen : ps.length = servers.length)
    (hlen : ∀ s < servers.length,
      (gs.getD s []).length = (ProductCert.serverSlice ps s).length)
    (hlang : ∀ (s : Nat) (hs : s < servers.length) (j : Nat) (hj : j < (gs.getD s []).length)
      (x : List Char),
      (gs.getD s [])[j].1.accepts x =
        ((ProductCert.serverSlice ps s)[j]'(by rw [← hlen s hs]; exact hj)).1.accepts x ∧
      (gs.getD s [])[j].2 = ((ProductCert.serverSlice ps s)[j]'(by rw [← hlen s hs]; exact hj)).2)
    (hdirect : ∀ s < servers.length, (servers.getD s []).all LocationBlock.isDirect = true)
    (hnb : ∀ r, valid r → hasNullByte r.path = false)
    (set : NginxSym.HttpReqSet) (allowed : List Intent.NgAnswer)
    (cells : List DimCell)
    (hcover : ∀ rest : NginxSym.RestTuple, ∃ cell ∈ cells, cell.mem rest)
    (hcells : ∀ (cell : DimCell) (rest : NginxSym.RestTuple), cell ∈ cells →
      cell.mem rest → ∀ (i : Nat), i < c.states.length →
        Intent.coversAny allowed (cellOutcome ps c i rest) = true ∨
        ¬ ∃ (r : HttpRequest), valid r ∧ Intent.ReqMem set r ∧
          cell.mem (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) ∧
          ProductCert.runFrom c 0 r.path.toList = i) :
    Intent.NgDecides valid (Http.evalServers servers) set allowed := by
  intro r hv hmem
  have hnbT : hasNullByte r.path = false := hnb r hv
  have hrun : ProductCert.runFrom c 0 r.path.toList < c.states.length :=
    ProductCert.runFrom_lt hcheck r.path.toList 0 (ProductCert.check_nonempty hcheck)
  obtain ⟨cell, hin, hcellmem⟩ :=
    hcover (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r))
  have hread : Http.evalServers servers r =
      cellOutcome ps c (ProductCert.runFrom c 0 r.path.toList)
        (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) :=
    cellOutcome_read hcheck hguards hpslen hlen hlang hdirect r hnbT _ rfl
  rw [hread]
  cases hcells cell _ hin hcellmem _ hrun with
  | inl hcov => exact hcov
  | inr hne => exact absurd ⟨r, hv, hmem, hcellmem, rfl⟩ hne

/-! ### The rest side of the membership analysis: the per-field checks

The checks decide, per rest field, that no value satisfies all the constraints of a leaf: the
cell's class, the header's test, the negation of the chosen exception's test and what `valid`
says. The specifications take the constraints as Bool equations on the request (`Intent.serversIn`
and friends) and on the cell, so that no hypothesis is a `match` on a variable that `cases` would
generalize. -/

theorem contains_eq_true {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α} :
    l.contains x = true ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.contains_cons, Bool.or_eq_true, ih, List.mem_cons, beq_iff_eq]

theorem contains_eq_false {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α} :
    l.contains x = false ↔ x ∉ l := by
  constructor
  · intro h hmem
    have : l.contains x = true := contains_eq_true.2 hmem
    rw [this] at h
    cases h
  · intro h
    cases hsc : l.contains x
    · rfl
    · exact absurd (contains_eq_true.1 hsc) h

section Methods

/-- The `other` names of a list of methods. -/
def otherMethodNames (xs : List Http.Method) : List String :=
  xs.filterMap fun m => match m with
    | .other name => some name
    | _ => none

theorem otherMethodNames_spec (xs : List Http.Method) (name : String) :
    Http.Method.other name ∈ xs ↔ name ∈ otherMethodNames xs := by
  constructor
  · intro hm
    exact List.mem_filterMap.2 ⟨Http.Method.other name, hm, rfl⟩
  · simp only [otherMethodNames, List.mem_filterMap]
    rintro ⟨m, hm, heq⟩
    cases m with
    | other n =>
      have hn : n = name := Option.some.inj heq
      subst hn
      exact hm
    | _ => cases heq

/-- Whether a method satisfies every method constraint of a leaf: the cell's method class, the
    header's method names (if any), the negation of the exception's (if any), and the standard
    names `valid` refuses. -/
def methodSat (cell : DimCell) (hNames eNames : Option (List String)) (std : List String)
    (m : Http.Method) : Bool :=
  cell.method.contains m &&
    (match hNames with | none => true | some hs => decide (hs.contains m.name)) &&
    (match eNames with | none => true | some ns => decide (!ns.contains m.name)) &&
    (match m with | .other name => decide (!std.contains name) | _ => true)

/-- The names a leaf's method data mentions: the `other` names of a cofinite cell class, the
    header's names, the exception's and the standard names. -/
def methodNames (cell : DimCell) (hNames eNames : Option (List String))
    (std : List String) : List String :=
  (match cell.method with
   | .fin _ => []
   | .cofin xs => otherMethodNames xs) ++
    (match hNames with | none => [] | some hs => hs) ++
    (match eNames with | none => [] | some ns => ns) ++ std

/-- The candidate methods of a leaf whose header constrains the methods: the class itself for a
    finite cell; for a cofinite cell, the seven known methods and the `other` of every name the
    leaf mentions — a method satisfying every constraint is one of them, the header pinning the
    name of an `other`. -/
def methodCandidates (cell : DimCell) (hNames eNames : Option (List String))
    (std : List String) : List Http.Method :=
  match cell.method, hNames with
  | .fin xs, _ => xs
  | .cofin _, some _ =>
      allMethods ++ (methodNames cell hNames eNames std).map Http.Method.other
  | .cofin _, none => []

/-- **The method field of a leaf is empty**: no method is in the cell's class, in the header's
    names, out of the exception's and sendable. A leaf whose header does not constrain the
    methods is never empty: the `other` of a name outside the leaf satisfies every constraint. -/
def methodLeafEmpty (cell : DimCell) (hNames eNames : Option (List String))
    (std : List String) : Bool :=
  match hNames with
  | none => false
  | some _ =>
      (methodCandidates cell hNames eNames std).all
        (fun m => !methodSat cell hNames eNames std m)

theorem methodLeafEmpty_spec (cell : DimCell) (hNames eNames : Option (List String))
    (std : List String) (r : HttpRequest)
    (hchk : methodLeafEmpty cell hNames eNames std = true)
    (hcell : cell.method.mem r.method)
    (hhead : Intent.methodsIn hNames r = true)
    (hneg : Intent.methodsIn eNames r = false ∨ eNames = none)
    (hsend : r.method ∉ std.map Http.Method.other) : False := by
  cases hNames with
  | none =>
    have hfalse : methodLeafEmpty cell none eNames std = false := rfl
    rw [hfalse] at hchk
    cases hchk
  | some hs =>
    have hnm : r.method ∈ NginxSym.namedMethods hs := by
      simp only [Intent.methodsIn] at hhead
      rw [decide_eq_true_eq] at hhead
      exact hhead
    have hcand : r.method ∈ methodCandidates cell (some hs) eNames std := by
      cases hCM : cell.method with
      | fin xs =>
        have hxm : r.method ∈ xs := by
          have hcell' : (FinCofin.fin xs).mem r.method := by rw [← hCM]; exact hcell
          exact hcell'
        simpa [methodCandidates, hCM] using hxm
      | cofin xs =>
        cases hM : r.method with
        | other name =>
          have hnm' : Http.Method.other name ∈ NginxSym.namedMethods hs := by
            rw [← hM]
            exact hnm
          have hhs : hs.contains name = true :=
            (NginxSym.mem_namedMethods hs (Http.Method.other name)).1 hnm'
          have hmem : name ∈ hs := contains_eq_true.1 hhs
          have hmemNames : name ∈ methodNames cell (some hs) eNames std := by
            simp only [methodNames, hCM, List.mem_append]
            exact Or.inl (Or.inl (Or.inr hmem))
          simp only [methodCandidates, hCM]
          exact List.mem_append.2 (Or.inr
            (List.mem_map.2 ⟨name, hmemNames, rfl⟩))
        | GET =>
          simp only [methodCandidates, hCM]
          exact List.mem_append.2 (Or.inl (by simp [allMethods]))
        | POST =>
          simp only [methodCandidates, hCM]
          exact List.mem_append.2 (Or.inl (by simp [allMethods]))
        | PUT =>
          simp only [methodCandidates, hCM]
          exact List.mem_append.2 (Or.inl (by simp [allMethods]))
        | DELETE =>
          simp only [methodCandidates, hCM]
          exact List.mem_append.2 (Or.inl (by simp [allMethods]))
        | HEAD =>
          simp only [methodCandidates, hCM]
          exact List.mem_append.2 (Or.inl (by simp [allMethods]))
        | OPTIONS =>
          simp only [methodCandidates, hCM]
          exact List.mem_append.2 (Or.inl (by simp [allMethods]))
        | PATCH =>
          simp only [methodCandidates, hCM]
          exact List.mem_append.2 (Or.inl (by simp [allMethods]))
    have hred : methodLeafEmpty cell (some hs) eNames std
        = (methodCandidates cell (some hs) eNames std).all
            (fun m => !methodSat cell (some hs) eNames std m) := rfl
    rw [hred] at hchk
    have hall := List.all_eq_true.1 hchk
    have hcontra := hall r.method hcand
    have hsat : methodSat cell (some hs) eNames std r.method = true := by
      cases hneg with
      | inl hf =>
        cases eNames with
        | none => cases hf
        | some ns =>
          simp only [methodSat]
          have A : cell.method.contains r.method = true :=
            (FinCofin.contains_iff cell.method r.method).2 hcell
          have B : decide (hs.contains r.method.name) = true := by
            rw [decide_eq_true_eq]
            exact (NginxSym.mem_namedMethods hs r.method).1 hnm
          have C : decide (!ns.contains r.method.name) = true := by
            rw [decide_eq_true_eq, Bool.not_eq_true']
            have hnn : ¬(ns.contains r.method.name = true) := by
              simp only [Intent.methodsIn] at hf
              rw [decide_eq_false_iff_not, NginxSym.mem_namedMethods] at hf
              exact hf
            exact Bool.eq_false_iff.2 hnn
          rw [A, B, C]
          cases hM : r.method with
          | other name =>
            dsimp only
            have hD : decide ((!std.contains name) = true) = true := by
              rw [decide_eq_true_eq, Bool.not_eq_true', contains_eq_false]
              intro hc
              exact hsend (by rw [hM]; exact List.mem_map.2 ⟨name, hc, rfl⟩)
            rw [hD]
            rfl
          | GET => rfl
          | POST => rfl
          | PUT => rfl
          | DELETE => rfl
          | HEAD => rfl
          | OPTIONS => rfl
          | PATCH => rfl
      | inr he =>
        cases eNames with
        | none =>
          simp only [methodSat]
          have A : cell.method.contains r.method = true :=
            (FinCofin.contains_iff cell.method r.method).2 hcell
          have B : decide (hs.contains r.method.name) = true := by
            rw [decide_eq_true_eq]
            exact (NginxSym.mem_namedMethods hs r.method).1 hnm
          rw [A, B]
          cases hM : r.method with
          | other name =>
            dsimp only
            have hD : decide ((!std.contains name) = true) = true := by
              rw [decide_eq_true_eq, Bool.not_eq_true', contains_eq_false]
              intro hc
              exact hsend (by rw [hM]; exact List.mem_map.2 ⟨name, hc, rfl⟩)
            rw [hD]
            rfl
          | GET => rfl
          | POST => rfl
          | PUT => rfl
          | DELETE => rfl
          | HEAD => rfl
          | OPTIONS => rfl
          | PATCH => rfl
        | some ns => cases he
    rw [hsat] at hcontra
    cases hcontra

end Methods
section BodyAtoms

/-- The body atom of `n < v`. -/
def belowAtom (v : Nat) : Interval :=
  if v = 0 then ⟨1, some 0⟩ else ⟨0, some (v - 1)⟩

/-- The body atom of `v < n`. -/
def aboveAtom (v : Nat) : Interval := ⟨v + 1, none⟩

theorem belowAtom_contains (v n : Nat) (h : n < v) : (belowAtom v).contains n = true := by
  have hdef : belowAtom v = ⟨0, some (v - 1)⟩ := by
    show (if v = 0 then (⟨1, some 0⟩ : Interval) else ⟨0, some (v - 1)⟩)
      = ⟨0, some (v - 1)⟩
    split
    · omega
    · rfl
  rw [hdef]
  simp only [Interval.contains, belowTop, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Nat.zero_le n, by omega⟩

theorem aboveAtom_contains (v n : Nat) (h : v < n) : (aboveAtom v).contains n = true := by
  have hdef : aboveAtom v = ⟨v + 1, none⟩ := rfl
  rw [hdef]
  simp only [Interval.contains, belowTop, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, trivial⟩

/-- Whether the intersection of the atoms is empty: a lower end is above an upper end. -/
def atomSetEmpty (atoms : List Interval) : Bool :=
  (atoms.map Interval.lo).any fun l =>
    (atoms.filterMap Interval.hi).any fun h => decide (l > h)

theorem atomSetEmpty_spec (atoms : List Interval) (h : atomSetEmpty atoms = true)
    (n : Nat) (hn : ∀ i ∈ atoms, i.contains n = true) : False := by
  simp only [atomSetEmpty, List.any_eq_true] at h
  obtain ⟨l, hl, ho, hh, hlt⟩ := h
  obtain ⟨i, hi, hli⟩ := List.mem_map.1 hl
  obtain ⟨k, hk, hko⟩ := List.mem_filterMap.1 hh
  have hci : i.contains n = true := hn i hi
  have hck : k.contains n = true := hn k hk
  simp only [Interval.contains, Bool.and_eq_true, decide_eq_true_eq] at hci
  simp only [Interval.contains] at hck
  rw [hko] at hck
  simp only [belowTop, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨hlo, _⟩ := hci
  obtain ⟨_, hhi⟩ := hck
  rw [← hli] at hlt
  rw [decide_eq_true_eq] at hlt
  omega

/-- The body atoms of the header's body test: none when it tests nothing, otherwise the lower
    end and the upper end of the header. -/
def bodyHeaderAtoms (hL hU : Option Nat) : List Interval :=
  match hL, hU with
  | none, none => []
  | lrg, upt => [⟨(lrg.map (· + 1)).getD 0, none⟩, ⟨0, upt⟩]

/-- The body atoms of a leaf: the cell's interval and the header's. -/
def bodyAtomsHeader (hL hU : Option Nat) (cell : DimCell) : List Interval :=
  cell.bodyInterval :: bodyHeaderAtoms hL hU

theorem bodyAtomsHeader_contains (hL hU : Option Nat) (cell : DimCell) (r : HttpRequest)
    (hcell : cell.bodyInterval.contains r.bodySize = true)
    (hhead : Intent.bodyIn hL hU r = true) :
    ∀ i ∈ bodyAtomsHeader hL hU cell, i.contains r.bodySize = true := by
  intro i hi
  cases hL with
  | none =>
    cases hU with
    | none =>
      have hlist : bodyAtomsHeader none none cell = [cell.bodyInterval] := rfl
      rw [hlist] at hi
      simp only [List.mem_singleton] at hi
      subst hi
      exact hcell
    | some hiU =>
      simp [Intent.bodyIn] at hhead
      have hlist : bodyAtomsHeader none (some hiU) cell =
          [cell.bodyInterval, ⟨0, none⟩, ⟨0, some hiU⟩] := rfl
      rw [hlist] at hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | rfl | rfl | hnil
      · exact hcell
      · show decide (0 ≤ r.bodySize) && belowTop r.bodySize none = true
        simp [belowTop]
      · show decide (0 ≤ r.bodySize) && decide (r.bodySize ≤ hiU) = true
        simp [hhead]
      · cases hnil
  | some hL' =>
    cases hU with
    | none =>
      simp [Intent.bodyIn] at hhead
      have hlist : bodyAtomsHeader (some hL') none cell =
          [cell.bodyInterval, ⟨hL' + 1, none⟩, ⟨0, none⟩] := rfl
      rw [hlist] at hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | rfl | rfl | hnil
      · exact hcell
      · show decide (hL' + 1 ≤ r.bodySize) && belowTop r.bodySize none = true
        simp [belowTop, hhead]
      · show decide (0 ≤ r.bodySize) && belowTop r.bodySize none = true
        simp [belowTop]
      · cases hnil
    | some hiU =>
      simp [Intent.bodyIn] at hhead
      have hlist : bodyAtomsHeader (some hL') (some hiU) cell =
          [cell.bodyInterval, ⟨hL' + 1, none⟩, ⟨0, some hiU⟩] := rfl
      rw [hlist] at hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | rfl | rfl | hnil
      · exact hcell
      · show decide (hL' + 1 ≤ r.bodySize) && belowTop r.bodySize none = true
        simp [belowTop, hhead.1]
      · show decide (0 ≤ r.bodySize) && decide (r.bodySize ≤ hiU) = true
        simp [hhead.2]
      · cases hnil

end BodyAtoms

section Body

/-- **The body field of a leaf is empty**: no body size is in the cell's interval, in the
    header's range (if any) and out of the exception's, on the side the case analysis picks. -/
def bodyLeafEmpty (hL hU eL : Option Nat) (eU : Option Nat) (cell : DimCell) : Bool :=
  match eL, eU with
  | none, none => atomSetEmpty (bodyAtomsHeader hL hU cell)
  | lrg, none =>
      atomSetEmpty (bodyAtomsHeader hL hU cell ++ [belowAtom ((lrg.map (· + 1)).getD 0)])
  | none, some hi => atomSetEmpty (bodyAtomsHeader hL hU cell ++ [aboveAtom hi])
  | lrg, some hi =>
      atomSetEmpty (bodyAtomsHeader hL hU cell ++ [belowAtom ((lrg.map (· + 1)).getD 0)]) &&
      atomSetEmpty (bodyAtomsHeader hL hU cell ++ [aboveAtom hi])

theorem bodyLeafEmpty_spec (hL hU eL : Option Nat) (eU : Option Nat) (cell : DimCell)
    (r : HttpRequest) (hchk : bodyLeafEmpty hL hU eL eU cell = true)
    (hcell : cell.bodyInterval.contains r.bodySize = true)
    (hhead : Intent.bodyIn hL hU r = true)
    (hneg : Intent.bodyIn eL eU r = false ∨ (eL = none ∧ eU = none)) : False := by
  cases hneg with
  | inl hf =>
    cases eL with
    | none =>
      cases eU with
      | none => cases hf
      | some hiU =>
        simp [Intent.bodyIn] at hf
        have hgt : hiU < r.bodySize := by omega
        simp only [bodyLeafEmpty] at hchk
        exact atomSetEmpty_spec _ hchk r.bodySize (by
          intro i hi
          simp only [List.mem_append] at hi
          rcases hi with hic | hlast
          · exact bodyAtomsHeader_contains hL hU cell r hcell hhead i hic
          · simp only [List.mem_singleton] at hlast
            rcases hlast with rfl
            exact aboveAtom_contains hiU r.bodySize hgt)
    | some hL' =>
      cases eU with
      | none =>
        simp [Intent.bodyIn] at hf
        have hlt : r.bodySize < hL' + 1 := by omega
        simp only [bodyLeafEmpty] at hchk
        exact atomSetEmpty_spec _ hchk r.bodySize (by
          intro i hi
          simp only [List.mem_append] at hi
          rcases hi with hic | hlast
          · exact bodyAtomsHeader_contains hL hU cell r hcell hhead i hic
          · simp only [List.mem_singleton] at hlast
            rcases hlast with rfl
            exact belowAtom_contains _ r.bodySize hlt)
      | some hiU =>
        simp [Intent.bodyIn] at hf
        have hcases : r.bodySize < hL' + 1 ∨ hiU < r.bodySize := by
          by_cases h1 : r.bodySize < hL' + 1
          · exact Or.inl h1
          · exact Or.inr (hf (by omega))
        simp only [bodyLeafEmpty, Bool.and_eq_true] at hchk
        obtain ⟨hbelow, habove⟩ := hchk
        cases hcases with
        | inl hlt =>
          exact atomSetEmpty_spec _ hbelow r.bodySize (by
            intro i hi
            simp only [List.mem_append] at hi
            rcases hi with hic | hlast
            · exact bodyAtomsHeader_contains hL hU cell r hcell hhead i hic
            · simp only [List.mem_singleton] at hlast
              rcases hlast with rfl
              exact belowAtom_contains _ r.bodySize hlt)
        | inr hgt =>
          exact atomSetEmpty_spec _ habove r.bodySize (by
            intro i hi
            simp only [List.mem_append] at hi
            rcases hi with hic | hlast
            · exact bodyAtomsHeader_contains hL hU cell r hcell hhead i hic
            · simp only [List.mem_singleton] at hlast
              rcases hlast with rfl
              exact aboveAtom_contains hiU r.bodySize hgt)
  | inr he =>
    rcases he with ⟨rfl, rfl⟩
    exact atomSetEmpty_spec _ hchk r.bodySize
      (bodyAtomsHeader_contains hL hU cell r hcell hhead)

end Body

section Clients

/-- The side choices for the intervals of the exception's client list: one Bool per interval,
    `false` for the side below, `true` for the side above. -/
def sidePatterns (cs : List Network.Interval) : List (List Bool) :=
  cs.foldr (fun _ acc => acc.flatMap fun p => [false :: p, true :: p]) [[]]

theorem sidePatterns_mem (cs : List Network.Interval) :
    ∀ (bs : List Bool), bs.length = cs.length → bs ∈ sidePatterns cs := by
  induction cs with
  | nil =>
    intro bs h
    cases bs with
    | nil => simp [sidePatterns]
    | cons b bt => simp at h
  | cons c t ih =>
    intro bs h
    cases bs with
    | nil => simp at h
    | cons b bt =>
      have ht : bt.length = t.length := by
        simp only [List.length_cons] at h
        omega
      have hmem : bt ∈ sidePatterns t := ih bt ht
      have hfold : sidePatterns (c :: t) =
          (sidePatterns t).flatMap fun p => [false :: p, true :: p] := rfl
      rw [hfold]
      exact List.mem_flatMap.2 ⟨bt, hmem, by cases b <;> simp⟩

theorem sides_exist (cs : List Network.Interval) (ad : Nat)
    (hside : ∀ c ∈ cs, ad < c.lo ∨ c.hi < ad) :
    ∃ sides : List Bool, sides.length = cs.length ∧
      ∀ (p : Network.Interval × Bool), p ∈ cs.zip sides →
        (p.2 = true → p.1.hi < ad) ∧ (p.2 = false → ad < p.1.lo) := by
  induction cs with
  | nil =>
    exact ⟨[], rfl, fun p hp => by
      have hz : List.zip ([] : List Network.Interval) ([] : List Bool)
          = ([] : List (Network.Interval × Bool)) := rfl
      rw [hz] at hp
      cases hp⟩
  | cons c t ih =>
    obtain ⟨st, ht, hst⟩ := ih (fun x hx => hside x (List.mem_cons_of_mem _ hx))
    have hcases := hside c (List.mem_cons_self ..)
    cases hcases with
    | inl hlt =>
      have hlen : (false :: st).length = (c :: t).length := by simp [ht]
      exact ⟨false :: st, hlen, fun p hp => by
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · refine ⟨?_, ?_⟩
          · intro h
            cases h
          · intro _
            exact hlt
        · exact hst p hp'⟩
    | inr hgt =>
      have hlen : (true :: st).length = (c :: t).length := by simp [ht]
      exact ⟨true :: st, hlen, fun p hp => by
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · refine ⟨?_, ?_⟩
          · intro _
            exact hgt
          · intro h
            cases h
        · exact hst p hp'⟩

/-- The side atoms of a side pattern: one atom per interval of the exception's client list. -/
def sideAtoms (cs : List Network.Interval) (sides : List Bool) : List Interval :=
  (cs.zip sides).map fun p =>
    if p.2 = true then aboveAtom p.1.hi else belowAtom p.1.lo

theorem sideAtoms_contains (cs : List Network.Interval) (sides : List Bool) (ad : Nat)
    (hside : ∀ (p : Network.Interval × Bool), p ∈ cs.zip sides →
      (p.2 = true → p.1.hi < ad) ∧ (p.2 = false → ad < p.1.lo)) :
    ∀ i ∈ sideAtoms cs sides, i.contains ad = true := by
  intro i hi
  simp only [sideAtoms, List.mem_map] at hi
  obtain ⟨p, hp, hpe⟩ := hi
  have hps := hside p hp
  cases hpb : p.2 with
  | false =>
    have hite : (if p.2 = true then aboveAtom p.1.hi else belowAtom p.1.lo)
        = belowAtom p.1.lo := by simp [hpb]
    rw [← hpe, hite]
    exact belowAtom_contains _ ad (hps.2 hpb)
  | true =>
    have hite : (if p.2 = true then aboveAtom p.1.hi else belowAtom p.1.lo)
        = aboveAtom p.1.hi := by simp [hpb]
    rw [← hpe, hite]
    exact aboveAtom_contains _ ad (hps.1 hpb)

/-- **The client-address field of a leaf is empty**: no client address is in the cell's interval,
    in the header's client list (if any) and out of the exception's, on the sides the case
    analysis picks. -/
def clientsLeafEmpty (hC eC : Option (List Network.Interval)) (cell : DimCell) : Bool :=
  match eC with
  | none => match hC with
            | none => false
            | some cs => cs.all fun c =>
                atomSetEmpty [cell.addrInterval, ⟨c.lo, some c.hi⟩]
  | some cs =>
      let bases : List (List Interval) := match hC with
        | none => [[cell.addrInterval]]
        | some cs' => cs'.map fun ci => [cell.addrInterval, ⟨ci.lo, some ci.hi⟩]
      (bases.flatMap fun atoms =>
        (sidePatterns cs).map fun s => atoms ++ sideAtoms cs s).all atomSetEmpty

theorem clientsLeafEmpty_spec (hC eC : Option (List Network.Interval)) (cell : DimCell)
    (r : HttpRequest) (hchk : clientsLeafEmpty hC eC cell = true)
    (hcell : cell.addrInterval.contains r.world.clientAddr = true)
    (hhead : Intent.clientsIn hC r = true)
    (hneg : Intent.clientsIn eC r = false ∨ eC = none) : False := by
  cases hneg with
  | inl hf =>
    cases eC with
    | none => cases hf
    | some cs =>
      simp only [Intent.clientsIn] at hf
      rw [List.any_eq_false] at hf
      have hside : ∀ c ∈ cs, r.world.clientAddr < c.lo ∨ c.hi < r.world.clientAddr := by
        intro c hc
        have hc' := hf c hc
        rw [decide_eq_true_eq] at hc'
        by_cases hlt : r.world.clientAddr < c.lo
        · exact Or.inl hlt
        · exact Or.inr (by
            have hge : c.lo ≤ r.world.clientAddr := by omega
            by_cases h2 : c.hi < r.world.clientAddr
            · exact h2
            · exact absurd ⟨hge, by omega⟩ hc')
      obtain ⟨sides, hlen, hsideOk⟩ := sides_exist cs r.world.clientAddr hside
      have hsmem : sides ∈ sidePatterns cs := sidePatterns_mem cs sides hlen
      simp only [clientsLeafEmpty] at hchk
      have hall := List.all_eq_true.1 hchk
      cases hC with
      | none =>
        have hmemEl : [cell.addrInterval] ++ sideAtoms cs sides ∈
            ([[cell.addrInterval]] : List (List Interval)).flatMap
              (fun atoms => (sidePatterns cs).map fun s => atoms ++ sideAtoms cs s) :=
          List.mem_flatMap.2 ⟨[cell.addrInterval], List.mem_singleton.mpr rfl,
            List.mem_map.2 ⟨sides, hsmem, rfl⟩⟩
        exact atomSetEmpty_spec _ (hall _ hmemEl) r.world.clientAddr (by
          intro i hi
          simp only [List.mem_append, List.mem_singleton] at hi
          rcases hi with rfl | hsa
          · exact hcell
          · exact sideAtoms_contains cs sides r.world.clientAddr hsideOk i hsa)
      | some cs' =>
        simp only [Intent.clientsIn] at hhead
        rw [List.any_eq_true] at hhead
        obtain ⟨c, hc, hc'⟩ := hhead
        rw [decide_eq_true_eq] at hc'
        obtain ⟨hlo, hhi⟩ := hc'
        have hbasemem : [cell.addrInterval, ⟨c.lo, some c.hi⟩] ∈
            (cs'.map fun ci => [cell.addrInterval, ⟨ci.lo, some ci.hi⟩]) :=
          List.mem_map.2 ⟨c, hc, rfl⟩
        have hmemEl : [cell.addrInterval, ⟨c.lo, some c.hi⟩] ++ sideAtoms cs sides ∈
            ((cs'.map fun ci => [cell.addrInterval, ⟨ci.lo, some ci.hi⟩]) :
              List (List Interval)).flatMap
              (fun atoms => (sidePatterns cs).map fun s => atoms ++ sideAtoms cs s) :=
          List.mem_flatMap.2 ⟨[cell.addrInterval, ⟨c.lo, some c.hi⟩], hbasemem,
            List.mem_map.2 ⟨sides, hsmem, rfl⟩⟩
        exact atomSetEmpty_spec _ (hall _ hmemEl) r.world.clientAddr (by
          intro i hi
          simp only [List.mem_append] at hi
          rcases hi with hic | hsa
          · simp only [List.mem_cons] at hic
            rcases hic with rfl | rfl | hnil
            · exact hcell
            · show decide (c.lo ≤ r.world.clientAddr) && belowTop r.world.clientAddr (some c.hi) = true
              simp [belowTop, hlo, hhi]
            · cases hnil
          · exact sideAtoms_contains cs sides r.world.clientAddr hsideOk i hsa)
  | inr he =>
    cases eC with
    | none =>
      cases hC with
      | none =>
        have hfalse : clientsLeafEmpty none none cell = false := rfl
        rw [hfalse] at hchk
        cases hchk
      | some cs =>
        simp only [Intent.clientsIn] at hhead
        rw [List.any_eq_true] at hhead
        obtain ⟨c, hc, hc'⟩ := hhead
        rw [decide_eq_true_eq] at hc'
        obtain ⟨hlo, hhi⟩ := hc'
        simp only [clientsLeafEmpty] at hchk
        have hce := List.all_eq_true.1 hchk c hc
        have hcontains : ∀ i ∈ [cell.addrInterval, ⟨c.lo, some c.hi⟩],
            i.contains r.world.clientAddr = true := by
          intro i hi
          simp only [List.mem_cons] at hi
          rcases hi with rfl | hi'
          · exact hcell
          · rcases hi' with rfl | hnil
            · show decide (c.lo ≤ r.world.clientAddr) && belowTop r.world.clientAddr (some c.hi) = true
              simp [belowTop, hlo, hhi]
            · cases hnil
        exact atomSetEmpty_spec _ hce r.world.clientAddr hcontains
    | some cs => cases he

end Clients

section Servers

/-- **The server field of a leaf is empty**: no server index below `n` is in the cell's server
    interval, in the header's server list (if any) and out of the exception's (if any). -/
def serverLeafEmpty (n : Nat) (cell : DimCell) (hS eS : Option (List Nat)) : Bool :=
  match eS with
  | none => (List.range n).all fun sv =>
      !(cell.serverInterval.contains sv &&
        (match hS with | none => true | some hs => decide (sv ∈ hs)))
  | some ss => (List.range n).all fun sv =>
      !(cell.serverInterval.contains sv &&
        (match hS with | none => true | some hs => decide (sv ∈ hs)) &&
        decide (sv ∉ ss))

theorem serverLeafEmpty_spec (n : Nat) (cell : DimCell) (hS eS : Option (List Nat))
    (r : HttpRequest) (hchk : serverLeafEmpty n cell hS eS = true)
    (hlt : r.server < n)
    (hcell : cell.serverInterval.contains r.server = true)
    (hhead : Intent.serversIn hS r = true)
    (hneg : Intent.serversIn eS r = false ∨ eS = none) : False := by
  cases hneg with
  | inl hf =>
    cases eS with
    | none => cases hf
    | some ss =>
      simp only [Intent.serversIn] at hf
      rw [decide_eq_false_iff_not] at hf
      simp only [serverLeafEmpty] at hchk
      have hall := List.all_eq_true.1 hchk r.server (List.mem_range.2 hlt)
      simp only [Bool.not_eq_true'] at hall
      cases hS with
      | none =>
        simp [hcell, hf] at hall
      | some hs =>
        simp only [Intent.serversIn] at hhead
        rw [decide_eq_true_eq] at hhead
        simp [hcell, hhead, hf] at hall
  | inr he =>
    cases eS with
    | none =>
      simp only [serverLeafEmpty] at hchk
      have hall := List.all_eq_true.1 hchk r.server (List.mem_range.2 hlt)
      simp only [Bool.not_eq_true'] at hall
      cases hS with
      | none =>
        simp [hcell] at hall
      | some hs =>
        simp only [Intent.serversIn] at hhead
        rw [decide_eq_true_eq] at hhead
        simp [hcell, hhead] at hall
    | some ss => cases he

end Servers

section Auth

/-- **The credentials field of a leaf is empty**: no credentials value is the cell's value,
    equal to the header's (if any) and different from the exception's (if any). -/
def authLeafEmpty (cell : DimCell) (hA eA : Option Bool) : Bool :=
  !((match hA with | none => true | some b => (cell.hasAuth == b)) &&
     (match eA with | none => true | some be => !(cell.hasAuth == be)))

theorem authLeafEmpty_spec (cell : DimCell) (hA eA : Option Bool) (r : HttpRequest)
    (hchk : authLeafEmpty cell hA eA = true)
    (hhead : Intent.authIn hA r = true)
    (hneg : Intent.authIn eA r = false ∨ eA = none)
    (hcellv : r.hasAuth = cell.hasAuth) : False := by
  cases hneg with
  | inl hf =>
    cases eA with
    | none => cases hf
    | some be =>
      simp only [Intent.authIn] at hf
      rw [decide_eq_false_iff_not] at hf
      cases hA with
      | none =>
        simp only [authLeafEmpty] at hchk
        have hbeq : (cell.hasAuth == be) = false := by
          cases hsc : (cell.hasAuth == be)
          · rfl
          · rw [beq_iff_eq] at hsc
            exact absurd (hcellv.trans hsc) hf
        simp [hbeq] at hchk
      | some b =>
        simp only [Intent.authIn] at hhead
        rw [decide_eq_true_eq] at hhead
        have hbeq1 : (cell.hasAuth == b) = true := by
          have hcb : cell.hasAuth = b := hcellv.symm.trans hhead
          rw [hcb]
          exact beq_self_eq_true b
        have hbeq2 : (cell.hasAuth == be) = false := by
          cases hsc : (cell.hasAuth == be)
          · rfl
          · rw [beq_iff_eq] at hsc
            exact absurd (hcellv.trans hsc) hf
        simp only [authLeafEmpty, hbeq1, hbeq2] at hchk
        simp at hchk
  | inr he =>
    cases eA with
    | none =>
      simp only [authLeafEmpty] at hchk
      cases hA with
      | none => simp at hchk
      | some b =>
        simp only [Intent.authIn] at hhead
        rw [decide_eq_true_eq] at hhead
        have hbeq1 : (cell.hasAuth == b) = true := by
          have hcb : cell.hasAuth = b := hcellv.symm.trans hhead
          rw [hcb]
          exact beq_self_eq_true b
        simp [hbeq1] at hchk
    | some be => cases he

end Auth

/-! #### The path constraints of a leaf, the decomposition of the region and cell facts, and
the rest refutation -/

/-- The DFAs of a path field list of a header, in order: the prefix or the exact path. -/
def pathDFAs (pth : List (Bool × String)) : List DFA :=
  pth.map fun p => match p.1 with
    | true => DFA.prefixPath p.2
    | false => DFA.exactPath p.2

/-- A prefix path field holds for a request exactly when the prefix DFA accepts its path. -/
theorem pathIn_prefix (s : String) (r : HttpRequest) :
    Intent.pathIn (true, s) r = (DFA.prefixPath s).accepts r.path.toList := by
  simp only [Intent.pathIn]
  have hiff : (DFA.prefixPath s).accepts r.path.toList = true ↔
      s.toList.isPrefixOf r.path.toList = true := DFA.accepts_prefixPath s r.path.toList
  cases hacc : (DFA.prefixPath s).accepts r.path.toList with
  | true =>
    have hpre : s.toList.isPrefixOf r.path.toList = true := hiff.1 hacc
    simp [hpre, hacc]
  | false =>
    have hnp : s.toList.isPrefixOf r.path.toList = false := by
      cases hpre : s.toList.isPrefixOf r.path.toList
      · rfl
      · exact absurd (hiff.2 hpre) (by simp [hacc])
    simp [hnp, hacc]

/-- An exact path field holds for a request exactly when the exact DFA accepts its path. -/
theorem pathIn_exact (s : String) (r : HttpRequest) :
    Intent.pathIn (false, s) r = (DFA.exactPath s).accepts r.path.toList := by
  simp only [Intent.pathIn]
  have hiff : (DFA.exactPath s).accepts r.path.toList = true ↔
      r.path.toList = s.toList := DFA.accepts_exactPath s r.path.toList
  cases hacc : (DFA.exactPath s).accepts r.path.toList with
  | true =>
    rw [decide_eq_true_eq]
    exact hiff.1 hacc
  | false =>
    rw [decide_eq_false_iff_not]
    intro heq
    have htrue := hiff.2 heq
    rw [hacc] at htrue
    cases htrue

/-- The base path test of a region, read as the acceptance of the prefix `/` DFA. -/
theorem startsWithSlash_accepts (r : HttpRequest) :
    Http.strStartsWith r.path "/" = (DFA.prefixPath "/").accepts r.path.toList :=
  pathIn_prefix "/" r

/-- The path constraints of a leaf on a word: the normalisation of nginx, the prefix `/`, the
    path list of the header (when it has one) and the negated path lists of the chosen
    exceptions. -/
def leafPaths (normD slashD : DFA) (hdrD : List DFA) (negD : List DFA) : List Char → Bool :=
  fun w => normD.accepts w && slashD.accepts w &&
    (if hdrD.isEmpty then true else hdrD.any (fun d => d.accepts w)) &&
    (negD.all (fun d => !d.accepts w))

/-- **The per-field facts of a header region test that holds.** -/
theorem regionIn_facts (n : Nat) (h : Intent.NgHeader) (r : HttpRequest)
    (hreg : Intent.NgHeader.regionIn n h r = true) :
    (Http.strStartsWith r.path "/" = true ∧ decide (r.world.clientAddr ≤ Intent.maxIp) = true ∧
      decide (r.server < n) = true ∧ Intent.serversIn h.servers r = true ∧
      (if h.paths.isEmpty then true
        else h.paths.any (fun p => Intent.pathIn p r)) = true ∧
      Intent.methodsIn h.methods r = true ∧ Intent.authIn h.authenticated r = true ∧
      Intent.bodyIn h.largerThan h.upTo r = true ∧ Intent.clientsIn h.clients r = true) := by
  simp only [Intent.NgHeader.regionIn, Bool.and_eq_true] at hreg
  exact ⟨hreg.1.1.1.1.1.1.1.1, hreg.1.1.1.1.1.1.1.2, hreg.1.1.1.1.1.1.2,
    hreg.1.1.1.1.1.2, hreg.1.1.1.1.2, hreg.1.1.1.2, hreg.1.1.2, hreg.1.2, hreg.2⟩

/-- **The per-field facts of a cell membership.** -/
theorem cellMem_facts (cell : DimCell) (r : HttpRequest)
    (hcell : cell.mem (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r))) :
    cell.method.mem r.method ∧
    cell.bodyInterval.contains r.bodySize = true ∧
    cell.hasCL = r.hasContentLength ∧
    cell.hasAuth = r.hasAuth ∧
    cell.addrInterval.contains r.world.clientAddr = true ∧
    cell.serverInterval.contains r.server = true := hcell

/-- The rest checks of a leaf with the chosen exception `e0`: one check per field of the case
    analysis on the region test of `e0`; a field of `e0` that is absent makes its test always
    true, so its branch of the case analysis is impossible and its check is `true`. -/
def restLeafEmptyCons (n : Nat) (cell : DimCell) (h e0 : Intent.NgHeader)
    (std : List String) : Bool :=
  (match e0.servers with
   | none => true
   | some ss => serverLeafEmpty n cell h.servers (some ss)) &&
  (match e0.methods with
   | none => true
   | some ns => methodLeafEmpty cell h.methods (some ns) std) &&
  (match e0.authenticated with
   | none => true
   | some be => authLeafEmpty cell h.authenticated (some be)) &&
  (match e0.largerThan, e0.upTo with
   | none, none => true
   | lrg, upt => bodyLeafEmpty h.largerThan h.upTo lrg upt cell) &&
  (match e0.clients with
   | none => true
   | some cs => clientsLeafEmpty h.clients (some cs) cell)

private theorem or5 (A B C D E : Bool) :
    ((A || (B || (C || (D || E)))) = true) ↔
      ((A = true) ∨ ((B = true) ∨ ((C = true) ∨ ((D = true) ∨ (E = true))))) := by
  cases A <;> cases B <;> cases C <;> cases D <;> cases E <;> simp

/-- The rest check of a change without exceptions: the header's region, the cell and `valid`
    are unsatisfiable on the rest fields. -/
def restLeafEmptyNoExn (n : Nat) (cell : DimCell) (h : Intent.NgHeader)
    (std : List String) : Bool :=
  serverLeafEmpty n cell h.servers none ||
    (methodLeafEmpty cell h.methods none std ||
      (authLeafEmpty cell h.authenticated none ||
        (bodyLeafEmpty h.largerThan h.upTo none none cell ||
          clientsLeafEmpty h.clients none cell)))

/-- **The rest refutation without exceptions.** When the header's region, the cell and `valid`
    are unsatisfiable on the rest fields, no valid request of the region of a change is in the
    cell — whatever the exceptions and the paths. -/
theorem ngDecides_restEmpty {valid : HttpRequest → Prop} (n : Nat) (ch : Intent.NgChange)
    (cell : DimCell) (std : List String)
    (hvalidMethod : ∀ r, valid r → r.method ∉ std.map Http.Method.other)
    (hchk : restLeafEmptyNoExn n cell ch.header std = true) :
    ¬ ∃ r, valid r ∧ Intent.ReqMem (Intent.NgChange.region n ch) r ∧
        cell.mem (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) := by
  rintro ⟨r, hv, hmem, hcell⟩
  rw [Intent.NgChange.regionIn_eq] at hmem
  obtain ⟨hhead, _⟩ := hmem
  obtain ⟨_hslash, _hadr, hlt3, hsrv, _hpaths, hmeth, hauth, hbody, hcl⟩ :=
    regionIn_facts n ch.header r hhead
  obtain ⟨hcellM, hcellB, _hcellCL, hcellA, hcellD, hcellS⟩ := cellMem_facts cell r hcell
  rw [decide_eq_true_eq] at hlt3
  simp only [restLeafEmptyNoExn] at hchk
  rw [or5] at hchk
  rcases hchk with hs1 | hm1 | ha1 | hb1 | hc1
  · exact serverLeafEmpty_spec n cell ch.header.servers none r hs1 hlt3 hcellS hsrv
      (Or.inr rfl)
  · exact methodLeafEmpty_spec cell ch.header.methods none std r hm1 hcellM hmeth
      (Or.inr rfl) (hvalidMethod r hv)
  · exact authLeafEmpty_spec cell ch.header.authenticated none r ha1 hauth
      (Or.inr rfl) hcellA.symm
  · exact bodyLeafEmpty_spec ch.header.largerThan ch.header.upTo none none cell r hb1 hcellB
      hbody (Or.inr ⟨rfl, rfl⟩)
  · exact clientsLeafEmpty_spec ch.header.clients none cell r hc1 hcellD hcl (Or.inr rfl)

/-! ### The path side of the membership analysis: the joint leaf -/

/-- The path fields of the first exception of a change: the case analysis of the refutation picks
    the first exception, and its path fields are the negated path DFAs of the joint product. -/
def ngExnPaths (ch : Intent.NgChange) : List (Bool × String) :=
  match ch.excepts with
  | [] => []
  | e :: _ => e.paths

/-- The rest check of a leaf of a change: the checks of the case analysis on the exceptions —
    the checks of the first exception when the change has one, the checks without exceptions
    otherwise. -/
def restLeafEmptyFor (n : Nat) (cell : DimCell) (ch : Intent.NgChange)
    (std : List String) : Bool :=
  match ch.excepts with
  | [] => restLeafEmptyNoExn n cell ch.header std
  | e :: _ => restLeafEmptyCons n cell ch.header e std

/-- Whether the acceptance of the component `j` at its number in the tuple `t` is `true`. -/
def accAt (ds : List DFA) (t : List Nat) (j : Nat) : Bool :=
  match ds[j]? with
  | none => false
  | some d => d.acc (t.getD j 0)

private theorem accAt_eq {ds : List DFA} {t : List Nat} {j : Nat} (hj : j < ds.length) :
    accAt ds t j = (ds[j]'hj).acc (t.getD j 0) := by
  have hq : ds[j]? = some (ds[j]'hj) := (List.getElem?_eq_some_iff).2 ⟨hj, rfl⟩
  simp only [accAt, hq]

/-- Whether one of the acceptances of the components at the tuple positions from `off` on is
    `true`, read position by position. -/
def accsPosAny (ds : List DFA) (t : List Nat) (off : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => accAt ds t off || accsPosAny ds t (off + 1) k

/-- Whether all the acceptances of the components at the tuple positions from `off` on are
    `false`, read position by position. -/
def accsPosAll (ds : List DFA) (t : List Nat) (off : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => !(accAt ds t off) && accsPosAll ds t (off + 1) k

theorem accsPosAny_some : ∀ (ds : List DFA) (t : List Nat) (k : Nat) (off : Nat),
    (∃ q < k, accAt ds t (off + q) = true) → accsPosAny ds t off k = true := by
  intro ds t k
  induction k with
  | zero => intro off h; obtain ⟨q, hq, _⟩ := h; omega
  | succ k ih =>
    intro off h
    simp only [accsPosAny]
    obtain ⟨q, hq, hq'⟩ := h
    cases q with
    | zero =>
      have h0 : accAt ds t off = true := by simpa using hq'
      simp [h0]
    | succ q =>
      have hq1 : accAt ds t ((off + 1) + q) = true := by
        have heq : (off + 1) + q = off + (q + 1) := by omega
        rw [heq]
        exact hq'
      have := ih (off + 1) ⟨q, by omega, hq1⟩
      simp [this]

theorem accsPosAll_of : ∀ (ds : List DFA) (t : List Nat) (k : Nat) (off : Nat),
    (∀ q < k, accAt ds t (off + q) = false) → accsPosAll ds t off k = true := by
  intro ds t k
  induction k with
  | zero => intro off _; rfl
  | succ k ih =>
    intro off h
    simp only [accsPosAll]
    have hnb : (!accAt ds t off) = true := by
      have hb := h 0 (by simp)
      have heq : off + 0 = off := rfl
      rw [heq] at hb
      simp [hb]
    have ht : accsPosAll ds t (off + 1) k = true :=
      ih (off + 1) (fun q hq => by
        have hb := h (q + 1) (by simp at hq ⊢; omega)
        have heq : (off + 1) + q = off + (q + 1) := by omega
        rw [heq]
        exact hb)
    simp [hnb, ht]

/-- **The joint leaf of the path side.** At a joint state `s` of the joint product of the leaf
    (`ds`: the certificate of the run, the normalisation and the prefix `/` in positions `0..2`,
    then the `hdrN` path DFAs of the header and the `negN` path DFAs of the first exception):
    the certificate component accepts (the run of the certificate ends at `i`), the normalisation
    and the prefix `/` accept, one of the header's path DFAs accepts, and all the exception's path
    DFAs refuse — the path constraints of a request in the region of a change whose first
    exception refuses it on its paths. -/
def pathLeaf (ds : List DFA) (hdrN negN : Nat) (states : List (List Nat)) (s : Nat) : Bool :=
  accAt ds (states.getD s []) 0 &&
    accAt ds (states.getD s []) 1 &&
    accAt ds (states.getD s []) 2 &&
    (if hdrN = 0 then true else accsPosAny ds (states.getD s []) 3 hdrN) &&
    accsPosAll ds (states.getD s []) (3 + hdrN) negN

/-- **No joint state of a closed marking is a leaf.** A plain list check, linear in the size of
    the table: no marked joint state has the path constraints of the leaf holding at it. -/
def pathLeafEmpty (ds : List DFA) (hdrN negN : Nat) (cj : ProductCert) (closed : List Bool) : Bool :=
  (List.range cj.states.length).all fun s =>
    (!closed.getD s false) || !(pathLeaf ds hdrN negN cj.states s)

/-- **The per-field facts of a header region test that is false**: one of the nine conjuncts of
    `regionIn` is false. -/
private theorem bool_cases (b : Bool) : b = false ∨ b = true := by
  cases b <;> simp

private theorem chain9_false (a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bool)
    (h : ((((((((a1 && a2) && a3) && a4) && a5) && a6) && a7) && a8) && a9) = false) :
    a1 = false ∨ (a2 = false ∨ (a3 = false ∨ (a4 = false ∨ (a5 = false ∨
      (a6 = false ∨ (a7 = false ∨ (a8 = false ∨ a9 = false))))))) := by
  have step : ∀ x y : Bool, (x && y) = false → x = false ∨ y = false := by
    intro x y hxy
    cases x
    · exact Or.inl rfl
    · simp at hxy
      exact Or.inr hxy
  rcases step _ _ h with hX | ha9
  · rcases step _ _ hX with hX | ha8
    · rcases step _ _ hX with hX | ha7
      · rcases step _ _ hX with hX | ha6
        · rcases step _ _ hX with hX | ha5
          · rcases step _ _ hX with hX | ha4
            · rcases step _ _ hX with hX | ha3
              · rcases step _ _ hX with h1 | ha2
                · exact Or.inl h1
                · exact Or.inr (Or.inl ha2)
              · exact Or.inr (Or.inr (Or.inl ha3))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ha4)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha5))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha6)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha7))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha8)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha9)))))))

private theorem regionIn_false_cases (n : Nat) (e : Intent.NgHeader) (r : HttpRequest)
    (h : e.regionIn n r = false) :
    Http.strStartsWith r.path "/" = false ∨
    decide (r.world.clientAddr ≤ Intent.maxIp) = false ∨
    decide (r.server < n) = false ∨
    Intent.serversIn e.servers r = false ∨
    (if e.paths.isEmpty then true else e.paths.any (fun p => Intent.pathIn p r)) = false ∨
    Intent.methodsIn e.methods r = false ∨
    Intent.authIn e.authenticated r = false ∨
    Intent.bodyIn e.largerThan e.upTo r = false ∨
    Intent.clientsIn e.clients r = false := by
  simp only [Intent.NgHeader.regionIn] at h
  exact chain9_false _ _ _ _ _ _ _ _ _ h

/-- **The path-side refutation.** No request that a client can send is in the region of the change,
    in the cell, with its path run ending at the product state `i`, when the rest checks of the
    leaf are empty and no joint state of the joint product of the leaf is a leaf under the closed
    marking. The proof is the case analysis on the first exception's region test: the shared
    conjuncts contradict the header's region; the rest fields are refuted by the rest checks;
    the paths are refuted by the joint leaf — the run of the request ends at a joint state that is
    a leaf (the certificate run ends at `i`, the normalisation, the prefix `/` and the header's
    paths accept, the exception's paths refuse), and a closed marking keeps every run inside
    (`ProductCert.runFrom_in_closed`), so the leaf-emptiness check refutes it. The acceptances are
    read from the joint states (`ProductCert.accepts_read`). No automaton combination. -/
theorem ngDecides_cellEmpty {valid : HttpRequest → Prop}
    (n : Nat) (ch : Intent.NgChange) (cell : DimCell) (std : List String)
    (c : ProductCert) (i : Nat)
    (hvalidMethod : ∀ r, valid r → r.method ∉ std.map Http.Method.other)
    (hrest : restLeafEmptyFor n cell ch std = true)
    (ds : List DFA) (hdrN negN : Nat)
    (cj : ProductCert) (closed : List Bool)
    (hcheck : ProductCert.check ds cj = true)
    (hclosed : ProductCert.closedOk cj closed = true)
    (hleaf : pathLeafEmpty ds hdrN negN cj closed = true)
    (hlen : ds.length = 3 + hdrN + negN)
    (hcert : ∀ (w : List Char), ProductCert.runFrom c 0 w = i →
      (ds[0]'(by rw [hlen]; omega)).accepts w = true)
    (hnorm : ∀ (r : HttpRequest), valid r →
      (ds[1]'(by rw [hlen]; omega)).accepts r.path.toList = true)
    (hslash : ∀ (r : HttpRequest), Http.strStartsWith r.path "/" = true →
      (ds[2]'(by rw [hlen]; omega)).accepts r.path.toList = true)
    (hhdr : ∀ (r : HttpRequest),
      (if ch.header.paths.isEmpty then true
        else ch.header.paths.any (fun p => Intent.pathIn p r)) = true →
      ∃ (q : Nat) (hq : q < hdrN),
        (ds[3 + q]'(by rw [hlen]; omega)).accepts r.path.toList = true)
    (hneg : ∀ (r : HttpRequest), (∀ p ∈ ngExnPaths ch, Intent.pathIn p r = false) →
      ∀ (q : Nat) (hq : q < negN),
        (ds[3 + hdrN + q]'(by rw [hlen]; omega)).accepts r.path.toList = false) :
    ¬ ∃ (r : HttpRequest), valid r ∧ Intent.ReqMem (Intent.NgChange.region n ch) r ∧
      cell.mem (NginxSym.RequestCore.rest (NginxSym.RequestCore.of r)) ∧
      ProductCert.runFrom c 0 r.path.toList = i := by
  cases ch with
  | mk h excs claim part =>
    cases excs with
    | nil =>
      rintro ⟨r, hv, hmem, hcellmem, hrun⟩
      have hrest' : restLeafEmptyNoExn n cell h std = true := by
        simpa [restLeafEmptyFor] using hrest
      exact absurd ⟨r, hv, hmem, hcellmem⟩
        (ngDecides_restEmpty n (Intent.NgChange.mk h [] claim part) cell std hvalidMethod hrest')
    | cons e t =>
      cases e with
      | mk eS eP eM eA eL eU eC =>
        rintro ⟨r, hv, hmem, hcellmem, hrun⟩
        rw [Intent.NgChange.regionIn_eq] at hmem
        obtain ⟨hhead, hexc⟩ := hmem
        obtain ⟨hslash0, hadr0, hlt3, hsrv0, hpaths0, hmeth0, hauth0, hbody0, hcl0⟩ :=
          regionIn_facts n h r hhead
        obtain ⟨hcellM, hcellB, _hcellCL, hcellA, hcellD, hcellS⟩ :=
          cellMem_facts cell r hcellmem
        have hne : (Intent.NgHeader.mk eS eP eM eA eL eU eC).regionIn n r = false :=
          hexc _ (List.mem_cons_self ..)
        have hrestC : restLeafEmptyCons n cell h (Intent.NgHeader.mk eS eP eM eA eL eU eC) std = true := by
          simpa [restLeafEmptyFor] using hrest
        have hcases := regionIn_false_cases n (Intent.NgHeader.mk eS eP eM eA eL eU eC) r hne
        rcases hcases with hA | hB | hC | hD | hE | hF | hG | hH | hI
        · -- the shared slash conjunct: the header's region gives it true
          exact absurd (hA.symm.trans hslash0) (by decide)
        · -- the shared address conjunct
          exact absurd (hB.symm.trans hadr0) (by decide)
        · -- the shared server conjunct
          exact absurd (hC.symm.trans hlt3) (by decide)
        · -- the servers of the exception
          simp at hD
          cases eS with
          | none =>
            have htrue : Intent.serversIn none r = true := rfl
            rw [htrue] at hD
            exact absurd hD (by decide)
          | some ss =>
            have hchk : serverLeafEmpty n cell h.servers (some ss) = true := by
              have h1 := hrestC
              simp only [restLeafEmptyCons, Bool.and_eq_true] at h1
              rcases h1 with ⟨⟨⟨⟨h1', _⟩, _⟩, _⟩, _⟩
              exact h1'
            have hlt : r.server < n := by
              rw [decide_eq_true_eq] at hlt3
              exact hlt3
            exact serverLeafEmpty_spec n cell h.servers (some ss) r hchk hlt hcellS hsrv0
              (Or.inl hD)
        · -- the paths of the exception: the joint leaf refutes
          cases eP with
          | nil =>
            have htrue : (if (Intent.NgHeader.mk eS [] eM eA eL eU eC).paths.isEmpty then true
                else (Intent.NgHeader.mk eS [] eM eA eL eU eC).paths.any
                  (fun p => Intent.pathIn p r)) = true := rfl
            rw [htrue] at hE
            exact absurd hE (by decide)
          | cons p pt =>
            have hred : (if (Intent.NgHeader.mk eS (p :: pt) eM eA eL eU eC).paths.isEmpty then true
                else (Intent.NgHeader.mk eS (p :: pt) eM eA eL eU eC).paths.any
                  (fun p => Intent.pathIn p r))
                = (p :: pt).any (fun p => Intent.pathIn p r) := by simp
            rw [hred] at hE
            have hE' : ∀ q ∈ p :: pt, Intent.pathIn q r = false := by
              intro q hq
              rcases bool_cases (Intent.pathIn q r) with hf | ht
              · exact hf
              · have hany : (p :: pt).any (fun q => Intent.pathIn q r) = true :=
                  List.any_eq_true.2 ⟨q, hq, ht⟩
                rw [hany] at hE
                exact absurd hE (by decide)
            obtain ⟨s, hs, hrun', hacc⟩ := ProductCert.accepts_read hcheck r.path.toList
            have hclosedS : closed.getD s false = true := by
              have := ProductCert.runFrom_in_closed hcheck hclosed r.path.toList
              rwa [hrun'] at this
            have hleafFalse : pathLeaf ds hdrN negN cj.states s = false := by
              have hall := List.all_eq_true.1 hleaf s (List.mem_range.2 hs)
              have hnot : (!closed.getD s false) = false := by rw [hclosedS]; rfl
              simp only [hnot, Bool.false_or] at hall
              have key : ∀ (b : Bool), (!b) = true → b = false := by
                intro b hb
                cases b
                · rfl
                · have hft : false = true := hb
                  cases hft
              exact key _ hall
            have hleafTrue : pathLeaf ds hdrN negN cj.states s = true := by
              have hne0 : hdrN ≠ 0 := by
                obtain ⟨q, hq, _⟩ := hhdr r hpaths0
                omega
              have c0 : accAt ds (cj.states.getD s []) 0 = true := by
                rw [accAt_eq (by rw [hlen]; omega)]
                have h0 := hacc 0 (by rw [hlen]; omega)
                have hc := hcert _ hrun
                have e1 : (ds[0]'(by rw [hlen]; omega)).acc (ProductCert.stateAt cj s 0) = true := by
                  rw [← h0]; exact hc
                simpa [ProductCert.stateAt] using e1
              have c1 : accAt ds (cj.states.getD s []) 1 = true := by
                rw [accAt_eq (by rw [hlen]; omega)]
                have h1 := hacc 1 (by rw [hlen]; omega)
                have hn := hnorm r hv
                have e1 : (ds[1]'(by rw [hlen]; omega)).acc (ProductCert.stateAt cj s 1) = true := by
                  rw [← h1]; exact hn
                simpa [ProductCert.stateAt] using e1
              have c2 : accAt ds (cj.states.getD s []) 2 = true := by
                rw [accAt_eq (by rw [hlen]; omega)]
                have h2 := hacc 2 (by rw [hlen]; omega)
                have hs2 := hslash r hslash0
                have e1 : (ds[2]'(by rw [hlen]; omega)).acc (ProductCert.stateAt cj s 2) = true := by
                  rw [← h2]; exact hs2
                simpa [ProductCert.stateAt] using e1
              have c3 : accsPosAny ds (cj.states.getD s []) 3 hdrN = true := by
                obtain ⟨q, hq, hqacc⟩ := hhdr r hpaths0
                have hq3 : 3 + q < ds.length := by rw [hlen]; omega
                have e1 : accAt ds (cj.states.getD s []) (3 + q) = true := by
                  rw [accAt_eq hq3]
                  have h3q := hacc (3 + q) hq3
                  have e2 : (ds[3 + q]'hq3).acc (ProductCert.stateAt cj s (3 + q)) = true := by
                    rw [← h3q]; exact hqacc
                  simpa [ProductCert.stateAt] using e2
                exact accsPosAny_some ds (cj.states.getD s []) hdrN 3 ⟨q, hq, e1⟩
              have c4 : accsPosAll ds (cj.states.getD s []) (3 + hdrN) negN = true :=
                accsPosAll_of ds (cj.states.getD s []) negN (3 + hdrN) (fun q hq => by
                  have hqn := hneg r hE' q hq
                  have hidx : 3 + hdrN + q < ds.length := by rw [hlen]; omega
                  have e1 : accAt ds (cj.states.getD s []) (3 + hdrN + q) = false := by
                    rw [accAt_eq hidx]
                    have h3 := hacc (3 + hdrN + q) hidx
                    have e2 : (ds[3 + hdrN + q]'hidx).acc
                        (ProductCert.stateAt cj s (3 + hdrN + q)) = false := by
                      rw [← h3]; exact hqn
                    simpa [ProductCert.stateAt] using e2
                  exact e1)
              simp only [pathLeaf]
              rw [ite_eq_right hne0, c0, c1, c2, c3, c4]
              rfl
            exact absurd (hleafTrue.symm.trans hleafFalse) (by decide)
        · -- the methods of the exception
          simp at hF
          cases eM with
          | none =>
            have htrue : Intent.methodsIn none r = true := rfl
            rw [htrue] at hF
            exact absurd hF (by decide)
          | some ns =>
            have hchk : methodLeafEmpty cell h.methods (some ns) std = true := by
              have h1 := hrestC
              simp only [restLeafEmptyCons, Bool.and_eq_true] at h1
              rcases h1 with ⟨⟨⟨⟨_, h2'⟩, _⟩, _⟩, _⟩
              exact h2'
            exact methodLeafEmpty_spec cell h.methods (some ns) std r hchk hcellM hmeth0
              (Or.inl hF) (hvalidMethod r hv)
        · -- the credentials of the exception
          simp at hG
          cases eA with
          | none =>
            have htrue : Intent.authIn none r = true := rfl
            rw [htrue] at hG
            exact absurd hG (by decide)
          | some be =>
            have hchk : authLeafEmpty cell h.authenticated (some be) = true := by
              have h1 := hrestC
              simp only [restLeafEmptyCons, Bool.and_eq_true] at h1
              rcases h1 with ⟨⟨⟨⟨_, _⟩, h3'⟩, _⟩, _⟩
              exact h3'
            exact authLeafEmpty_spec cell h.authenticated (some be) r hchk hauth0
              (Or.inl hG) hcellA.symm
        · -- the body interval of the exception
          simp at hH
          cases eL with
          | none =>
            cases eU with
            | none =>
              have htrue : Intent.bodyIn none none r = true := rfl
              rw [htrue] at hH
              exact absurd hH (by decide)
            | some hiU =>
              have hchk : bodyLeafEmpty h.largerThan h.upTo none (some hiU) cell = true := by
                have h1 := hrestC
                simp only [restLeafEmptyCons, Bool.and_eq_true] at h1
                rcases h1 with ⟨⟨⟨⟨_, _⟩, _⟩, h4'⟩, _⟩
                exact h4'
              exact bodyLeafEmpty_spec h.largerThan h.upTo none (some hiU) cell r hchk hcellB
                hbody0 (Or.inl hH)
          | some hL' =>
            cases eU with
            | none =>
              have hchk : bodyLeafEmpty h.largerThan h.upTo (some hL') none cell = true := by
                have h1 := hrestC
                simp only [restLeafEmptyCons, Bool.and_eq_true] at h1
                rcases h1 with ⟨⟨⟨⟨_, _⟩, _⟩, h4'⟩, _⟩
                exact h4'
              exact bodyLeafEmpty_spec h.largerThan h.upTo (some hL') none cell r hchk hcellB
                hbody0 (Or.inl hH)
            | some hiU =>
              have hchk : bodyLeafEmpty h.largerThan h.upTo (some hL') (some hiU) cell = true := by
                have h1 := hrestC
                simp only [restLeafEmptyCons, Bool.and_eq_true] at h1
                rcases h1 with ⟨⟨⟨⟨_, _⟩, _⟩, h4'⟩, _⟩
                exact h4'
              exact bodyLeafEmpty_spec h.largerThan h.upTo (some hL') (some hiU) cell r hchk
                hcellB hbody0 (Or.inl hH)
        · -- the client addresses of the exception
          simp at hI
          cases eC with
          | none =>
            have htrue : Intent.clientsIn none r = true := rfl
            rw [htrue] at hI
            exact absurd hI (by decide)
          | some cs =>
            have hchk : clientsLeafEmpty h.clients (some cs) cell = true := by
              have h1 := hrestC
              simp only [restLeafEmptyCons, Bool.and_eq_true] at h1
              rcases h1 with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h5'⟩
              exact h5'
            exact clientsLeafEmpty_spec h.clients (some cs) cell r hchk hcellD hcl0
              (Or.inl hI)

end NginxCert

end DiffProve

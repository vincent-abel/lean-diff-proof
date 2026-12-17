/-
  DiffProve.ProductCert
  ---------------------
  First brick of the certificate for the `kernel` engine: a product of automata over one shared
  character partition, checked by the kernel.

  The cost of the kernel on the Nginx configurations is the box splits of `prepareNginx`: each
  split is a `DFA.combine` (`inter`, `diff`), whose search over the pairs of states is too
  expensive for the kernel (docs/diffprove-check.md). This file removes the combination from the
  kernel: an untrusted producer (the compiled checker, or Python) builds the reachable product by
  BFS from the tables of the components and emits it as a certificate — the product states as
  tuples of component states, and for each product state and each character class of a shared
  partition the index of the successor state — all plain `List Nat`, no proofs inside.
  `ProductCert.check` validates a certificate at a cost linear in the size of the tables (no
  `combine`, no search), and `ProductCert.check_sound` states its meaning: the run of the
  certificate on a word `w` from state `0` ends at a product state whose tuple is the tuple of
  the runs of the components over `w`.

  Corollary: the acceptance of each component on `w` is read from the product state
  (`accepts_read`), so any Boolean combination of the components — `inter`, `diff`, the winner of
  a list of locations — is a function of the product state (`combine_is_function`, `inter_read`,
  `diff_read`).

  What this file does not do (later bricks): connecting the certificate to `Holds` and
  `KernelRun`, the boxes, the method and body dimensions, the firewall marks.
-/

import DiffProve.RegexDFA

namespace DiffProve

/-- **A product certificate.** For a list `ds : List DFA` of automata that share one character
    partition `c.partition` — the check verifies the sharing — :
      - `states[i]` is the tuple of component states of the product state `i`; `states[0]` is
        the tuple of the start states of the components; every tuple has the length of `ds` and
        components in range;
      - `trans[i][k]` is the index of the successor product state of `i` on class `k` of the
        shared partition; every row has `partition.numClasses` entries, every entry is a state
        number, and `states[trans[i][k]]` is the tuple of the successors of the components of
        `states[i]` on class `k`.

    Plain lists of numbers, no `Array`, no proofs: the kernel evaluates them fast. -/
structure ProductCert where
  /-- The character partition that all the components share. -/
  partition : CharPartition
  /-- The product states, as tuples of component states. `states[0]` is the start tuple. -/
  states : List (List Nat)
  /-- For the product state `i` and the class `k`, the index of the successor product state. -/
  trans : List (List Nat)

namespace ProductCert

/-! ### Small lemmas about lists and booleans -/

private theorem getD_mem (l : List α) : ∀ (i : Nat) (d : α), i < l.length → l.getD i d ∈ l := by
  induction l with
  | nil => intro i d h; cases h
  | cons a l ih =>
    intro i d h
    cases i with
    | zero => simp only [List.getD_cons_zero]; exact List.mem_cons_self ..
    | succ i =>
      simp only [List.getD_cons_succ]
      refine List.mem_cons_of_mem _ (ih i d ?_)
      simp only [List.length_cons] at h
      omega

private theorem beq_eq {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a == b) = true) : a = b :=
  beq_iff_eq.1 h

private theorem getD_zero_of_head? {α : Type} {l : List α} {a d : α} (h : l.head? = some a) :
    l.getD 0 d = a := by
  cases l with
  | nil => cases h
  | cons x t =>
    simp only [List.getD_cons_zero]
    have hx : (x :: t).head? = some x := rfl
    rw [hx] at h
    exact Option.some.inj h

private theorem length_pos {l : List α} (h : (!l.isEmpty) = true) : 0 < l.length := by
  cases l with
  | nil => cases h
  | cons x t => simp only [List.length_cons]; omega

/-! ### The check -/

/-- Whether every component of the tuple `t` is a state of the automaton at the same position of
    `ds`. `true` only when `t` and `ds` have the same length. -/
def tupleOk (ds : List DFA) (t : List Nat) : Bool :=
  match ds, t with
  | [], [] => true
  | d :: ds, s :: t => decide (s < d.numStates) && tupleOk ds t
  | _, _ => false

/-- The tuple of the successors of the components of the product state `t` on class `k`: the
    successor of every component state, read through `DFA.next` (the kernel reads the arrays of
    an automaton through lists, `RegexDFA.aget`). -/
def nextTupleGo (k : Nat) : List DFA → List Nat → List Nat
  | [], _ => []
  | d :: ds, s :: t => d.next s k :: nextTupleGo k ds t
  | _, _ => []

/-- Whether the row of successors of the product state `t` is correct from position `k` on:
    every entry is a state number, and its state is the tuple of the successors of the components
    of `t` on the class of its position. -/
def rowOk (ds : List DFA) (c : ProductCert) (i : Nat) (t : List Nat) (k : Nat) : List Nat → Bool
  | [] => true
  | j :: rest =>
      decide (j < c.states.length) &&
      (c.states.getD j [] == nextTupleGo k ds t &&
        rowOk ds c i t (k + 1) rest)

/-- Whether `row` is a full row over the classes of the shared partition for the product state
    `i` (whose tuple of component states is `t`), and correct. -/
def stateOk (ds : List DFA) (c : ProductCert) (i : Nat) (t : List Nat) (row : List Nat) : Bool :=
  row.length == c.partition.numClasses && rowOk ds c i t 0 row

/-- Whether the table of successors matches the table of states: the same length, and one correct
    row per product state. -/
def transOk (ds : List DFA) (c : ProductCert) : List (List Nat) → List (List Nat) → Nat → Bool
  | [], [], _ => true
  | [], _ :: _, _ => false
  | _ :: _, [], _ => false
  | t :: ts, row :: rows, i => stateOk ds c i t row && transOk ds c ts rows (i + 1)

/-- **The check of a certificate** for the list of automata `ds`: the states are nonempty, every
    automaton of `ds` shares the partition of the certificate, every state tuple has the length
    of `ds` with components in range, the first tuple is the tuple of the start states, and the
    table of successors has one correct row per state. The cost is linear in the size of the
    tables: no `combine`, no search. -/
def check (ds : List DFA) (c : ProductCert) : Bool :=
  (!c.states.isEmpty) &&
    (ds.all (fun d => d.partition.bounds == c.partition.bounds) &&
      (c.states.all (fun t => tupleOk ds t) &&
        ((c.states.head? == some (ds.map fun d => d.start)) &&
          transOk ds c c.states c.trans 0)))

/-! ### The runs -/

/-- The run of the certificate from the product state `i` on a word: at every character, the
    successor of the current state on the class of the character in the shared partition. -/
def runFrom (c : ProductCert) (i : Nat) : List Char → Nat
  | [] => i
  | ch :: cs => runFrom c ((c.trans.getD i []).getD (c.partition.classify ch) 0) cs

/-- The run of the component `d` from state `s` on `w`, when `s` is a state of `d`; `0` otherwise.
    The check puts every component state in range, so the default never shows up. -/
def runTotal (d : DFA) (s : Nat) (w : List Char) : Nat :=
  if h : s < d.numStates then (d.runFrom s h w).1 else 0

/-- The runs of the components of a product state, position by position: the run of every
    component from its state in the tuple `t`. -/
def runsOf (ds : List DFA) (t : List Nat) (w : List Char) : List Nat :=
  match ds, t with
  | [], _ => []
  | d :: ds, s :: t => runTotal d s w :: runsOf ds t w
  | _ :: _, _ => []

/-- The state number of component `j` in the product state `i`. -/
def stateAt (c : ProductCert) (i j : Nat) : Nat := (c.states.getD i []).getD j 0

/-! ### What the check gives -/

private theorem check_parts {ds : List DFA} {c : ProductCert} (h : ProductCert.check ds c = true) :
    (!c.states.isEmpty) = true ∧
    (ds.all (fun d => d.partition.bounds == c.partition.bounds) = true ∧
      (c.states.all (fun t => tupleOk ds t) = true ∧
        ((c.states.head? == some (ds.map fun d => d.start)) = true ∧
          transOk ds c c.states c.trans 0 = true))) := by
  simp only [ProductCert.check, Bool.and_eq_true] at h
  exact h

theorem check_nonempty {ds : List DFA} {c : ProductCert} (h : ProductCert.check ds c = true) :
    0 < c.states.length :=
  length_pos ((check_parts h).1)

/-- The sharing: every component of `ds` has the partition of the certificate. -/
theorem check_shared {ds : List DFA} {c : ProductCert} (h : ProductCert.check ds c = true)
    {d : DFA} (hd : d ∈ ds) : d.partition.bounds = c.partition.bounds :=
  beq_eq ((List.all_eq_true.1 ((check_parts h).2.1)) d hd)

theorem check_tuple {ds : List DFA} {c : ProductCert} (h : ProductCert.check ds c = true)
    {t : List Nat} (ht : t ∈ c.states) : tupleOk ds t = true :=
  (List.all_eq_true.1 ((check_parts h).2.2.1)) t ht

theorem check_head {ds : List DFA} {c : ProductCert} (h : ProductCert.check ds c = true) :
    c.states.head? = some (ds.map fun d => d.start) :=
  beq_eq ((check_parts h).2.2.2.1)

theorem stateOk_spec {ds : List DFA} {c : ProductCert} {i : Nat} {t row : List Nat}
    (h : stateOk ds c i t row = true) :
    row.length = c.partition.numClasses ∧ rowOk ds c i t 0 row = true := by
  simp only [stateOk, Bool.and_eq_true] at h
  exact ⟨beq_eq h.1, h.2⟩

theorem transOk_spec : ∀ (ds : List DFA) (c : ProductCert) (st : List (List Nat)),
    ∀ (tr : List (List Nat)) (i : Nat), transOk ds c st tr i = true →
    tr.length = st.length ∧
      ∀ j < st.length, stateOk ds c (i + j) (st.getD j []) (tr.getD j []) = true := by
  intro ds c st
  induction st with
  | nil =>
    intro tr i h
    cases tr with
    | nil => exact ⟨rfl, fun j hj => by simp at hj⟩
    | cons r rs => cases h
  | cons t ts ih =>
    intro tr i h
    cases tr with
    | nil => cases h
    | cons row rows =>
      simp only [transOk, Bool.and_eq_true] at h
      obtain ⟨hrow, hrest⟩ := h
      obtain ⟨hlen, hall⟩ := ih rows (i + 1) hrest
      refine ⟨by simp only [List.length_cons]; omega, fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [List.getD_cons_zero]
        exact hrow
      | succ j =>
        have hj' : j < ts.length := by simp only [List.length_cons] at hj; omega
        have heq : i + (j + 1) = (i + 1) + j := by omega
        rw [List.getD_cons_succ, heq]
        exact hall j hj'

theorem check_trans {ds : List DFA} {c : ProductCert} (h : ProductCert.check ds c = true)
    {i : Nat} (hi : i < c.states.length) :
    stateOk ds c i (c.states.getD i []) (c.trans.getD i []) = true := by
  obtain ⟨_, hall⟩ := transOk_spec ds c c.states c.trans 0 ((check_parts h).2.2.2.2)
  simpa using hall i hi

theorem rowOk_spec : ∀ (ds : List DFA) (c : ProductCert) (i : Nat) (t : List Nat)
    (row : List Nat), ∀ (k : Nat), rowOk ds c i t k row = true →
    ∀ m < row.length, row.getD m 0 < c.states.length ∧
      c.states.getD (row.getD m 0) [] = nextTupleGo (k + m) ds t := by
  intro ds c i t row
  induction row with
  | nil => intro k h m hm; cases hm
  | cons j rest ih =>
    intro k h m hm
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hin, heq, hrest⟩ := h
    cases m with
    | zero =>
      refine ⟨hin, ?_⟩
      have hb := beq_eq heq
      simp only [List.getD_cons_zero]
      simpa using hb
    | succ m =>
      have hm' : m < rest.length := by simp only [List.length_cons] at hm; omega
      obtain ⟨h1, h2⟩ := ih (k + 1) hrest m hm'
      have heq : k + (m + 1) = (k + 1) + m := by omega
      refine ⟨by rw [List.getD_cons_succ]; exact h1, ?_⟩
      rw [List.getD_cons_succ, heq]
      exact h2

/-! ### The induction on the word -/

theorem runTotal_nil (d : DFA) (s : Nat) (hs : s < d.numStates) : runTotal d s [] = s := by
  simp only [runTotal, dite_eq_left hs, DFA.runFrom]

theorem runTotal_cons (d : DFA) (s : Nat) (hs : s < d.numStates) (ch : Char) (cs : List Char) :
    runTotal d s (ch :: cs) = runTotal d ((d.step s hs ch).1) cs := by
  have h1 : (d.step s hs ch).1 < d.numStates := (d.step s hs ch).2
  simp only [runTotal, dite_eq_left hs, dite_eq_left h1]
  rfl

/-- One step of a component, read through the shared partition: the successor on the character
    `ch` is the successor on its class in `c.partition`. -/
theorem step_next_of_shared {d : DFA} {c : ProductCert}
    (hshared : d.partition.bounds = c.partition.bounds)
    (s : Nat) (hs : s < d.numStates) (ch : Char) :
    (d.step s hs ch).1 = d.next s (c.partition.classify ch) := by
  have hnc : d.partition.numClasses = c.partition.numClasses := by
    simp only [CharPartition.numClasses, hshared]
  have hcl : d.partition.classify ch = c.partition.classify ch := by
    simp only [CharPartition.classify, hshared]
  have hk : c.partition.classify ch < d.partition.numClasses := by
    rw [hnc]; exact CharPartition.classify_lt _ _
  calc (d.step s hs ch).1
      = (d.stepClass s hs (d.partition.classify ch) (CharPartition.classify_lt _ _)).1 := rfl
    _ = (d.stepClass s hs (c.partition.classify ch) hk).1 :=
        d.stepClass_eq hs hs (CharPartition.classify_lt _ _) hk rfl hcl
    _ = d.next s (c.partition.classify ch) := (DFA.next_eq_stepClass d s hs _ hk).symm

theorem runsOf_nil : ∀ (ds : List DFA) (t : List Nat),
    tupleOk ds t = true → runsOf ds t [] = t := by
  intro ds
  induction ds with
  | nil =>
    intro t ht
    cases t with
    | nil => rfl
    | cons s t => cases ht
  | cons d ds ih =>
    intro t ht
    cases t with
    | nil => cases ht
    | cons s t =>
      simp only [tupleOk, Bool.and_eq_true, decide_eq_true_eq] at ht
      simp only [runsOf]
      rw [runTotal_nil d s ht.1, ih t ht.2]

theorem runsOf_nextTuple : ∀ (c : ProductCert) (k : Nat) (ch : Char) (cs : List Char),
    k = c.partition.classify ch →
    ∀ (ds : List DFA), (∀ d ∈ ds, d.partition.bounds = c.partition.bounds) →
    ∀ (t : List Nat), tupleOk ds t = true →
      runsOf ds (nextTupleGo k ds t) cs = runsOf ds t (ch :: cs) := by
  intro c k ch cs hk ds
  induction ds with
  | nil => intro hshared t ht; rfl
  | cons d ds ih =>
    intro hshared t ht
    cases t with
    | nil => cases ht
    | cons s t =>
      simp only [tupleOk, Bool.and_eq_true, decide_eq_true_eq] at ht
      have hmem : d ∈ (d :: ds) := List.mem_cons_self ..
      have htail : ∀ x ∈ ds, x.partition.bounds = c.partition.bounds :=
        fun x hx => hshared x (List.mem_cons_of_mem d hx)
      have h1 : runTotal d (d.next s k) cs = runTotal d s (ch :: cs) := by
        rw [runTotal_cons d s ht.1 ch cs,
            step_next_of_shared (hshared d hmem) s ht.1 ch, ← hk]
      have h2 := ih htail t ht.2
      simp only [runsOf, nextTupleGo]
      rw [h1]
      exact congrArg _ h2

theorem runFrom_spec {ds : List DFA} {c : ProductCert} (h : ProductCert.check ds c = true) :
    ∀ (w : List Char) (i : Nat), i < c.states.length →
      ∃ i2 < c.states.length,
        runFrom c i w = i2 ∧
        c.states.getD i2 [] = runsOf ds (c.states.getD i []) w := by
  have hshared : ∀ d ∈ ds, d.partition.bounds = c.partition.bounds := fun d hd => check_shared h hd
  have htup : ∀ t ∈ c.states, tupleOk ds t = true := fun t ht => check_tuple h ht
  intro w
  induction w with
  | nil =>
    intro i hi
    refine ⟨i, hi, rfl, ?_⟩
    exact (runsOf_nil ds (c.states.getD i []) (htup _ (getD_mem _ i [] hi))).symm
  | cons ch cs ih =>
    intro i hi
    have hk : c.partition.classify ch < c.partition.numClasses := CharPartition.classify_lt _ _
    have hrow : stateOk ds c i (c.states.getD i []) (c.trans.getD i []) = true := check_trans h hi
    obtain ⟨hrowlen, hrowok⟩ := stateOk_spec hrow
    have hkc : c.partition.classify ch < (c.trans.getD i []).length := by rw [hrowlen]; exact hk
    obtain ⟨hj, hjsucc⟩ := rowOk_spec ds c i (c.states.getD i []) (c.trans.getD i []) 0 hrowok
      (c.partition.classify ch) hkc
    rw [Nat.zero_add] at hjsucc
    have hrun : runFrom c i (ch :: cs)
        = runFrom c ((c.trans.getD i []).getD (c.partition.classify ch) 0) cs := rfl
    obtain ⟨i2, hi2, hirun, histates⟩ :=
      ih ((c.trans.getD i []).getD (c.partition.classify ch) 0) hj
    refine ⟨i2, hi2, ?_, ?_⟩
    · rw [hrun, hirun]
    · rw [histates, hjsucc]
      exact runsOf_nextTuple c (c.partition.classify ch) ch cs rfl ds hshared
        (c.states.getD i []) (htup _ (getD_mem _ i [] hi))

/-- **The run of a checked certificate stays in its states.** Every entry of a row of `trans` is a
    state number (the check verifies it for every row and every class), a row shorter than the
    partition gives the state `0`, which exists because the states are nonempty, and the run
    follows the rows. -/
theorem runFrom_lt {ds : List DFA} {c : ProductCert} (h : ProductCert.check ds c = true) :
    ∀ (w : List Char) (i : Nat), i < c.states.length →
      runFrom c i w < c.states.length := by
  intro w
  induction w with
  | nil => intro i hi; exact hi
  | cons ch cs ih =>
    intro i hi
    have hrow : stateOk ds c i (c.states.getD i []) (c.trans.getD i []) = true := check_trans h hi
    obtain ⟨hrowlen, hrowok⟩ := stateOk_spec hrow
    have hk : c.partition.classify ch < (c.trans.getD i []).length := by
      rw [hrowlen]
      exact CharPartition.classify_lt _ _
    have hlt : (c.trans.getD i []).getD (c.partition.classify ch) 0 < c.states.length :=
      (rowOk_spec ds c i (c.states.getD i []) (c.trans.getD i []) 0 hrowok
        (c.partition.classify ch) hk).1
    have hrun : runFrom c i (ch :: cs)
        = runFrom c ((c.trans.getD i []).getD (c.partition.classify ch) 0) cs := rfl
    rw [hrun]
    exact ih _ hlt

/-! ### Soundness -/

theorem runsOf_map_start : ∀ (ds : List DFA) (w : List Char),
    runsOf ds (ds.map DFA.start) w = ds.map (fun d => (d.runFrom d.start d.start_lt w).1) := by
  intro ds
  induction ds with
  | nil => intro w; rfl
  | cons d ds ih =>
    intro w
    simp only [runsOf, List.map_cons]
    rw [ih w]
    congr 1
    simp only [runTotal, dite_eq_left d.start_lt]

/-- **Soundness of the certificate.** If the test `ProductCert.check ds c` gives `true`, then the
    run of the certificate on every word `w` from the state `0` ends at a product state whose
    tuple is the tuple of the runs of the components of `ds` over `w`, from their start states. -/
theorem check_sound {ds : List DFA} {c : ProductCert} (h : ProductCert.check ds c = true) :
    ∀ w : List Char, ∃ i < c.states.length,
      runFrom c 0 w = i ∧
      c.states.getD i [] = ds.map (fun d => (d.runFrom d.start d.start_lt w).1) := by
  intro w
  have h0 : 0 < c.states.length := check_nonempty h
  obtain ⟨i2, hi2, hr, hin⟩ := runFrom_spec h w 0 h0
  have hhead : c.states.getD 0 [] = ds.map DFA.start :=
    getD_zero_of_head? (check_head h)
  rw [hhead, runsOf_map_start] at hin
  exact ⟨i2, hi2, hr, hin⟩

/-! ### Corollaries: the combinations are functions of the product state -/

theorem acc_eq_getElem {d : DFA} {s : Nat} (hs : s < d.numStates) :
    d.acc s = d.accept[s]'(by rw [d.accept_size]; exact hs) := by
  have hsize : s < d.accept.size := by rw [d.accept_size]; exact hs
  simp only [DFA.acc, aget_eq, Array.getD, dite_eq_left hsize]
  rfl

/-- **The acceptance is read from the product state.** The acceptance of every component on `w`
    is the acceptance of its state in the product state where the run of the certificate on `w`
    ends. -/
theorem accepts_read {ds : List DFA} {c : ProductCert} (h : ProductCert.check ds c = true)
    (w : List Char) :
    ∃ i < c.states.length, runFrom c 0 w = i ∧
      ∀ (j : Nat) (hj : j < ds.length), ds[j].accepts w = ds[j].acc (stateAt c i j) := by
  obtain ⟨i2, hi2, hr, hin⟩ := check_sound h w
  refine ⟨i2, hi2, hr, fun j hj => ?_⟩
  have hkey : stateAt c i2 j = (ds[j].runFrom ds[j].start ds[j].start_lt w).1 := by
    simp only [stateAt]
    rw [hin, List.getD_eq_getElem?_getD, List.getElem?_map]
    have hq : ds[j]? = some (ds[j]'hj) := (List.getElem?_eq_some_getElem_iff hj).mpr trivial
    rw [hq, Option.map_some, Option.getD_some]
  rw [hkey, acc_eq_getElem ((ds[j].runFrom ds[j].start ds[j].start_lt w).2)]
  exact DFA.accepts_eq_of_runFrom (ds[j]) w ((ds[j].runFrom ds[j].start ds[j].start_lt w).2) rfl

/-- **Any Boolean combination of two components is a function of the product state.** -/
theorem combine_is_function (op : Bool → Bool → Bool) {d₁ d₂ : DFA} {c : ProductCert}
    (h : ProductCert.check [d₁, d₂] c = true) :
    ∃ f : Nat → Bool, ∀ w : List Char,
      op (d₁.accepts w) (d₂.accepts w) = f (runFrom c 0 w) := by
  refine ⟨fun i => op (d₁.acc (stateAt c i 0)) (d₂.acc (stateAt c i 1)), fun w => ?_⟩
  obtain ⟨i2, _, hr, hacc⟩ := accepts_read (ds := [d₁, d₂]) h w
  have h0 : d₁.accepts w = d₁.acc (stateAt c i2 0) := hacc 0 (by simp)
  have h1 : d₂.accepts w = d₂.acc (stateAt c i2 1) := hacc 1 (by simp)
  rw [h0, h1, hr]

/-- `inter` of two components is read from the product state. -/
theorem inter_read {d₁ d₂ : DFA} {c : ProductCert}
    (h : ProductCert.check [d₁, d₂] c = true) (w : List Char) :
    ∃ i < c.states.length, runFrom c 0 w = i ∧
      (d₁.inter d₂).accepts w = (d₁.acc (stateAt c i 0) && d₂.acc (stateAt c i 1)) := by
  obtain ⟨i2, hi2, hr, hacc⟩ := accepts_read (ds := [d₁, d₂]) h w
  refine ⟨i2, hi2, hr, ?_⟩
  have h0 : d₁.accepts w = d₁.acc (stateAt c i2 0) := hacc 0 (by simp)
  have h1 : d₂.accepts w = d₂.acc (stateAt c i2 1) := hacc 1 (by simp)
  rw [DFA.accepts_inter, h0, h1]

/-- `diff` of two components is read from the product state. -/
theorem diff_read {d₁ d₂ : DFA} {c : ProductCert}
    (h : ProductCert.check [d₁, d₂] c = true) (w : List Char) :
    ∃ i < c.states.length, runFrom c 0 w = i ∧
      (d₁.diff d₂).accepts w = (d₁.acc (stateAt c i 0) && !d₂.acc (stateAt c i 1)) := by
  obtain ⟨i2, hi2, hr, hacc⟩ := accepts_read (ds := [d₁, d₂]) h w
  refine ⟨i2, hi2, hr, ?_⟩
  have h0 : d₁.accepts w = d₁.acc (stateAt c i2 0) := hacc 0 (by simp)
  have h1 : d₂.accepts w = d₂.acc (stateAt c i2 1) := hacc 1 (by simp)
  rw [DFA.accepts_diff, h0, h1]

/-! ### Marking a run: closed tables and the certificate as a component

The membership analysis of the certificate (the path side of `DiffProve.NginxCert`) marks, by a
table of booleans, the product states a run must not end at when the word satisfies the path
constraints of a leaf. The marking the producer emits is the set of reachable states, and the
kernel only checks that it is *closed*: it marks state `0`, and every successor of a marked state
is marked (`closedOk`, a plain list check linear in the size of the table). Then no run of the
certificate ends outside it (`closedOk_spec`), whatever the word.

The certificate itself enters a joint product as a DFA component (`certDFA`): the states of the
certificate are the states of the component, the successors read the table of the certificate, and
the acceptance marks the state `i` — so the run of the component is the run of the certificate
(`certDFA_runFrom`), and the joint product of the certificate component with the path automata of
a leaf reads both at once. -/

private theorem getD_default_of_not_lt {α : Type} (l : List α) (i : Nat) (d : α)
    (h : ¬ i < l.length) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

/-- Whether the marking `closed` marks state `0` and is closed under successors: every row of a
    marked state is marked. A plain list check, linear in the size of the table. -/
def closedOk (c : ProductCert) (closed : List Bool) : Bool :=
  closed.getD 0 false &&
    (List.range c.states.length).all fun s =>
      (!closed.getD s false) || (c.trans.getD s []).all fun j => closed.getD j false

theorem closedOk_zero {c : ProductCert} {closed : List Bool}
    (h : closedOk c closed = true) : closed.getD 0 false = true := by
  simp only [closedOk, Bool.and_eq_true] at h
  exact h.1

/-- The table of successors of a checked certificate has one row per state. -/
private theorem trans_length {ds : List DFA} {c : ProductCert}
    (hcheck : ProductCert.check ds c = true) : c.trans.length = c.states.length :=
  (transOk_spec ds c c.states c.trans 0 ((check_parts hcheck).2.2.2.2)).1

/-- **A closed marking keeps every run of the certificate inside.** If `closed` marks state `0`
    and is closed under successors, then a run from a marked state is marked at every word: the
    successors of a marked state are marked, and a state outside the states of the certificate has
    the empty row (the table has one row per state, the check), whose successor is state `0`,
    marked. -/
theorem closedOk_spec {ds : List DFA} {c : ProductCert} {closed : List Bool}
    (hcheck : ProductCert.check ds c = true) (h : closedOk c closed = true) :
    ∀ (s : Nat), closed.getD s false = true →
      ∀ (w : List Char), closed.getD (runFrom c s w) false = true := by
  have hlen : c.trans.length = c.states.length := trans_length hcheck
  have h0 : closed.getD 0 false = true := closedOk_zero h
  simp only [closedOk, Bool.and_eq_true] at h
  obtain ⟨_, hrow⟩ := h
  have hstep : ∀ (s : Nat), s < c.states.length → closed.getD s false = true →
      (c.trans.getD s []).all (fun j => closed.getD j false) = true := by
    intro s hs hcs
    have hall := List.all_eq_true.1 hrow s (List.mem_range.2 hs)
    have hnot : (!closed.getD s false) = false := by rw [hcs]; rfl
    simp only [hnot, Bool.false_or] at hall
    exact hall
  intro s hs w
  induction w generalizing s with
  | nil =>
    have hnil : runFrom c s [] = s := rfl
    rw [hnil]
    exact hs
  | cons ch cs ih =>
    have hrun : runFrom c s (ch :: cs)
        = runFrom c ((c.trans.getD s []).getD (c.partition.classify ch) 0) cs := rfl
    rw [hrun]
    have ht : closed.getD ((c.trans.getD s []).getD (c.partition.classify ch) 0) false = true := by
      by_cases hsl : s < c.states.length
      · have hrow' := hstep s hsl hs
        by_cases hkl : c.partition.classify ch < (c.trans.getD s []).length
        · have hmem : (c.trans.getD s []).getD (c.partition.classify ch) 0
              ∈ (c.trans.getD s []) :=
            getD_mem _ _ _ hkl
          exact List.all_eq_true.1 hrow' _ hmem
        · have hdef : (c.trans.getD s []).getD (c.partition.classify ch) 0 = 0 :=
            getD_default_of_not_lt _ _ _ (by omega)
          rw [hdef]
          exact h0
      · have hnil : c.trans.getD s [] = [] := getD_default_of_not_lt _ _ _ (by omega)
        rw [hnil]
        exact h0
    exact ih _ ht

/-- **No run of the certificate ends outside a closed marking.** -/
theorem runFrom_in_closed {ds : List DFA} {c : ProductCert} {closed : List Bool}
    (hcheck : ProductCert.check ds c = true) (h : closedOk c closed = true) (w : List Char) :
    closed.getD (runFrom c 0 w) false = true :=
  closedOk_spec hcheck h 0 (closedOk_zero h) w

/-- The certificate as a DFA component of a joint product: the states of the certificate are the
    states of the component, the successors read the table of the certificate (an entry out of
    range — which the check of the certificate excludes — would go to state `0`), and the
    acceptance marks the state `i`. -/
def certDFA (c : ProductCert) (i : Nat) (hm : 0 < c.states.length) : DFA :=
  DFA.ofTable c.partition c.states.length hm (fun s => decide (s = i))
    (fun s k => (c.trans.getD s []).getD k 0)

/-- The transitions of the certificate component, as the table of the certificate. -/
private theorem certDFA_trans_arr (c : ProductCert) (i : Nat) (hm : 0 < c.states.length) :
    (certDFA c i hm).trans = Array.ofFn (fun (a : Fin c.states.length) =>
      Array.ofFn (fun (b : Fin c.partition.numClasses) =>
        if (c.trans.getD a.1 []).getD b.1 0 < c.states.length
        then (c.trans.getD a.1 []).getD b.1 0 else 0)) := rfl

/-- **An entry of the table of a checked certificate is a state number.** -/
private theorem certDFA_entry_lt {ds : List DFA} {c : ProductCert}
    (hcheck : ProductCert.check ds c = true) (s k : Nat)
    (hs : s < c.states.length) (hk : k < c.partition.numClasses) :
    (c.trans.getD s []).getD k 0 < c.states.length := by
  have hrow := check_trans hcheck hs
  obtain ⟨hrowlen, hrowok⟩ := stateOk_spec hrow
  exact (rowOk_spec ds c s (c.states.getD s []) (c.trans.getD s []) 0 hrowok k
    (by rw [hrowlen]; exact hk)).1

/-- **The successor of the certificate component is the successor of the certificate.** -/
theorem certDFA_next {ds : List DFA} {c : ProductCert} (hcheck : ProductCert.check ds c = true)
    (i : Nat) (s k : Nat) (hs : s < c.states.length) (hk : k < c.partition.numClasses) :
    (certDFA c i (ProductCert.check_nonempty hcheck)).next s k = (c.trans.getD s []).getD k 0 := by
  have hlt : (c.trans.getD s []).getD k 0 < c.states.length :=
    certDFA_entry_lt hcheck s k hs hk
  calc (certDFA c i (ProductCert.check_nonempty hcheck)).next s k
      = ((certDFA c i (ProductCert.check_nonempty hcheck)).stepClass s hs k hk).1 :=
        DFA.next_eq_stepClass _ s hs k hk
    _ = if (c.trans.getD s []).getD k 0 < c.states.length
          then (c.trans.getD s []).getD k 0 else 0 := by
        simp only [DFA.stepClass, certDFA_trans_arr, Array.getElem_ofFn]
    _ = (c.trans.getD s []).getD k 0 := ite_eq_left hlt

/-- **The run of the certificate component is the run of the certificate.** From a state of the
    certificate, the component follows the table of the certificate, character by character. -/
theorem certDFA_runFrom {ds : List DFA} {c : ProductCert} (hcheck : ProductCert.check ds c = true)
    (i : Nat) :
    ∀ (w : List Char) (s : Nat), s < c.states.length →
      ProductCert.runTotal (certDFA c i (ProductCert.check_nonempty hcheck)) s w =
        ProductCert.runFrom c s w := by
  intro w
  induction w with
  | nil =>
    intro s hs
    rw [ProductCert.runTotal_nil (certDFA c i (ProductCert.check_nonempty hcheck)) s hs]
    rfl
  | cons ch cs ih =>
    intro s hs
    have ht : (c.trans.getD s []).getD (c.partition.classify ch) 0 < c.states.length :=
      certDFA_entry_lt hcheck s _ hs (c.partition.classify_lt ch)
    have hproj : ((certDFA c i (ProductCert.check_nonempty hcheck)).step s hs ch).1
        = (c.trans.getD s []).getD (c.partition.classify ch) 0 := by
      calc ((certDFA c i (ProductCert.check_nonempty hcheck)).step s hs ch).1
          = ((certDFA c i (ProductCert.check_nonempty hcheck)).stepClass s hs
              (c.partition.classify ch) (c.partition.classify_lt ch)).1 := rfl
        _ = if (c.trans.getD s []).getD (c.partition.classify ch) 0 < c.states.length
              then (c.trans.getD s []).getD (c.partition.classify ch) 0 else 0 := by
            simp only [DFA.stepClass, certDFA_trans_arr, Array.getElem_ofFn]
        _ = (c.trans.getD s []).getD (c.partition.classify ch) 0 := ite_eq_left ht
    rw [ProductCert.runTotal_cons (certDFA c i (ProductCert.check_nonempty hcheck)) s hs ch cs,
        hproj]
    exact ih _ ht

/-- **The acceptance of the certificate component**: it accepts exactly the words whose run of the
    certificate ends at the marked state `i`. -/
theorem certDFA_accepts {ds : List DFA} {c : ProductCert} (hcheck : ProductCert.check ds c = true)
    (i : Nat) (w : List Char) :
    (certDFA c i (ProductCert.check_nonempty hcheck)).accepts w =
      decide (ProductCert.runFrom c 0 w = i) := by
  have hne : 0 < c.states.length := ProductCert.check_nonempty hcheck
  have hnum : (certDFA c i hne).numStates = c.states.length := rfl
  have hpos : 0 < (certDFA c i hne).numStates := by rw [hnum]; exact hne
  have hrun : ((certDFA c i hne).runFrom (certDFA c i hne).start (certDFA c i hne).start_lt w).1
      = ProductCert.runFrom c 0 w := by
    have h2 := certDFA_runFrom hcheck i w 0 hne
    have hrw : ProductCert.runTotal (certDFA c i hne) 0 w
        = ((certDFA c i hne).runFrom 0 hpos w).1 := by
      simp only [ProductCert.runTotal, dite_eq_left hpos]
    rw [hrw] at h2
    exact h2
  have hlt : ProductCert.runFrom c 0 w < (certDFA c i hne).numStates := by
    rw [hnum]
    exact ProductCert.runFrom_lt hcheck w 0 hne
  have hstep := DFA.accepts_eq_of_runFrom (certDFA c i hne) w hlt hrun
  rw [hstep]
  have haccArr : (certDFA c i hne).accept =
      Array.ofFn (fun (a : Fin (certDFA c i hne).numStates) => decide (a.1 = i)) := rfl
  simp only [haccArr, Array.getElem_ofFn]

end ProductCert

end DiffProve
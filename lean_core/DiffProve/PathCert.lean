/-
  DiffProve.PathCert
  ------------------
  The product layer of the certificate of the `kernel` engine on Nginx intents, after the design
  review of the first bricks (docs/diffprove-check.md).

  `ProductCert` needs components that share one character partition, so the producer retabulated
  the guards of the locations over a merged partition, and a bridge (`retab_accepts`) related
  each retabulated component to its guard, the guard itself being a combination of automata
  (`NginxSym.prefixWinDFA`, a `DFA.diff`) rebuilt in the kernel. Here:

    - **the components are the raw matchers of the locations** (`LocationBlock.comp`: the
      automaton of an exact path, of a prefix, or of a pattern), each on its own partition: the
      certificate gives a partition `partition` that refines every component's partition, and the
      successor of a component on the class `k` of the certificate is its successor on the class
      of the representative of `k` in its own partition (`CharPartition.classify_rep_of_subset`).
      No retabulation, no bridge, no combination;
    - **the selection is read from the acceptances**: `selectFromAccs` runs the selection of
      `Http.selectLocation` on the locations paired with the acceptance of their matcher, and
      `selectFromAccs_eq` states that it is `selectLocation` when each acceptance is the test of
      the location on the path (the oracle locations `regex i` read the environment, as
      `selectLocation` does; named locations are never selected by a path);
    - **one product for every configuration**: the locations of a server are a slice of the
      components from an offset (`readSlice`), so one product holds the locations of V1, of V2
      and any other path automaton, and `selectLocation_readAt` reads the winner of any server at
      the product state where the run of the path ends.

  Every check is a plain test on lists of numbers that the kernel evaluates (`decide +kernel`).
-/

import DiffProve.ProductCert
import DiffProve.Http

namespace DiffProve

open DiffProve.Http

/-- **A product certificate over automata with their own partitions.** `partition` refines the
    partition of every component (every boundary of a component is one of its boundaries);
    `states[i]` is the tuple of component states of the product state `i`, `states[0]` the tuple
    of the start states; `trans[i][k]` is the successor of `i` on the class `k` of `partition`. -/
structure PathCert where
  partition : CharPartition
  states : List (List Nat)
  trans : List (List Nat)

namespace PathCert

/-! ### The check -/

/-- The successor of the component `d` from the state `s` on the class `k` of the partition `m`:
    its successor on the class of the representative of `k` in its own partition. -/
def stepOn (m : CharPartition) (d : DFA) (s k : Nat) : Nat :=
  d.next s (d.partition.classify (m.rep k))

/-- The tuple of the successors of the components of `t` on the class `k` of `m`. -/
def nextTuple (m : CharPartition) (k : Nat) : List DFA → List Nat → List Nat
  | [], _ => []
  | d :: ds, s :: t => stepOn m d s k :: nextTuple m k ds t
  | _, _ => []

/-- The row of successors of the product state whose tuple is `t`, from the class `k` on: every
    entry is a state number whose tuple is the tuple of the successors on its class. -/
def rowOk (ds : List DFA) (c : PathCert) (t : List Nat) (k : Nat) : List Nat → Bool
  | [] => true
  | j :: rest =>
      decide (j < c.states.length) &&
      (c.states.getD j [] == nextTuple c.partition k ds t && rowOk ds c t (k + 1) rest)

/-- One full and correct row per product state. -/
def transOk (ds : List DFA) (c : PathCert) : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | t :: ts, row :: rows =>
      (row.length == c.partition.numClasses && rowOk ds c t 0 row) && transOk ds c ts rows
  | _, _ => false

/-- Whether every boundary of the component's partition is a boundary of `m`. -/
def refines (m : CharPartition) (d : DFA) : Bool :=
  d.partition.bounds.all fun b => decide (b ∈ m.bounds)

/-- **The check of a certificate** for the components `ds`: the states are nonempty, the partition
    of the certificate refines every component's, every tuple has a state of each component, the
    first tuple is the tuple of the start states, and the table of successors is correct. -/
def check (ds : List DFA) (c : PathCert) : Bool :=
  (!c.states.isEmpty) &&
    (ds.all (refines c.partition) &&
      (c.states.all (ProductCert.tupleOk ds) &&
        ((c.states.head? == some (ds.map DFA.start)) && transOk ds c c.states c.trans)))

/-- The run of the certificate from the product state `i`. -/
def runFrom (c : PathCert) (i : Nat) : List Char → Nat
  | [] => i
  | ch :: cs => runFrom c ((c.trans.getD i []).getD (c.partition.classify ch) 0) cs

/-- The state of the component `j` in the product state `i`. -/
def stateAt (c : PathCert) (i j : Nat) : Nat := (c.states.getD i []).getD j 0

/-- The acceptance of the component `j` at the product state `i` (`false` past the components). -/
def accAt (ds : List DFA) (c : PathCert) (i j : Nat) : Bool :=
  match ds[j]? with
  | some d => d.acc (c.stateAt i j)
  | none => false

/-! ### What the check gives -/

private theorem beq_eq {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a == b) = true) : a = b :=
  beq_iff_eq.1 h

private theorem getD_mem (l : List α) : ∀ (i : Nat) (d : α), i < l.length → l.getD i d ∈ l := by
  induction l with
  | nil => intro i d h; cases h
  | cons a l ih =>
    intro i d h
    cases i with
    | zero => simp only [List.getD_cons_zero]; exact List.mem_cons_self ..
    | succ i =>
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem _ (ih i d (by simp only [List.length_cons] at h; omega))

private theorem check_parts {ds : List DFA} {c : PathCert} (h : check ds c = true) :
    (!c.states.isEmpty) = true ∧ ds.all (refines c.partition) = true ∧
      c.states.all (ProductCert.tupleOk ds) = true ∧
      (c.states.head? == some (ds.map DFA.start)) = true ∧ transOk ds c c.states c.trans = true := by
  simp only [check, Bool.and_eq_true] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem check_nonempty {ds : List DFA} {c : PathCert} (h : check ds c = true) :
    0 < c.states.length := by
  have h1 := (check_parts h).1
  cases hs : c.states with
  | nil => rw [hs] at h1; cases h1
  | cons x t => simp

theorem check_refines {ds : List DFA} {c : PathCert} (h : check ds c = true) {d : DFA}
    (hd : d ∈ ds) : ∀ b ∈ d.partition.bounds, b ∈ c.partition.bounds := by
  intro b hb
  have h1 : refines c.partition d = true := List.all_eq_true.1 (check_parts h).2.1 d hd
  exact of_decide_eq_true (List.all_eq_true.1 h1 b hb)

theorem check_tuple {ds : List DFA} {c : PathCert} (h : check ds c = true) {t : List Nat}
    (ht : t ∈ c.states) : ProductCert.tupleOk ds t = true :=
  List.all_eq_true.1 (check_parts h).2.2.1 t ht

theorem check_head {ds : List DFA} {c : PathCert} (h : check ds c = true) :
    c.states.getD 0 [] = ds.map DFA.start := by
  have h1 := beq_eq (check_parts h).2.2.2.1
  cases hs : c.states with
  | nil => rw [hs] at h1; cases h1
  | cons x t =>
    rw [hs] at h1
    simp only [List.head?_cons, Option.some.injEq] at h1
    simp [h1]

theorem transOk_spec (ds : List DFA) (c : PathCert) : ∀ (st tr : List (List Nat)),
    transOk ds c st tr = true → ∀ j < st.length,
      (tr.getD j []).length = c.partition.numClasses ∧ rowOk ds c (st.getD j []) 0 (tr.getD j []) = true := by
  intro st
  induction st with
  | nil => intro tr _ j hj; cases hj
  | cons t ts ih =>
    intro tr h j hj
    cases tr with
    | nil => cases h
    | cons row rows =>
      simp only [transOk, Bool.and_eq_true] at h
      obtain ⟨⟨hlen, hrow⟩, hrest⟩ := h
      cases j with
      | zero => exact ⟨by simpa using beq_eq hlen, by simpa using hrow⟩
      | succ j =>
        simp only [List.getD_cons_succ]
        exact ih rows hrest j (by simp only [List.length_cons] at hj; omega)

theorem rowOk_spec (ds : List DFA) (c : PathCert) (t : List Nat) : ∀ (row : List Nat) (k : Nat),
    rowOk ds c t k row = true → ∀ m < row.length,
      row.getD m 0 < c.states.length ∧ c.states.getD (row.getD m 0) [] = nextTuple c.partition (k + m) ds t := by
  intro row
  induction row with
  | nil => intro k _ m hm; cases hm
  | cons j rest ih =>
    intro k h m hm
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hin, heq, hrest⟩ := h
    cases m with
    | zero => exact ⟨by simpa using hin, by simpa using beq_eq heq⟩
    | succ m =>
      obtain ⟨h1, h2⟩ := ih (k + 1) hrest m (by simp only [List.length_cons] at hm; omega)
      refine ⟨by simpa using h1, ?_⟩
      rw [List.getD_cons_succ, h2]
      congr 1
      omega

/-! ### The induction on the word -/

/-- One step of a component on a character, read through the refining partition. -/
theorem step_stepOn {d : DFA} {m : CharPartition} (hsub : ∀ b ∈ d.partition.bounds, b ∈ m.bounds)
    (s : Nat) (hs : s < d.numStates) (ch : Char) :
    (d.step s hs ch).1 = stepOn m d s (m.classify ch) := by
  have hcl : d.partition.classify (m.rep (m.classify ch)) = d.partition.classify ch :=
    CharPartition.classify_rep_of_subset d.partition m hsub ch
  unfold stepOn
  rw [hcl, DFA.next_eq_stepClass d s hs _ (CharPartition.classify_lt _ _)]
  rfl

theorem runsOf_nextTuple (m : CharPartition) (ch : Char) (cs : List Char) : ∀ (ds : List DFA),
    (∀ d ∈ ds, ∀ b ∈ d.partition.bounds, b ∈ m.bounds) →
    ∀ (t : List Nat), ProductCert.tupleOk ds t = true →
      ProductCert.runsOf ds (nextTuple m (m.classify ch) ds t) cs = ProductCert.runsOf ds t (ch :: cs) := by
  intro ds
  induction ds with
  | nil => intro _ t _; rfl
  | cons d ds ih =>
    intro hsub t ht
    cases t with
    | nil => cases ht
    | cons s t =>
      simp only [ProductCert.tupleOk, Bool.and_eq_true, decide_eq_true_eq] at ht
      simp only [nextTuple, ProductCert.runsOf]
      rw [ProductCert.runTotal_cons d s ht.1 ch cs,
        step_stepOn (hsub d (List.mem_cons_self ..)) s ht.1 ch,
        ih (fun x hx => hsub x (List.mem_cons_of_mem d hx)) t ht.2]

theorem runFrom_spec {ds : List DFA} {c : PathCert} (h : check ds c = true) :
    ∀ (w : List Char) (i : Nat), i < c.states.length →
      runFrom c i w < c.states.length ∧
        c.states.getD (runFrom c i w) [] = ProductCert.runsOf ds (c.states.getD i []) w := by
  have hsub : ∀ d ∈ ds, ∀ b ∈ d.partition.bounds, b ∈ c.partition.bounds :=
    fun d hd => check_refines h hd
  have htup : ∀ t ∈ c.states, ProductCert.tupleOk ds t = true := fun t ht => check_tuple h ht
  have htr := transOk_spec ds c c.states c.trans (check_parts h).2.2.2.2
  intro w
  induction w with
  | nil =>
    intro i hi
    exact ⟨hi, (ProductCert.runsOf_nil ds _ (htup _ (getD_mem _ i [] hi))).symm⟩
  | cons ch cs ih =>
    intro i hi
    obtain ⟨hlen, hrow⟩ := htr i hi
    have hk : c.partition.classify ch < (c.trans.getD i []).length := by
      rw [hlen]; exact CharPartition.classify_lt _ _
    obtain ⟨hj, hjs⟩ := rowOk_spec ds c _ _ 0 hrow _ hk
    rw [Nat.zero_add] at hjs
    obtain ⟨h1, h2⟩ := ih _ hj
    refine ⟨h1, ?_⟩
    show c.states.getD (runFrom c ((c.trans.getD i []).getD (c.partition.classify ch) 0) cs) [] = _
    rw [h2, hjs]
    exact runsOf_nextTuple c.partition ch cs ds hsub _ (htup _ (getD_mem _ i [] hi))

/-- **Soundness.** The run of a checked certificate on `w` from the state `0` stays in its states
    and ends at the tuple of the runs of the components over `w` from their start states. -/
theorem check_sound {ds : List DFA} {c : PathCert} (h : check ds c = true) (w : List Char) :
    runFrom c 0 w < c.states.length ∧
      c.states.getD (runFrom c 0 w) [] = ds.map (fun d => (d.runFrom d.start d.start_lt w).1) := by
  obtain ⟨h1, h2⟩ := runFrom_spec h w 0 (check_nonempty h)
  rw [check_head h, ProductCert.runsOf_map_start] at h2
  exact ⟨h1, h2⟩

theorem runFrom_lt {ds : List DFA} {c : PathCert} (h : check ds c = true) (w : List Char) :
    runFrom c 0 w < c.states.length := (check_sound h w).1

/-- **The acceptances are read from the product state.** -/
theorem accAt_read {ds : List DFA} {c : PathCert} (h : check ds c = true) (w : List Char)
    (j : Nat) (d : DFA) (hj : ds[j]? = some d) :
    accAt ds c (runFrom c 0 w) j = d.accepts w := by
  have hlt : j < ds.length := (List.getElem?_eq_some_iff.1 hj).1
  have hd : ds[j] = d := (List.getElem?_eq_some_iff.1 hj).2
  have hkey : c.stateAt (runFrom c 0 w) j = (d.runFrom d.start d.start_lt w).1 := by
    simp only [stateAt]
    rw [(check_sound h w).2, List.getD_eq_getElem?_getD, List.getElem?_map, hj, Option.map_some,
      Option.getD_some]
  simp only [accAt, hj]
  rw [hkey, ProductCert.acc_eq_getElem ((d.runFrom d.start d.start_lt w).2)]
  exact (DFA.accepts_eq_of_runFrom d w ((d.runFrom d.start d.start_lt w).2) rfl).symm

end PathCert

/-! ### The raw matcher of a location -/

namespace PathCert

/-- The automaton of the path test of a location: its exact path, its prefix, or its pattern.
    The oracle locations `regex i` and the named locations have no automaton (`exactPath ""`
    stands in; `selectFromAccs` never reads it), nor a pattern that `DFA.ofRegex` does not compile
    (`compOk` is then `false`). -/
def comp (l : LocationBlock) : DFA :=
  match l.kind with
  | .exact => DFA.exactPath l.pathPrefix
  | .plain | .noRegex => DFA.prefixPath l.pathPrefix
  | .pattern r nocase => (DFA.ofRegex nocase r).getD (DFA.exactPath "")
  | .regex _ | .named => DFA.exactPath ""

/-- Whether the matcher of the location decides its path test: `false` only for a pattern that
    does not compile. -/
def compOk (l : LocationBlock) : Bool :=
  match l.kind with
  | .pattern r nocase => (DFA.ofRegex nocase r).isSome
  | _ => true

/-- Whether the location's path test is read from an automaton (not an oracle, not a name). -/
def readsPath (l : LocationBlock) : Bool :=
  match l.kind with
  | .regex _ | .named => false
  | _ => true

theorem exactPath_accepts_eq (s : String) (path : String) :
    (DFA.exactPath s).accepts path.toList = (path == s) := by
  cases h : (DFA.exactPath s).accepts path.toList with
  | true =>
    have := (DFA.accepts_exactPath s path.toList).1 h
    exact (beq_iff_eq.2 (String.toList_inj.1 this)).symm
  | false =>
    symm
    cases hb : (path == s) with
    | false => rfl
    | true =>
      have : path = s := beq_iff_eq.1 hb
      have h2 := (DFA.accepts_exactPath s path.toList).2 (by rw [this])
      rw [h] at h2; cases h2

theorem prefixPath_accepts_eq (pref path : String) :
    (DFA.prefixPath pref).accepts path.toList = strStartsWith path pref := by
  have hiff := DFA.accepts_prefixPath pref path.toList
  have hs : strStartsWith path pref = List.isPrefixOf pref.toList path.toList := rfl
  rw [hs]
  cases h1 : (DFA.prefixPath pref).accepts path.toList <;>
    cases h2 : List.isPrefixOf pref.toList path.toList <;> simp_all

/-- **The matcher decides the path test** of every location that reads the path. -/
theorem comp_accepts {l : LocationBlock} (hok : compOk l = true) (hreads : readsPath l = true)
    (path : String) (rx : Nat → Bool) :
    (comp l).accepts path.toList = l.matchesPath path rx := by
  unfold comp LocationBlock.matchesPath
  unfold compOk at hok
  unfold readsPath at hreads
  split
  · next h => simp only [h] at hok hreads ⊢; exact exactPath_accepts_eq _ _
  · next h => simp only [h] at hok hreads ⊢; exact prefixPath_accepts_eq _ _
  · next h => simp only [h] at hok hreads ⊢; exact prefixPath_accepts_eq _ _
  · next r nocase h =>
    simp only [h] at hok hreads ⊢
    cases hd : DFA.ofRegex nocase r with
    | none => rw [hd] at hok; cases hok
    | some d =>
      simp only [Option.getD_some]
      exact DFA.ofRegex_sound nocase r 4096 d hd path
  · next i h => simp only [h] at hreads; cases hreads
  · next h => simp only [h] at hreads; cases hreads

/-! ### The selection, read from the acceptances -/

/-- The exact test of a location whose path test gives `a`. -/
def accExact (l : LocationBlock) (a : Bool) : Bool :=
  match l.kind with
  | .exact => a
  | _ => false

def accPrefix (l : LocationBlock) (a : Bool) : Bool :=
  match l.kind with
  | .plain | .noRegex => a
  | _ => false

def accRegex (l : LocationBlock) (rx : Nat → Bool) (a : Bool) : Bool :=
  match l.kind with
  | .regex i => rx i
  | .pattern _ _ => a
  | _ => false

/-- `Http.longestPrefix` over the locations paired with their acceptances. -/
def longestPrefixAcc : List (LocationBlock × Bool) → Option LocationBlock → Option LocationBlock
  | [], best => best
  | (loc, a) :: rest, best =>
    if accPrefix loc a then
      match best with
      | none => longestPrefixAcc rest (some loc)
      | some b =>
        if loc.pathPrefix.length > b.pathPrefix.length then longestPrefixAcc rest (some loc)
        else longestPrefixAcc rest (some b)
    else longestPrefixAcc rest best

/-- `Http.selectLocation` over the locations paired with the acceptances of their path tests. -/
def selectFromAccs (ls : List (LocationBlock × Bool)) (rx : Nat → Bool) : Option LocationBlock :=
  match (ls.find? fun x => accExact x.1 x.2).map Prod.fst with
  | some loc => some loc
  | none =>
    match longestPrefixAcc ls none with
    | some b => if b.kind = .noRegex then some b else
        match (ls.find? fun x => accRegex x.1 rx x.2).map Prod.fst with
        | some loc => some loc
        | none => some b
    | none => (ls.find? fun x => accRegex x.1 rx x.2).map Prod.fst

/-- The pairs agree with the path: every location that reads the path is paired with its test. -/
def Fits (path : String) (rx : Nat → Bool) (ls : List (LocationBlock × Bool)) : Prop :=
  ∀ x ∈ ls, readsPath x.1 = true → x.2 = x.1.matchesPath path rx

theorem accExact_eq {path : String} {rx : Nat → Bool} {l : LocationBlock} {a : Bool}
    (h : readsPath l = true → a = l.matchesPath path rx) : accExact l a = l.matchesExact path := by
  cases hk : l.kind <;>
    simp_all [accExact, LocationBlock.matchesExact, readsPath, LocationBlock.matchesPath]

theorem accPrefix_eq {path : String} {rx : Nat → Bool} {l : LocationBlock} {a : Bool}
    (h : readsPath l = true → a = l.matchesPath path rx) : accPrefix l a = l.matchesPrefix path := by
  cases hk : l.kind <;>
    simp_all [accPrefix, LocationBlock.matchesPrefix, readsPath, LocationBlock.matchesPath]

theorem accRegex_eq {path : String} {rx : Nat → Bool} {l : LocationBlock} {a : Bool}
    (h : readsPath l = true → a = l.matchesPath path rx) : accRegex l rx a = l.matchesRegex path rx := by
  cases hk : l.kind <;>
    simp_all [accRegex, LocationBlock.matchesRegex, readsPath, LocationBlock.matchesPath]

theorem find_map_fst (p : LocationBlock → Bool) (q : LocationBlock × Bool → Bool) :
    ∀ (ls : List (LocationBlock × Bool)), (∀ x ∈ ls, q x = p x.1) →
      (ls.find? q).map Prod.fst = (ls.map Prod.fst).find? p := by
  intro ls
  induction ls with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro h
    have hx := h x (List.mem_cons_self ..)
    simp only [List.find?_cons, List.map_cons]
    rw [hx]
    cases p x.1 with
    | true => rfl
    | false => exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem longestPrefixAcc_eq (path : String) (rx : Nat → Bool) : ∀ (ls : List (LocationBlock × Bool))
    (best : Option LocationBlock), Fits path rx ls →
      longestPrefixAcc ls best = longestPrefix path (ls.map Prod.fst) best := by
  intro ls
  induction ls with
  | nil => intro best _; rfl
  | cons x rest ih =>
    intro best h
    obtain ⟨loc, a⟩ := x
    have hx : accPrefix loc a = loc.matchesPrefix path :=
      accPrefix_eq (h (loc, a) (List.mem_cons_self ..))
    have hr : Fits path rx rest := fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases hpre : loc.matchesPrefix path with
    | false =>
      simp only [longestPrefixAcc, List.map_cons, longestPrefix, hx, hpre, Bool.false_eq_true,
        ite_false]
      exact ih _ hr
    | true =>
      cases best with
      | none =>
        simp only [longestPrefixAcc, List.map_cons, longestPrefix, hx, hpre, ite_true]
        exact ih _ hr
      | some b =>
        simp only [longestPrefixAcc, List.map_cons, longestPrefix, hx, hpre, ite_true]
        by_cases hl : loc.pathPrefix.length > b.pathPrefix.length
        · simp only [hl, ↓reduceIte]; exact ih _ hr
        · simp only [hl, ↓reduceIte]; exact ih _ hr

/-- **The selection is read from the acceptances.** When every location that reads the path is
    paired with its test on the path, `selectFromAccs` is `Http.selectLocation`. -/
theorem selectFromAccs_eq {path : String} {rx : Nat → Bool} {ls : List (LocationBlock × Bool)}
    (h : Fits path rx ls) : selectFromAccs ls rx = selectLocation (ls.map Prod.fst) path rx := by
  have hex := find_map_fst (·.matchesExact path) (fun x => accExact x.1 x.2) ls
    (fun x hx => accExact_eq (h x hx))
  have hrx := find_map_fst (·.matchesRegex path rx) (fun x => accRegex x.1 rx x.2) ls
    (fun x hx => accRegex_eq (h x hx))
  have hlp := longestPrefixAcc_eq path rx ls none h
  unfold selectFromAccs selectLocation selectRegex
  rw [hex, hrx, hlp]
  rfl

/-! ### One product for every configuration: a server is a slice of the components -/

/-- The locations paired with the acceptances of the components `j`, `j + 1`, … at the product
    state `i`. -/
def readSlice (ds : List DFA) (c : PathCert) (i : Nat) : Nat → List LocationBlock → List (LocationBlock × Bool)
  | _, [] => []
  | j, l :: ls => (l, accAt ds c i j) :: readSlice ds c i (j + 1) ls

theorem readSlice_fst (ds : List DFA) (c : PathCert) (i : Nat) : ∀ (locs : List LocationBlock) (j : Nat),
    (readSlice ds c i j locs).map Prod.fst = locs := by
  intro locs
  induction locs with
  | nil => intro _; rfl
  | cons l ls ih => intro j; simp only [readSlice, List.map_cons, ih]

/-- The components from the offset `off` are the matchers of the locations. -/
def SliceAt (ds : List DFA) (off : Nat) (locs : List LocationBlock) : Prop :=
  ∀ (j : Nat) (hj : j < locs.length), ds[off + j]? = some (comp locs[j])

theorem readSlice_fits {ds : List DFA} {c : PathCert} (hcheck : check ds c = true) (path : String)
    (rx : Nat → Bool) : ∀ (locs : List LocationBlock) (off : Nat), SliceAt ds off locs →
      locs.all compOk = true → Fits path rx (readSlice ds c (runFrom c 0 path.toList) off locs) := by
  intro locs
  induction locs with
  | nil => intro _ _ _ x hx; cases hx
  | cons l ls ih =>
    intro off hslice hok x hx hreads
    simp only [List.all_cons, Bool.and_eq_true] at hok
    simp only [readSlice, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have h0 : ds[off + 0]? = some (comp l) := hslice 0 (by simp)
      rw [Nat.add_zero] at h0
      show accAt ds c (runFrom c 0 path.toList) off = l.matchesPath path rx
      rw [accAt_read hcheck path.toList off (comp l) h0]
      exact comp_accepts hok.1 hreads path rx
    · have hs : SliceAt ds (off + 1) ls := by
        intro j hj
        have := hslice (j + 1) (by simp only [List.length_cons]; omega)
        rw [show off + 1 + j = off + (j + 1) by omega]
        simpa using this
      exact ih (off + 1) hs hok.2 x hx hreads

/-- **The winner of a server, read at an offset of one product.** For a checked certificate over
    components `ds` whose slice from `off` is the matchers of the locations `locs` (whose patterns
    all compile), the winner of `Http.selectLocation` on every path is the selection read from the
    acceptances at the product state where the run of the path ends. -/
theorem selectLocation_readAt {ds : List DFA} {c : PathCert} (hcheck : check ds c = true)
    {off : Nat} {locs : List LocationBlock} (hslice : SliceAt ds off locs)
    (hok : locs.all compOk = true) (path : String) (rx : Nat → Bool) :
    selectLocation locs path rx = selectFromAccs (readSlice ds c (runFrom c 0 path.toList) off locs) rx := by
  rw [selectFromAccs_eq (readSlice_fits hcheck path rx locs off hslice hok), readSlice_fst]

/-! ### The layout of the components: the servers one after the other, then other automata -/

/-- The components of a list of servers (V1's then V2's, for an intent), followed by `extra`. -/
def layout (servers : List (List LocationBlock)) (extra : List DFA) : List DFA :=
  servers.flatten.map comp ++ extra

/-- The offset of the server `s` in the layout: the number of locations of the servers before it. -/
def offsetOf (servers : List (List LocationBlock)) (s : Nat) : Nat :=
  ((servers.take s).map List.length).sum

theorem flatten_getElem? : ∀ (servers : List (List LocationBlock)) (s : Nat) (locs : List LocationBlock),
    servers[s]? = some locs → ∀ j < locs.length,
      servers.flatten[offsetOf servers s + j]? = locs[j]? := by
  intro servers
  induction servers with
  | nil => intro s locs h; cases h
  | cons first rest ih =>
    intro s locs h j hj
    cases s with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [offsetOf, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons]
      rw [List.getElem?_append_left hj]
    | succ s =>
      simp only [List.getElem?_cons_succ] at h
      have hoff : offsetOf (first :: rest) (s + 1) = first.length + offsetOf rest s := by
        simp [offsetOf]
      rw [hoff, List.flatten_cons, Nat.add_assoc,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact ih s locs h j hj

/-- **Every server is a slice of the layout**, at its offset. -/
theorem sliceAt_layout (servers : List (List LocationBlock)) (extra : List DFA) {s : Nat}
    {locs : List LocationBlock} (h : servers[s]? = some locs) :
    SliceAt (layout servers extra) (offsetOf servers s) locs := by
  intro j hj
  have hf := flatten_getElem? servers s locs h j hj
  have hsome : servers.flatten[offsetOf servers s + j]? = some locs[j] := by
    rw [hf, List.getElem?_eq_getElem hj]
  have hlt : offsetOf servers s + j < servers.flatten.length := (List.getElem?_eq_some_iff.1 hsome).1
  unfold layout
  rw [List.getElem?_append_left (by rw [List.length_map]; exact hlt), List.getElem?_map, hf,
    List.getElem?_eq_getElem hj]
  rfl

/-- **The winner of every server of a layout** (V1's and V2's servers in one product): for a
    checked certificate over the layout whose patterns all compile, the winner of
    `Http.selectLocation` in the server `s`, on every path, is read at the offset of the server
    from the product state where the run of the path ends. -/
theorem selectLocation_layout {servers : List (List LocationBlock)} {extra : List DFA} {c : PathCert}
    (hcheck : check (layout servers extra) c = true) (hok : servers.all (·.all compOk) = true)
    {s : Nat} (hs : s < servers.length) (path : String) (rx : Nat → Bool) :
    selectLocation (servers.getD s []) path rx =
      selectFromAccs (readSlice (layout servers extra) c (runFrom c 0 path.toList) (offsetOf servers s)
        (servers.getD s [])) rx := by
  have hge : servers[s] = servers.getD s [] := List.getElem_eq_getD (l := servers) (i := s) (h := hs) (fallback := [])
  have h : servers[s]? = some (servers.getD s []) := by
    rw [List.getElem?_eq_getElem hs, hge]
  have hloc : (servers.getD s []).all compOk = true := by
    rw [← hge]
    exact List.all_eq_true.1 hok _ (List.getElem_mem hs)
  exact selectLocation_readAt hcheck (sliceAt_layout servers extra h) hloc path rx

end PathCert

end DiffProve

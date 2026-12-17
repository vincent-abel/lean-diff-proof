/-
  DiffProve.PySym
  ---------------
  Symbolic execution of the Python embedding of `Python.lean` to decision trees over linear integer
  constraints.

  Variables. An assignment (`Asg`) gives integers to integer variables and strings to string
  variables, both indexed by natural numbers. The parameter of index `i` of an endpoint is the
  integer variable `i` (an `int`, or a `bool`, true when the variable is at least 1) or the string
  variable `i` (a `str`). Each `x // k` and `x % k` gets a fresh integer variable `q`, with the
  definition `q = Int.fdiv x k` (`Def`); `x % k` is then `x - k * q`.

  Symbolic values (`SVal`) are linear combinations (`Lean.Omega.LinearCombo`), booleans, and
  strings that are literals or variables. A `Tree` asks questions (`Atom`): is a linear combination
  non-negative, is a string variable equal to a literal.

  Size of the trees. The execution carries the context of each node, the literals of the path that
  leads to it (`Lit`). A question that is constant, or that one literal of the context decides
  (`decideAtom`: the same linear combination up to a constant, its negation, the same string), is
  not asked again: `Tree.bindM` follows the branch that the context decides, and the result of each
  operation is pruned (`Tree.prune`). A second `x // k` of the same term reuses the variable of the
  first one (`fresh`), so that both versions of a program, executed in the same query, give the
  same questions where their code is the same. Division of a constant gives a constant.

  Main theorems:
    - `symExpr_sound`, `symStmt_sound`, `symSems_ok`: when the symbolic execution succeeds, for
      every assignment that respects the definitions it made and satisfies its context, the tree
      evaluates to the value of the concrete semantics (the context is empty at the root);
    - `extend_respects`, `decode_extend`: every typed input of an endpoint is the decoding of an
      assignment that respects the definitions, when they are well formed (`wfDefs`, evaluated).

  Refused (`throw`), so never a verdict: a product of two non-constant operands, an ordering of
  strings, an equality of two different string variables, a zero divisor, an operation on values of
  the wrong types, an unknown variable or function.
-/

import DiffProve.Python

namespace DiffProve.PySym

open DiffProve.Python
open Lean.Omega (LinearCombo IntList)

/-! ## 1. Assignments, symbolic values, trees -/

structure Asg where
  ints : IntList := []
  strs : List String := []
  deriving Repr, Inhabited

def Asg.int (σ : Asg) (i : Nat) : Int := σ.ints.get i
def Asg.str (σ : Asg) (i : Nat) : String := σ.strs.getD i ""

inductive SStr where
  | lit (s : String)
  | var (i : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive SVal where
  | int (t : LinearCombo)
  | bool (b : Bool)
  | str (s : SStr)
  deriving DecidableEq, Repr, Inhabited

def SStr.den (σ : Asg) : SStr → String
  | .lit s => s
  | .var i => σ.str i

def SVal.den (σ : Asg) : SVal → Val
  | .int t => .int (t.eval σ.ints)
  | .bool b => .bool b
  | .str s => .str (s.den σ)

inductive Atom where
  /-- The linear combination is non-negative. -/
  | nonneg (t : LinearCombo)
  /-- The string variable is equal to the literal. -/
  | streq (i : Nat) (s : String)
  deriving DecidableEq, Repr, Inhabited

def Atom.holds (σ : Asg) : Atom → Bool
  | .nonneg t => decide (0 ≤ t.eval σ.ints)
  | .streq i s => σ.str i == s

inductive Tree (α : Type) where
  | leaf (a : α)
  | node (a : Atom) (yes no : Tree α)
  deriving Repr, Inhabited

namespace Tree

def eval (σ : Asg) : Tree α → α
  | .leaf a => a
  | .node a yes no => if a.holds σ then yes.eval σ else no.eval σ

def bind : Tree α → (α → Tree β) → Tree β
  | .leaf a, g => g a
  | .node a yes no, g => .node a (yes.bind g) (no.bind g)

@[simp] theorem eval_leaf (σ : Asg) (a : α) : (Tree.leaf a).eval σ = a := rfl

theorem eval_bind (σ : Asg) (t : Tree α) (g : α → Tree β) : (t.bind g).eval σ = (g (t.eval σ)).eval σ := by
  induction t with
  | leaf a => rfl
  | node a yes no ihy ihn => simp only [bind, eval]; split <;> assumption

end Tree

/-- The constant `c`. -/
def lc (c : Int) : LinearCombo := { const := c }

@[simp] theorem lc_eval (c : Int) (v : IntList) : (lc c).eval v = c := by
  simp [lc, LinearCombo.eval, IntList.dot]

def isConst (t : LinearCombo) : Bool := t.coeffs.all (· == 0)

theorem eval_of_isConst {t : LinearCombo} (h : isConst t = true) (v : IntList) : t.eval v = t.const := by
  have hz : ∀ x, x ∈ t.coeffs → x = 0 := fun x hx => by
    have := List.all_eq_true.1 h x hx
    simpa using this
  simp [LinearCombo.eval, IntList.dot_of_left_zero hz]

/-! ### Contexts: the literals of the path that leads to a node -/

/-- A literal of a path: an atom and its truth. -/
abbrev Lit := Atom × Bool

/-- Every literal of the context holds. -/
def Holds (σ : Asg) (ctx : List Lit) : Prop := ∀ l ∈ ctx, l.1.holds σ = l.2

theorem holds_nil (σ : Asg) : Holds σ [] := fun _ h => nomatch h

theorem Holds.cons {σ : Asg} {ctx : List Lit} {a : Atom} {b : Bool} (h : a.holds σ = b) (hc : Holds σ ctx) :
    Holds σ ((a, b) :: ctx) := by
  intro l hl
  rcases List.mem_cons.1 hl with rfl | hl
  · exact h
  · exact hc l hl

/-- The linear constraint (`0 ≤ c`) of a literal on a linear combination. -/
def litConstraint : Lit → Option LinearCombo
  | (.nonneg t, true) => some t
  | (.nonneg t, false) => some (-t + lc (-1))
  | _ => none

theorem litConstraint_holds {σ : Asg} {l : Lit} {c : LinearCombo} (hl : l.1.holds σ = l.2)
    (hc : litConstraint l = some c) : 0 ≤ c.eval σ.ints := by
  obtain ⟨a, b⟩ := l
  cases a <;> cases b <;> simp [litConstraint] at hc <;> subst hc <;> simp [Atom.holds] at hl ⊢ <;> omega

/-- What the literal `l` tells about `0 ≤ t`: true when `t - c` is a non-negative constant, false
    when `t + c` is a negative constant, `c` being the constraint of `l`. -/
def decideBy (t : LinearCombo) (l : Lit) : Option Bool :=
  match litConstraint l with
  | some c =>
    if isConst (t - c) && decide (0 ≤ (t - c).const) then some true
    else if isConst (t + c) && decide ((t + c).const < 0) then some false
    else none
  | none => none

/-- What the literal `l` tells about the equality of the string variable `i` to `s`. -/
def decideStr (i : Nat) (s : String) : Lit → Option Bool
  | (.streq j s', b) => if j = i then (if s' = s then some b else if b then some false else none) else none
  | _ => none

/-- The truth of an atom, when it is constant or follows from one literal of the context. -/
def decideAtom (ctx : List Lit) : Atom → Option Bool
  | .nonneg t => if isConst t then some (decide (0 ≤ t.const)) else ctx.findSome? (decideBy t)
  | .streq i s => ctx.findSome? (decideStr i s)

theorem decideBy_sound {σ : Asg} {t : LinearCombo} {l : Lit} {b : Bool} (hl : l.1.holds σ = l.2)
    (h : decideBy t l = some b) : decide (0 ≤ t.eval σ.ints) = b := by
  unfold decideBy at h
  split at h
  · rename_i c hc
    have h0 := litConstraint_holds hl hc
    split at h
    · rename_i hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      have := eval_of_isConst hk.1 σ.ints
      simp only [LinearCombo.sub_eval] at this
      cases h
      simp only [decide_eq_true_eq]
      omega
    · split at h
      · rename_i _ hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        have := eval_of_isConst hk.1 σ.ints
        simp only [LinearCombo.add_eval] at this
        cases h
        simp only [decide_eq_false_iff_not]
        omega
      · cases h
  · cases h

theorem decideStr_sound {σ : Asg} {i : Nat} {s : String} {l : Lit} {b : Bool} (hl : l.1.holds σ = l.2)
    (h : decideStr i s l = some b) : (σ.str i == s) = b := by
  obtain ⟨a, b'⟩ := l
  cases a with
  | nonneg _ => simp [decideStr] at h
  | streq j s' =>
    simp only [Atom.holds] at hl
    simp only [decideStr] at h
    split at h
    · rename_i hj
      subst hj
      split at h
      · rename_i hs
        subst hs
        cases h
        exact hl
      · rename_i hs
        split at h
        · cases h
          rename_i hb
          subst hb
          have : σ.str j = s' := beq_iff_eq.1 hl
          simp [this, hs]
        · cases h
    · cases h

theorem decideAtom_sound {σ : Asg} {ctx : List Lit} {a : Atom} {b : Bool} (hc : Holds σ ctx)
    (h : decideAtom ctx a = some b) : a.holds σ = b := by
  cases a with
  | nonneg t =>
    simp only [decideAtom] at h
    split at h
    · cases h
      simp [Atom.holds, eval_of_isConst ‹_›]
    · obtain ⟨l, hl, hf⟩ := List.exists_of_findSome?_eq_some h
      exact decideBy_sound (hc l hl) hf
  | streq i s =>
    obtain ⟨l, hl, hf⟩ := List.exists_of_findSome?_eq_some h
    exact decideStr_sound (hc l hl) hf

namespace Tree

/-- The tree without the nodes that the context decides. -/
def prune (ctx : List Lit) : Tree α → Tree α
  | .leaf a => .leaf a
  | .node a yes no =>
    match decideAtom ctx a with
    | some true => yes.prune ctx
    | some false => no.prune ctx
    | none => .node a (yes.prune ((a, true) :: ctx)) (no.prune ((a, false) :: ctx))

theorem eval_prune {σ : Asg} (t : Tree α) {ctx : List Lit} (hc : Holds σ ctx) : (t.prune ctx).eval σ = t.eval σ := by
  induction t generalizing ctx with
  | leaf a => rfl
  | node a yes no ihy ihn =>
    simp only [prune]
    split
    · rename_i hd
      rw [ihy hc]
      simp [eval, decideAtom_sound hc hd]
    · rename_i hd
      rw [ihn hc]
      simp [eval, decideAtom_sound hc hd]
    · simp only [eval]
      by_cases h : a.holds σ = true
      · simp only [h, ↓reduceIte]
        exact ihy (hc.cons h)
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact ihn (hc.cons (by simpa using h))

end Tree

/-! ## 2. Definitions of the fresh variables, and the symbolic monad -/

/-- The variable `var` is `Int.fdiv (t) k`. -/
structure Def where
  var : Nat
  t   : LinearCombo
  k   : Int
  deriving DecidableEq, Repr, Inhabited

def Respects (σ : Asg) (D : List Def) : Prop :=
  ∀ d ∈ D, σ.int d.var = Int.fdiv (d.t.eval σ.ints) d.k

theorem Respects.mono {σ : Asg} {D D' : List Def} (h : Respects σ D') (hs : ∀ d ∈ D, d ∈ D') :
    Respects σ D := fun d hd => h d (hs d hd)

/-- The next fresh variable, and the definitions made so far, newest first. -/
structure St where
  next : Nat
  defs : List Def := []
  deriving Repr, Inhabited

abbrev SymM := StateT St (Except String)

/-- A symbolic computation is sound for `P` when, each time it succeeds, it keeps the definitions
    that it found, and `P` holds for its result in every assignment that respects the definitions
    after it. -/
def Sound (m : SymM α) (P : α → Asg → Prop) : Prop :=
  ∀ s a s', m s = .ok (a, s') → (∀ d ∈ s.defs, d ∈ s'.defs) ∧ ∀ σ, Respects σ s'.defs → P a σ

theorem sound_pure {a : α} {P : α → Asg → Prop} (h : ∀ σ, P a σ) : Sound (pure a) P := by
  intro s b s' hm
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  exact ⟨fun _ h => h, fun σ _ => h σ⟩

theorem sound_throw {e : String} {P : α → Asg → Prop} : Sound (throw e : SymM α) P := by
  intro s b s' hm
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind] at hm
  cases hm

theorem sound_bind {m : SymM α} {k : α → SymM β} {P : α → Asg → Prop} {Q : β → Asg → Prop}
    (hm : Sound m P) (hk : ∀ a, Sound (k a) fun b σ => P a σ → Q b σ) : Sound (m >>= k) Q := by
  intro s b s'' h
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨a, s'⟩ := r
    obtain ⟨hs1, hp⟩ := hm s a s' hr
    obtain ⟨hs2, hq⟩ := hk a s' b s'' h
    exact ⟨fun d hd => hs2 d (hs1 d hd), fun σ hσ => hq σ hσ (hp σ (hσ.mono hs2))⟩

theorem sound_mono {m : SymM α} {P Q : α → Asg → Prop} (h : Sound m P) (hpq : ∀ a σ, P a σ → Q a σ) :
    Sound m Q := fun s a s' hm => let ⟨h1, h2⟩ := h s a s' hm; ⟨h1, fun σ hσ => hpq a σ (h2 σ hσ)⟩

/-- A variable for `Int.fdiv (t) k`: the one of an earlier definition of the same quotient, or a
    fresh one. -/
def fresh (t : LinearCombo) (k : Int) : SymM Nat := fun s =>
  match s.defs.find? (fun d => d.t == t && d.k == k) with
  | some d => .ok (d.var, s)
  | none => .ok (s.next, { next := s.next + 1, defs := { var := s.next, t, k } :: s.defs })

theorem fresh_sound (t : LinearCombo) (k : Int) :
    Sound (fresh t k) fun q σ => σ.int q = Int.fdiv (t.eval σ.ints) k := by
  intro s q s' h
  simp only [fresh] at h
  split at h
  · rename_i d hd
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hm := List.mem_of_find?_eq_some hd
    have he := List.find?_some hd
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact ⟨fun _ h => h, fun σ hσ => by rw [← he.1, ← he.2]; exact hσ d hm⟩
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun d hd => List.mem_cons_of_mem _ hd, fun σ hσ => hσ _ (List.mem_cons_self ..)⟩

namespace Tree

/-- `bind` where the continuation may make definitions or fail. The context `ctx` holds the
    literals of the path to `t`: the nodes that it decides are not explored, and the continuation
    gets the context of each leaf. -/
def bindM (t : Tree α) (ctx : List Lit) (k : List Lit → α → SymM (Tree β)) : SymM (Tree β) :=
  match t with
  | .leaf a => k ctx a
  | .node a yes no =>
    match decideAtom ctx a with
    | some true => yes.bindM ctx k
    | some false => no.bindM ctx k
    | none => do
      let y ← yes.bindM ((a, true) :: ctx) k
      let n ← no.bindM ((a, false) :: ctx) k
      pure (.node a y n)

theorem bindM_sound (t : Tree α) (ctx : List Lit) {k : List Lit → α → SymM (Tree β)} {R : α → β → Asg → Prop}
    (hk : ∀ c a, Sound (k c a) fun tb σ => Holds σ c → R a (tb.eval σ) σ) :
    Sound (t.bindM ctx k) fun tb σ => Holds σ ctx → R (t.eval σ) (tb.eval σ) σ := by
  induction t generalizing ctx with
  | leaf a => exact hk ctx a
  | node a yes no ihy ihn =>
    simp only [bindM]
    split
    · rename_i hd
      refine sound_mono (ihy ctx) fun tb σ h hc => ?_
      have := decideAtom_sound hc hd
      simp only [eval, this, ↓reduceIte]
      exact h hc
    · rename_i hd
      refine sound_mono (ihn ctx) fun tb σ h hc => ?_
      have := decideAtom_sound hc hd
      simp only [eval, this, Bool.false_eq_true, ↓reduceIte]
      exact h hc
    · refine sound_bind (ihy _) fun y => sound_bind (ihn _) fun n => sound_pure fun σ hn hy hc => ?_
      simp only [eval]
      by_cases h : a.holds σ = true
      · simp only [h, ↓reduceIte]
        exact hy (hc.cons h)
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact hn (hc.cons (by simpa using h))

end Tree

/-- The tree of a computation, without the nodes that the context decides. -/
def pruned (ctx : List Lit) (m : SymM (Tree α)) : SymM (Tree α) := do
  let t ← m
  pure (t.prune ctx)

theorem pruned_sound {ctx : List Lit} {m : SymM (Tree α)} {P : α → Asg → Prop}
    (h : Sound m fun t σ => P (t.eval σ) σ) : Sound (pruned ctx m) fun t σ => Holds σ ctx → P (t.eval σ) σ :=
  sound_bind h fun t => sound_pure fun σ ht hc => by rw [Tree.eval_prune t hc]; exact ht

/-! ## 3. Operations on symbolic values -/

/-- A symbolic operation is correct for a concrete one when the tree it gives evaluates to the
    concrete result on the denotations of its operands. -/
def OpOK (sym : SVal → SVal → SymM (Tree SVal)) (sem : Option Val → Option Val → Option Val) : Prop :=
  ∀ a b, Sound (sym a b) fun t σ => sem (some (a.den σ)) (some (b.den σ)) = some ((t.eval σ).den σ)

def OpOK1 (sym : SVal → SymM (Tree SVal)) (sem : Option Val → Option Val) : Prop :=
  ∀ a, Sound (sym a) fun t σ => sem (some (a.den σ)) = some ((t.eval σ).den σ)

def yes : Tree SVal := .leaf (.bool true)
def no : Tree SVal := .leaf (.bool false)

/-- The truth of `0 ≤ t`, as a tree. -/
def test (t : LinearCombo) : Tree SVal := .node (.nonneg t) yes no

theorem test_eval (σ : Asg) (t : LinearCombo) :
    (test t).eval σ = .bool (decide (0 ≤ t.eval σ.ints)) := by
  simp only [test, Tree.eval, Atom.holds, yes, no]
  by_cases h : 0 ≤ t.eval σ.ints <;> simp [h]

def notTree : Tree SVal → Tree SVal
  | t => t.bind fun
    | .bool b => .leaf (.bool !b)
    | v => .leaf v

def symArith (f : LinearCombo → LinearCombo → LinearCombo) : SVal → SVal → SymM (Tree SVal)
  | .int a, .int b => pure (.leaf (.int (f a b)))
  | _, _ => throw "arithmetic on a value that is not an integer"

theorem symArith_ok {f : LinearCombo → LinearCombo → LinearCombo} {g : Int → Int → Int}
    (hfg : ∀ a b v, (f a b).eval v = g (a.eval v) (b.eval v)) : OpOK (symArith f) (intOp g) := by
  intro a b
  cases a <;> cases b <;> try exact sound_throw
  exact sound_pure fun σ => by simp [SVal.den, intOp, hfg, Tree.eval]

def symMul : SVal → SVal → SymM (Tree SVal)
  | .int a, .int b =>
      if isConst a then pure (.leaf (.int (a.const * b)))
      else if isConst b then pure (.leaf (.int (b.const * a)))
      else throw "product of two variables"
  | _, _ => throw "arithmetic on a value that is not an integer"

theorem symMul_ok : OpOK symMul (intOp (· * ·)) := by
  intro a b
  cases a <;> cases b <;> try exact sound_throw
  rename_i a b
  simp only [symMul]
  split
  · exact sound_pure fun σ => by simp [SVal.den, intOp, Tree.eval, eval_of_isConst ‹_›]
  · split
    · exact sound_pure fun σ => by simp [SVal.den, intOp, Tree.eval, eval_of_isConst ‹_›, Int.mul_comm]
    · exact sound_throw

def symDiv (isMod : Bool) (k : Int) : SVal → SymM (Tree SVal)
  | .int t =>
      if k = 0 then throw "division by zero"
      else if isConst t then
        pure (.leaf (.int (lc (if isMod then Int.fmod t.const k else Int.fdiv t.const k))))
      else do
        let q ← fresh t k
        pure (.leaf (.int (if isMod then t - k * LinearCombo.coordinate q else LinearCombo.coordinate q)))
  | _ => throw "arithmetic on a value that is not an integer"

theorem symDiv_ok (isMod : Bool) (k : Int) :
    OpOK1 (symDiv isMod k) (divOp (if isMod then Int.fmod else Int.fdiv) k) := by
  intro a
  cases a <;> try exact sound_throw
  rename_i t
  simp only [symDiv]
  split
  · exact sound_throw
  · rename_i hk
    split
    · rename_i hc
      exact sound_pure fun σ => by
        cases isMod <;> simp [SVal.den, divOp, hk, Tree.eval, eval_of_isConst hc]
    refine sound_bind (fresh_sound t k) fun q => sound_pure fun σ hq => ?_
    simp only [Asg.int] at hq
    cases isMod <;> simp [SVal.den, divOp, hk, Tree.eval, hq, Int.fmod_def]

def symMinMax (isMax : Bool) : SVal → SVal → SymM (Tree SVal)
  | .int a, .int b =>
      -- `min(a, b)` is `b` when `b < a`, `max(a, b)` is `b` when `b > a`
      let t := if isMax then b - a + lc (-1) else a - b + lc (-1)
      pure (.node (.nonneg t) (.leaf (.int b)) (.leaf (.int a)))
  | _, _ => throw "min or max of values that are not integers"

theorem symMinMax_ok (isMax : Bool) : OpOK (symMinMax isMax) (intOp (if isMax then pyMax else pyMin)) := by
  intro a b
  cases a <;> cases b <;> try exact sound_throw
  rename_i a b
  refine sound_pure fun σ => ?_
  cases isMax <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [SVal.den, intOp, pyMin, Tree.eval, Atom.holds, decide_eq_true_eq, symMinMax]
    by_cases h : b.eval σ.ints < a.eval σ.ints
    · rw [if_pos h, if_pos (by simp; omega)]
    · rw [if_neg h, if_neg (by simp; omega)]
  · simp only [SVal.den, intOp, pyMax, Tree.eval, Atom.holds, decide_eq_true_eq, symMinMax]
    by_cases h : b.eval σ.ints > a.eval σ.ints
    · rw [if_pos h, if_pos (by simp; omega)]
    · rw [if_neg h, if_neg (by simp; omega)]

def symNeg : SVal → SymM (Tree SVal)
  | .int a => pure (.leaf (.int (-a)))
  | _ => throw "arithmetic on a value that is not an integer"

theorem symNeg_ok : OpOK1 symNeg negOp := by
  intro a
  cases a <;> try exact sound_throw
  exact sound_pure fun σ => by simp [SVal.den, negOp, Tree.eval]

def symNot : SVal → SymM (Tree SVal)
  | .bool a => pure (.leaf (.bool !a))
  | _ => throw "`not` of a value that is not a boolean"

theorem symNot_ok : OpOK1 symNot notOp := by
  intro a
  cases a <;> try exact sound_throw
  exact sound_pure fun σ => by simp [SVal.den, notOp, Tree.eval]

def symBool (f : Bool → Bool → Bool) : SVal → SVal → SymM (Tree SVal)
  | .bool a, .bool b => pure (.leaf (.bool (f a b)))
  | _, _ => throw "`and` or `or` of values that are not booleans"

theorem symBool_ok (f : Bool → Bool → Bool) : OpOK (symBool f) (boolOp f) := by
  intro a b
  cases a <;> cases b <;> try exact sound_throw
  exact sound_pure fun σ => by simp [SVal.den, boolOp, Tree.eval]

/-- The tree of an integer comparison. -/
def intCmp (op : CmpOp) (a b : LinearCombo) : Tree SVal :=
  match op with
  | .lt => test (b - a + lc (-1))
  | .le => test (b - a)
  | .gt => test (a - b + lc (-1))
  | .ge => test (a - b)
  | .eq => .node (.nonneg (a - b)) (test (b - a)) no
  | .ne => .node (.nonneg (a - b)) (notTree (test (b - a))) yes

theorem intCmp_eval (σ : Asg) (op : CmpOp) (a b : LinearCombo) :
    (intCmp op a b).eval σ = .bool (op.onInt (a.eval σ.ints) (b.eval σ.ints)) := by
  cases op
  · simp only [intCmp, test_eval, CmpOp.onInt, SVal.bool.injEq]
    apply decide_eq_decide.2; simp only [LinearCombo.add_eval, LinearCombo.sub_eval, lc_eval]; omega
  · simp only [intCmp, test_eval, CmpOp.onInt, SVal.bool.injEq]
    apply decide_eq_decide.2; simp only [LinearCombo.add_eval, LinearCombo.sub_eval, lc_eval]; omega
  · simp only [intCmp, test_eval, CmpOp.onInt, SVal.bool.injEq]
    apply decide_eq_decide.2; simp only [LinearCombo.add_eval, LinearCombo.sub_eval, lc_eval]; omega
  · simp only [intCmp, test_eval, CmpOp.onInt, SVal.bool.injEq]
    apply decide_eq_decide.2; simp only [LinearCombo.add_eval, LinearCombo.sub_eval, lc_eval]; omega
  · simp only [intCmp, CmpOp.onInt, Tree.eval, Atom.holds, decide_eq_true_eq]
    by_cases h : 0 ≤ (a - b).eval σ.ints
    · rw [if_pos h, test_eval, SVal.bool.injEq]
      apply decide_eq_decide.2; simp at h ⊢; omega
    · rw [if_neg h]
      simp only [no, Tree.eval, SVal.bool.injEq]
      simp only [LinearCombo.sub_eval] at h ⊢; (try simp) <;> omega
  · simp only [intCmp, CmpOp.onInt, Tree.eval, Atom.holds, decide_eq_true_eq]
    by_cases h : 0 ≤ (a - b).eval σ.ints
    · rw [if_pos h, notTree, Tree.eval_bind, test_eval]
      simp only [Tree.eval, SVal.bool.injEq]
      simp at h ⊢; omega
    · rw [if_neg h]
      simp only [yes, Tree.eval, SVal.bool.injEq]
      simp only [LinearCombo.sub_eval] at h ⊢; (try simp) <;> omega

/-- A string atom: the variable `i` is equal to `s`. -/
def strTest (i : Nat) (s : String) (positive : Bool) : Tree SVal :=
  .node (.streq i s) (.leaf (.bool positive)) (.leaf (.bool !positive))

theorem strTest_eval (σ : Asg) (i : Nat) (s : String) (pos : Bool) :
    (strTest i s pos).eval σ = .bool (pos == decide (σ.str i = s)) := by
  by_cases h : σ.str i = s <;> cases pos <;> simp [strTest, Tree.eval, Atom.holds, h]

def symCmp (op : CmpOp) : SVal → SVal → SymM (Tree SVal)
  | .int a, .int b => pure (intCmp op a b)
  | .bool a, .bool b =>
      match op with
      | .eq => pure (.leaf (.bool (a == b)))
      | .ne => pure (.leaf (.bool (a != b)))
      | _ => throw "ordering of booleans"
  | .str (.lit a), .str (.lit b) => pure (.leaf (.bool (op.onStr a b)))
  | .str (.var i), .str (.lit s) =>
      match op with
      | .eq => pure (strTest i s true)
      | .ne => pure (strTest i s false)
      | _ => throw "string ordering"
  | .str (.lit s), .str (.var i) =>
      match op with
      | .eq => pure (strTest i s true)
      | .ne => pure (strTest i s false)
      | _ => throw "string ordering"
  | .str (.var i), .str (.var j) =>
      if i = j then
        match op with
        | .eq => pure yes
        | .ne => pure no
        | _ => throw "string ordering"
      else throw "comparison of two string parameters"
  | _, _ => throw "comparison of values of different types"

theorem symCmp_ok (op : CmpOp) : OpOK (symCmp op) (cmpVal op) := by
  intro a b
  rcases a with a | a | (a | a) <;> rcases b with b | b | (b | b) <;> simp only [symCmp] <;>
    first
    | exact sound_throw
    | exact sound_pure fun σ => by simp [SVal.den, SStr.den, cmpVal, intCmp_eval, Tree.eval]
    | skip
  all_goals (try split)
  all_goals (try split)
  all_goals first
    | exact sound_throw
    | exact sound_pure fun σ => by
        subst_vars; simp [SVal.den, SStr.den, cmpVal, CmpOp.onStr, strTest_eval, eq_comm, yes, no, Tree.eval]

/-! ## 4. Lifting the operations over trees -/

/-- The operation on each value of a tree, under the context `ctx`. -/
def lift1 (ctx : List Lit) (sym : SVal → SymM (Tree SVal)) (ma : SymM (Tree SVal)) : SymM (Tree SVal) := do
  let ta ← ma
  ta.bindM ctx fun c a => pruned c (sym a)

/-- The operation on each pair of values of two trees, under the context `ctx`: the second tree
    is explored under the context of each leaf of the first one. -/
def lift2 (ctx : List Lit) (sym : SVal → SVal → SymM (Tree SVal)) (ma mb : SymM (Tree SVal)) :
    SymM (Tree SVal) := do
  let ta ← ma
  let tb ← mb
  ta.bindM ctx fun c a => tb.bindM c fun c' b => pruned c' (sym a b)

/-- The tree of a computation evaluates to the concrete value `X σ`, for every assignment where
    the context holds. -/
def Computes (ctx : List Lit) (m : SymM (Tree SVal)) (X : Asg → Option Val) : Prop :=
  Sound m fun t σ => Holds σ ctx → X σ = some ((t.eval σ).den σ)

theorem lift1_sound {ctx : List Lit} {sym : SVal → SymM (Tree SVal)} {sem : Option Val → Option Val}
    {ma : SymM (Tree SVal)} {X : Asg → Option Val} (hs : OpOK1 sym sem) (ha : Computes ctx ma X) :
    Computes ctx (lift1 ctx sym ma) fun σ => sem (X σ) := by
  refine sound_bind ha fun ta => ?_
  refine sound_mono (Tree.bindM_sound ta ctx (R := fun a v σ => sem (some (a.den σ)) = some (v.den σ))
    fun c a => pruned_sound (P := fun (v : SVal) σ => sem (some (a.den σ)) = some (v.den σ)) (hs a)) ?_
  intro t σ h hx hc
  show sem (X σ) = _
  rw [hx hc]
  exact h hc

theorem lift2_sound {ctx : List Lit} {sym : SVal → SVal → SymM (Tree SVal)}
    {sem : Option Val → Option Val → Option Val}
    {ma mb : SymM (Tree SVal)} {X Y : Asg → Option Val} (hs : OpOK sym sem) (ha : Computes ctx ma X)
    (hb : Computes ctx mb Y) : Computes ctx (lift2 ctx sym ma mb) fun σ => sem (X σ) (Y σ) := by
  refine sound_bind ha fun ta => sound_bind hb fun tb => ?_
  refine sound_mono (Tree.bindM_sound ta ctx (R := fun a v σ =>
      Y σ = some ((tb.eval σ).den σ) → sem (some (a.den σ)) (Y σ) = some (v.den σ)) fun c a => ?_) ?_
  · refine sound_mono (Tree.bindM_sound tb c (R := fun b v σ =>
        sem (some (a.den σ)) (some (b.den σ)) = some (v.den σ))
        fun c' b => pruned_sound (P := fun (v : SVal) σ => sem (some (a.den σ)) (some (b.den σ)) = some (v.den σ))
          (hs a b)) ?_
    intro t σ h hc hy
    show sem _ (Y σ) = _
    rw [hy]
    exact h hc
  · intro t σ h hy hx hc
    show sem (X σ) (Y σ) = _
    rw [hx hc]
    exact h hc (hy hc)

/-! ## 5. Expressions, statements, programs -/

abbrev SEnv := List (String × SVal)

/-- A symbolic function: its tree on symbolic arguments, under a context. -/
abbrev SymFn := List Lit → List SVal → SymM (Tree SVal)

def denEnv (σ : Asg) (env : SEnv) : Env := env.map fun p => (p.1, p.2.den σ)

theorem lookup_denEnv (σ : Asg) (env : SEnv) (x : String) :
    (denEnv σ env).lookup x = (env.lookup x).map (SVal.den σ) := by
  induction env with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨y, v⟩ := p
    simp only [denEnv, List.map_cons, List.lookup_cons] at ih ⊢
    split <;> simp_all

mutual
/-- The tree of an expression, under the context `ctx`. -/
def symExpr (fs : List SymFn) (ctx : List Lit) (env : SEnv) : Expr → SymM (Tree SVal)
  | .lit v =>
      match v with
      | .int n => pure (.leaf (.int (lc n)))
      | .bool b => pure (.leaf (.bool b))
      | .str s => pure (.leaf (.str (.lit s)))
  | .var x =>
      match env.lookup x with
      | some v => pure (.leaf v)
      | none => throw s!"unknown variable {x}"
  | .neg a => lift1 ctx symNeg (symExpr fs ctx env a)
  | .add a b => lift2 ctx (symArith (· + ·)) (symExpr fs ctx env a) (symExpr fs ctx env b)
  | .sub a b => lift2 ctx (symArith (· - ·)) (symExpr fs ctx env a) (symExpr fs ctx env b)
  | .mul a b => lift2 ctx symMul (symExpr fs ctx env a) (symExpr fs ctx env b)
  | .fdiv a k => lift1 ctx (symDiv false k) (symExpr fs ctx env a)
  | .fmod a k => lift1 ctx (symDiv true k) (symExpr fs ctx env a)
  | .min a b => lift2 ctx (symMinMax false) (symExpr fs ctx env a) (symExpr fs ctx env b)
  | .max a b => lift2 ctx (symMinMax true) (symExpr fs ctx env a) (symExpr fs ctx env b)
  | .not a => lift1 ctx symNot (symExpr fs ctx env a)
  | .and a b => lift2 ctx (symBool (· && ·)) (symExpr fs ctx env a) (symExpr fs ctx env b)
  | .or a b => lift2 ctx (symBool (· || ·)) (symExpr fs ctx env a) (symExpr fs ctx env b)
  | .cmp op a b => lift2 ctx (symCmp op) (symExpr fs ctx env a) (symExpr fs ctx env b)
  | .ite c t e => do
      let tc ← symExpr fs ctx env c
      tc.bindM ctx fun c' v =>
        match v with
        | .bool true => symExpr fs c' env t
        | .bool false => symExpr fs c' env e
        | _ => throw "condition that is not a boolean"
  | .call j args => do
      let ta ← symArgs fs ctx env args
      ta.bindM ctx fun c' vs =>
        match fs[j]? with
        | some f => f c' vs
        | none => throw s!"call of an unknown function {j}"

def symArgs (fs : List SymFn) (ctx : List Lit) (env : SEnv) : List Expr → SymM (Tree (List SVal))
  | [] => pure (.leaf [])
  | a :: rest => do
      let ta ← symExpr fs ctx env a
      let tr ← symArgs fs ctx env rest
      ta.bindM ctx fun c v => tr.bindM c fun _ vs => pure (.leaf (v :: vs))
end

/-- Each symbolic function computes the concrete function of the same index, under any context. -/
def FnsOK (sfs : List SymFn) (fs : List FnSem) : Prop :=
  sfs.length = fs.length ∧
    ∀ j (h1 : j < sfs.length) (h2 : j < fs.length) (ctx : List Lit) (sargs : List SVal),
      Sound (sfs[j] ctx sargs) fun t σ => Holds σ ctx → fs[j] (sargs.map (SVal.den σ)) = some ((t.eval σ).den σ)

theorem FnsOK.nil : FnsOK [] [] := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

mutual
theorem symExpr_sound {sfs : List SymFn} {fs : List FnSem} (hfs : FnsOK sfs fs) (ctx : List Lit) (env : SEnv) :
    ∀ e : Expr, Computes ctx (symExpr sfs ctx env e) fun σ => evalExpr fs (denEnv σ env) e
  | .lit v => by
      cases v <;> exact sound_pure fun σ _ => by simp [symExpr, evalExpr, SVal.den, SStr.den, Tree.eval]
  | .var x => by
      simp only [symExpr]
      split
      · rename_i v hv
        exact sound_pure fun σ _ => by simp [evalExpr, lookup_denEnv, hv, Tree.eval]
      · exact sound_throw
  | .neg a => lift1_sound symNeg_ok (symExpr_sound hfs ctx env a)
  | .add a b => lift2_sound (symArith_ok fun _ _ _ => by simp) (symExpr_sound hfs ctx env a)
      (symExpr_sound hfs ctx env b)
  | .sub a b => lift2_sound (symArith_ok fun _ _ _ => by simp) (symExpr_sound hfs ctx env a)
      (symExpr_sound hfs ctx env b)
  | .mul a b => lift2_sound symMul_ok (symExpr_sound hfs ctx env a) (symExpr_sound hfs ctx env b)
  | .fdiv a k => lift1_sound (symDiv_ok false k) (symExpr_sound hfs ctx env a)
  | .fmod a k => lift1_sound (symDiv_ok true k) (symExpr_sound hfs ctx env a)
  | .min a b => lift2_sound (symMinMax_ok false) (symExpr_sound hfs ctx env a) (symExpr_sound hfs ctx env b)
  | .max a b => lift2_sound (symMinMax_ok true) (symExpr_sound hfs ctx env a) (symExpr_sound hfs ctx env b)
  | .not a => lift1_sound symNot_ok (symExpr_sound hfs ctx env a)
  | .and a b => lift2_sound (symBool_ok _) (symExpr_sound hfs ctx env a) (symExpr_sound hfs ctx env b)
  | .or a b => lift2_sound (symBool_ok _) (symExpr_sound hfs ctx env a) (symExpr_sound hfs ctx env b)
  | .cmp op a b => lift2_sound (symCmp_ok op) (symExpr_sound hfs ctx env a) (symExpr_sound hfs ctx env b)
  | .ite c t e => by
      refine sound_bind (symExpr_sound hfs ctx env c) fun tc => ?_
      refine sound_mono (Tree.bindM_sound tc ctx (R := fun v w σ =>
          evalExpr fs (denEnv σ env) c = some (v.den σ) →
            evalExpr fs (denEnv σ env) (.ite c t e) = some (w.den σ)) fun c' v => ?_) ?_
      · match v with
        | .bool true =>
          exact sound_mono (symExpr_sound hfs c' env t) fun w σ h hc' hc => by
            simp only [evalExpr, hc, SVal.den]; exact h hc'
        | .bool false =>
          exact sound_mono (symExpr_sound hfs c' env e) fun w σ h hc' hc => by
            simp only [evalExpr, hc, SVal.den]; exact h hc'
        | .int _ => exact sound_throw
        | .str _ => exact sound_throw
      · intro w σ h hc hctx
        exact h hctx (hc hctx)
  | .call j args => by
      refine sound_bind (symArgs_sound hfs ctx env args) fun ta => ?_
      refine sound_mono (Tree.bindM_sound ta ctx (R := fun vs w σ =>
          evalArgs fs (denEnv σ env) args = some (vs.map (SVal.den σ)) →
            evalExpr fs (denEnv σ env) (.call j args) = some (w.den σ)) fun c' vs => ?_) ?_
      · split
        · rename_i f hf
          have hj1 : j < sfs.length := (List.getElem?_eq_some_iff.1 hf).1
          have hj2 : j < fs.length := hfs.1 ▸ hj1
          have hsf : sfs[j] = f := (List.getElem?_eq_some_iff.1 hf).2
          have := hfs.2 j hj1 hj2 c' vs
          rw [hsf] at this
          refine sound_mono this fun w σ h hc' hargs => ?_
          simp only [evalExpr, hargs, List.getElem?_eq_getElem hj2]
          exact h hc'
        · exact sound_throw
      · intro w σ h hargs hctx
        exact h hctx (hargs hctx)

theorem symArgs_sound {sfs : List SymFn} {fs : List FnSem} (hfs : FnsOK sfs fs) (ctx : List Lit) (env : SEnv) :
    ∀ args : List Expr, Sound (symArgs sfs ctx env args) fun t σ =>
      Holds σ ctx → evalArgs fs (denEnv σ env) args = some ((t.eval σ).map (SVal.den σ))
  | [] => sound_pure fun σ _ => by simp [symArgs, evalArgs, Tree.eval]
  | a :: rest => by
      refine sound_bind (symExpr_sound hfs ctx env a) fun ta =>
        sound_bind (symArgs_sound hfs ctx env rest) fun tr => ?_
      refine sound_mono (Tree.bindM_sound ta ctx (R := fun v w σ =>
          evalExpr fs (denEnv σ env) a = some (v.den σ) →
          evalArgs fs (denEnv σ env) rest = some ((tr.eval σ).map (SVal.den σ)) →
            evalArgs fs (denEnv σ env) (a :: rest) = some (w.map (SVal.den σ))) fun c v => ?_) ?_
      · refine sound_mono (Tree.bindM_sound tr c (R := fun vs w σ =>
            evalExpr fs (denEnv σ env) a = some (v.den σ) →
            evalArgs fs (denEnv σ env) rest = some (vs.map (SVal.den σ)) →
              evalArgs fs (denEnv σ env) (a :: rest) = some (w.map (SVal.den σ))) fun _ vs =>
            sound_pure fun σ _ ha hr => by simp [evalArgs, ha, hr, Tree.eval]) ?_
        intro w σ h
        exact h
      · intro w σ h hr ha hctx
        exact h hctx (ha hctx) (hr hctx)
end

/-- The tree of a statement, under the context `ctx`. -/
def symStmt (fs : List SymFn) (ctx : List Lit) (env : SEnv) : Stmt → SymM (Tree SVal)
  | .ret e => symExpr fs ctx env e
  | .assign x e rest => do
      let t ← symExpr fs ctx env e
      t.bindM ctx fun c v => symStmt fs c ((x, v) :: env) rest
  | .cond c yes no => do
      let tc ← symExpr fs ctx env c
      tc.bindM ctx fun c' v =>
        match v with
        | .bool true => symStmt fs c' env yes
        | .bool false => symStmt fs c' env no
        | _ => throw "condition that is not a boolean"

theorem symStmt_sound {sfs : List SymFn} {fs : List FnSem} (hfs : FnsOK sfs fs) (s : Stmt) :
    ∀ (ctx : List Lit) (env : SEnv), Computes ctx (symStmt sfs ctx env s) fun σ => evalStmt fs (denEnv σ env) s := by
  induction s with
  | ret e => exact fun ctx env => symExpr_sound hfs ctx env e
  | assign x e rest ih =>
    intro ctx env
    refine sound_bind (symExpr_sound hfs ctx env e) fun te => ?_
    refine sound_mono (Tree.bindM_sound te ctx (R := fun v w σ =>
        evalExpr fs (denEnv σ env) e = some (v.den σ) →
          evalStmt fs (denEnv σ env) (.assign x e rest) = some (w.den σ)) fun c v => ?_) ?_
    · refine sound_mono (ih c ((x, v) :: env)) fun w σ h hc he => ?_
      simp only [evalStmt, he]
      exact h hc
    · intro w σ h he hctx
      exact h hctx (he hctx)
  | cond c yes no ihy ihn =>
    intro ctx env
    refine sound_bind (symExpr_sound hfs ctx env c) fun tc => ?_
    refine sound_mono (Tree.bindM_sound tc ctx (R := fun v w σ =>
        evalExpr fs (denEnv σ env) c = some (v.den σ) →
          evalStmt fs (denEnv σ env) (.cond c yes no) = some (w.den σ)) fun c' v => ?_) ?_
    · match v with
      | .bool true =>
        exact sound_mono (ihy c' env) fun w σ h hc' hc => by simp only [evalStmt, hc, SVal.den]; exact h hc'
      | .bool false =>
        exact sound_mono (ihn c' env) fun w σ h hc' hc => by simp only [evalStmt, hc, SVal.den]; exact h hc'
      | .int _ => exact sound_throw
      | .str _ => exact sound_throw
    · intro w σ h hc hctx
      exact h hctx (hc hctx)

def symFn (sfs : List SymFn) (f : Fn) : SymFn := fun ctx sargs =>
  if f.params.length = sargs.length then symStmt sfs ctx ((f.params.map Prod.fst).zip sargs) f.body
  else throw s!"call of {f.name} with a wrong number of arguments"

theorem denEnv_zip (σ : Asg) (names : List String) (sargs : List SVal) :
    denEnv σ (names.zip sargs) = names.zip (sargs.map (SVal.den σ)) := by
  induction names generalizing sargs with
  | nil => rfl
  | cons x xs ih => cases sargs <;> simp_all [denEnv]

theorem symFn_sound {sfs : List SymFn} {fs : List FnSem} (hfs : FnsOK sfs fs) (f : Fn) (ctx : List Lit)
    (sargs : List SVal) :
    Sound (symFn sfs f ctx sargs) fun t σ =>
      Holds σ ctx → f.sem fs (sargs.map (SVal.den σ)) = some ((t.eval σ).den σ) := by
  simp only [symFn]
  split
  · rename_i hlen
    refine sound_mono (symStmt_sound hfs f.body ctx _) fun t σ h hc => ?_
    have hb : bindParams f.params (sargs.map (SVal.den σ)) =
        some ((f.params.map Prod.fst).zip (sargs.map (SVal.den σ))) := by
      simp [bindParams, hlen]
    simp only [Fn.sem, hb]
    rw [← denEnv_zip]
    exact h hc
  · exact sound_throw

theorem FnsOK.snoc {sfs : List SymFn} {fs : List FnSem} (hfs : FnsOK sfs fs) (f : Fn) :
    FnsOK (sfs ++ [symFn sfs f]) (fs ++ [f.sem fs]) := by
  refine ⟨by simp [hfs.1], fun j h1 h2 ctx sargs => ?_⟩
  by_cases hj : j < sfs.length
  · have hj' : j < fs.length := hfs.1 ▸ hj
    rw [List.getElem_append_left hj, List.getElem_append_left hj']
    exact hfs.2 j hj hj' ctx sargs
  · have he : j = sfs.length := by simp at h1; omega
    subst he
    have e1 : (sfs ++ [symFn sfs f])[sfs.length] = symFn sfs f := by simp
    have e2 : (fs ++ [f.sem fs])[sfs.length] = f.sem fs := by simp [hfs.1]
    rw [e1, e2]
    exact symFn_sound hfs f ctx sargs

/-- The symbolic meaning of each function of a program, in order. -/
def Prog.symSems (p : Prog) : List SymFn :=
  p.foldl (fun acc f => acc ++ [symFn acc f]) []

theorem symSems_ok (p : Prog) : FnsOK (Prog.symSems p) (Prog.sems p) := by
  suffices ∀ (sacc : List SymFn) (acc : List FnSem), FnsOK sacc acc →
      FnsOK (p.foldl (fun acc f => acc ++ [symFn acc f]) sacc)
        (p.foldl (fun acc f => acc ++ [f.sem acc]) acc) from this [] [] FnsOK.nil
  induction p with
  | nil => exact fun _ _ h => h
  | cons f rest ih => exact fun sacc acc h => ih _ _ (h.snoc f)

/-- The symbolic call of the function of index `j`, under the context `ctx`. -/
def Prog.symCall (sfs : List SymFn) (j : Nat) (ctx : List Lit) (sargs : List SVal) : SymM (Tree SVal) :=
  match sfs[j]? with
  | some f => f ctx sargs
  | none => throw s!"no function of index {j}"

theorem symCall_sound (p : Prog) (j : Nat) (ctx : List Lit) (sargs : List SVal) :
    Computes ctx (Prog.symCall (Prog.symSems p) j ctx sargs) fun σ => p.call j (sargs.map (SVal.den σ)) := by
  have hfs := symSems_ok p
  simp only [Prog.symCall]
  split
  · rename_i f hf
    have hj1 : j < (Prog.symSems p).length := (List.getElem?_eq_some_iff.1 hf).1
    have hj2 : j < (Prog.sems p).length := hfs.1 ▸ hj1
    have hsf : (Prog.symSems p)[j] = f := (List.getElem?_eq_some_iff.1 hf).2
    have := hfs.2 j hj1 hj2 ctx sargs
    rw [hsf] at this
    refine sound_mono this fun w σ h hc => ?_
    simp only [Prog.call, List.getElem?_eq_getElem hj2]
    exact h hc
  · exact sound_throw

/-! ## 6. Inputs of an endpoint -/

namespace Tree
def map (g : α → β) (t : Tree α) : Tree β := t.bind fun a => .leaf (g a)

theorem eval_map (σ : Asg) (g : α → β) (t : Tree α) : (t.map g).eval σ = g (t.eval σ) := by
  simp [map, eval_bind]
end Tree

/-- The symbolic parameters of an endpoint, from the variable `i` on. A `bool` is true when its
    integer variable is at least 1. -/
def initEnv : Nat → List (String × Ty) → Tree SEnv
  | _, [] => .leaf []
  | i, (x, ty) :: rest =>
      let tail := initEnv (i + 1) rest
      match ty with
      | .int => tail.map ((x, .int (LinearCombo.coordinate i)) :: ·)
      | .str => tail.map ((x, .str (.var i)) :: ·)
      | .bool => .node (.nonneg (LinearCombo.coordinate i + lc (-1)))
          (tail.map ((x, .bool true) :: ·)) (tail.map ((x, .bool false) :: ·))

def decodeAt (σ : Asg) (i : Nat) : Ty → Val
  | .int => .int (σ.int i)
  | .bool => .bool (decide (1 ≤ σ.int i))
  | .str => .str (σ.str i)

/-- The input that an assignment denotes, from the variable `i` on. -/
def decode (σ : Asg) : Nat → List (String × Ty) → List Val
  | _, [] => []
  | i, (_, ty) :: rest => decodeAt σ i ty :: decode σ (i + 1) rest

theorem initEnv_eval (σ : Asg) (ps : List (String × Ty)) (i : Nat) :
    denEnv σ ((initEnv i ps).eval σ) = (ps.map Prod.fst).zip (decode σ i ps) := by
  induction ps generalizing i with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨x, ty⟩ := p
    cases ty
    · simp [initEnv, decode, decodeAt, Tree.eval_map, denEnv, SVal.den, Asg.int] at ih ⊢
      exact ih (i + 1)
    · simp only [initEnv, decode, decodeAt, Tree.eval, Atom.holds]
      by_cases h : 0 ≤ (LinearCombo.coordinate i + lc (-1)).eval σ.ints
      · have h' : 1 ≤ σ.int i := by simp [Asg.int, Lean.Omega.Coeffs.get] at h ⊢; omega
        simp only [h, decide_true, ↓reduceIte, Tree.eval_map, h']
        simp [denEnv, SVal.den] at ih ⊢
        exact ih (i + 1)
      · have h' : ¬ 1 ≤ σ.int i := by simp [Asg.int, Lean.Omega.Coeffs.get] at h ⊢; omega
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Tree.eval_map, h']
        simp [denEnv, SVal.den] at ih ⊢
        exact ih (i + 1)
    · simp [initEnv, decode, decodeAt, Tree.eval_map, denEnv, SVal.den, SStr.den] at ih ⊢
      exact ih (i + 1)

theorem decode_typed (σ : Asg) (ps : List (String × Ty)) (i : Nat) : Typed ps (decode σ i ps) := by
  induction ps generalizing i with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨x, ty⟩ := p
    have := ih (i + 1)
    simp only [Typed] at this ⊢
    cases ty <;> simp [decode, decodeAt, Val.ty, this]

def encInt : Val → Int
  | .int n => n
  | .bool b => if b then 1 else 0
  | .str _ => 0

def encStr : Val → String
  | .str s => s
  | _ => ""

/-- The assignment of an input. -/
def encode (args : List Val) : Asg := { ints := args.map encInt, strs := args.map encStr }

theorem decode_of (σ : Asg) (ps : List (String × Ty)) (args : List Val) (h : Typed ps args) (i : Nat)
    (hσ : ∀ k (hk : k < args.length), σ.int (i + k) = encInt args[k] ∧ σ.str (i + k) = encStr args[k]) :
    decode σ i ps = args := by
  induction ps generalizing i args with
  | nil =>
    cases args with
    | nil => rfl
    | cons _ _ => simp [Typed] at h
  | cons p rest ih =>
    cases args with
    | nil => simp [Typed] at h
    | cons a as =>
      obtain ⟨x, ty⟩ := p
      simp only [Typed, List.map_cons, List.cons.injEq] at h
      have h0 := hσ 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      have htail : decode σ (i + 1) rest = as := ih as h.2 (i + 1) fun k hk => by
        have := hσ (k + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      simp only [decode, htail, List.cons.injEq, and_true]
      cases a <;> cases ty <;> simp [Val.ty] at h <;> simp [decodeAt, h0.1, h0.2, encInt, encStr]
      rename_i b
      cases b <;> simp

theorem encode_get (args : List Val) (k : Nat) (hk : k < args.length) :
    (encode args).int k = encInt args[k] ∧ (encode args).str k = encStr args[k] := by
  constructor
  · simp [encode, Asg.int, IntList.get, hk]
  · simp [encode, Asg.str, hk]

/-! ## 7. Assignments that respect the definitions -/

/-- The definitions, newest first, define distinct variables from `base` on, each from earlier
    variables only. -/
def wfDefs (base : Nat) : List Def → Bool
  | [] => true
  | d :: D => decide (base ≤ d.var) && decide (d.t.coeffs.length ≤ d.var) && D.all (·.var < d.var) && wfDefs base D

/-- `σ` with the defined variables set to their definitions, oldest first. -/
def extend (σ : Asg) : List Def → Asg
  | [] => σ
  | d :: D =>
      let τ := extend σ D
      { τ with ints := τ.ints.set d.var (Int.fdiv (d.t.eval τ.ints) d.k) }

theorem IntList.get_set (xs : IntList) (i j : Nat) (z : Int) :
    (xs.set i z).get j = if i = j then z else xs.get j := by
  induction xs generalizing i j with
  | nil =>
    induction i generalizing j with
    | zero => cases j <;> simp
    | succ i ih => cases j <;> simp [ih]
  | cons x xs ih => cases i <;> cases j <;> simp [ih]

theorem IntList.dot_set_right (xs ys : IntList) (i : Nat) (z : Int) (h : xs.length ≤ i) :
    xs.dot (ys.set i z) = xs.dot ys := by
  induction xs generalizing ys i with
  | nil => simp [IntList.dot]
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      cases ys with
      | nil =>
        simp only [IntList.set_nil_succ, IntList.dot_cons_cons, Int.mul_zero, Int.zero_add]
        rw [ih [] i (by simp at h; omega)]
        simp
      | cons y ys =>
        simp only [IntList.set_cons_succ, IntList.dot_cons_cons]
        rw [ih ys i (by simp at h; omega)]

theorem eval_set (t : LinearCombo) (v : IntList) (i : Nat) (z : Int) (h : t.coeffs.length ≤ i) :
    t.eval (v.set i z) = t.eval v := by
  simp [LinearCombo.eval, IntList.dot_set_right _ _ _ _ h]

theorem wfDefs_cons {base : Nat} {d : Def} {D : List Def} (h : wfDefs base (d :: D) = true) :
    base ≤ d.var ∧ d.t.coeffs.length ≤ d.var ∧ (∀ d' ∈ D, d'.var < d.var) ∧ wfDefs base D = true := by
  simp only [wfDefs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem wfDefs_len {base : Nat} {D : List Def} (h : wfDefs base D = true) :
    ∀ d ∈ D, base ≤ d.var ∧ d.t.coeffs.length ≤ d.var := by
  induction D with
  | nil => intro d hd; cases hd
  | cons e E ih =>
    obtain ⟨hb, hl, _, hE⟩ := wfDefs_cons h
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd'
    · exact ⟨hb, hl⟩
    · exact ih hE d hd'

theorem extend_strs (σ : Asg) (D : List Def) : (extend σ D).strs = σ.strs := by
  induction D with
  | nil => rfl
  | cons d D ih => simp [extend, ih]

theorem extend_int_of_lt (σ : Asg) (D : List Def) (j : Nat) (hj : ∀ d ∈ D, j < d.var) :
    (extend σ D).int j = σ.int j := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    have h1 := hj d (List.mem_cons_self ..)
    simp only [extend, Asg.int, IntList.get_set] at ih ⊢
    rw [if_neg (by omega)]
    exact ih fun d' hd' => hj d' (List.mem_cons_of_mem _ hd')

theorem extend_respects (σ : Asg) (base : Nat) (D : List Def) (h : wfDefs base D = true) :
    Respects (extend σ D) D := by
  induction D with
  | nil => intro d hd; cases hd
  | cons d D ih =>
    obtain ⟨_, hlen, hlt, hD⟩ := wfDefs_cons h
    have ih := ih hD
    intro d' hd'
    simp only [extend, Asg.int, IntList.get_set]
    rcases List.mem_cons.1 hd' with rfl | hin
    · simp [eval_set _ _ _ _ hlen]
    · have hv := hlt d' hin
      rw [if_neg (by omega)]
      have hwf := (wfDefs_len hD d' hin).2
      rw [eval_set _ _ _ _ (by omega)]
      exact ih d' hin

/-- Every typed input is the decoding of an assignment that respects well-formed definitions. -/
theorem decode_extend (ps : List (String × Ty)) (args : List Val) (h : Typed ps args) (D : List Def)
    (hD : wfDefs ps.length D = true) :
    Respects (extend (encode args) D) D ∧ decode (extend (encode args) D) 0 ps = args := by
  refine ⟨extend_respects _ _ D hD, decode_of _ ps args h 0 fun k hk => ?_⟩
  have hall : ∀ d ∈ D, k < d.var := fun d hd => by
    have := (wfDefs_len hD d hd).1
    have := h.length
    omega
  rw [Nat.zero_add, extend_int_of_lt _ _ _ hall]
  simp only [Asg.str, extend_strs]
  exact encode_get args k hk

/-! ## 8. Paths and linear constraints -/

namespace Tree

def paths : Tree α → List (List Lit × α)
  | .leaf a => [([], a)]
  | .node q yes no =>
      yes.paths.map (fun p => ((q, true) :: p.1, p.2)) ++ no.paths.map (fun p => ((q, false) :: p.1, p.2))

theorem mem_paths_eval (σ : Asg) (t : Tree α) :
    ∃ p ∈ t.paths, (∀ l ∈ p.1, l.1.holds σ = l.2) ∧ p.2 = t.eval σ := by
  induction t with
  | leaf a => exact ⟨([], a), by simp [paths], by simp, rfl⟩
  | node q yes no ihy ihn =>
    by_cases h : q.holds σ = true
    · obtain ⟨p, hp, hl, he⟩ := ihy
      refine ⟨((q, true) :: p.1, p.2), ?_, ?_, ?_⟩
      · simp only [paths, List.mem_append, List.mem_map]; exact Or.inl ⟨p, hp, rfl⟩
      · intro l hl'
        rcases List.mem_cons.1 hl' with rfl | hl''
        · exact h
        · exact hl l hl''
      · simp [eval, h, he]
    · obtain ⟨p, hp, hl, he⟩ := ihn
      refine ⟨((q, false) :: p.1, p.2), ?_, ?_, ?_⟩
      · simp only [paths, List.mem_append, List.mem_map]; exact Or.inr ⟨p, hp, rfl⟩
      · intro l hl'
        rcases List.mem_cons.1 hl' with rfl | hl''
        · simpa using h
        · exact hl l hl''
      · simp [eval, h, he]

end Tree

/-- The linear constraints of a definition: `q = Int.fdiv t k` is `t - k * q` between 0 and `k - 1`
    when `k > 0`, between `k + 1` and 0 when `k < 0`. -/
def defConstraints (d : Def) : List LinearCombo :=
  let r := d.t - d.k * LinearCombo.coordinate d.var
  if 0 < d.k then [r, -r + lc (d.k - 1)]
  else if d.k < 0 then [-r, r + lc (-d.k - 1)]
  else []

theorem defConstraints_holds {σ : Asg} {D : List Def} (h : Respects σ D) :
    ∀ d ∈ D, ∀ c ∈ defConstraints d, 0 ≤ c.eval σ.ints := by
  intro d hd c hc
  have hq := h d hd
  simp only [Asg.int] at hq
  have hr : (d.t - d.k * LinearCombo.coordinate d.var).eval σ.ints = Int.fmod (d.t.eval σ.ints) d.k := by
    simp [hq, Int.fmod_def]
  simp only [defConstraints] at hc
  split at hc
  · rename_i hk
    have h0 := Int.fmod_nonneg_of_pos (d.t.eval σ.ints) hk
    have h1 := Int.fmod_lt_of_pos (d.t.eval σ.ints) hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [hr]; exact h0
    · simp only [LinearCombo.add_eval, LinearCombo.neg_eval, lc_eval, hr]; omega
  · split at hc
    · rename_i _ hk
      have hneg : Int.fmod (d.t.eval σ.ints) d.k = -Int.fmod (-d.t.eval σ.ints) (-d.k) := by
        have := Int.neg_fmod_neg (-d.t.eval σ.ints) (-d.k)
        simp only [Int.neg_neg] at this
        exact this
      have hk' : 0 < -d.k := by omega
      have h0 := Int.fmod_nonneg_of_pos (-d.t.eval σ.ints) hk'
      have h1 := Int.fmod_lt_of_pos (-d.t.eval σ.ints) hk'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simp only [LinearCombo.neg_eval, hr, hneg]; omega
      · simp only [LinearCombo.add_eval, lc_eval, hr, hneg]; omega
    · simp at hc

end DiffProve.PySym

/-
  DiffProve.PyCheck
  -----------------
  The verified checker of Python evolutions, for the embedding of `Python.lean`.

  A `Problem` holds two programs, the endpoints that change, each with its intent (valid inputs,
  inputs left unchanged, optional output range, baseline range of V1 and exact output in the
  delta), and the endpoints that must not change. `Certified` states the obligations over every
  typed input: `CertifiedEvolution` of the contract of each changed endpoint, the baseline range,
  the tightness of the new upper bound, and the equality of the untouched endpoints.

  Each obligation is a query (`Q`), a boolean combination of intent expressions and of the results
  of both versions, whose value is `true` exactly on an input that violates it (or, for the
  effectiveness, that witnesses it). The query is executed symbolically (`PySym`) and every path of
  its tree that ends with `true` is a conjunction of linear and string constraints, decided by
  `PyLia.solve` and by `strConsistent`. Only the definitions of `x // k` that the constraints of a
  path depend on are added to them (`relevantDefs`); a model gets the other defined variables from
  their definitions (`extend`), and the search checks it on the whole tree.

  Main theorems:
    - `runQ_found`, `runQ_absent`: a found input makes the query true; an absent one means that the
      query is false on every typed input;
    - `check_certified`: when every obligation is proved, `Certified` holds;
    - `check_refuted`: a counterexample, or an ineffective change, refutes `Certified`;
    - `check_certified_iff`: without an `unsupported` obligation, all the obligations are proved
      exactly when `Certified` holds.
  An obligation is `unsupported` when the symbolic execution refuses a construct (a product of two
  variables, an ordering of strings, a comparison of two string parameters, a type error), or when
  the solver answers `unknown`. It is never a verdict.
-/

import DiffProve.PyLia
import DiffProve.Core

namespace DiffProve.PyCheck

open DiffProve.Python DiffProve.PySym DiffProve.PyLia
open Lean.Omega (LinearCombo IntList)

/-! ## 1. Search for an assignment that makes a tree true -/

/-- A string literal of a path: variable, literal, truth of the equality. -/
abbrev SLit := Nat × String × Bool

def strLits (p : List Lit) : List SLit :=
  p.filterMap fun
    | (.streq i s, b) => some (i, s, b)
    | _ => none

def intLits (p : List Lit) : List LinearCombo := p.filterMap litConstraint

/-- No variable is equal to two literals, or equal and different to the same one. -/
def strConsistent (ls : List SLit) : Bool :=
  ls.all fun l => !l.2.2 || ls.all fun m => m.1 != l.1 || (if m.2.2 then m.2.1 == l.2.1 else m.2.1 != l.2.1)

theorem strConsistent_of (σ : Asg) (ls : List SLit) (h : ∀ l ∈ ls, (σ.str l.1 == l.2.1) = l.2.2) :
    strConsistent ls = true := by
  unfold strConsistent
  rw [List.all_eq_true]
  intro l hl
  have hl' := h l hl
  cases hp : l.2.2
  · simp
  · rw [hp] at hl'
    have hls : σ.str l.1 = l.2.1 := beq_iff_eq.1 hl'
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
    intro m hm
    have hm' := h m hm
    by_cases hi : m.1 = l.1
    · rw [hi, hls] at hm'
      have : (m.1 != l.1) = false := by simp [hi]
      rw [this, Bool.false_or]
      cases hmp : m.2.2
      · rw [hmp] at hm'
        simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq]
        intro he
        rw [he] at hm'
        simp at hm'
      · rw [hmp] at hm'
        simp only [↓reduceIte]
        rw [beq_iff_eq] at hm' ⊢
        exact hm'.symm
    · simp [hi]

/-- A candidate assignment of the string variables: the literal they are equal to, or a string
    longer than every literal they differ from. -/
def strModel (ls : List SLit) : List String :=
  let n := (ls.map (·.1)).foldl max 0 + 1
  (List.range n).map fun i =>
    match ls.find? (fun l => l.1 == i && l.2.2) with
    | some l => l.2.1
    | none => String.join ((ls.filter (·.1 == i)).map (·.2.1)) ++ "#"

inductive Search where
  | found (σ : Asg)
  | absent
  | unknown (why : String)
  deriving Inhabited

def isTrue : SVal → Bool
  | .bool true => true
  | _ => false

def respectsB (D : List Def) (σ : Asg) : Bool :=
  D.all fun d => σ.int d.var == Int.fdiv (d.t.eval σ.ints) d.k

theorem respectsB_sound {D : List Def} {σ : Asg} (h : respectsB D σ = true) : Respects σ D := by
  intro d hd
  simp only [respectsB, List.all_eq_true, beq_iff_eq] at h
  exact h d hd

/-- The variables of a linear combination. -/
def varsOf (c : LinearCombo) : List Nat :=
  (List.range c.coeffs.length).filter fun i => c.coeffs.get i != 0

/-- The definitions that constraints over the variables `vs` depend on. The definitions are newest
    first, and each one depends on the variables of its term, which are older. -/
def relevantDefs (vs : List Nat) : List Def → List Def
  | [] => []
  | d :: D => if vs.contains d.var then d :: relevantDefs (vs ++ varsOf d.t) D else relevantDefs vs D

theorem mem_relevantDefs {vs : List Nat} {d : Def} {D : List Def} (h : d ∈ relevantDefs vs D) : d ∈ D := by
  induction D generalizing vs with
  | nil => cases h
  | cons e E ih =>
    simp only [relevantDefs] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h')
    · exact List.mem_cons_of_mem _ (ih h)

/-- A path that ends with `true`: `absent` when its constraints, with the definitions that they
    depend on, have no solution; otherwise an assignment built from a model, with every defined
    variable set to its definition (the caller checks it). -/
def checkPath (D : List Def) (p : List Lit × SVal) : Search :=
  if !isTrue p.2 then .absent
  else
    let sl := strLits p.1
    if !strConsistent sl then .absent
    else
      let cs := intLits p.1
      match solve (cs ++ (relevantDefs (cs.flatMap varsOf) D).flatMap defConstraints) with
      | .unsat => .absent
      | .unknown r => .unknown r
      | .sat v => .found (extend { ints := v, strs := strModel sl } D)

def searchGo (D : List Def) (t : Tree SVal) (unk : Option String) : List (List Lit × SVal) → Search
  | [] => match unk with
    | some r => .unknown r
    | none => .absent
  | p :: ps =>
    match checkPath D p with
    | .found σ =>
      if respectsB D σ && isTrue (t.eval σ) then .found σ
      else searchGo D t (some (unk.getD "a model of a path did not check")) ps
    | .unknown r => searchGo D t (some (unk.getD r)) ps
    | .absent => searchGo D t unk ps

/-- An assignment that respects the definitions and makes the tree true, or `absent`. -/
def search (D : List Def) (t : Tree SVal) : Search := searchGo D t none t.paths

theorem searchGo_found {D : List Def} {t : Tree SVal} {unk : Option String} {ps : List (List Lit × SVal)}
    {σ : Asg} (h : searchGo D t unk ps = .found σ) : Respects σ D ∧ isTrue (t.eval σ) = true := by
  induction ps generalizing unk with
  | nil => simp only [searchGo] at h; split at h <;> cases h
  | cons p ps ih =>
    simp only [searchGo] at h
    split at h
    · split at h
      · cases h
        rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact ⟨respectsB_sound hc.1, hc.2⟩
      · exact ih h
    · exact ih h
    · exact ih h

theorem searchGo_some (D : List Def) (t : Tree SVal) (u : String) (ps : List (List Lit × SVal)) :
    searchGo D t (some u) ps ≠ .absent := by
  induction ps generalizing u with
  | nil => simp [searchGo]
  | cons p ps ih =>
    simp only [searchGo]
    split
    · split
      · simp
      · exact ih _
    · exact ih _
    · exact ih _

theorem searchGo_absent {D : List Def} {t : Tree SVal} {unk : Option String} {ps : List (List Lit × SVal)}
    (h : searchGo D t unk ps = .absent) : ∀ p ∈ ps, checkPath D p = .absent := by
  induction ps generalizing unk with
  | nil => intro p hp; cases hp
  | cons p ps ih =>
    simp only [searchGo] at h
    intro q hq
    split at h
    · split at h
      · cases h
      · exact absurd h (searchGo_some D t _ ps)
    · exact absurd h (searchGo_some D t _ ps)
    · rename_i hp
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact hp
      · exact ih h q hq'

theorem search_found {D : List Def} {t : Tree SVal} {σ : Asg} (h : search D t = .found σ) :
    Respects σ D ∧ isTrue (t.eval σ) = true := searchGo_found h

theorem search_absent {D : List Def} {t : Tree SVal} (h : search D t = .absent) (σ : Asg)
    (hσ : Respects σ D) : isTrue (t.eval σ) = false := by
  obtain ⟨p, hp, hlits, heval⟩ := Tree.mem_paths_eval σ t
  have hc := searchGo_absent h p hp
  rw [← heval]
  simp only [checkPath] at hc
  split at hc
  · rename_i hnt; simpa using hnt
  · exfalso
    split at hc
    · rename_i hns
      have : strConsistent (strLits p.1) = true := by
        apply strConsistent_of σ
        intro l hl
        simp only [strLits, List.mem_filterMap] at hl
        obtain ⟨⟨a, b⟩, hab, he⟩ := hl
        cases a <;> simp at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        simpa [Atom.holds] using hlits _ hab
      simp [this] at hns
    · split at hc
      · rename_i hs
        refine solve_unsat hs ⟨σ.ints, fun c hc' => ?_⟩
        rcases List.mem_append.1 hc' with hi | hd
        · simp only [intLits, List.mem_filterMap] at hi
          obtain ⟨l, hl, hlc⟩ := hi
          exact litConstraint_holds (hlits l hl) hlc
        · simp only [List.mem_flatMap] at hd
          obtain ⟨d, hd, hcd⟩ := hd
          exact defConstraints_holds hσ d (mem_relevantDefs hd) c hcd
      · cases hc
      · cases hc

/-! ## 2. Queries -/

/-- An endpoint: its parameters, and its index in each program. -/
structure Endpoint where
  params : List (String × Ty)
  j1 : Nat
  j2 : Nat
  deriving Repr, Inhabited

/-- A boolean combination of intent expressions and of the results of both versions. -/
inductive Q where
  | intent (e : Expr)
  | out1
  | out2
  | lit (v : Val)
  | not (a : Q)
  | and (a b : Q)
  | or (a b : Q)
  | cmp (op : CmpOp) (a b : Q)
  deriving Inhabited

/-- The value of a query, in the local variables `env` of the endpoint. -/
def Q.evalEnv (p1 p2 : Prog) (ep : Endpoint) (env : Env) : Q → Option Val
  | .intent e => evalExpr [] env e
  | .out1 => p1.call ep.j1 (env.map Prod.snd)
  | .out2 => p2.call ep.j2 (env.map Prod.snd)
  | .lit v => some v
  | .not a => notOp (a.evalEnv p1 p2 ep env)
  | .and a b => boolOp (· && ·) (a.evalEnv p1 p2 ep env) (b.evalEnv p1 p2 ep env)
  | .or a b => boolOp (· || ·) (a.evalEnv p1 p2 ep env) (b.evalEnv p1 p2 ep env)
  | .cmp op a b => cmpVal op (a.evalEnv p1 p2 ep env) (b.evalEnv p1 p2 ep env)

/-- The value of a query on an input. -/
def Q.eval (p1 p2 : Prog) (ep : Endpoint) (args : List Val) (q : Q) : Option Val :=
  q.evalEnv p1 p2 ep ((ep.params.map Prod.fst).zip args)

def litSVal : Val → SVal
  | .int n => .int (lc n)
  | .bool b => .bool b
  | .str s => .str (.lit s)

def Q.sym (sfs1 sfs2 : List SymFn) (ep : Endpoint) (ctx : List Lit) (env : SEnv) : Q → SymM (Tree SVal)
  | .intent e => symExpr [] ctx env e
  | .out1 => Prog.symCall sfs1 ep.j1 ctx (env.map Prod.snd)
  | .out2 => Prog.symCall sfs2 ep.j2 ctx (env.map Prod.snd)
  | .lit v => pure (.leaf (litSVal v))
  | .not a => lift1 ctx symNot (a.sym sfs1 sfs2 ep ctx env)
  | .and a b => lift2 ctx (symBool (· && ·)) (a.sym sfs1 sfs2 ep ctx env) (b.sym sfs1 sfs2 ep ctx env)
  | .or a b => lift2 ctx (symBool (· || ·)) (a.sym sfs1 sfs2 ep ctx env) (b.sym sfs1 sfs2 ep ctx env)
  | .cmp op a b => lift2 ctx (symCmp op) (a.sym sfs1 sfs2 ep ctx env) (b.sym sfs1 sfs2 ep ctx env)

theorem denEnv_snd (σ : Asg) (env : SEnv) :
    (env.map Prod.snd).map (SVal.den σ) = (denEnv σ env).map Prod.snd := by
  simp [denEnv]

theorem Q.sym_sound (p1 p2 : Prog) (ep : Endpoint) (ctx : List Lit) (env : SEnv) (q : Q) :
    Computes ctx (q.sym (Prog.symSems p1) (Prog.symSems p2) ep ctx env)
      fun σ => q.evalEnv p1 p2 ep (denEnv σ env) := by
  induction q with
  | intent e => exact symExpr_sound FnsOK.nil ctx env e
  | out1 =>
    refine sound_mono (symCall_sound p1 ep.j1 ctx (env.map Prod.snd)) fun t σ h hc => ?_
    simp only [Q.evalEnv, ← denEnv_snd]; exact h hc
  | out2 =>
    refine sound_mono (symCall_sound p2 ep.j2 ctx (env.map Prod.snd)) fun t σ h hc => ?_
    simp only [Q.evalEnv, ← denEnv_snd]; exact h hc
  | lit v => exact sound_pure fun σ _ => by cases v <;> simp [Q.evalEnv, litSVal, SVal.den, SStr.den, Tree.eval]
  | not a ih => exact lift1_sound symNot_ok ih
  | and a b iha ihb => exact lift2_sound (symBool_ok _) iha ihb
  | or a b iha ihb => exact lift2_sound (symBool_ok _) iha ihb
  | cmp op a b iha ihb => exact lift2_sound (symCmp_ok op) iha ihb

/-- The symbolic execution of a query over the parameters of its endpoint. -/
def Q.run (p1 p2 : Prog) (ep : Endpoint) (q : Q) : Except String (Tree SVal × St) :=
  ((initEnv 0 ep.params).bindM [] fun ctx env => q.sym (Prog.symSems p1) (Prog.symSems p2) ep ctx env)
    { next := ep.params.length }

theorem Q.run_sound {p1 p2 : Prog} {ep : Endpoint} {q : Q} {t : Tree SVal} {s : St}
    (h : q.run p1 p2 ep = .ok (t, s)) (σ : Asg) (hσ : Respects σ s.defs) :
    q.eval p1 p2 ep (decode σ 0 ep.params) = some ((t.eval σ).den σ) := by
  have hs := Tree.bindM_sound (initEnv 0 ep.params) [] (R := fun (env : SEnv) (v : SVal) (σ : Asg) =>
      q.evalEnv p1 p2 ep (denEnv σ env) = some (v.den σ)) fun ctx env => Q.sym_sound p1 p2 ep ctx env q
  have := (hs _ t s h).2 σ hσ (holds_nil σ)
  simp only [Q.eval, ← initEnv_eval]
  exact this

def runQ (p1 p2 : Prog) (ep : Endpoint) (q : Q) : Search :=
  match q.run p1 p2 ep with
  | .error e => .unknown e
  | .ok (t, s) => if wfDefs ep.params.length s.defs then search s.defs t else .unknown "ill-formed definitions"

theorem runQ_found {p1 p2 : Prog} {ep : Endpoint} {q : Q} {σ : Asg} (h : runQ p1 p2 ep q = .found σ) :
    q.eval p1 p2 ep (decode σ 0 ep.params) = some (.bool true) := by
  simp only [runQ] at h
  split at h
  · cases h
  · rename_i t s hrun
    split at h
    · obtain ⟨hσ, ht⟩ := search_found h
      rw [Q.run_sound hrun σ hσ]
      revert ht
      cases t.eval σ <;> simp [isTrue, SVal.den]
      rename_i b
      cases b <;> simp
    · cases h

theorem runQ_absent {p1 p2 : Prog} {ep : Endpoint} {q : Q} (h : runQ p1 p2 ep q = .absent)
    (x : List Val) (hx : Typed ep.params x) : ∃ v, q.eval p1 p2 ep x = some v ∧ v ≠ .bool true := by
  simp only [runQ] at h
  split at h
  · cases h
  · rename_i t s hrun
    split at h
    · rename_i hwf
      obtain ⟨hresp, hdec⟩ := decode_extend ep.params x hx s.defs hwf
      have hf := search_absent h _ hresp
      have := Q.run_sound hrun _ hresp
      rw [hdec] at this
      refine ⟨_, this, fun he => ?_⟩
      revert hf
      cases hv : t.eval (extend (encode x) s.defs) <;> simp_all [isTrue, SVal.den]
    · cases h

/-! ## 3. Contracts and obligations -/

/-- An endpoint that changes, with its intent. -/
structure Change where
  ep        : Endpoint
  valid     : Expr
  unchanged : Expr
  range     : Option (Int × Int) := none
  baseline  : Option (Int × Int) := none
  exact     : Option Expr := none
  deriving Inhabited

structure Problem where
  prog1     : Prog
  prog2     : Prog
  changes   : List Change
  untouched : List Endpoint
  deriving Inhabited

def InRange : Option (Int × Int) → Option Val → Prop
  | none, _ => True
  | some (lo, hi), out => ∃ n, out = some (.int n) ∧ lo ≤ n ∧ n ≤ hi

/-- The exact output in the delta, when the intent gives one. -/
def ExactOK (c : Change) (x : List Val) (out : Option Val) : Prop :=
  ∀ e, c.exact = some e → evalOn c.ep.params x c.unchanged = some (.bool false) → out = evalOn c.ep.params x e

/-- The contract of a changed endpoint, over its typed inputs. -/
def Change.contract (p1 p2 : Prog) (c : Change) : DiffContract (List Val) (Option Val) where
  v1 x := p1.call c.ep.j1 x
  v2 x := p2.call c.ep.j2 x
  validInput x := Typed c.ep.params x ∧ evalOn c.ep.params x c.valid = some (.bool true)
  inDelta x := evalOn c.ep.params x c.unchanged = some (.bool false)
  specV2 x out := InRange c.range out ∧ ExactOK c x out

structure ChangeCertified (p1 p2 : Prog) (c : Change) : Prop where
  evolution : CertifiedEvolution (c.contract p1 p2)
  baseline  : ∀ x, (c.contract p1 p2).validInput x → InRange c.baseline ((c.contract p1 p2).v1 x)
  tight     : ∀ lo hi, c.range = some (lo, hi) → ∃ x, (c.contract p1 p2).validInput x ∧
    (c.contract p1 p2).inDelta x ∧ (c.contract p1 p2).v2 x = some (.int hi) ∧
    (c.contract p1 p2).v1 x ≠ (c.contract p1 p2).v2 x

def Certified (P : Problem) : Prop :=
  (∀ c ∈ P.changes, ChangeCertified P.prog1 P.prog2 c) ∧
  (∀ e ∈ P.untouched, ∀ x, Typed e.params x → P.prog1.call e.j1 x = P.prog2.call e.j2 x)

def le (a b : Q) : Q := .cmp .le a b

/-- The output is in the range. -/
def rangeQ (out : Q) : Option (Int × Int) → Q
  | none => .lit (.bool true)
  | some (lo, hi) => .and (le (.lit (.int lo)) out) (le out (.lit (.int hi)))

def Change.exactQ (c : Change) : Q :=
  match c.exact with
  | none => Q.lit (.bool true)
  | some e => .or (.intent c.unchanged) (.cmp .eq .out2 (.intent e))

def Change.rangeViolQ (c : Change) : Q := .and (.intent c.valid) (.not (rangeQ .out2 c.range))

def Change.exactViolQ (c : Change) : Q := .and (.intent c.valid) (.not c.exactQ)

def Change.baselineQ (c : Change) : Q := .and (.intent c.valid) (.not (rangeQ .out1 c.baseline))

def Change.effectQ (c : Change) : Q :=
  let reaches := match c.range with
    | none => Q.lit (.bool true)
    | some (_, hi) => .cmp .eq .out2 (.lit (.int hi))
  .and (.intent c.valid) (.and (.not (.intent c.unchanged)) (.and (.cmp .ne .out1 .out2) reaches))

def Change.regressionQ (c : Change) : Q :=
  .and (.intent c.valid) (.and (.intent c.unchanged) (.cmp .ne .out1 .out2))

def untouchedQ : Q := .cmp .ne .out1 .out2

/-! ### Values of the queries -/

theorem boolOp_some {f : Bool → Bool → Bool} {a b : Option Val} {v : Val} (h : boolOp f a b = some v) :
    ∃ x y, a = some (.bool x) ∧ b = some (.bool y) ∧ v = .bool (f x y) := by
  match a, b, h with
  | some (.bool x), some (.bool y), h => exact ⟨x, y, rfl, rfl, (Option.some.inj h).symm⟩

theorem notOp_some {a : Option Val} {v : Val} (h : notOp a = some v) : ∃ x, a = some (.bool x) ∧ v = .bool !x := by
  match a, h with
  | some (.bool x), h => exact ⟨x, rfl, (Option.some.inj h).symm⟩

/-- A comparison has a value only on two values of the same type; `!=` is then the inequality. -/
theorem cmpVal_ne_some {a b : Option Val} {v : Val} (h : cmpVal .ne a b = some v) :
    ∃ u w, a = some u ∧ b = some w ∧ v = .bool (decide (u ≠ w)) := by
  match a, b, h with
  | some (.int x), some (.int y), h =>
    refine ⟨_, _, rfl, rfl, ?_⟩; simp [cmpVal, CmpOp.onInt] at h; subst h; simp
  | some (.str x), some (.str y), h =>
    refine ⟨_, _, rfl, rfl, ?_⟩; simp [cmpVal, CmpOp.onStr] at h; subst h; simp
  | some (.bool x), some (.bool y), h =>
    refine ⟨_, _, rfl, rfl, ?_⟩; simp [cmpVal] at h; subst h; cases x <;> cases y <;> simp

theorem cmpVal_eq_some {a b : Option Val} {v : Val} (h : cmpVal .eq a b = some v) :
    ∃ u w, a = some u ∧ b = some w ∧ v = .bool (decide (u = w)) := by
  match a, b, h with
  | some (.int x), some (.int y), h =>
    refine ⟨_, _, rfl, rfl, ?_⟩; simp [cmpVal, CmpOp.onInt] at h; subst h; simp
  | some (.str x), some (.str y), h =>
    refine ⟨_, _, rfl, rfl, ?_⟩; simp [cmpVal, CmpOp.onStr] at h; subst h; simp
  | some (.bool x), some (.bool y), h =>
    refine ⟨_, _, rfl, rfl, ?_⟩; simp [cmpVal] at h; subst h; cases x <;> cases y <;> simp

theorem cmpVal_le_some {a b : Option Val} {v : Val} (h : cmpVal .le a b = some v) :
    (∃ x y, a = some (.int x) ∧ b = some (.int y) ∧ v = .bool (decide (x ≤ y))) ∨
    (∃ x y, a = some (.str x) ∧ b = some (.str y) ∧ v = .bool (decide (x ≤ y))) := by
  match a, b, h with
  | some (.int x), some (.int y), h => left; exact ⟨x, y, rfl, rfl, by simp [cmpVal, CmpOp.onInt] at h; exact h.symm⟩
  | some (.str x), some (.str y), h => right; exact ⟨x, y, rfl, rfl, by simp [cmpVal, CmpOp.onStr] at h; exact h.symm⟩
  | some (.bool x), some (.bool y), h => simp [cmpVal] at h

theorem rangeQ_eval {p1 p2 : Prog} {ep : Endpoint} {env : Env} {out : Q} {r : Option (Int × Int)} {b : Bool}
    (h : (rangeQ out r).evalEnv p1 p2 ep env = some (.bool b)) :
    (b = true ↔ InRange r (out.evalEnv p1 p2 ep env)) := by
  cases r with
  | none => simp [rangeQ, Q.evalEnv] at h; subst h; simp [InRange]
  | some lh =>
    obtain ⟨lo, hi⟩ := lh
    simp only [rangeQ, Q.evalEnv, le] at h
    obtain ⟨x, y, hx, hy, hb⟩ := boolOp_some h
    simp only [Val.bool.injEq] at hb
    subst hb
    rcases cmpVal_le_some hx with ⟨a, n, ha, hn, hxv⟩ | ⟨a, n, ha, _, _⟩
    · rcases cmpVal_le_some hy with ⟨m, c, hm, hc, hyv⟩ | ⟨m, c, hm, _, _⟩
      · simp only [Option.some.injEq, Val.int.injEq] at ha hc
        rw [hn] at hm
        simp only [Option.some.injEq, Val.int.injEq] at hm
        simp only [Val.bool.injEq] at hxv hyv
        subst ha hc hm hxv hyv
        simp [InRange, hn]
      · rw [hn] at hm; simp at hm
    · simp at ha


/-! ### The queries in terms of the contract -/

theorem zip_snd {names : List String} {x : List Val} (h : names.length = x.length) :
    (names.zip x).map Prod.snd = x := by
  induction names generalizing x with
  | nil => cases x <;> simp_all
  | cons n ns ih => cases x <;> simp_all

theorem out1_eval {p1 p2 : Prog} {ep : Endpoint} {x : List Val} (hx : Typed ep.params x) :
    Q.out1.eval p1 p2 ep x = p1.call ep.j1 x := by
  simp [Q.eval, Q.evalEnv, zip_snd (by simpa using hx.length : (ep.params.map Prod.fst).length = x.length)]

theorem out2_eval {p1 p2 : Prog} {ep : Endpoint} {x : List Val} (hx : Typed ep.params x) :
    Q.out2.eval p1 p2 ep x = p2.call ep.j2 x := by
  simp [Q.eval, Q.evalEnv, zip_snd (by simpa using hx.length : (ep.params.map Prod.fst).length = x.length)]

theorem cmpVal_ne_iff {a b : Option Val} {r : Bool} (h : cmpVal .ne a b = some (.bool r)) :
    (r = true ↔ a ≠ b) := by
  obtain ⟨u, w, rfl, rfl, hv⟩ := cmpVal_ne_some h
  simp only [Val.bool.injEq] at hv
  subst hv
  simp

theorem cmpVal_eq_iff {a b : Option Val} {r : Bool} (h : cmpVal .eq a b = some (.bool r)) :
    (r = true ↔ a = b) := by
  obtain ⟨u, w, rfl, rfl, hv⟩ := cmpVal_eq_some h
  simp only [Val.bool.injEq] at hv
  subst hv
  simp

theorem exactQ_eval {p1 p2 : Prog} {c : Change} {env : Env} {b : Bool}
    (h : c.exactQ.evalEnv p1 p2 c.ep env = some (.bool b)) :
    (b = true ↔ ∀ e, c.exact = some e → evalExpr [] env c.unchanged = some (.bool false) →
      Q.out2.evalEnv p1 p2 c.ep env = evalExpr [] env e) := by
  unfold Change.exactQ at h
  split at h
  · rename_i hn
    simp [Q.evalEnv] at h
    subst h
    simp [hn]
  · rename_i e he
    simp only [Q.evalEnv] at h
    obtain ⟨u, w, hu, hw, hb⟩ := boolOp_some h
    simp only [Val.bool.injEq] at hb
    subst hb
    have hw' := cmpVal_eq_iff hw
    simp only [he, Option.some.injEq, forall_eq', hu, Q.evalEnv] at hw' ⊢
    cases u <;> simp [hw']

/-- The value of each query is a boolean, which is `true` exactly when the input violates the
    obligation (or, for the effectiveness, witnesses it). -/
structure Means (v : Option Val) (P : Prop) : Prop where
  isBool : ∃ b, v = some (.bool b)
  iff    : v = some (.bool true) ↔ P

theorem valid_iff {c : Change} {p1 p2 : Prog} {x : List Val} (hx : Typed c.ep.params x) {a : Bool}
    (h : evalOn c.ep.params x c.valid = some (.bool a)) :
    (a = true ↔ (c.contract p1 p2).validInput x) := by
  simp [Change.contract, hx, h]

theorem rangeViolQ_means {p1 p2 : Prog} {c : Change} {x : List Val} (hx : Typed c.ep.params x) {v : Val}
    (h : c.rangeViolQ.eval p1 p2 c.ep x = some v) :
    Means (some v) ((c.contract p1 p2).validInput x ∧ ¬ InRange c.range ((c.contract p1 p2).v2 x)) := by
  simp only [Change.rangeViolQ, Q.eval, Q.evalEnv] at h
  obtain ⟨a, n, ha, hn, rfl⟩ := boolOp_some h
  obtain ⟨r, hr, hnr⟩ := notOp_some hn
  simp only [Val.bool.injEq] at hnr
  subst hnr
  have hva := valid_iff (p1 := p1) (p2 := p2) hx ha
  have hra := rangeQ_eval hr
  have ho2 := out2_eval (p1 := p1) (p2 := p2) hx
  simp only [Q.eval] at ho2
  rw [ho2] at hra
  refine ⟨⟨_, rfl⟩, ?_⟩
  simp only [Change.contract] at hva ⊢
  simp only [Option.some.injEq, Val.bool.injEq]
  rw [← hra]
  cases a <;> cases r <;> simp_all

theorem exactViolQ_means {p1 p2 : Prog} {c : Change} {x : List Val} (hx : Typed c.ep.params x) {v : Val}
    (h : c.exactViolQ.eval p1 p2 c.ep x = some v) :
    Means (some v) ((c.contract p1 p2).validInput x ∧ ¬ ExactOK c x ((c.contract p1 p2).v2 x)) := by
  simp only [Change.exactViolQ, Q.eval, Q.evalEnv] at h
  obtain ⟨a, n, ha, hn, rfl⟩ := boolOp_some h
  obtain ⟨e, he, hne⟩ := notOp_some hn
  simp only [Val.bool.injEq] at hne
  subst hne
  have hva := valid_iff (p1 := p1) (p2 := p2) hx ha
  have hea := exactQ_eval he
  have ho2 := out2_eval (p1 := p1) (p2 := p2) hx
  simp only [Q.eval] at ho2
  rw [ho2] at hea
  refine ⟨⟨_, rfl⟩, ?_⟩
  simp only [Change.contract, ExactOK, evalOn] at hva ⊢
  simp only [Option.some.injEq, Val.bool.injEq]
  rw [← hea]
  cases a <;> cases e <;> simp_all

theorem baselineQ_means {p1 p2 : Prog} {c : Change} {x : List Val} (hx : Typed c.ep.params x) {v : Val}
    (h : c.baselineQ.eval p1 p2 c.ep x = some v) :
    Means (some v) ((c.contract p1 p2).validInput x ∧ ¬ InRange c.baseline ((c.contract p1 p2).v1 x)) := by
  simp only [Change.baselineQ, Q.eval, Q.evalEnv] at h
  obtain ⟨a, n, ha, hn, rfl⟩ := boolOp_some h
  obtain ⟨r, hr, hnr⟩ := notOp_some hn
  simp only [Val.bool.injEq] at hnr
  subst hnr
  have hva := valid_iff (p1 := p1) (p2 := p2) hx ha
  have hra := rangeQ_eval hr
  have ho1 := out1_eval (p1 := p1) (p2 := p2) hx
  simp only [Q.eval] at ho1
  rw [ho1] at hra
  refine ⟨⟨_, rfl⟩, ?_⟩
  simp only [Change.contract] at hva ⊢
  simp only [Option.some.injEq, Val.bool.injEq]
  rw [← hra]
  cases a <;> cases r <;> simp_all

/-- The effectiveness, with the new upper bound reached when the intent has a range. -/
def Reaches (c : Change) (out : Option Val) : Prop :=
  ∀ lo hi, c.range = some (lo, hi) → out = some (.int hi)

theorem effectQ_means {p1 p2 : Prog} {c : Change} {x : List Val} (hx : Typed c.ep.params x) {v : Val}
    (h : c.effectQ.eval p1 p2 c.ep x = some v) :
    Means (some v) ((c.contract p1 p2).validInput x ∧ (c.contract p1 p2).inDelta x ∧
      (c.contract p1 p2).v1 x ≠ (c.contract p1 p2).v2 x ∧ Reaches c ((c.contract p1 p2).v2 x)) := by
  have ho1 := out1_eval (p1 := p1) (p2 := p2) hx
  have ho2 := out2_eval (p1 := p1) (p2 := p2) hx
  simp only [Q.eval, Q.evalEnv] at ho1 ho2
  unfold Change.effectQ at h
  simp only [Q.eval, Q.evalEnv] at h
  obtain ⟨a, n, ha, hn, rfl⟩ := boolOp_some h
  obtain ⟨u', m, hu', hm, hre⟩ := boolOp_some hn
  simp only [Val.bool.injEq] at hre
  subst hre
  obtain ⟨u, hu, hnu⟩ := notOp_some hu'
  simp only [Val.bool.injEq] at hnu
  subst hnu
  obtain ⟨d, t, hd, ht, hre'⟩ := boolOp_some hm
  simp only [Val.bool.injEq] at hre'
  subst hre'
  have hva := valid_iff (p1 := p1) (p2 := p2) hx ha
  have hda := cmpVal_ne_iff hd
  rw [ho1, ho2] at hda
  have hta : t = true ↔ Reaches c (p2.call c.ep.j2 x) := by
    unfold Reaches
    split at ht
    · rename_i hnone
      simp [Q.evalEnv] at ht
      subst ht
      simp [hnone]
    · rename_i lo hi hr
      simp only [Q.evalEnv] at ht
      have := cmpVal_eq_iff ht
      rw [ho2] at this
      simp [hr, this]
  refine ⟨⟨_, rfl⟩, ?_⟩
  simp only [Change.contract] at hva hda hta ⊢
  simp only [Option.some.injEq, Val.bool.injEq]
  rw [← hda, ← hta]
  simp only [evalOn] at hva ⊢
  rw [hu]
  cases a <;> cases u <;> cases d <;> cases t <;> simp_all

theorem regressionQ_means {p1 p2 : Prog} {c : Change} {x : List Val} (hx : Typed c.ep.params x) {v : Val}
    (h : c.regressionQ.eval p1 p2 c.ep x = some v) :
    Means (some v) ((c.contract p1 p2).validInput x ∧ ¬ (c.contract p1 p2).inDelta x ∧
      (c.contract p1 p2).v1 x ≠ (c.contract p1 p2).v2 x) := by
  have ho1 := out1_eval (p1 := p1) (p2 := p2) hx
  have ho2 := out2_eval (p1 := p1) (p2 := p2) hx
  simp only [Q.eval, Q.evalEnv] at ho1 ho2
  simp only [Change.regressionQ, Q.eval, Q.evalEnv] at h
  obtain ⟨a, n, ha, hn, rfl⟩ := boolOp_some h
  obtain ⟨u, d, hu, hd, hre⟩ := boolOp_some hn
  simp only [Val.bool.injEq] at hre
  subst hre
  have hva := valid_iff (p1 := p1) (p2 := p2) hx ha
  have hda := cmpVal_ne_iff hd
  rw [ho1, ho2] at hda
  refine ⟨⟨_, rfl⟩, ?_⟩
  simp only [Change.contract] at hva hda ⊢
  simp only [Option.some.injEq, Val.bool.injEq]
  rw [← hda]
  simp only [evalOn] at hva ⊢
  rw [hu]
  cases a <;> cases u <;> cases d <;> simp_all

theorem untouchedQ_means {p1 p2 : Prog} {e : Endpoint} {x : List Val} (hx : Typed e.params x) {v : Val}
    (h : untouchedQ.eval p1 p2 e x = some v) : Means (some v) (p1.call e.j1 x ≠ p2.call e.j2 x) := by
  have ho1 := out1_eval (p1 := p1) (p2 := p2) hx
  have ho2 := out2_eval (p1 := p1) (p2 := p2) hx
  simp only [Q.eval] at ho1 ho2
  simp only [untouchedQ, Q.eval, Q.evalEnv] at h
  obtain ⟨u, w, hu, hw, rfl⟩ := cmpVal_ne_some h
  refine ⟨⟨_, rfl⟩, ?_⟩
  simp only [Q.evalEnv] at ho1 ho2
  rw [ho1] at hu
  rw [ho2] at hw
  simp [hu, hw]

/-! ### From the searches to the obligations -/

/-- A query searched with `runQ`: `absent` makes its property false on every typed input, `found`
    gives a typed input where it holds. -/
theorem query_absent {p1 p2 : Prog} {ep : Endpoint} {q : Q} {P : List Val → Prop}
    (hm : ∀ x v, Typed ep.params x → q.eval p1 p2 ep x = some v → Means (some v) (P x))
    (h : runQ p1 p2 ep q = .absent) : ∀ x, Typed ep.params x → ¬ P x := by
  intro x hx hp
  obtain ⟨v, hv, hne⟩ := runQ_absent h x hx
  have := (hm x v hx hv).iff.2 hp
  simp only [Option.some.injEq] at this
  exact hne this

theorem query_found {p1 p2 : Prog} {ep : Endpoint} {q : Q} {P : List Val → Prop}
    (hm : ∀ x v, Typed ep.params x → q.eval p1 p2 ep x = some v → Means (some v) (P x))
    {σ : Asg} (h : runQ p1 p2 ep q = .found σ) : Typed ep.params (decode σ 0 ep.params) ∧ P (decode σ 0 ep.params) := by
  have hx := decode_typed σ ep.params 0
  have ht := runQ_found h
  exact ⟨hx, (hm _ _ hx ht).iff.1 rfl⟩

/-! ## 4. The checker -/

inductive Status where
  | proved
  /-- The effectiveness is proved by this input. -/
  | witness (x : List Val)
  | counterexample (x : List Val)
  | ineffective
  | unsupported (why : String)
  deriving Inhabited

def Status.ok : Status → Bool
  | .proved | .witness _ => true
  | _ => false

def Status.refutes : Status → Bool
  | .counterexample _ | .ineffective => true
  | _ => false

def Status.isUnsupported : Status → Bool
  | .unsupported _ => true
  | _ => false

theorem Status.trichotomy (s : Status) : s.ok = true ∨ s.refutes = true ∨ s.isUnsupported = true := by
  cases s <;> simp [ok, refutes, isUnsupported]

def forallStatus (ps : List (String × Ty)) : Search → Status
  | .absent => .proved
  | .found σ => .counterexample (decode σ 0 ps)
  | .unknown r => .unsupported r

def existsStatus (ps : List (String × Ty)) : Search → Status
  | .found σ => .witness (decode σ 0 ps)
  | .absent => .ineffective
  | .unknown r => .unsupported r

/-- The output range and the exact output (together, the safety), the baseline range, the
    effectiveness and the non-regression of a changed endpoint. -/
def checkChange (p1 p2 : Prog) (c : Change) : List Status :=
  [forallStatus c.ep.params (runQ p1 p2 c.ep c.rangeViolQ),
   forallStatus c.ep.params (runQ p1 p2 c.ep c.exactViolQ),
   forallStatus c.ep.params (runQ p1 p2 c.ep c.baselineQ),
   existsStatus c.ep.params (runQ p1 p2 c.ep c.effectQ),
   forallStatus c.ep.params (runQ p1 p2 c.ep c.regressionQ)]

def checkUntouched (p1 p2 : Prog) (e : Endpoint) : Status :=
  forallStatus e.params (runQ p1 p2 e untouchedQ)

/-- The status of every obligation. -/
def check (P : Problem) : List Status :=
  (P.changes.flatMap (checkChange P.prog1 P.prog2)) ++ P.untouched.map (checkUntouched P.prog1 P.prog2)

/-- Every obligation is proved. -/
def certifies (P : Problem) : Bool := (check P).all Status.ok

theorem forall_ok {ps : List (String × Ty)} {s : Search} (h : (forallStatus ps s).ok = true) : s = .absent := by
  cases s <;> simp_all [forallStatus, Status.ok]

theorem exists_ok {ps : List (String × Ty)} {s : Search} (h : (existsStatus ps s).ok = true) :
    ∃ σ, s = .found σ := by
  cases s <;> simp_all [existsStatus, Status.ok]

theorem checkChange_certified {p1 p2 : Prog} {c : Change} (h : ∀ s ∈ checkChange p1 p2 c, s.ok = true) :
    ChangeCertified p1 p2 c := by
  simp only [checkChange, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨hs, hx, hb, he, hr⟩ := h
  have hrange := query_absent (fun x v hx hv => rangeViolQ_means hx hv) (forall_ok hs)
  have hexact := query_absent (fun x v hx hv => exactViolQ_means hx hv) (forall_ok hx)
  have hbase := query_absent (fun x v hx hv => baselineQ_means hx hv) (forall_ok hb)
  obtain ⟨σ, hσ⟩ := exists_ok he
  have heff := query_found (fun x v hx hv => effectQ_means (p1 := p1) (p2 := p2) hx hv) hσ
  have hreg := query_absent (fun x v hx hv => regressionQ_means hx hv) (forall_ok hr)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨Classical.byContradiction fun hn => hrange x hx.1 ⟨hx, hn⟩,
      Classical.byContradiction fun hn => hexact x hx.1 ⟨hx, hn⟩⟩
  · exact ⟨_, heff.2.1, heff.2.2.1, heff.2.2.2.1⟩
  · intro x hx hd
    have := hreg x hx.1
    exact Classical.byContradiction fun hn => this ⟨hx, hd, hn⟩
  · intro x hx
    exact Classical.byContradiction fun hn => hbase x hx.1 ⟨hx, hn⟩
  · intro lo hi hr
    exact ⟨_, heff.2.1, heff.2.2.1, heff.2.2.2.2 lo hi hr, heff.2.2.2.1⟩

theorem checkChange_refuted {p1 p2 : Prog} {c : Change} {s : Status} (hs : s ∈ checkChange p1 p2 c)
    (hr : s.refutes = true) : ¬ ChangeCertified p1 p2 c := by
  intro hc
  simp only [checkChange, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · cases h : runQ p1 p2 c.ep c.rangeViolQ <;> simp [h, forallStatus, Status.refutes] at hr
    obtain ⟨hx, hv, hn⟩ := query_found (fun x v hx hv => rangeViolQ_means hx hv) h
    exact hn (hc.evolution.safety _ hv).1
  · cases h : runQ p1 p2 c.ep c.exactViolQ <;> simp [h, forallStatus, Status.refutes] at hr
    obtain ⟨hx, hv, hn⟩ := query_found (fun x v hx hv => exactViolQ_means hx hv) h
    exact hn (hc.evolution.safety _ hv).2
  · cases h : runQ p1 p2 c.ep c.baselineQ <;> simp [h, forallStatus, Status.refutes] at hr
    obtain ⟨hx, hv, hn⟩ := query_found (fun x v hx hv => baselineQ_means hx hv) h
    exact hn (hc.baseline _ hv)
  · cases h : runQ p1 p2 c.ep c.effectQ <;> simp [h, existsStatus, Status.refutes] at hr
    have hno := query_absent (fun x v hx hv => effectQ_means (p1 := p1) (p2 := p2) hx hv) h
    cases hrange : c.range with
    | none =>
      obtain ⟨x, hv, hd, hne⟩ := hc.evolution.effectiveness
      exact hno x hv.1 ⟨hv, hd, hne, fun lo hi h' => by rw [hrange] at h'; cases h'⟩
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      obtain ⟨x, hv, hd, hreach, hne⟩ := hc.tight lo hi hrange
      refine hno x hv.1 ⟨hv, hd, hne, fun lo' hi' h' => ?_⟩
      rw [hrange] at h'
      cases h'
      exact hreach
  · cases h : runQ p1 p2 c.ep c.regressionQ <;> simp [h, forallStatus, Status.refutes] at hr
    obtain ⟨hx, hv, hd, hne⟩ := query_found (fun x v hx hv => regressionQ_means hx hv) h
    exact hne (hc.evolution.nonRegression _ hv hd)

theorem checkUntouched_certified {p1 p2 : Prog} {e : Endpoint} (h : (checkUntouched p1 p2 e).ok = true) :
    ∀ x, Typed e.params x → p1.call e.j1 x = p2.call e.j2 x := by
  have := query_absent (fun x v hx hv => untouchedQ_means (p1 := p1) (p2 := p2) hx hv) (forall_ok h)
  intro x hx
  exact Classical.byContradiction (this x hx)

theorem checkUntouched_refuted {p1 p2 : Prog} {e : Endpoint} (hr : (checkUntouched p1 p2 e).refutes = true) :
    ∃ x, Typed e.params x ∧ p1.call e.j1 x ≠ p2.call e.j2 x := by
  simp only [checkUntouched] at hr
  cases h : runQ p1 p2 e untouchedQ <;> simp [h, forallStatus, Status.refutes] at hr
  exact ⟨_, query_found (fun x v hx hv => untouchedQ_means hx hv) h⟩

/-- **Soundness.** When every obligation is proved, the evolution is certified. -/
theorem check_certified {P : Problem} (h : certifies P = true) : Certified P := by
  simp only [certifies, check, List.all_append, Bool.and_eq_true, List.all_eq_true, List.mem_flatMap,
    List.mem_map] at h
  refine ⟨fun c hc => checkChange_certified fun s hs => h.1 s ⟨c, hc, hs⟩, fun e he => ?_⟩
  exact checkUntouched_certified (h.2 _ ⟨e, he, rfl⟩)

/-- **Refutation.** A counterexample or an ineffective change refutes the evolution. -/
theorem check_refuted {P : Problem} {s : Status} (hs : s ∈ check P) (hr : s.refutes = true) :
    ¬ Certified P := by
  intro hc
  simp only [check, List.mem_append, List.mem_flatMap, List.mem_map] at hs
  rcases hs with ⟨c, hc', hs⟩ | ⟨e, he, rfl⟩
  · exact checkChange_refuted hs hr (hc.1 c hc')
  · obtain ⟨x, hx, hne⟩ := checkUntouched_refuted hr
    exact hne (hc.2 e he x hx)

/-- **Completeness relative to the fragment.** When no obligation is `unsupported`, the checker
    proves every obligation exactly when the evolution is certified. -/
theorem check_certified_iff {P : Problem} (hs : ∀ s ∈ check P, s.isUnsupported = false) :
    certifies P = true ↔ Certified P := by
  refine ⟨check_certified, fun hc => ?_⟩
  simp only [certifies, List.all_eq_true]
  intro s hmem
  rcases s.trichotomy with h | h | h
  · exact h
  · exact absurd hc (check_refuted hmem h)
  · rw [hs s hmem] at h; cases h

end DiffProve.PyCheck

/-
  DiffProve.PyLia
  ---------------
  Feasibility of conjunctions of linear constraints over the integers (`0 ≤ c` for each linear
  combination `c`), by exact elimination steps of the Omega test.

  Method (`solveCore`), repeated until no variable is left:
    1. each constraint is divided by the gcd of its coefficients, and its constant is rounded down
       (`tighten`): this keeps the same integer solutions and finds `2x = 1` infeasible;
    2. a constraint that another one implies (same coefficients, a constant at least as large) is
       dropped (`dropWeaker`);
    3. a constant constraint below zero, or two constraints whose sum is a negative constant, mean
       that there is no solution;
    4. an equality (a constraint and its opposite) whose coefficients are not 1 or -1 is reduced by
       a change of variables `x = x' - q * y` (`shear`, `findShear`), until one of them is;
    5. otherwise one variable is eliminated by Fourier-Motzkin (`elimVar`): each lower bound is
       combined with each upper bound with positive factors, or only with the equality when the
       variable has the coefficient 1 or -1 in one (a substitution). The variable is chosen among
       those whose elimination is exact over the integers (`exactAt`: Pugh's exact cases), when
       there is one, then by the fewest constraints left after the elimination;
    6. on the way back, the eliminated variable gets the greatest of its lower bounds, or the least
       of its upper bounds (`chooseVal`), and a change of variables is undone.

  What is proved (`solve_unsat`, `solve_sat`, `solve_decides`):
    - `unsat` is proved: every step keeps every integer solution, so no solution exists. This does
      not depend on the exactness of the steps;
    - `sat v` is checked: the model is evaluated on every constraint before it is returned;
    - otherwise the answer is `unknown`, with the reason. This happens only when an elimination was
      not exact and its model does not satisfy the constraints (the dark and grey shadows of the
      full Omega test are not implemented), so `unknown` is never a verdict.
  Hence, whenever the answer is not `unknown`, it is `unsat` exactly when there is no solution.
-/

import DiffProve.PySym

namespace DiffProve.PyLia

open Lean.Omega (LinearCombo IntList)
open DiffProve.PySym (lc lc_eval isConst eval_of_isConst)

/-- Every constraint holds: `0 ≤ c` for each `c`. -/
def SatAll (cs : List LinearCombo) (v : IntList) : Prop := ∀ c ∈ cs, 0 ≤ c.eval v

theorem SatAll.sub {cs cs' : List LinearCombo} {v : IntList} (h : SatAll cs v) (hs : ∀ c ∈ cs', c ∈ cs) :
    SatAll cs' v := fun c hc => h c (hs c hc)

/-! ## 1. Tightening -/

/-- `c` divided by the gcd of its coefficients, with the constant rounded down. -/
def tighten (c : LinearCombo) : LinearCombo :=
  if c.coeffs.gcd = 0 then c
  else { const := c.const / (c.coeffs.gcd : Int), coeffs := c.coeffs.sdiv (c.coeffs.gcd : Int) }

theorem div_add_nonneg {g c s : Int} (hg : 0 < g) (h : 0 ≤ c + g * s) : 0 ≤ c / g + s := by
  have h1 := Int.mul_ediv_add_emod c g
  have h2 := Int.emod_lt_of_pos c hg
  have h4 := Int.emod_nonneg c (by omega : g ≠ 0)
  apply Int.not_lt.1
  intro hn
  have h3 : g * (c / g + s) ≤ g * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_add] at h3
  omega

theorem tighten_sound {c : LinearCombo} {v : IntList} (h : 0 ≤ c.eval v) : 0 ≤ (tighten c).eval v := by
  unfold tighten
  split
  · exact h
  · rename_i hg
    have hpos : (0 : Int) < (c.coeffs.gcd : Int) := by omega
    obtain ⟨s, hs⟩ := Lean.Omega.Coeffs.gcd_dvd_dot_left c.coeffs v
    have hd := Lean.Omega.Coeffs.dot_sdiv_left c.coeffs v (Int.dvd_refl (c.coeffs.gcd : Int))
    simp only [LinearCombo.eval] at h ⊢
    rw [hd, hs, Int.mul_ediv_cancel_left _ (by omega)]
    rw [hs] at h
    exact div_add_nonneg hpos h

/-! ## 2. Fourier-Motzkin elimination -/

def coef (c : LinearCombo) (i : Nat) : Int := c.coeffs.get i

/-- `l` is a lower bound and `u` an upper bound of the variable `i`: the combination with positive
    factors where it cancels. -/
def combine (i : Nat) (l u : LinearCombo) : LinearCombo := (-(coef u i)) * l + (coef l i) * u

def lowers (i : Nat) (cs : List LinearCombo) : List LinearCombo := cs.filter fun c => 0 < coef c i
def uppers (i : Nat) (cs : List LinearCombo) : List LinearCombo := cs.filter fun c => coef c i < 0

/-- The constraints without the variable `i`, and the combinations of its bounds, those pairs that
    `keep` selects (all of them, unless an equality makes the others redundant). -/
def elimVar (i : Nat) (keep : LinearCombo → LinearCombo → Bool) (cs : List LinearCombo) : List LinearCombo :=
  cs.filter (fun c => coef c i == 0) ++
    (lowers i cs).flatMap fun l => ((uppers i cs).filter (keep l)).map (combine i l)

theorem elimVar_sound {i : Nat} {keep : LinearCombo → LinearCombo → Bool} {cs : List LinearCombo} {v : IntList}
    (h : SatAll cs v) : SatAll (elimVar i keep cs) v := by
  intro c hc
  simp only [elimVar, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map, lowers,
    uppers, decide_eq_true_eq] at hc
  rcases hc with ⟨hc, _⟩ | ⟨l, ⟨hl, hl0⟩, u, ⟨⟨hu, hu0⟩, _⟩, rfl⟩
  · exact h c hc
  · simp only [combine, LinearCombo.add_eval, LinearCombo.smul_eval]
    have := Int.mul_nonneg (by omega : 0 ≤ -coef u i) (h l hl)
    have := Int.mul_nonneg (by omega : 0 ≤ coef l i) (h u hu)
    omega

/-- The constraints without those that another one implies: `c` is dropped when `c - d` is a
    positive constant for another constraint `d`, or zero and `d` comes later. -/
def dropWeaker : List LinearCombo → List LinearCombo
  | [] => []
  | c :: cs =>
    let r := dropWeaker cs
    if cs.any (fun d => isConst (c - d) && decide (0 ≤ (c - d).const)) then r
    else c :: r.filter fun d => !(isConst (d - c) && decide (0 < (d - c).const))

theorem mem_dropWeaker {c : LinearCombo} {cs : List LinearCombo} (h : c ∈ dropWeaker cs) : c ∈ cs := by
  induction cs with
  | nil => cases h
  | cons d ds ih =>
    simp only [dropWeaker] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.1 h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih (List.mem_filter.1 h').1)

/-- Two constraints whose sum is a negative constant: they have no common solution. -/
def hasClash (cs : List LinearCombo) : Bool :=
  cs.any fun c => cs.any fun d => isConst (c + d) && decide ((c + d).const < 0)

theorem hasClash_unsat {cs : List LinearCombo} (h : hasClash cs = true) (v : IntList) : ¬ SatAll cs v := by
  intro hv
  simp only [hasClash, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c, hc, d, hd, hconst, hneg⟩ := h
  have h1 := hv c hc
  have h2 := hv d hd
  have := eval_of_isConst hconst v
  simp only [LinearCombo.add_eval] at this
  omega

/-! ## 3. Equalities without a unit coefficient

  An equality `e = 0` is a constraint `e` with its opposite `-e`. When none of its coefficients is
  1 or -1, the change of variables `x = x' - q * y` (`shear`), with `x'` in place of `x`, gives `y`
  the coefficient `b - q * a` in it, where `a` and `b` are those of `x` and `y`. With `a` the
  smallest coefficient and `q = b / a`, the coefficients follow Euclid's algorithm, down to 1 or -1
  since tightening leaves them coprime. The variable with that coefficient is then eliminated exactly,
  as in Pugh's equality step. Every integer solution of the constraints is one of the new constraints
  after the change, so no solution is lost. -/

theorem dot_set_right (xs ys : IntList) (i : Nat) (z : Int) :
    xs.dot (ys.set i z) = xs.dot ys + xs.get i * (z - ys.get i) := by
  induction xs generalizing i ys with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      cases ys with
      | nil => simp
      | cons y ys => simp; grind
    | succ i =>
      cases ys with
      | nil =>
        simp only [IntList.set_nil_succ, IntList.dot_cons_cons, IntList.get_cons_succ, IntList.get_nil]
        rw [ih]
        simp
      | cons y ys =>
        simp only [IntList.set_cons_succ, IntList.dot_cons_cons, IntList.get_cons_succ]
        rw [ih]
        grind

/-- `c` after the change of variables `x = x' - q * y`, `x'` taking the index of `x`. -/
def shear (x y : Nat) (q : Int) (c : LinearCombo) : LinearCombo :=
  c + (-(q * coef c x)) * LinearCombo.coordinate y

theorem shear_eval {x y : Nat} (hxy : x ≠ y) (q : Int) (c : LinearCombo) (v : IntList) :
    (shear x y q c).eval (v.set x (v.get x + q * v.get y)) = c.eval v := by
  have hy : (v.set x (v.get x + q * v.get y)).get y = v.get y := by
    rw [DiffProve.PySym.IntList.get_set]; simp [hxy]
  simp only [shear, LinearCombo.add_eval, LinearCombo.smul_eval, LinearCombo.coordinate_eval, hy]
  simp only [LinearCombo.eval, coef, Lean.Omega.Coeffs.dot, Lean.Omega.Coeffs.get]
  rw [dot_set_right]
  grind

theorem shear_sound {x y : Nat} (hxy : x ≠ y) (q : Int) {cs : List LinearCombo} {v : IntList}
    (h : SatAll cs v) : SatAll (cs.map (shear x y q)) (v.set x (v.get x + q * v.get y)) := by
  intro c hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  rw [shear_eval hxy]
  exact h c' hc'

/-- `c` is an equality: its opposite is a constraint too. -/
def isEquality (cs : List LinearCombo) (c : LinearCombo) : Bool :=
  cs.any fun d => isConst (c + d) && (c + d).const == 0

/-- A change of variables `(x, y, q)` that reduces an equality whose coefficients are not 1 or -1. -/
def findShear (cs : List LinearCombo) : Option (Nat × Nat × Int) :=
  cs.findSome? fun c =>
    let nz := (List.range c.coeffs.length).filter fun i => coef c i != 0
    if nz.length < 2 || nz.any (fun i => (coef c i).natAbs == 1) || !isEquality cs c then none
    else
      let x := nz.foldl (fun b i => if (coef c i).natAbs < (coef c b).natAbs then i else b) (nz.headD 0)
      (nz.find? (· != x)).map fun y => (x, y, coef c y / coef c x)

/-! ## 4. Choice of the variable, and of its value -/

/-- `i` has the coefficient 1 or -1 in one of the equalities `eqs`. -/
def unitEq (i : Nat) (eqs : List LinearCombo) : Bool :=
  eqs.any fun c => (coef c i).natAbs == 1

/-- The pair of bounds `l` (`a * x ≥ ...`) and `u` (`b * x ≤ ...`) of the variable `i` loses no
    integer solution when it is combined: `a` or `b` is 1, or the combination is a constant at
    least `(a - 1) * (b - 1)`, so that the dark shadow of the pair is its real shadow (the case of
    the two bounds of `q = x // k`). -/
def exactPair (i : Nat) (l u : LinearCombo) : Bool :=
  coef l i == 1 || coef u i == -1 ||
    (let c := combine i l u
     isConst c && decide ((coef l i - 1) * (-coef u i - 1) ≤ c.const))

/-- The elimination of `i` is exact over the integers: each pair of a lower and an upper bound is
    exact, or `i` has the coefficient 1 or -1 in an equality. -/
def exactAt (i : Nat) (cs eqs : List LinearCombo) : Bool :=
  unitEq i eqs || (lowers i cs).all fun l => (uppers i cs).all fun u => exactPair i l u

def width (cs : List LinearCombo) : Nat := (cs.map fun c => c.coeffs.length).foldl max 0

/-- A variable to eliminate: exact if possible, then the one whose elimination leaves the fewest
    constraints (the combinations of its bounds replace the bounds). -/
def pickVar (cs eqs : List LinearCombo) : Option Nat :=
  let score (i : Nat) : Nat × Int :=
    let l := (lowers i cs).length
    let u := (uppers i cs).length
    -- with an equality, each other bound is combined with it only
    (if exactAt i cs eqs then 0 else 1, if unitEq i eqs then -1 else (l * u : Int) - l - u)
  let better (a b : Nat × Int) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  let candidates := (List.range (width cs)).filter fun i => cs.any fun c => coef c i != 0
  candidates.foldl (fun best i =>
    match best with
    | none => some i
    | some j => if better (score i) (score j) then some i else some j) none

/-- The value of the eliminated variable `i` in a model `v` of the other ones. -/
def chooseVal (i : Nat) (cs : List LinearCombo) (v : IntList) : Int :=
  let w := v.set i 0
  let los := (lowers i cs).map fun c => -(c.eval w / coef c i)
  let his := (uppers i cs).map fun c => c.eval w / (-coef c i)
  match los.max?, his.min? with
  | some lo, _ => lo
  | none, some hi => hi
  | none, none => 0

/-! ## 5. The procedure -/

inductive Outcome where
  | unsat
  | model (v : IntList)
  | stuck
  deriving Repr, Inhabited

/-- The constraints after tightening, without the true constant ones and those that another one
    implies (duplicates included). -/
def prepare (cs : List LinearCombo) : List LinearCombo :=
  dropWeaker ((cs.map tighten).filter fun c => !(isConst c && decide (0 ≤ c.const)))

theorem prepare_sound {cs : List LinearCombo} {v : IntList} (h : SatAll cs v) : SatAll (prepare cs) v := by
  intro c hc
  have hc := mem_dropWeaker hc
  simp only [List.mem_filter, List.mem_map] at hc
  obtain ⟨⟨c', hc', rfl⟩, _⟩ := hc
  exact tighten_sound (h c' hc')

def hasFalse (cs : List LinearCombo) : Bool := cs.any fun c => isConst c && decide (c.const < 0)

theorem hasFalse_unsat {cs : List LinearCombo} (h : hasFalse cs = true) (v : IntList) : ¬ SatAll cs v := by
  intro hv
  simp only [hasFalse, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c, hc, hconst, hneg⟩ := h
  have := hv c hc
  rw [eval_of_isConst hconst] at this
  omega

theorem falseOrClash_unsat {cs : List LinearCombo} (h : (hasFalse cs || hasClash cs) = true) (v : IntList) :
    ¬ SatAll cs v := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact hasFalse_unsat h v
  · exact hasClash_unsat h v

def solveCore : Nat → List LinearCombo → Outcome
  | fuel, cs0 =>
    let cs := prepare cs0
    if hasFalse cs || hasClash cs then .unsat
    else
      match fuel with
      | 0 => if cs.isEmpty then .model [] else .stuck
      | fuel + 1 =>
        match findShear cs with
        | some (x, y, q) =>
          if x = y then .stuck
          else
            match solveCore fuel (cs.map (shear x y q)) with
            | .unsat => .unsat
            | .model v => .model (v.set x (v.get x - q * v.get y))
            | .stuck => .stuck
        | none =>
          let eqs := cs.filter (isEquality cs)
          match pickVar cs eqs with
          | none => if cs.isEmpty then .model [] else .stuck
          | some i =>
            -- With an equality where `i` has the coefficient 1 or -1, its combinations with the
            -- other bounds substitute `i`, and imply all the other combinations
            let unit := eqs.filter fun c => (coef c i).natAbs == 1
            let keep (l u : LinearCombo) : Bool := unit.isEmpty || unit.contains l || unit.contains u
            match solveCore fuel (elimVar i keep cs) with
            | .unsat => .unsat
            | .model v => .model (v.set i (chooseVal i cs v))
            | .stuck => .stuck

theorem solveCore_unsat (fuel : Nat) (cs : List LinearCombo) (h : solveCore fuel cs = .unsat) (v : IntList) :
    ¬ SatAll cs v := by
  intro hv
  have hp := prepare_sound hv
  induction fuel generalizing cs v with
  | zero =>
    simp only [solveCore] at h
    split at h
    · exact falseOrClash_unsat ‹_› v hp
    · split at h <;> cases h
  | succ n ih =>
    simp only [solveCore] at h
    split at h
    · exact falseOrClash_unsat ‹_› v hp
    · split at h
      · rename_i x y q _
        split at h
        · cases h
        · rename_i hxy
          split at h
          · rename_i hrec
            have hs := shear_sound hxy q hp
            exact ih _ hrec _ hs (prepare_sound hs)
          · cases h
          · cases h
      · split at h
        · split at h <;> cases h
        · split at h
          · rename_i i _ hrec
            exact ih _ hrec v (elimVar_sound hp) (prepare_sound (elimVar_sound hp))
          · cases h
          · cases h

inductive Result where
  | unsat
  | sat (v : IntList)
  | unknown (why : String)
  deriving Repr, Inhabited

def holdsAll (cs : List LinearCombo) (v : IntList) : Bool := cs.all fun c => decide (0 ≤ c.eval v)

theorem holdsAll_iff {cs : List LinearCombo} {v : IntList} : holdsAll cs v = true ↔ SatAll cs v := by
  simp [holdsAll, SatAll]

def solve (cs : List LinearCombo) : Result :=
  match solveCore ((width cs + 1) * 64) cs with
  | .unsat => .unsat
  | .model v =>
      if holdsAll cs v then .sat v
      else .unknown "an elimination step was not exact (dark shadow not implemented)"
  | .stuck => .unknown "the elimination did not end"

theorem solve_sat {cs : List LinearCombo} {v : IntList} (h : solve cs = .sat v) : SatAll cs v := by
  simp only [solve] at h
  split at h
  · cases h
  · split at h
    · cases h
      exact holdsAll_iff.1 ‹_›
    · cases h
  · cases h

theorem solve_unsat {cs : List LinearCombo} (h : solve cs = .unsat) : ¬ ∃ v, SatAll cs v := by
  rintro ⟨v, hv⟩
  simp only [solve] at h
  split at h
  · exact solveCore_unsat _ cs ‹_› v hv
  · split at h <;> cases h
  · cases h

/-- When the answer is not `unknown`, it decides the feasibility. -/
theorem solve_decides {cs : List LinearCombo} (h : ∀ r, solve cs ≠ .unknown r) :
    (solve cs = .unsat ↔ ¬ ∃ v, SatAll cs v) := by
  refine ⟨solve_unsat, fun hn => ?_⟩
  cases hs : solve cs with
  | unsat => rfl
  | sat v => exact absurd ⟨v, solve_sat hs⟩ hn
  | unknown r => exact absurd hs (h r)

end DiffProve.PyLia

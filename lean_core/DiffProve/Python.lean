/-
  DiffProve.Python
  ----------------
  Deep embedding of the pure Python subset accepted by the frontend `python_api.py`, with its
  semantics.

  Values are unbounded integers (`int`), booleans and strings. A program is a list of functions in
  dependency order: a call names a function by its index in the list, and a function can only call
  the functions before it, so every evaluation terminates and no fuel is needed.

  The semantics follows CPython on well-typed programs:
    - `//` and `%` are `Int.fdiv` and `Int.fmod` (floor convention for both signs); a zero divisor is
      an error, as `ZeroDivisionError` is in Python;
    - `min` and `max` of two integers; comparisons of integers, of booleans with `==` and `!=`, and of
      strings (`<` is the order of `String`, by code points, as in Python);
    - `and`, `or` and `not` on booleans, conditional expressions, `if` statements, assignments and
      calls of earlier functions.
  An operation applied to values of other types has no value (`none`). The frontend type-checks the
  programs from their annotations, so these cases do not arise on its output; the symbolic executor
  of `PySym.lean` refuses them.

  Contents:
    1. Syntax
    2. Semantics
    3. Typed inputs
-/

namespace DiffProve.Python

/-! ## 1. Syntax -/

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  deriving DecidableEq, Repr, Inhabited

inductive Ty where
  | int | bool | str
  deriving DecidableEq, Repr, Inhabited

def Val.ty : Val → Ty
  | .int _ => .int
  | .bool _ => .bool
  | .str _ => .str

inductive CmpOp where
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr, Inhabited

inductive Expr where
  | lit (v : Val)
  | var (name : String)
  | neg (a : Expr)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | fdiv (a : Expr) (k : Int)
  | fmod (a : Expr) (k : Int)
  | min (a b : Expr)
  | max (a b : Expr)
  | not (a : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | cmp (op : CmpOp) (a b : Expr)
  | ite (c t e : Expr)
  /-- A call of the function with this index in the program, with positional arguments. -/
  | call (fn : Nat) (args : List Expr)
  deriving Repr, Inhabited

inductive Stmt where
  | ret (e : Expr)
  | assign (x : String) (e : Expr) (rest : Stmt)
  | cond (c : Expr) (t e : Stmt)
  deriving Repr, Inhabited

structure Fn where
  name   : String
  params : List (String × Ty)
  ret    : Ty
  body   : Stmt
  deriving Repr, Inhabited

/-- Functions in dependency order. -/
abbrev Prog := List Fn

/-- The meaning of a function: its result on a list of arguments, or `none` on an error. -/
abbrev FnSem := List Val → Option Val

abbrev Env := List (String × Val)

/-! ## 2. Semantics -/

def intOp (f : Int → Int → Int) : Option Val → Option Val → Option Val
  | some (.int a), some (.int b) => some (.int (f a b))
  | _, _ => none

def boolOp (f : Bool → Bool → Bool) : Option Val → Option Val → Option Val
  | some (.bool a), some (.bool b) => some (.bool (f a b))
  | _, _ => none

def CmpOp.onInt : CmpOp → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)

def CmpOp.onStr : CmpOp → String → String → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)

def cmpVal (op : CmpOp) : Option Val → Option Val → Option Val
  | some (.int a), some (.int b) => some (.bool (op.onInt a b))
  | some (.str a), some (.str b) => some (.bool (op.onStr a b))
  | some (.bool a), some (.bool b) =>
      match op with
      | .eq => some (.bool (a == b))
      | .ne => some (.bool (a != b))
      | _ => none
  | _, _ => none

def divOp (f : Int → Int → Int) (k : Int) : Option Val → Option Val
  | some (.int a) => if k = 0 then none else some (.int (f a k))
  | _ => none

def negOp : Option Val → Option Val
  | some (.int a) => some (.int (-a))
  | _ => none

def notOp : Option Val → Option Val
  | some (.bool a) => some (.bool (!a))
  | _ => none

/-- Python's `min(a, b)` and `max(a, b)` on integers. -/
def pyMin (a b : Int) : Int := if b < a then b else a
def pyMax (a b : Int) : Int := if b > a then b else a

mutual
/-- The value of an expression, where `fs` gives the meaning of the functions that can be called. -/
def evalExpr (fs : List FnSem) (env : Env) : Expr → Option Val
  | .lit v => some v
  | .var x => env.lookup x
  | .neg a => negOp (evalExpr fs env a)
  | .add a b => intOp (· + ·) (evalExpr fs env a) (evalExpr fs env b)
  | .sub a b => intOp (· - ·) (evalExpr fs env a) (evalExpr fs env b)
  | .mul a b => intOp (· * ·) (evalExpr fs env a) (evalExpr fs env b)
  | .fdiv a k => divOp Int.fdiv k (evalExpr fs env a)
  | .fmod a k => divOp Int.fmod k (evalExpr fs env a)
  | .min a b => intOp pyMin (evalExpr fs env a) (evalExpr fs env b)
  | .max a b => intOp pyMax (evalExpr fs env a) (evalExpr fs env b)
  | .not a => notOp (evalExpr fs env a)
  | .and a b => boolOp (· && ·) (evalExpr fs env a) (evalExpr fs env b)
  | .or a b => boolOp (· || ·) (evalExpr fs env a) (evalExpr fs env b)
  | .cmp op a b => cmpVal op (evalExpr fs env a) (evalExpr fs env b)
  | .ite c t e =>
      match evalExpr fs env c with
      | some (.bool true) => evalExpr fs env t
      | some (.bool false) => evalExpr fs env e
      | _ => none
  | .call j args =>
      match evalArgs fs env args, fs[j]? with
      | some vs, some f => f vs
      | _, _ => none

def evalArgs (fs : List FnSem) (env : Env) : List Expr → Option (List Val)
  | [] => some []
  | a :: rest =>
      match evalExpr fs env a, evalArgs fs env rest with
      | some v, some vs => some (v :: vs)
      | _, _ => none
end

def evalStmt (fs : List FnSem) (env : Env) : Stmt → Option Val
  | .ret e => evalExpr fs env e
  | .assign x e rest =>
      match evalExpr fs env e with
      | some v => evalStmt fs ((x, v) :: env) rest
      | none => none
  | .cond c t e =>
      match evalExpr fs env c with
      | some (.bool true) => evalStmt fs env t
      | some (.bool false) => evalStmt fs env e
      | _ => none

/-- The local variables of a call: the parameters bound to the arguments, when their numbers agree. -/
def bindParams (params : List (String × Ty)) (args : List Val) : Option Env :=
  if params.length = args.length then some (params.map Prod.fst |>.zip args) else none

/-- The meaning of a function, given the meaning of the functions before it. -/
def Fn.sem (fs : List FnSem) (f : Fn) : FnSem := fun args =>
  match bindParams f.params args with
  | some env => evalStmt fs env f.body
  | none => none

/-- The meaning of each function of a program, in order. -/
def Prog.sems (p : Prog) : List FnSem :=
  p.foldl (fun acc f => acc ++ [f.sem acc]) []

/-- The result of the function of index `j` of a program. -/
def Prog.call (p : Prog) (j : Nat) (args : List Val) : Option Val :=
  match p.sems[j]? with
  | some f => f args
  | none => none

/-! ## 3. Typed inputs -/

/-- The arguments have the number and the types of the parameters. -/
def Typed (params : List (String × Ty)) (args : List Val) : Prop :=
  args.map Val.ty = params.map Prod.snd

instance (params : List (String × Ty)) (args : List Val) : Decidable (Typed params args) :=
  inferInstanceAs (Decidable (_ = _))

theorem Typed.length {params : List (String × Ty)} {args : List Val} (h : Typed params args) :
    params.length = args.length := by
  have := congrArg List.length h
  simpa using this.symm

/-- An expression over the parameters of an endpoint (an intent), without calls. -/
def evalOn (params : List (String × Ty)) (args : List Val) (e : Expr) : Option Val :=
  evalExpr [] (params.map Prod.fst |>.zip args) e

/-! Sanity checks of the semantics on closed terms. -/

example : evalExpr [] [] (.fdiv (.lit (.int (-7))) 2) = some (.int (-4)) := by decide
example : evalExpr [] [] (.fmod (.lit (.int (-7))) 2) = some (.int 1) := by decide
example : evalExpr [] [] (.fmod (.lit (.int 7)) (-2)) = some (.int (-1)) := by decide
example : evalExpr [] [] (.fdiv (.lit (.int 7)) 0) = none := by decide

end DiffProve.Python

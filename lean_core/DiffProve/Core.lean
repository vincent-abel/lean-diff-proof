/-
  DiffProve.Core
  --------------
  Unified mathematical framework for Contract-Guided Differential Verification in Lean 4.

  Every verified evolution (whether Python API code, iptables/nftables firewall rules,
  or Nginx reverse-proxy configuration) instantiates the same 3 proof obligations:
    1. Safety        : V2 always satisfies the new human-declared specification.
    2. Effectiveness : The change actually takes effect on at least one valid input in Delta.
    3. NonRegression : For every valid input outside Delta, V1 and V2 behave identically.
-/

namespace DiffProve

/-- A differential contract relating an old system `v1` and a modified system `v2`. -/
structure DiffContract (α β : Type) where
  v1         : α → β
  v2         : α → β
  validInput : α → Prop
  inDelta    : α → Prop
  specV2     : α → β → Prop

/-- Stage 1a: V2 satisfies the target specification on all valid inputs. -/
def Safety {α β : Type} (c : DiffContract α β) : Prop :=
  ∀ x, c.validInput x → c.specV2 x (c.v2 x)

/-- Stage 1b: The modification is effective (not a no-op or shadowed rule). -/
def Effectiveness {α β : Type} (c : DiffContract α β) : Prop :=
  ∃ x, c.validInput x ∧ c.inDelta x ∧ c.v1 x ≠ c.v2 x

/-- Stage 2: Outside the declared delta, V1 and V2 are strictly identical. -/
def NonRegression {α β : Type} (c : DiffContract α β) : Prop :=
  ∀ x, c.validInput x → ¬ c.inDelta x → c.v1 x = c.v2 x

/-- A complete machine-checked certificate of a safe, effective, non-regressing evolution. -/
structure CertifiedEvolution {α β : Type} (c : DiffContract α β) : Prop where
  safety        : Safety c
  effectiveness : Effectiveness c
  nonRegression : NonRegression c

/-- Helper: models silent 32-bit unsigned integer wrap-around (classic 4G -> 16G bug). -/
def u32Wrap (n : Int) : Int :=
  n % 4294967296

/-- Helper: integer clamping between [lo, hi]. -/
def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo else if x > hi then hi else x

end DiffProve

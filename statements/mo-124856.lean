import Mathlib

/-!
# Is being a full ring of quotients a Morita invariant property?

Source: https://mathoverflow.net/questions/124856
Credit: @petepp2

An associative unital ring `R` is classical (a full quotient ring) if every regular element,
i.e. one that is neither a left nor a right zero divisor, is a unit. Question 1: is being
classical a Morita invariant property?

Two rings are Morita equivalent when their categories of (left) modules are equivalent. We state
the positive answer.
-/

namespace OMA.S_mo_124856

/-- `R` is classical: every regular element is a unit. -/
def IsClassical (R : Type) [Ring R] : Prop :=
  ∀ a : R, ((∀ z : R, z * a = 0 → z = 0) ∧ (∀ z : R, a * z = 0 → z = 0)) → IsUnit a

/-- MathOverflow 124856: Morita equivalent rings are both classical or both not. -/
theorem main : ∀ (R S : Type) [Ring R] [Ring S],
    Nonempty (ModuleCat.{0} R ≌ ModuleCat.{0} S) → (IsClassical R ↔ IsClassical S) := by
  sorry

end OMA.S_mo_124856

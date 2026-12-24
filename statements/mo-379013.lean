import Mathlib

/-!
Source: https://mathoverflow.net/questions/379013
Credit: @Kay0k1

Finite transverse intersection model for an involution: the signed count differs from the fixed-point count by twice the signed free-orbit count, recovering the virtual two-element orbit coefficient. No general RO-graded construction.
-/

namespace OMA.S_mo_379013

theorem main :
  ∀ (X : Type) [Fintype X] [DecidableEq X] (τ : X → X) (s : X → ℤ)
    (r : X → ℤ), Function.Involutive τ → (∀ x, s (τ x) = s x) →
    (∀ x, r x + r (τ x) = if τ x = x then 0 else 1) →
    (∑ x, s x) = (∑ x, if τ x = x then s x else 0) + 2 * ∑ x, r x * s x := by
  sorry

end OMA.S_mo_379013

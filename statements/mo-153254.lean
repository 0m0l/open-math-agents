import Mathlib

/-!
Source: https://mathoverflow.net/questions/153254
Credit: @Kay0k1

Uniform denominator criterion for normalized values satisfying a common quadratic equation shape with integral coefficients and fixed nonzero leading coefficient. No assertion that ordinary forms meet this hypothesis.
-/

namespace OMA.S_mo_153254

theorem main :
  ∀ (K : Type) [Field K] [CharZero K] (S : Set K) (d : ℤ), d ≠ 0 →
    (∀ x ∈ S, ∃ a b : ℤ, (d:K)*x^2 + a*x + b = 0) →
    ∃ c : ℤ, c ≠ 0 ∧ ∀ x ∈ S, IsIntegral ℤ ((c:K)*x) := by
  sorry

end OMA.S_mo_153254

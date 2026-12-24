import Mathlib

/-!
Source: https://mathoverflow.net/questions/483978
Credit: @Kay0k1

Compact covering K only: an integral monomial character descends to a base monomial exactly when its exponent is divisible by the degree. The circle is expressed in additive angular coordinates modulo one. No Langlands classification.
-/

namespace OMA.S_mo_483978

theorem main :
  ∀ (d n : ℤ), 2 ≤ d →
    ((∃ m : ℤ, ∀ t : ℝ, ∃ k : ℤ, (n : ℝ)*t - m*(d*t) = k) ↔ d ∣ n) := by
  sorry

end OMA.S_mo_483978

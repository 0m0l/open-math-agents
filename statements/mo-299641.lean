import Mathlib

/-!
Source: https://mathoverflow.net/questions/299641
Credit: @Kay0k1

Kummer independence calculation for k = 0 on Y(2): given the two cusp orders of lambda and 1-lambda, their classes generate a free rank-two subgroup modulo m-th powers. Abstract unit group; no etale comparison.
-/

namespace OMA.S_mo_299641

theorem main :
  ∀ (U : Type) [CommGroup U] (x y : U) (v w : U → ℤ),
    (∀ z t, v (z*t) = v z + v t) → (∀ z t, w (z*t) = w z + w t) →
    v x = 1 → v y = 0 → w x = 0 → w y = 1 →
    ∀ a b m : ℕ, (∃ z : U, x^a*y^b = z^m) ↔ m ∣ a ∧ m ∣ b := by
  sorry

end OMA.S_mo_299641

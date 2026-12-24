import Mathlib

/-!
Source: https://mathoverflow.net/questions/337196
Credit: @Kay0k1

Conditional pseudo-null ascent over a common commutative coefficient ring. At every tested height-one prime, if the base and the norm kernel have annihilators outside the prime, so does the upstairs module. No arithmetic claim on the norm kernel.
-/

namespace OMA.S_mo_337196

theorem main :
  ∀ (R X Y : Type) [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (N : Y →ₗ[R] X) (P : Ideal R) [P.IsPrime],
    (∃ a : R, a ∉ P ∧ ∀ x : X, a • x = 0) →
    (∃ b : R, b ∉ P ∧ ∀ y : Y, N y = 0 → b • y = 0) →
    ∃ c : R, c ∉ P ∧ ∀ y : Y, c • y = 0 := by
  sorry

end OMA.S_mo_337196

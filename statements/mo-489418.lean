import Mathlib

/-!
Source: https://mathoverflow.net/questions/489418
Credit: @Kay0k1

Finite harmonic analysis only: exact untwisted final-frequency average of the unit-unit hyper-Kloosterman kernel over a finite field vanishes. Arbitrary first two phase weights; no automorphic functional equation.
-/

namespace OMA.S_mo_489418

theorem main :
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (χ : K → ℂ),
    (∀ a b, χ (a+b) = χ a * χ b) → (∃ a, χ a ≠ 1) →
    ∀ w : Kˣ → Kˣ → ℂ, (∑ m : K, ∑ x : Kˣ, ∑ y : Kˣ, w x y * χ (m * (↑(y⁻¹) : K))) = 0 := by
  sorry

end OMA.S_mo_489418

import Mathlib

namespace OMA.S_mo_226262

def invConic (c : ℝ) : Set ℂ :=
  {z : ℂ | Complex.normSq z - c * z.re + 1 = 0}

theorem main :
    ∀ c : ℝ,
      (0 ∉ invConic c) ∧
      (∀ z : ℂ, z ∈ invConic c ↔ starRingEnd ℂ z ∈ invConic c) ∧
      (∀ z : ℂ, z ∈ invConic c ↔ z⁻¹ ∈ invConic c) ∧
      ((invConic c).Nonempty ↔ |c| ≥ 2) := by
  sorry

end OMA.S_mo_226262

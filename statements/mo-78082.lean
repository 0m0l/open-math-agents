import Mathlib

namespace OMA.S_mo_78082

noncomputable def tbaOp (R : ℝ) (u : ℝ → ℝ) (β : ℝ) : ℝ :=
  Real.exp (-R * Real.cosh β) *
    Real.exp (∫ β', Real.log (1 + u β') / (Real.pi * Real.cosh (β - β')))

theorem main :
    ∀ R : ℝ, 0 < R →
      (∀ u : ℝ → ℝ, Continuous u → (∀ β, 0 ≤ u β ∧ u β ≤ (Real.exp R - 1)⁻¹) →
        ∀ β, 0 ≤ tbaOp R u β ∧ tbaOp R u β ≤ (Real.exp R - 1)⁻¹) ∧
      (∀ u v : ℝ → ℝ, Continuous u → Continuous v →
        (∀ β, 0 ≤ u β ∧ u β ≤ (Real.exp R - 1)⁻¹) →
        (∀ β, 0 ≤ v β ∧ v β ≤ (Real.exp R - 1)⁻¹) →
        ∀ C : ℝ, (∀ β, |u β - v β| ≤ C) →
        ∀ β, |tbaOp R u β - tbaOp R v β| ≤ (Real.exp R - 1)⁻¹ * C) := by
  sorry

end OMA.S_mo_78082

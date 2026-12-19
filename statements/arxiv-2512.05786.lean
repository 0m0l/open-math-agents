import Mathlib

namespace OMA.S_arxiv_2512_05786

open Complex

/-- Global analytic conjugacy to a planar Hamiltonian vector field on an open image. -/
def GloballyHamiltonian (U : Set ℂ) (X : ℂ → ℂ) : Prop :=
  ∃ (V : Set ℂ) (h : ℂ → ℂ) (H : ℂ → ℝ), IsOpen V ∧ Set.BijOn h U V ∧
    AnalyticOnNhd ℝ h U ∧ (∀ z ∈ U, Function.Bijective (fderiv ℝ h z)) ∧
    AnalyticOnNhd ℝ H V ∧ ∀ z ∈ U,
      ((fderiv ℝ h z) (X z)).re = (fderiv ℝ H (h z)) I ∧
      ((fderiv ℝ h z) (X z)).im = -(fderiv ℝ H (h z)) 1

theorem main : ∀ (U : Set ℂ) (X : ℂ → ℂ), IsOpen U → (0 : ℂ) ∈ U →
    (∀ z ∈ U, star z ∈ U) → AnalyticOnNhd ℝ X U →
    X 0 = 0 → Function.Bijective (fderiv ℝ X 0) →
    (∀ z ∈ U, X (star z) = -star (X z)) → GloballyHamiltonian U X := by sorry

end OMA.S_arxiv_2512_05786

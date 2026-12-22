import Mathlib

/-! Gaussian upper bound on spherical heat kernel.
Source: https://mathoverflow.net/questions/308040 -/
namespace OMA.S_mo_308040
open scoped InnerProductSpace
abbrev RoundSphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
/-- Unnormalized Riemannian volume of the round unit sphere. -/
noncomputable def area (n : ℕ) : ℝ :=
  2 * Real.pi ^ ((n + 1 : ℝ) / 2) / Real.Gamma ((n + 1 : ℝ) / 2)
/-- A necessary lower bound on the Gaussian constant. Conservation of mass
and the total volume are the only heat-kernel facts used here. -/
theorem main : ∀ (n : ℕ) (T : ℝ), 0 < T →
    ∀ (μ : MeasureTheory.Measure (RoundSphere n)) [MeasureTheory.IsFiniteMeasure μ],
    μ.real Set.univ = area n →
    ∀ (p : ℝ → RoundSphere n → RoundSphere n → ℝ) (C : ℝ), 0 ≤ C →
    (∀ t ∈ Set.Ioo 0 T, ∀ x, MeasureTheory.Integrable (p t x) μ ∧
      (∫ y, p t x y ∂μ) = 1) →
    (∀ t ∈ Set.Ioo 0 T, ∀ x y, p t x y ≤
      C * t ^ (-(n : ℝ) / 2) *
        Real.exp (-((Real.arccos ⟪(x : EuclideanSpace ℝ (Fin (n + 1))),
          (y : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ)^2) / (5 * t))) →
    T ^ ((n : ℝ) / 2) / area n ≤ C := by sorry
end OMA.S_mo_308040

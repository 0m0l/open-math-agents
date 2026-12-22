import Mathlib
/-! # "Expanding" around the invariant measure
Source: https://mathoverflow.net/questions/303813

A reset semigroup on the Hilbert space ℝ supplies a setting with an exact
first correction. The correction depends on the observable and starting point.
-/
namespace OMA.S_mo_303813
open MeasureTheory Filter
open scoped Topology
noncomputable def P (μ : Measure ℝ) (t : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y, F y ∂μ) + Real.exp (-t) * (F x - ∫ y, F y ∂μ)
noncomputable def correction (μ : Measure ℝ) (t : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-t) * (F x - ∫ y, F y ∂μ)
theorem main : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    (∀ (F : ℝ → ℝ), Integrable F μ → ∀ t, ∫ x, P μ t F x ∂μ = ∫ x, F x ∂μ) ∧
    (∀ (F : ℝ → ℝ), Integrable F μ → ∀ s t x, P μ s (P μ t F) x = P μ (s+t) F x) ∧
    (∀ F x, P μ 0 F x = F x) ∧
    (∀ t x, P μ t (fun _ => 1) x = 1) ∧
    (∀ (F : ℝ → ℝ), Integrable F μ → (∀ x, 0 ≤ F x) → ∀ t, 0 ≤ t → ∀ x, 0 ≤ P μ t F x) ∧
    (∀ (F : BoundedContinuousFunction ℝ ℝ) x t,
      HasDerivAt (fun u => P μ u F x) (-correction μ t F x) t) ∧
    (∀ (F : BoundedContinuousFunction ℝ ℝ) x,
      Tendsto (fun t => correction μ t F x) atTop (𝓝 0)) ∧
    (∀ (F : BoundedContinuousFunction ℝ ℝ) t x,
      |P μ t F x - (∫ y, F y ∂μ) - correction μ t F x| = 0) := by sorry
end OMA.S_mo_303813

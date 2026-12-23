import Mathlib
/-! # Maximization of an integral functional over a closed convex set
https://mathoverflow.net/questions/342173

The prerequisite that the formula defines a functional on the indicated subset of L². -/
namespace OMA.S_mo_342173
open MeasureTheory
noncomputable def value {E : Type} [MeasurableSpace E] (meas : Measure E) (f : Fin 2 → E × E → ℝ) (g : Fin 2 → Fin 2 → E × E → ℝ) (w : Fin 2 → E → ℝ) : ℝ := ∑ i, ∑ j, ∫ z, min (w i z.1 * f j z) (w j z.2 * f i z.swap) * g i j z ∂(meas.prod meas)
theorem main : ∀ (E : Type) [MeasurableSpace E] (meas μ : Measure E) [IsProbabilityMeasure μ], μ ≪ meas → ∀ (f : Fin 2 → E × E → ℝ) (g : Fin 2 → Fin 2 → E × E → ℝ), (∀ i, Measurable (f i) ∧ ∀ z, 0 ≤ f i z) → (∀ i j, Measurable (g i j) ∧ ∀ z, 0 ≤ g i j z) → ∃ F : (Fin 2 → Lp ℝ 2 μ) → ℝ, ∀ (w : Fin 2 → E → ℝ) (hw : ∀ i, MemLp (w i) 2 μ), (∀ᵐ x ∂μ, w 0 x + w 1 x = 1) → F (fun i => (hw i).toLp (w i)) = value meas f g w := by sorry
end OMA.S_mo_342173

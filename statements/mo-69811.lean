import Mathlib
/-! # Weak*-continuity of regular conditional probabilities in time
https://mathoverflow.net/questions/69811
-/
namespace OMA.S_mo_69811
open MeasureTheory Set
/-- At time one a binary signal is disclosed; at time two the terminal value is disclosed. -/
noncomputable def X (t y : ℝ) : ℝ := if t < 1 then 0 else if t < 2 then (if y ≤ 0 then 0 else 1) else y
/-- Conditional law of the terminal coordinate given the observed level. -/
def RCP (μ : Measure ℝ) (t : ℝ) (p : ℝ → Measure ℝ) : Prop :=
  (∀ x, IsProbabilityMeasure (p x)) ∧ (∀ A, MeasurableSet A → Measurable (fun x => p x A)) ∧
  ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
    ∫⁻ y in (X t ⁻¹' B), p (X t y) A ∂μ = μ (A ∩ X t ⁻¹' B)
/-- For any density split evenly across two separated bands, even the common atom
of the level laws admits no continuous choice at the disclosure time. -/
theorem main : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ ≪ volume →
    μ (Iic 0) = 1/2 → μ (Ioi 0 ∩ Iio 1) = 0 →
    ∀ (p : ℝ → ℝ → Measure ℝ), (∀ t ∈ Ico (0:ℝ) 2, RCP μ t (p t)) →
    (∀ t ∈ Ico (0:ℝ) 2, ∀ x, p t x ≪ volume) →
    ¬ (∀ f : BoundedContinuousFunction ℝ ℝ, ContinuousOn (fun t => ∫ y, f y ∂p t 0) (Ico 0 2)) := by sorry
end OMA.S_mo_69811

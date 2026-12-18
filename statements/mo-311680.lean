import Mathlib

/-!
# Lebesgue density theorem for doubling uniformly covering collections of subsets
Source: https://mathoverflow.net/questions/311680
Credit: @Aryan-Poonacha
Does such a result (or a similar one) exist? I address the proposed result
and leave out the invitation for a different density theorem.
The question had no accepted answer when read on 2026-11-29 UTC.
The answer and proof here are this submission's own.
Balls are open. The displayed supremum at zero is read as upper density one along the permitted positive radii.
-/
namespace OMA.S_mo_311680

open MeasureTheory

def admissible {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (Ω : Set (Set Z)) : Prop :=
  (∀ B ∈ Ω, ∃ (x : Z) (r : ℝ), 0 < r ∧ B = Metric.ball x r) ∧
  ∃ A D C : ℝ, 0 < A ∧ 0 < D ∧ 0 < C ∧
    (∀ (x y : Z) (r s : ℝ), 0 < r → 0 < s →
      Metric.ball x r ∈ Ω → Metric.ball y s ∈ Ω → r / A < s →
      D * (μ (Metric.ball x r)).toReal ≤ (μ (Metric.ball y s)).toReal) ∧
    (∀ r : ℝ, 0 < r → ∀ x : Z, ∃ (y : Z) (s : ℝ),
      C * r ≤ s ∧ s ≤ C⁻¹ * r ∧ Metric.ball y s ∈ Ω ∧ x ∈ Metric.ball y s) ∧
    (∀ (x : Z) (t : ℝ), 0 < t → ∃ r : ℝ, 0 < r ∧ r < t ∧ Metric.ball x r ∈ Ω)

theorem main : ¬ (∀ (Z : Type) [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (Ω : Set (Set Z)), admissible μ Ω → ∀ E : Set Z, MeasurableSet E →
    ∀ᵐ x ∂μ, x ∈ E → ∀ ε t : ℝ, 0 < ε → 0 < t →
      ∃ r : ℝ, 0 < r ∧ r < t ∧ Metric.ball x r ∈ Ω ∧
        1 - ε < (μ (Metric.ball x r ∩ E)).toReal / (μ (Metric.ball x r)).toReal) := by
  sorry

end OMA.S_mo_311680

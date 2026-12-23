import Mathlib

/-!
# Stability of the isodiametric inequality in a normed space

MathOverflow question 114369 (https://mathoverflow.net/questions/114369).
For a fixed norm, volume normalization, and diameter bound, the error in symmetric
difference tends to zero with the relative volume deficit. The volume is a Lebesgue
measure on the finite-dimensional real space, represented here by an additive Haar measure.
-/

namespace OMA.S_mo_114369

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
      (r : ℝ), 0 < r →
      ∃ f : ℝ → ℝ≥0, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
        ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ S : Set E,
          NullMeasurableSet S μ →
          (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ r) →
          μ S = ENNReal.ofReal (1 - ε) * μ (Metric.closedBall 0 (r / 2)) →
          ∃ center : E,
            μ (symmDiff S (Metric.closedBall center (r / 2))) ≤ (f ε : ℝ≥0∞) := by
  sorry

end OMA.S_mo_114369

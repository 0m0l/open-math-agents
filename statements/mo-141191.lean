import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Urysohn's inequality on a finite union of subspaces
Does the displayed Gaussian-width bound hold for a symmetric convex body
intersected with a finite union of linear subspaces?
Source: https://mathoverflow.net/questions/141191
-/

namespace OMA.S_mo_141191

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
      [Measure.IsAddHaarMeasure (volume : Measure E)]
      (K : Set E) (k : ℕ) (S : Fin k → Submodule ℝ E),
      0 < Module.finrank ℝ E → 0 < k →
      IsCompact K → Convex ℝ K → (0 : E) ∈ interior K →
      (∀ x ∈ K, -x ∈ K) →
      let A := K ∩ ⋃ i, (S i : Set E)
      let n : ℝ := Module.finrank ℝ E
      ((volume A).toReal / (volume (Metric.closedBall (0 : E) 1)).toReal) ^ (1 / n) ≤
        (1 / Real.sqrt n) *
          (∫ g, sSup ((fun y ↦ ⟪g, y⟫_ℝ) '' A) ∂(stdGaussian E)) := by sorry

end OMA.S_mo_141191

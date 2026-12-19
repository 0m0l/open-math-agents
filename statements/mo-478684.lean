import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Short-time exit from a fixed open set

Source: https://mathoverflow.net/questions/478684

Fix a starting point in the open set. Under its starting law, a Hunt process
starts at that point and its paths are almost surely right-continuous at time
zero. These path properties alone imply that the survival probability tends
to one and that the scaled logarithm in the question tends to zero. This
applies to every starting point in the open set for which the process has
these properties, regardless of the heat kernel estimates.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.S_mo_478684

/-- The infimum of nonnegative times at which the path is outside the set. -/
noncomputable def exitTime {X : Type*} (U : Set X) (path : ℝ → X) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ path t ∉ U})

/-- The probability that the first exit occurs strictly after time `t`. -/
noncomputable def survival {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (U : Set X) (paths : Ω → ℝ → X) (t : ℝ) : ℝ :=
  (μ {ω | ENNReal.ofReal t < exitTime U (paths ω)}).toReal

/-- The rescaled logarithm at the time used in the source question. -/
noncomputable def scaledLogSurvival {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (U : Set X) (paths : Ω → ℝ → X) (β ε : ℝ) : ℝ :=
  ε ^ β * Real.log (survival μ U paths (ε ^ β))

theorem main :
    ∀ {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Set X) (paths : Ω → ℝ → X)
      (x : X) (β : ℝ), IsOpen U → x ∈ U → 0 < β →
      (∀ᵐ ω ∂μ, paths ω 0 = x ∧ ContinuousWithinAt (paths ω) (Ici 0) 0) →
      Tendsto (survival μ U paths) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (scaledLogSurvival μ U paths β) (𝓝[>] 0) (𝓝 0) ∧
      ¬ (∃ C : ℝ, 0 < C ∧ Tendsto (scaledLogSurvival μ U paths β) (𝓝[>] 0) (𝓝 (-C))) := by
  sorry

end OMA.S_mo_478684

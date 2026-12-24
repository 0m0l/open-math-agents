import Mathlib

/-!
# Does this notion of "differential" entropy exist?

Source: https://mathoverflow.net/questions/485951
Credit: @marcusbuffett

Every atomless real probability law is a reparametrization of uniform
measure on the open unit interval by a measurable embedding. The image
has full measure and the inverse on the image is measurable. Thus a
law-invariant entropy unchanged under invertible reparametrizations
up to null sets has the same value on all these laws.
-/

open MeasureTheory Set

namespace OMA.S_mo_485951

theorem main : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ],
    ∃ e : Ioo (0 : ℝ) 1 → ℝ,
      MeasurableEmbedding e ∧
      Measure.map e (volume.comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)) = μ := by
  sorry

end OMA.S_mo_485951

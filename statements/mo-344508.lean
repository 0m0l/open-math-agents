import Mathlib

namespace OMA.S_mo_344508

/-- For every real number `s > 1`, there exists a metric space `X` (with its Borel σ-algebra)
and a subset `A ⊆ X` whose `s`-dimensional Hausdorff measure is `1`. -/
theorem main :
    ∀ s : ℝ, 1 < s →
      ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X) (A : Set X),
        MeasureTheory.Measure.hausdorffMeasure s A = 1 := by
  sorry

end OMA.S_mo_344508

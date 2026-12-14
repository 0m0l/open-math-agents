import Mathlib

/-! Source: https://mathoverflow.net/questions/332357 -/

namespace OMA.S_mo_332357

open MeasureTheory Set Metric

/-- Polar integration computes the pullback volume of the unit ball from the norm of the linear parametrization on the unit sphere. -/
theorem main : ∀ {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (μ : Measure V) [μ.IsAddHaarMeasure] (T : V →L[ℝ] E), Function.Injective T →
    μ {x | ‖T x‖ < 1} =
      ∫⁻ u : sphere (0 : V) 1,
        ENNReal.ofReal ((‖T (u : V)‖⁻¹) ^ Module.finrank ℝ V /
          (Module.finrank ℝ V : ℝ)) ∂μ.toSphere := by sorry

end OMA.S_mo_332357

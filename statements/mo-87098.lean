import Mathlib

/-!
# Marginals of a measure on paths with finite support

Source: https://mathoverflow.net/questions/87098
Credit: @kent234535

This answers question 1 on the stated space of paths with finite support,
taking finite support to mean compact support in time. The time parameter in
the displayed density ranges over all positive reals. The underlying sample
space is arbitrary, so it includes the path space with its evaluation maps.
-/

namespace OMA.S_mo_87098

open MeasureTheory

noncomputable def limitingLaw : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-2 * |x|)))

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ → ℝ),
      (∀ t > 0, Measurable (fun ω => X ω t)) →
      (∀ t > 0, μ.map (fun ω => X ω t) = limitingLaw) →
      ¬ (∀ᵐ ω ∂μ, Continuous (X ω) ∧ HasCompactSupport (X ω)) := by
  sorry

end OMA.S_mo_87098

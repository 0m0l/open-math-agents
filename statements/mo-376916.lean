import Mathlib

/-!
# Is there any nontrivial measure on $L^p$ or Sobolev spaces?

Source: https://mathoverflow.net/questions/376916
Credit: @marcusbuffett

Every nonzero real normed space, including normed Lebesgue and Sobolev
spaces, has a Borel probability measure giving zero mass to each point.
In infinite dimension no Borel measure can assign every ball a strictly
positive finite mass determined by its radius alone.
-/

open MeasureTheory Metric

namespace OMA.S_mo_376916

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E],
    (∃ μ : Measure E, IsProbabilityMeasure μ ∧ ∀ x : E, μ {x} = 0) ∧
    (¬ FiniteDimensional ℝ E → ∀ (μ : Measure E) (g : ℝ → ENNReal),
      (∀ r > 0, 0 < g r ∧ g r < ⊤) →
      ¬ (∀ (x : E) (r : ℝ), 0 < r → μ (ball x r) = g r)) := by
  sorry

end OMA.S_mo_376916

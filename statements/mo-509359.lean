import Mathlib

open MeasureTheory

namespace OMA.S_mo_509359

/-- The supremum of integrals over windows of length delta in the unit interval. -/
noncomputable def concentration (g : ℝ → ℝ) (delta : ℝ) : ℝ :=
  sSup {y | ∃ x ∈ Set.Icc 0 (1 - delta), y = ∫ t in x..(x + delta), g t}

/-- MathOverflow 509359. Is the one-sided concentration function of every
nonnegative integrable function on the unit interval absolutely continuous? -/
theorem main :
    ∀ g : ℝ → ℝ, IntegrableOn g (Set.Icc 0 1) volume →
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 1), 0 ≤ g t) →
      AbsolutelyContinuousOnInterval (concentration g) 0 1 := by
  sorry

end OMA.S_mo_509359

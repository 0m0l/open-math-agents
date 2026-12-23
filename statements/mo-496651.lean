import Mathlib

open MeasureTheory

namespace OMA.S_mo_496651

theorem main :
    ¬ ∃ g : ℝ → ℝ,
      MemLp g (2 : ENNReal) (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∫ x in Set.Icc (0 : ℝ) 1, min x t * g x ∂volume = t := by
  sorry

end OMA.S_mo_496651

import Mathlib

namespace OMA.S_mo_378145

theorem main :
    ¬ ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun p : ℝ × ℝ => p.1 * Real.log (1 + p.2)) := by
  sorry

end OMA.S_mo_378145

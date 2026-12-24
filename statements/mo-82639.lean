import Mathlib

namespace OMA.S_mo_82639

theorem main :
    Filter.Tendsto (fun k : ℕ => (1 - (1 : ℝ) / (2 * (k : ℝ))) ^ k)
      Filter.atTop (nhds (Real.exp (-1 / 2))) ∧
    Real.exp (-1 / 2) > 1 / 2 := by
  sorry

end OMA.S_mo_82639

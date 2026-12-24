import Mathlib

/-!
Source: https://mathoverflow.net/questions/238130
Credit: @Kay0k1

Real rank-one flag obstruction: the compact rotation group contains a quarter-turn stabilizing no real line, so its standard plane has no invariant complete real flag. This concerns triangularization over the base field, not nonexistence of all moduli constructions.
-/

namespace OMA.S_mo_238130

theorem main :
  ¬ ∃ x y a : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ -y = a*x ∧ x = a*y := by
  sorry

end OMA.S_mo_238130

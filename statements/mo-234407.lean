import Mathlib
/-
Source: https://mathoverflow.net/questions/234407
Credit: @Kay0k1
Explicit cyclic covers of the punctured complex line for nZ: the graph x=y^n has unique base coordinate and nonzero vertical Jacobian everywhere. No fundamental group classification.
-/

namespace OMA.S_mo_234407

theorem main :
  ∀ n : ℕ, 0 < n → ∀ y : ℂ, y ≠ 0 →
    (∃! x : ℂ, x ≠ 0 ∧ y^n - x = 0) ∧ deriv (fun z : ℂ => z^n) y ≠ 0 := by
  sorry

end OMA.S_mo_234407

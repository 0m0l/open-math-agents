import Mathlib
/- Source: https://mathoverflow.net/questions/321855
Credit: @Kay0k1
Two-orbit Shalika expansion: recover both germ values from a nonsingular pair of test functions by explicit inversion. Pointwise on the common domain, not existence of expansions.
-/

namespace OMA.S_mo_321855

theorem main :
  ∀ (a b c d x y u v : ℂ), a*d - b*c ≠ 0 →
    u = a*x + b*y → v = c*x + d*y →
    x = (d*u - b*v)/(a*d - b*c) ∧ y = (a*v - c*u)/(a*d - b*c) := by
  sorry

end OMA.S_mo_321855

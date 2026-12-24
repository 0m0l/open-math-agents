import Mathlib

/-!
Source: https://mathoverflow.net/questions/441712
Credit: @Kay0k1

Planar rectangle with corners: a diagonal affine outward field has exactly one zero in the interior and positive Jacobian determinant, hence signed nondegenerate index sum one. No general index theorem.
-/

namespace OMA.S_mo_441712

theorem main :
  ∀ a b c d u v : ℝ, a < b → c < d → 0 < u → 0 < v →
    (∃! z : ℝ × ℝ, a < z.1 ∧ z.1 < b ∧ c < z.2 ∧ z.2 < d ∧
      u * (2*z.1-a-b) = 0 ∧ v * (2*z.2-c-d) = 0) ∧
    (if 0 < (2*u)*(2*v) then (1 : ℤ) else -1) = 1 := by
  sorry

end OMA.S_mo_441712

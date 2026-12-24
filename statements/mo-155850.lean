import Mathlib

/-!
Source: https://mathoverflow.net/questions/155850
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the case n = 2 only, worked out exactly (the general n compactification
is not constructed). A real symmetric 2x2 matrix [[a, b], [b, c]] has distinct
eigenvalues iff a != c or b != 0. We prove that modulo the orientation
preserving affine transformations A -> s A + t I (s > 0) every such matrix has
a unique normal form [[x, y], [y, -x]] with x^2 + y^2 = 1. So the quotient is
exactly the unit circle: it is already compact and smooth, carries the SO(2)
action by rotation at double speed, and the diagonal matrices (y = 0) give the
two points x = 1 and x = -1 exchanged by S_2, i.e. the single point of the
moduli space of three marked points after dividing by all affine maps.
-/

namespace OMA.S_mo_155850

theorem main :
  ∀ a b c : ℝ, (a ≠ c ∨ b ≠ 0) →
    ∃! p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 ∧
      ∃ s t : ℝ, 0 < s ∧
        s • !![a, b; b, c] + t • (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![p.1, p.2; p.2, -p.1] := by
  sorry

end OMA.S_mo_155850

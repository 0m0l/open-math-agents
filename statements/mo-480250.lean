import Mathlib

namespace OMA.S_mo_480250

/--
# Lifting a morphism between quasi-projective varieties

Source: https://mathoverflow.net/questions/480250

The proposed general lifting guarantee is false. A counterexample is
`V = G_m` over `ℝ`, with the free action of the group `{±1}` by multiplication.
Its algebraic quotient map is the squaring map `x ↦ x²` on `G_m`. The constant
regular map from `A¹` to the quotient with value `-1` has no regular lift:
such a lift would give a polynomial `F` with `F² = -1`.
-/
theorem main : ¬ ∃ F : Polynomial ℝ, F ≠ 0 ∧ F ^ 2 = (-1 : Polynomial ℝ) := by
  sorry

end OMA.S_mo_480250

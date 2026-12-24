import Mathlib
/- Source: https://mathoverflow.net/questions/144714
Credit: @Kay0k1
Rank-two Weil-Deligne linear algebra with nonzero monodromy in Jordan coordinates: the scaling relation forces simultaneous upper triangularity and the diagonal ratio. No p-adic comparison or Langlands claim.
-/

namespace OMA.S_mo_144714

theorem main :
  ∀ (G : Type) (a c d q : G → ℂ),
    (∀ g x y, (a g * y, c g * y) = (q g * (c g * x + d g * y), (0 : ℂ))) ↔
    (∀ g, c g = 0 ∧ a g = q g * d g) := by
  sorry

end OMA.S_mo_144714

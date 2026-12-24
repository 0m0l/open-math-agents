import Mathlib

/-!
Source: https://mathoverflow.net/questions/133935
Credit: @Kay0k1

Rank one at each vertex of the two-stratum projective-line nearby/vanishing cycle quiver. With trivial open monodromy the two arrows have zero product; classify up to vertex rescaling into three normal forms. No sheaf-quiver equivalence is asserted.
-/

namespace OMA.S_mo_133935

theorem main :
  ∀ (K : Type) [Field K] (a b : K), a * b = 0 ↔
    ∃ u : K, u ≠ 0 ∧ ((u*a = 0 ∧ b/u = 0) ∨ (u*a = 1 ∧ b/u = 0) ∨ (u*a = 0 ∧ b/u = 1)) := by
  sorry

end OMA.S_mo_133935

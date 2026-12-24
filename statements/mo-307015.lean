import Mathlib

/-!
Source: https://mathoverflow.net/questions/307015
Credit: @Kay0k1

For abelian Lie algebras the adjoint cochain differential vanishes. On degree zero, any bilinear multiplication natural under scalar doubling is zero, excluding a natural unital Gerstenhaber product on nonzero adjoint cohomology. Not an obstruction to nonunital zero products.
-/

namespace OMA.S_mo_307015

theorem main :
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [Nontrivial V]
    (m : V →ₗ[ℚ] V →ₗ[ℚ] V), (∀ x y, m (x+x) (y+y) = m x y + m x y) →
    (∀ x y, m x y = 0) ∧ ¬ ∃ e, ∀ x, m e x = x := by
  sorry

end OMA.S_mo_307015

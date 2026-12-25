import Mathlib

/-!
Source: https://mathoverflow.net/questions/321674
Credit: @Kay0k1

Conditional Abel-Jacobi bound: if distinct rational points have nonzero divisor-class difference and multiplication by m kills their images, the point count is bounded by rational m-torsion. No construction of the Jacobian.
-/

namespace OMA.S_mo_321674

theorem main :
  ∀ (C J : Type) [Fintype C] [AddCommGroup J] (m : ℕ)
    (a : C → J) (T : Finset J), (∀ x y, x ≠ y → a x - a y ≠ 0) →
    (∀ x, m • a x = 0) → (∀ j, j ∈ T ↔ m • j = 0) →
    Fintype.card C ≤ T.card := by
  sorry

end OMA.S_mo_321674

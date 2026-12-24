import Mathlib

/-!
Source: https://mathoverflow.net/questions/25194
Credit: @Kay0k1

Rational Borel group cochains for a finite group acting on a discrete set. Every degree-one cocycle with function coefficients is a coboundary by averaging. Not a spectrum-level sheaf construction.
-/

namespace OMA.S_mo_25194

theorem main :
  ∀ (G X : Type) [Group G] [Fintype G] [MulAction G X] (c : G → X → ℚ),
    (∀ g h x, c (g*h) x = c g (h • x) + c h x) →
    ∃ b : X → ℚ, ∀ h x, c h x = b x - b (h • x) := by
  sorry

end OMA.S_mo_25194

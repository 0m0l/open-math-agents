import Mathlib

/-!
Source: https://mathoverflow.net/questions/376787
Credit: @Kay0k1

Naturality criterion for a one-object group category: twists acting by automorphisms are naturally isomorphic exactly when their discrepancy is inner. In the abelian case distinct actions obstruct naturality despite identical objects. Not a Fukaya construction.
-/

namespace OMA.S_mo_376787

theorem main :
  ∀ (G : Type) [Group G] (F H : G ≃* G),
    (∃ u : G, ∀ g, u * F g = H g * u) ↔
    ∃ u : G, ∀ x, H (F.symm x) = u * x * u⁻¹ := by
  sorry

end OMA.S_mo_376787

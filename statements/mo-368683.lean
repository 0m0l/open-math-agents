import Mathlib

/-!
Source: https://mathoverflow.net/questions/368683
Credit: @Kay0k1

Finite quotient case of the stable finite submodule construction for D_dif plus: every vector belongs to a finitely generated stable submodule for a finite linear action. No construction of a universal period ring or infinite semilinear descent.
-/

namespace OMA.S_mo_368683

theorem main :
  ∀ (R M G : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Group G] [Finite G] (ρ : G →* (M →ₗ[R] M)) (x : M),
    ∃ N : Submodule R M, N.FG ∧ x ∈ N ∧ ∀ g, ∀ y ∈ N, ρ g y ∈ N := by
  sorry

end OMA.S_mo_368683

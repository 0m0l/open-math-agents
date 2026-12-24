import Mathlib

/-!
Source: https://mathoverflow.net/questions/14179
Credit: @Kay0k1

Monodromy model for a connected locus with markings forming a group torsor. Components given by right multiplication by loop monodromies are left cosets; connectedness iff monodromy is onto. No trigonal monodromy computation.
-/

namespace OMA.S_mo_14179

theorem main :
  ∀ (G H : Type) [Group G] [Group H] (ρ : H →* G),
    (∀ x y : G, (∃ a, x * ρ a = y) ↔ x⁻¹ * y ∈ ρ.range) ∧
    ((∀ x y : G, ∃ a, x * ρ a = y) ↔ Function.Surjective ρ) := by
  sorry

end OMA.S_mo_14179

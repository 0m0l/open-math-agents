import Mathlib

/-!
Source: https://mathoverflow.net/questions/149865
Credit: @Kay0k1

Part 2: centralizer inclusion reverses holonomy inclusion for double-centralizer closed holonomy sets. No flow existence or uniqueness claim.
-/

namespace OMA.S_mo_149865

theorem main :
  ∀ (G : Type) [Group G] (H K : Set G),
    let C := fun S : Set G => {x : G | ∀ y ∈ S, x*y = y*x}
    C (C H) = H → C (C K) = K → (C H ⊆ C K ↔ K ⊆ H) := by
  sorry

end OMA.S_mo_149865

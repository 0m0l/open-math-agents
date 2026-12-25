import Mathlib

/-!
Source: https://mathoverflow.net/questions/187697
Credit: @Kay0k1

For an infinite simple monster every homomorphism with finite image is trivial. In particular this excludes nontrivial finite-image unitary representations; infinite-image representations are not classified.
-/

namespace OMA.S_mo_187697

theorem main :
  ∀ (G H : Type) [Group G] [Group H] [Infinite G] [IsSimpleGroup G]
    (ρ : G →* H), (Set.range ρ).Finite → ∀ g, ρ g = 1 := by
  sorry

end OMA.S_mo_187697

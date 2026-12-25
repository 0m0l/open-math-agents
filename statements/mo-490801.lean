import Mathlib

/-!
Source: https://mathoverflow.net/questions/490801
Credit: @Kay0k1

Degree zero for finite extensions in canonical subgroup-quotient form. Using the standard reciprocal-order formula for finite-group L2 Betti zero, this proves multiplicativity without assuming a split extension. No higher degrees or infinite groups.
-/

namespace OMA.S_mo_490801

theorem main :
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) [H.Normal],
    (Nat.card G : ℚ)⁻¹ = (Nat.card H : ℚ)⁻¹ * (Nat.card (G ⧸ H) : ℚ)⁻¹ := by
  sorry

end OMA.S_mo_490801

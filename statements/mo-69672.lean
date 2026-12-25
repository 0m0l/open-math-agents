import Mathlib

/-!
Source: https://mathoverflow.net/questions/69672
Credit: @Kay0k1

Posetal strict case of internal hom: for nerves of preorders the pointwise ordered monotone maps have the cartesian exponential universal property. Proved on order data, not general weak complicial sets.
-/

namespace OMA.S_mo_69672

theorem main :
  ∀ (A B C : Type) [Preorder A] [Preorder B] [Preorder C],
    Nonempty (((A × B) →o C) ≃ (A →o (B →o C))) := by
  sorry

end OMA.S_mo_69672

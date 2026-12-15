import Mathlib

/-!
# The ideal frame of a Boolean algebra and reconstruction

Source: https://mathoverflow.net/questions/172670
Credit: @marcusbuffett
-/

namespace OMA.S_mo_172670

open scoped BigOperators

open Order

/-- The ideals of a Boolean algebra form a frame. The Boolean algebra of
answers is recovered as the complemented part of this frame, via principal
ideals. The order isomorphism determines the Boolean operations there. -/
theorem main : ∀ (B : Type*) [BooleanAlgebra B],
    (∀ (I : Ideal B) (S : Set (Ideal B)), I ⊓ sSup S = ⨆ J ∈ S, I ⊓ J) ∧
    Nonempty (B ≃o {I : Ideal B // ∃ J : Ideal B, IsCompl I J}) := by
  sorry

end OMA.S_mo_172670

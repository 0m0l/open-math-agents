import Mathlib

/-!
Source: https://mathoverflow.net/questions/158091
Credit: @Kay0k1

No small family of small types exhausts sets up to equivalence: diagonalize in the powerset of its dependent sum. This is a size obstruction, not a survey of foundations.
-/

namespace OMA.S_mo_158091

theorem main :
  ∀ (I : Type) (A : I → Type), ∃ B : Type, ∀ i, IsEmpty (A i ≃ B) := by
  sorry

end OMA.S_mo_158091

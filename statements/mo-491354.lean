import Mathlib

/-!
Source: https://mathoverflow.net/questions/491354
Credit: @Kay0k1

Algebraic obstruction to a unital DGA cobordism map: if a source generator has differential one and the target admits an augmentation annihilating boundaries, no such map exists. No geometric realization of a cobordism is asserted.
-/

namespace OMA.S_mo_491354

theorem main :
  ∀ (A B K : Type) [Ring A] [Ring B] [Field K] (d : A → A) (δ : B → B)
    (ε : B →+* K), (∀ y, ε (δ y) = 0) → (∃ x, d x = 1) →
    ¬ ∃ F : A →+* B, ∀ x, F (d x) = δ (F x) := by
  sorry

end OMA.S_mo_491354

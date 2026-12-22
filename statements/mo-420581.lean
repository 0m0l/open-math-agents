import Mathlib

namespace OMA.S_mo_420581

theorem main :
    ∀ (F : Type) [Field F] [Fintype F],
      (∃ g : Fˣ, ∀ x : Fˣ, ∃ k : ℕ, g ^ k = x) ∧
      ∀ g : Fˣ, (∀ x : Fˣ, ∃ k : ℕ, g ^ k = x) ↔ orderOf g = Fintype.card F - 1 := by
  sorry

end OMA.S_mo_420581

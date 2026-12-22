import Mathlib

namespace OMA.S_mo_233042

theorem main :
    ∀ L : ℕ, ∃ a : ℕ, 1 ≤ a ∧ ∀ n : ℕ, a ≤ n → n < a + L →
      ¬ Nat.Prime n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n ≠ p * q := by
  sorry

end OMA.S_mo_233042

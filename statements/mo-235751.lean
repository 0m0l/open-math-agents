import Mathlib

namespace OMA.S_mo_235751

theorem main :
    ∀ (p n : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] [Nontrivial G]
      [Group.IsNilpotent G],
      Nat.card G = p ^ n →
      Nat.card (G × Multiplicative (ZMod p)) = p ^ (n + 1) ∧
      Group.nilpotencyClass (G × Multiplicative (ZMod p)) = Group.nilpotencyClass G ∧
      ((n + 1 : ℤ) - Group.nilpotencyClass (G × Multiplicative (ZMod p))) =
        ((n : ℤ) - Group.nilpotencyClass G) + 1 := by
  sorry

end OMA.S_mo_235751

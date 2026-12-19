import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace OMA.S_mo_262598

/--
Uniqueness of groups of order `p * q` when `p < q` are primes with `p ∤ q - 1`, and in
particular for the composite order `15` (MathOverflow 262598, comment by Gabriel Verret):
1. Every group of order `p * q` (with `p < q` primes and `¬ (p ∣ q - 1)`) is cyclic, so all
   groups of order `p * q` are pairwise isomorphic.
2. In particular, `15` is composite, yet every group of order `15` is cyclic and any two
   groups of order `15` are isomorphic.
-/
theorem main :
    (∀ (p q : ℕ), p.Prime → q.Prime → p < q → ¬ (p ∣ q - 1) →
      (∀ (G : Type) [Group G], Nat.card G = p * q → IsCyclic G) ∧
      (∀ (G H : Type) [Group G] [Group H],
        Nat.card G = p * q → Nat.card H = p * q → Nonempty (G ≃* H))) ∧
    (¬ Nat.Prime 15 ∧
      ∀ (G H : Type) [Group G] [Group H],
        Nat.card G = 15 → Nat.card H = 15 → Nonempty (G ≃* H)) := by
  sorry

end OMA.S_mo_262598

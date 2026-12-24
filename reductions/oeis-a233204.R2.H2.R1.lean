import OMAReductions.R_oeis_a233204_R2

/-!
Split tail 3 < n at n = 300.
-/

namespace OMA.R_oeis_a233204_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 300 → Nat.nth Nat.Prime (n - 2) % 5 ≠ 1 → ¬ (2 * Nat.nth Nat.Prime (n - 2) + 3).Prime → ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧ (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Nat.nth Nat.Prime (n - 2) % 5 ≠ 1 → ¬ (2 * Nat.nth Nat.Prime (n - 2) + 3).Prime → ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧ (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime

theorem main : H1 → H2 → OMA.R_oeis_a233204_R2.H2 := by
  intro h1 h2 n hn hm hnp
  by_cases hle : n ≤ 300
  · exact h1 n hn hle hm hnp
  · exact h2 n (by omega) hm hnp

end OMA.R_oeis_a233204_R2_H2_R1

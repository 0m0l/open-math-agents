import OMAReductions.R_oeis_a210650_R1

/-!
Split tail 23 < n at n = 50.
-/

namespace OMA.R_oeis_a210650_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 23 < n → n ≤ 50 → 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (((2 ^ k - 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k - 1) * 2 ^ n + 1).Prime ∨ ((2 ^ k + 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k + 1) * 2 ^ n + 1).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 50 < n → 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (((2 ^ k - 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k - 1) * 2 ^ n + 1).Prime ∨ ((2 ^ k + 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k + 1) * 2 ^ n + 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a210650_R1.H2 := by
  intro h1 h2 n hn h1n
  by_cases hle : n ≤ 50
  · exact h1 n hn hle h1n
  · exact h2 n (by omega) h1n

end OMA.R_oeis_a210650_R1_H2_R1

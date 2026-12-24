import OMAReductions.R_mse_4520132_R1

namespace OMA.R_mse_4520132_R1_H1_R1

/-- Even case of `mse-4520132.R1.H1`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 0 < k → k ≤ 100 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 5 → k ≠ 24 → k ≠ 30 →
    ∃ m n : ℕ, k ^ (2 ^ m) ≤ Nat.factorial^[n] 4 ∧ Nat.factorial^[n] 4 < (k + 1) ^ (2 ^ m)

/-- Odd case of `mse-4520132.R1.H1`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 0 < k → k ≤ 100 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 5 → k ≠ 24 → k ≠ 30 →
    ∃ m n : ℕ, k ^ (2 ^ m) ≤ Nat.factorial^[n] 4 ∧ Nat.factorial^[n] 4 < (k + 1) ^ (2 ^ m)

theorem main : H1 → H2 → OMA.R_mse_4520132_R1.H1 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mse_4520132_R1_H1_R1

import OMAReductions.R_oeis_a072296_R1_H2_R1_H1_R1_H2_R1

/-!
Split tail 45 < n at n = 345.
-/

namespace OMA.R_oeis_a072296_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 45 < n → n ≤ 345 → (6 * n + 1).Prime → ¬ (2 * (6 * n + 1) - 3).Prime → ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 1).Prime ∧ (6 * (n + d) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 345 < n → (6 * n + 1).Prime → ¬ (2 * (6 * n + 1) - 3).Prime → ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 1).Prime ∧ (6 * (n + d) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn hp hnp
  by_cases hle : n ≤ 345
  · exact h1 n hn hle hp hnp
  · exact h2 n (by omega) hp hnp

end OMA.R_oeis_a072296_R1_H2_R1_H1_R1_H2_R1_H2_R1

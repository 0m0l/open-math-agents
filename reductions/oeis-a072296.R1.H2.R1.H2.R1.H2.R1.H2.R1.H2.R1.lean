import OMAReductions.R_oeis_a072296_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 480 < n at n = 780.
-/

namespace OMA.R_oeis_a072296_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 480 < n → n ≤ 780 → (6 * n + 5).Prime → ¬ (2 * (6 * n + 5) - 3).Prime → ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime

def H2 : Prop :=
  ∀ n : ℕ, 780 < n → (6 * n + 5).Prime → ¬ (2 * (6 * n + 5) - 3).Prime → ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hp hnp
  by_cases hle : n ≤ 780
  · exact h1 n hn hle hp hnp
  · exact h2 n (by omega) hp hnp

end OMA.R_oeis_a072296_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

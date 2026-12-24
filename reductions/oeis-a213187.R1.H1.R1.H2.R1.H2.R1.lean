import OMAReductions.R_oeis_a213187_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 454 < n at n = 754.
-/

namespace OMA.R_oeis_a213187_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 454 < n → n ≤ 754 → ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 754 < n → ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1)

theorem main : H1 → H2 → OMA.R_oeis_a213187_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 754
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a213187_R1_H1_R1_H2_R1_H2_R1

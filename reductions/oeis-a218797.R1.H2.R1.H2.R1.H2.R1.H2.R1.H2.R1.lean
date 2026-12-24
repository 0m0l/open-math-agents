import OMAReductions.R_oeis_a218797_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 8300 < n at n = 8600.
-/

namespace OMA.R_oeis_a218797_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 8300 < n → n ≤ 8600 → 1715 ≤ n → ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 8600 < n → 1715 ≤ n → ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a218797_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h1715
  by_cases hle : n ≤ 8600
  · exact h1 n hn hle h1715
  · exact h2 n (by omega) h1715

end OMA.R_oeis_a218797_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

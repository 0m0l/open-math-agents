import OMAReductions.R_oeis_a218825_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 799 < n at n = 1099.
-/

namespace OMA.R_oeis_a218825_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 799 < n → n ≤ 1099 → 8 < n → ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 1099 < n → 8 < n → ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a218825_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h8
  by_cases hle : n ≤ 1099
  · exact h1 n hn hle h8
  · exact h2 n (by omega) h8

end OMA.R_oeis_a218825_R1_H2_R1_H2_R1_H2_R1_H2_R1

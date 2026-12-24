import OMAReductions.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 6450 < n at n = 6750.
-/

namespace OMA.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 6450 < n → n ≤ 6750 → 5 < n → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 6750 < n → 5 < n → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem main : H1 → H2 → OMA.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h5
  by_cases hle : n ≤ 6750
  · exact h1 n hn hle h5
  · exact h2 n (by omega) h5

end OMA.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

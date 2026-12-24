import OMAReductions.R_oeis_a083338_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 300 < n at n = 600.
-/

namespace OMA.R_oeis_a083338_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 300 < n → n ≤ 600 → n % 4 = 3 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 600 < n → n % 4 = 3 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem main : H1 → H2 → OMA.R_oeis_a083338_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n ho hn hm
  by_cases hle : n ≤ 600
  · exact h1 n ho hn hle hm
  · exact h2 n ho (by omega) hm

end OMA.R_oeis_a083338_R1_H2_R1_H2_R1_H2_R1

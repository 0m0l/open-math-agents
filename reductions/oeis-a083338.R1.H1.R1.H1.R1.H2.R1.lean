import OMAReductions.R_oeis_a083338_R1_H1_R1_H1_R1
import Mathlib

/-!
Split tail 153 < n at n = 453.
-/

namespace OMA.R_oeis_a083338_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 153 < n → n ≤ 453 → Even n → n % 4 = 0 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 453 < n → Even n → n % 4 = 0 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

theorem main : H1 → H2 → OMA.R_oeis_a083338_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hn he h4
  by_cases hle : n ≤ 453
  · exact h1 n hn hle he h4
  · exact h2 n (by omega) he h4

end OMA.R_oeis_a083338_R1_H1_R1_H1_R1_H2_R1

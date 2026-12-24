import OMAReductions.R_oeis_a083338_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 453 < n at n = 753.
-/

namespace OMA.R_oeis_a083338_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 453 < n → n ≤ 753 → Even n → n % 4 = 2 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 753 < n → Even n → n % 4 = 2 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

theorem main : H1 → H2 → OMA.R_oeis_a083338_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn he hm
  by_cases hle : n ≤ 753
  · exact h1 n hn hle he hm
  · exact h2 n (by omega) he hm

end OMA.R_oeis_a083338_R1_H1_R1_H2_R1_H2_R1_H2_R1

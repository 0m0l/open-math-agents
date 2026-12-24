import OMAReductions.R_oeis_a007944_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
Split tail 40150 < n at n = 40450.
-/

namespace OMA.R_oeis_a007944_R1_H2_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 40150 < n → n ≤ 40450 → Even n → ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 40450 < n → Even n → ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n

theorem main : H1 → H2 → OMA.R_oeis_a007944_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hn he
  by_cases hle : n ≤ 40450
  · exact h1 n hn hle he
  · exact h2 n (by omega) he

end OMA.R_oeis_a007944_R1_H2_R1_H2_R1_H4_R1_H2_R1

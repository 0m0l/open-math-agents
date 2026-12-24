import OMAReductions.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 5450 < n at n = 5750.
-/

namespace OMA.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 5450 < n → n ≤ 5750 → n.Prime → n % 8 = 1 → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 5750 < n → n.Prime → n % 8 = 1 → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn hp hm
  by_cases hle : n ≤ 5750
  · exact h1 n hn hle hp hm
  · exact h2 n (by omega) hp hm

end OMA.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

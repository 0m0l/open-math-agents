import OMAReductions.R_oeis_a057368_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 3150 < n at n = 3450.
-/

namespace OMA.R_oeis_a057368_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 3150 < n → n ≤ 3450 → Odd n → 3 ≤ n → ¬ n.Prime → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3450 < n → Odd n → 3 ≤ n → ¬ n.Prime → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a057368_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn ho h3 hnp
  by_cases hle : n ≤ 3450
  · exact h1 n hn hle ho h3 hnp
  · exact h2 n (by omega) ho h3 hnp

end OMA.R_oeis_a057368_R1_H2_R1_H2_R1_H2_R1

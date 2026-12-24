import OMAReductions.R_oeis_a077767_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
Split tail 1700 < n at n = 2000.
-/

namespace OMA.R_oeis_a077767_R1_H2_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1700 < n → n ≤ 2000 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a077767_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2000
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a077767_R1_H2_R1_H2_R1_H4_R1_H2_R1

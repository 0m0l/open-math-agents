import OMAReductions.R_oeis_a279931_R1_H2_R1_H4_R1
import Mathlib

/-!
Split tail 1550 < n at n = 1850.
-/

namespace OMA.R_oeis_a279931_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1550 < n → n ≤ 1850 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 1850 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a279931_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1850
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a279931_R1_H2_R1_H4_R1_H2_R1

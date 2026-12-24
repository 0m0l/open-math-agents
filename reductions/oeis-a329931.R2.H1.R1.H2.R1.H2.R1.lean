import OMAReductions.R_oeis_a329931_R2_H1_R1_H2_R1
import Mathlib

/-!
Split tail 164 < n at n = 464.
-/

namespace OMA.R_oeis_a329931_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 164 < n → n ≤ 464 → ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 464 < n → ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a329931_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 464
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a329931_R2_H1_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a343974_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 350 < n at n = 650.
-/

namespace OMA.R_oeis_a343974_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 650 → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime

def H2 : Prop :=
  ∀ n : ℕ, 650 < n → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime

theorem main : H1 → H2 → OMA.R_oeis_a343974_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 650
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a343974_R1_H2_R1_H1_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a220272_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1450 < n at n = 1750.
-/

namespace OMA.R_oeis_a220272_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1450 < n → n ≤ 1750 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1750 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a220272_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1750
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a220272_R1_H2_R1_H2_R1_H2_R1_H2_R1

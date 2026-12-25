import OMAReductions.R_oeis_a187758_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1454 < n at n = 1754.
-/

namespace OMA.R_oeis_a187758_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1454 < n → n ≤ 1754 → 4 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1754 < n → 4 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem main : H1 → H2 → OMA.R_oeis_a187758_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h4
  by_cases hle : n ≤ 1754
  · exact h1 n hn hle h4
  · exact h2 n (by omega) h4

end OMA.R_oeis_a187758_R1_H2_R1_H2_R1_H2_R1_H2_R1

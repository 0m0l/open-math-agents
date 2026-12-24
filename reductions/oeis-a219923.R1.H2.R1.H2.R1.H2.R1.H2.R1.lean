import OMAReductions.R_oeis_a219923_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 2073 < n at n = 2373.
-/

namespace OMA.R_oeis_a219923_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2073 < n → n ≤ 2373 → 623 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2373 < n → 623 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219923_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h623
  by_cases hle : n ≤ 2373
  · exact h1 n hn hle h623
  · exact h2 n (by omega) h623

end OMA.R_oeis_a219923_R1_H2_R1_H2_R1_H2_R1_H2_R1

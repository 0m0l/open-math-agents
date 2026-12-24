import OMAReductions.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 4450 < n at n = 4750.
-/

namespace OMA.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4450 < n → n ≤ 4750 → n > 1 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop :=
  ∀ n : ℕ, 4750 < n → n > 1 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem main : H1 → H2 → OMA.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hgt
  by_cases hle : n ≤ 4750
  · exact h1 n hn hle hgt
  · exact h2 n (by omega) hgt

end OMA.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1

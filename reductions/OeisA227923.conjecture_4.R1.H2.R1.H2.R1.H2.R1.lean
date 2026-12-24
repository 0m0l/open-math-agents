import OMAReductions.R_OeisA227923_conjecture_4_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1451 < n at n = 1751.
-/

namespace OMA.R_OeisA227923_conjecture_4_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1451 < n → n ≤ 1751 → n > 1 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1751 < n → n > 1 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime

theorem main : H1 → H2 → OMA.R_OeisA227923_conjecture_4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hgt
  by_cases hle : n ≤ 1751
  · exact h1 n hn hle hgt
  · exact h2 n (by omega) hgt

end OMA.R_OeisA227923_conjecture_4_R1_H2_R1_H2_R1_H2_R1

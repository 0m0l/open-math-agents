import OMAReductions.R_OeisA229969_conjecture_4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 2454 < n at n = 2754.
-/

namespace OMA.R_OeisA229969_conjecture_4_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2454 < n → n ≤ 2754 → n > 4 → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2754 < n → n > 4 → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hgt
  by_cases hle : n ≤ 2754
  · exact h1 n hn hle hgt
  · exact h2 n (by omega) hgt

end OMA.R_OeisA229969_conjecture_4_R1_H2_R1_H2_R1_H2_R1_H2_R1

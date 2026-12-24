import OMAReductions.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1604 < n at n = 1904.
-/

namespace OMA.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1604 < n → n ≤ 1904 → n > 4 → n ≠ 13 → ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1904 < n → n > 4 → n ≠ 13 → ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hgt hne
  by_cases hle : n ≤ 1904
  · exact h1 n hn hle hgt hne
  · exact h2 n (by omega) hgt hne

end OMA.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1

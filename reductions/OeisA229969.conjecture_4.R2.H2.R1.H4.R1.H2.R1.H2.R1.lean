import OMAReductions.R_OeisA229969_conjecture_4_R2_H2_R1_H4_R1_H2_R1
import Mathlib

/-!
Split tail 2250 < n at n = 2550.
-/

namespace OMA.R_OeisA229969_conjecture_4_R2_H2_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2250 < n → n ≤ 2550 → n % 5 = 3 → ∃ y : ℕ, 0 < y ∧ y < n - 6 ∧ (2 * y + 1).Prime ∧ (12 * y * (n - 6 - y) - 1).Prime ∧ (12 * y * (n - 6 - y) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2550 < n → n % 5 = 3 → ∃ y : ℕ, 0 < y ∧ y < n - 6 ∧ (2 * y + 1).Prime ∧ (12 * y * (n - 6 - y) - 1).Prime ∧ (12 * y * (n - 6 - y) + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_4_R2_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hn hm
  by_cases hle : n ≤ 2550
  · exact h1 n hn hle hm
  · exact h2 n (by omega) hm

end OMA.R_OeisA229969_conjecture_4_R2_H2_R1_H4_R1_H2_R1_H2_R1

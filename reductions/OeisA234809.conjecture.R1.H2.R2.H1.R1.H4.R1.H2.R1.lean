import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H1_R1_H4_R1
import Mathlib

/-!
Split tail 22150 < n at n = 22450.
-/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R2_H1_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 22150 < n → n ≤ 22450 → Even n → ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 22450 < n → Even n → ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA234809_conjecture_R1_H2_R2_H1_R1_H4_R1.H2 := by
  intro h1 h2 n hn he
  by_cases hle : n ≤ 22450
  · exact h1 n hn hle he
  · exact h2 n (by omega) he

end OMA.R_OeisA234809_conjecture_R1_H2_R2_H1_R1_H4_R1_H2_R1

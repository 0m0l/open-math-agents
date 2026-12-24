import OMAReductions.R_OeisA232194_conjecture_3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-!
Split tail 2650 < n at n = 2950.
-/

namespace OMA.R_OeisA232194_conjecture_3_R1_H2_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2650 < n → n ≤ 2950 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2950 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime

theorem main : H1 → H2 → OMA.R_OeisA232194_conjecture_3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2950
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_OeisA232194_conjecture_3_R1_H2_R1_H4_R1_H2_R1_H2_R1

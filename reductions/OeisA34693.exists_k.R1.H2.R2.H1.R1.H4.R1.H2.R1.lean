import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H1_R1_H4_R1
import Mathlib

/-!
Split tail 8150 < m at m = 8450.
-/

namespace OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 8150 < m → m ≤ 8450 → m % 2 = 1 → ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 8450 < m → m % 2 = 1 → ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1_H4_R1.H2 := by
  intro h1 h2 m hm ho
  by_cases hle : m ≤ 8450
  · exact h1 m hm hle ho
  · exact h2 m (by omega) ho

end OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1_H4_R1_H2_R1

import OMAReductions.R_OeisA34693_exists_k_stronger_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
Split tail 50300 < m at m = 50600.
-/

namespace OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 50300 < m → m ≤ 50600 → ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 50600 < m → ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 50600
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1_H3_R1_H2_R1_H2_R1

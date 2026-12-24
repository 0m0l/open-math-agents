import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1
import Mathlib

/-!
Split tail 3650 < m at m = 3950.
-/

namespace OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 3650 < m → m ≤ 3950 → ∃ k < 4 * m, (4 * m * k + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 3950 < m → ∃ k < 4 * m, (4 * m * k + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 3950
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1_H2_R1

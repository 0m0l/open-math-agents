import OMAReductions.R_OeisA34693_exists_k_stronger_R1_H2_R1_H1_R1
import Mathlib

/-!
Split tail 200150 < m at m = 200450.
-/

namespace OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 200150 < m → m ≤ 200450 → Odd m → ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 200450 < m → Odd m → ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hm ho
  by_cases hle : m ≤ 200450
  · exact h1 m hm hle ho
  · exact h2 m (by omega) ho

end OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1_H1_R1_H2_R1

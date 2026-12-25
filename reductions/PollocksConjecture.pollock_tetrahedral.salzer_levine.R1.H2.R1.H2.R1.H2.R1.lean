import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 344017 < N at N = 344317.
-/

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, 344017 < N → N ≤ 344317 → ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N

def H2 : Prop :=
  ∀ N : ℕ, 344317 < N → ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N

theorem main : H1 → H2 → OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hN
  by_cases hle : N ≤ 344317
  · exact h1 N hN hle
  · exact h2 N (by omega)

end OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1_H2_R1_H2_R1

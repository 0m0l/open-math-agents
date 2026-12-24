import OMAReductions.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
Split tail 9150 < k at k = 9450.
-/

namespace OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 9150 < k → k ≤ 9450 → ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime

def H2 : Prop :=
  ∀ k : ℕ, 9450 < k → ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 9450
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

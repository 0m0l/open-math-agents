import OMAReductions.R_oeis_a087243_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 766 < k at k = 1066.
-/

namespace OMA.R_oeis_a087243_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 766 < k → k ≤ 1066 → ¬ (6 * k + 5).Prime → ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 1066 < k → ¬ (6 * k + 5).Prime → ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a087243_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk hnp
  by_cases hle : k ≤ 1066
  · exact h1 k hk hle hnp
  · exact h2 k (by omega) hnp

end OMA.R_oeis_a087243_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

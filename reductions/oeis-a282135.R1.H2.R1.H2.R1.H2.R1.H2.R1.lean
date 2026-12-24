import OMAReductions.R_oeis_a282135_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 500 < k at k = 800.
-/

namespace OMA.R_oeis_a282135_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 500 < k → k ≤ 800 → ¬ (3 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k

def H2 : Prop :=
  ∀ k : ℕ, 800 < k → ¬ (3 * k + 1).Prime → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk hp1 hp2
  by_cases hle : k ≤ 800
  · exact h1 k hk hle hp1 hp2
  · exact h2 k (by omega) hp1 hp2

end OMA.R_oeis_a282135_R1_H2_R1_H2_R1_H2_R1_H2_R1

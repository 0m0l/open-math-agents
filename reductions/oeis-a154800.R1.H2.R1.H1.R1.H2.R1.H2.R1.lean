import OMAReductions.R_oeis_a154800_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 634 < k at k = 934.
-/

namespace OMA.R_oeis_a154800_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 634 < k → k ≤ 934 → ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime

def H2 : Prop :=
  ∀ k : ℕ, 934 < k → ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime

theorem main : H1 → H2 → OMA.R_oeis_a154800_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 934
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a154800_R1_H2_R1_H1_R1_H2_R1_H2_R1

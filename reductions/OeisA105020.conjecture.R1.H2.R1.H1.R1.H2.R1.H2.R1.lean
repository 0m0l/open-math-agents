import OMAReductions.R_OeisA105020_conjecture_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 500 < k at k = 800.
-/

namespace OMA.R_OeisA105020_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 500 < k → k ≤ 800 → ¬ (12 * k + 1).Prime → ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime

def H2 : Prop :=
  ∀ k : ℕ, 800 < k → ¬ (12 * k + 1).Prime → ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime

theorem main : H1 → H2 → OMA.R_OeisA105020_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk hnp
  by_cases hle : k ≤ 800
  · exact h1 k hk hle hnp
  · exact h2 k (by omega) hnp

end OMA.R_OeisA105020_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a087243_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 466 < k at k = 766.
-/

namespace OMA.R_oeis_a087243_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 466 < k → k ≤ 766 → ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime

def H2 : Prop :=
  ∀ k : ℕ, 766 < k → ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime

theorem main : H1 → H2 → OMA.R_oeis_a087243_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 766
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a087243_R1_H2_R1_H1_R1_H2_R1_H2_R1

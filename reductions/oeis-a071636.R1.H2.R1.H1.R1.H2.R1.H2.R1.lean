import OMAReductions.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 174 < k at k = 474.
-/

namespace OMA.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 174 < k → k ≤ 474 → ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime)

def H2 : Prop :=
  ∀ k : ℕ, 474 < k → ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 474
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a214834_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 650 < k at k = 950.
-/

namespace OMA.R_oeis_a214834_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 650 < k → k ≤ 950 → (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime)

def H2 : Prop :=
  ∀ k : ℕ, 950 < k → (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a214834_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 950
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a214834_R1_H2_R1_H2_R1_H2_R1_H2_R1

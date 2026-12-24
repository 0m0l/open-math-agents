import OMAReductions.R_oeis_a101349_R1_H2_R1_H1_R1
import Mathlib

/-!
Split tail 150 < k ≤ (1649 * 10^37)^(1/3) at k = 450.
-/

namespace OMA.R_oeis_a101349_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 450 → k ^ 3 ≤ 1649 * 10 ^ 37 → ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ^ 3 ≤ 1649 * 10 ^ 37 → ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a101349_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hk hbd
  by_cases hle : k ≤ 450
  · exact h1 k hk hle hbd
  · exact h2 k (by omega) hbd

end OMA.R_oeis_a101349_R1_H2_R1_H1_R1_H2_R1

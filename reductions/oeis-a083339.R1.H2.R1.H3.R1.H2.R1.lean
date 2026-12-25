import OMAReductions.R_oeis_a083339_R1_H2_R1_H3_R1
import Mathlib

/-!
Split tail 152 < k at k = 452.
-/

namespace OMA.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 152 < k → k ≤ 452 → k % 6 = 5 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k

def H2 : Prop :=
  ∀ k : ℕ, 452 < k → k % 6 = 5 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 k hk hm hnp1 hnp2
  by_cases hle : k ≤ 452
  · exact h1 k hk hle hm hnp1 hnp2
  · exact h2 k (by omega) hm hnp1 hnp2

end OMA.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1

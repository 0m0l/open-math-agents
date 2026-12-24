import OMAReductions.R_oeis_a083339_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 452 < k at k = 752.
-/

namespace OMA.R_oeis_a083339_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 452 < k → k ≤ 752 → k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k

def H2 : Prop :=
  ∀ k : ℕ, 752 < k → k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk hm hp1 hp2
  by_cases hle : k ≤ 752
  · exact h1 k hk hle hm hp1 hp2
  · exact h2 k (by omega) hm hp1 hp2

end OMA.R_oeis_a083339_R1_H2_R1_H2_R1_H2_R1_H2_R1

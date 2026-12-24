import OMAReductions.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 18784 < m at m = 19984.
-/

namespace OMA.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 18784 < m → m ≤ 19984 → m < 247371098958 → m % 4 = 0 → m % 3 = 0 → ∃ k : ℕ, 1 ≤ k ∧ (if k % 2 = 0 then (m + 2 ^ k + 1).Prime else (m + 2 ^ k - 1).Prime)

def H2 : Prop :=
  ∀ m : ℕ, 19984 < m → m < 247371098958 → m % 4 = 0 → m % 3 = 0 → ∃ k : ℕ, 1 ≤ k ∧ (if k % 2 = 0 then (m + 2 ^ k + 1).Prime else (m + 2 ^ k - 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm1 hm2 h4 h3
  by_cases hle : m ≤ 19984
  · exact h1 m hm1 hle hm2 h4 h3
  · exact h2 m (by omega) hm2 h4 h3

end OMA.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

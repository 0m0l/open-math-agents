import OMAReductions.R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1000 < k at k = 1300.
-/

namespace OMA.R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 1000 < k → k ≤ 1300 → 1 ≤ k → ¬ (2 < k ∧ IsSquare k) → ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1)

def H2 : Prop :=
  ∀ k : ℕ, 1300 < k → 1 ≤ k → ¬ (2 < k ∧ IsSquare k) → ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1)

theorem main : H1 → H2 → OMA.R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk h1k hs
  by_cases hle : k ≤ 1300
  · exact h1 k hk hle h1k hs
  · exact h2 k (by omega) h1k hs

end OMA.R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1_H2_R1

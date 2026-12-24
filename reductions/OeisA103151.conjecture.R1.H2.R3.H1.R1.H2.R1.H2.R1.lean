import OMAReductions.R_OeisA103151_conjecture_R1_H2_R3_H1_R1_H2_R1
import Mathlib

/-!
Split tail 500 < k at k = 800.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R3_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 500 < k → k ≤ 800 → ¬ Nat.Prime (6 * k - 1) → ¬ Nat.Prime (3 * k + 1) → ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1)

def H2 : Prop :=
  ∀ k : ℕ, 800 < k → ¬ Nat.Prime (6 * k - 1) → ¬ Nat.Prime (3 * k + 1) → ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1)

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk hnp1 hnp2
  by_cases hle : k ≤ 800
  · exact h1 k hk hle hnp1 hnp2
  · exact h2 k (by omega) hnp1 hnp2

end OMA.R_OeisA103151_conjecture_R1_H2_R3_H1_R1_H2_R1_H2_R1

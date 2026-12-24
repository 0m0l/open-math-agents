import OMAReductions.R_oeis_a152522_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
Split tail 450 < k at k = 750.
-/

namespace OMA.R_oeis_a152522_R1_H1_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 750 → ¬ Nat.Prime (6 * k + 1) → ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k

def H2 : Prop :=
  ∀ k : ℕ, 750 < k → ¬ Nat.Prime (6 * k + 1) → ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k

theorem main : H1 → H2 → OMA.R_oeis_a152522_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hk hnp
  by_cases hle : k ≤ 750
  · exact h1 k hk hle hnp
  · exact h2 k (by omega) hnp

end OMA.R_oeis_a152522_R1_H1_R1_H3_R1_H2_R1_H2_R1

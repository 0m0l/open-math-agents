import OMAReductions.R_oeis_a152522_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 451 < k at k = 751.
-/

namespace OMA.R_oeis_a152522_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 451 < k → k ≤ 751 → ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k

def H2 : Prop :=
  ∀ k : ℕ, 751 < k → ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k

theorem main : H1 → H2 → OMA.R_oeis_a152522_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 751
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a152522_R1_H1_R1_H1_R1_H2_R1_H2_R1

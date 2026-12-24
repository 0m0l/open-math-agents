import OMAReductions.R_oeis_a224030_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 4787 < n at n = 5087.
-/

namespace OMA.R_oeis_a224030_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4787 < n → n ≤ 5087 → 4 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3)

def H2 : Prop :=
  ∀ n : ℕ, 5087 < n → 4 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3)

theorem main : H1 → H2 → OMA.R_oeis_a224030_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h4
  by_cases hle : n ≤ 5087
  · exact h1 n hn hle h4
  · exact h2 n (by omega) h4

end OMA.R_oeis_a224030_R1_H2_R1_H2_R1_H2_R1

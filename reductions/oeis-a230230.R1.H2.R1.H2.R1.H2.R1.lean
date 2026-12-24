import OMAReductions.R_oeis_a230230_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1303 < n at n = 1603.
-/

namespace OMA.R_oeis_a230230_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1303 < n → n ≤ 1603 → 3 < n → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)

def H2 : Prop :=
  ∀ n : ℕ, 1603 < n → 3 < n → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)

theorem main : H1 → H2 → OMA.R_oeis_a230230_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h3
  by_cases hle : n ≤ 1603
  · exact h1 n hn hle h3
  · exact h2 n (by omega) h3

end OMA.R_oeis_a230230_R1_H2_R1_H2_R1_H2_R1

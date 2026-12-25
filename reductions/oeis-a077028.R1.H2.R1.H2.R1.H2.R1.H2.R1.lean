import OMAReductions.R_oeis_a077028_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1799 < n at n = 2099.
-/

namespace OMA.R_oeis_a077028_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1799 < n → n ≤ 2099 → n ≠ 0 → n ≠ 1 → n ≠ 6 → n ≠ 30 → n ≠ 54 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)

def H2 : Prop :=
  ∀ n : ℕ, 2099 < n → n ≠ 0 → n ≠ 1 → n ≠ 6 → n ≠ 30 → n ≠ 54 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a077028_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h0 h1n h6 h30 h54
  by_cases hle : n ≤ 2099
  · exact h1 n hn hle h0 h1n h6 h30 h54
  · exact h2 n (by omega) h0 h1n h6 h30 h54

end OMA.R_oeis_a077028_R1_H2_R1_H2_R1_H2_R1_H2_R1

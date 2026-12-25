import OMAReductions.R_oeis_a240233_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 3300 < n at n = 3600.
-/

namespace OMA.R_oeis_a240233_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 3300 < n → n ≤ 3600 → 0 < n → 1000 < n → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

def H2 : Prop :=
  ∀ n : ℕ, 3600 < n → 0 < n → 1000 < n → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

theorem main : H1 → H2 → OMA.R_oeis_a240233_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h0 h1000
  by_cases hle : n ≤ 3600
  · exact h1 n hn hle h0 h1000
  · exact h2 n (by omega) h0 h1000

end OMA.R_oeis_a240233_R1_H2_R1_H2_R1_H2_R1_H2_R1

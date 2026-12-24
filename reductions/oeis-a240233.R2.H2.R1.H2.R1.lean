import OMAReductions.R_oeis_a240233_R2_H2_R1
import Mathlib

/-!
Split tail 6150 < n at n = 6450.
-/

namespace OMA.R_oeis_a240233_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 6150 < n → n ≤ 6450 → 0 < n → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

def H2 : Prop :=
  ∀ n : ℕ, 6450 < n → 0 < n → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

theorem main : H1 → H2 → OMA.R_oeis_a240233_R2_H2_R1.H2 := by
  intro h1 h2 n hn h0
  by_cases hle : n ≤ 6450
  · exact h1 n hn hle h0
  · exact h2 n (by omega) h0

end OMA.R_oeis_a240233_R2_H2_R1_H2_R1

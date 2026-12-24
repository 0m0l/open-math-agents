import OMAReductions.R_oeis_a227909_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 2800 < n at n = 3100.
-/

namespace OMA.R_oeis_a227909_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2800 < n → n ≤ 3100 → 1 < n → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 3100 < n → 1 < n → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a227909_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h1n
  by_cases hle : n ≤ 3100
  · exact h1 n hn hle h1n
  · exact h2 n (by omega) h1n

end OMA.R_oeis_a227909_R1_H2_R1_H2_R1_H2_R1_H2_R1

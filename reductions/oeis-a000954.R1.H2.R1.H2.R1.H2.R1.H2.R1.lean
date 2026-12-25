import OMAReductions.R_oeis_a000954_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1452 < n at n = 1752.
-/

namespace OMA.R_oeis_a000954_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1452 < n → n ≤ 1752 → 2 < n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 1752 < n → 2 < n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

theorem main : H1 → H2 → OMA.R_oeis_a000954_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h2n he
  by_cases hle : n ≤ 1752
  · exact h1 n hn hle h2n he
  · exact h2 n (by omega) h2n he

end OMA.R_oeis_a000954_R1_H2_R1_H2_R1_H2_R1_H2_R1

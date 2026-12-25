import OMAReductions.R_oeis_a056927_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 513 < m at m = 813.
-/

namespace OMA.R_oeis_a056927_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 513 < m → m ≤ 813 → Odd m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

def H2 : Prop :=
  ∀ m : ℕ, 813 < m → Odd m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

theorem main : H1 → H2 → OMA.R_oeis_a056927_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm ho
  by_cases hle : m ≤ 813
  · exact h1 m hm hle ho
  · exact h2 m (by omega) ho

end OMA.R_oeis_a056927_R1_H2_R1_H2_R1_H2_R1_H2_R1

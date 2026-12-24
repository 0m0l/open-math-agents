import OMAReductions.R_oeis_a306400_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1300 < p at p = 1600.
-/

namespace OMA.R_oeis_a306400_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 1300 < p → p ≤ 1600 → Nat.Prime p → p % 6 = 5 → ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1)

def H2 : Prop :=
  ∀ p : ℕ, 1600 < p → Nat.Prime p → p % 6 = 5 → ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_oeis_a306400_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hpr hm
  by_cases hle : p ≤ 1600
  · exact h1 p hp hle hpr hm
  · exact h2 p (by omega) hpr hm

end OMA.R_oeis_a306400_R1_H2_R1_H2_R1_H2_R1

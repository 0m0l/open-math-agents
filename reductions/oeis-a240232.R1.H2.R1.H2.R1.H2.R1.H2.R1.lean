import OMAReductions.R_oeis_a240232_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 600 < p at p = 900.
-/

namespace OMA.R_oeis_a240232_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 900 → Nat.Prime p → p % 4 = 3 → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

def H2 : Prop :=
  ∀ p : ℕ, 900 < p → Nat.Prime p → p % 4 = 3 → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a240232_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hpr hm
  by_cases hle : p ≤ 900
  · exact h1 p hp hle hpr hm
  · exact h2 p (by omega) hpr hm

end OMA.R_oeis_a240232_R1_H2_R1_H2_R1_H2_R1_H2_R1

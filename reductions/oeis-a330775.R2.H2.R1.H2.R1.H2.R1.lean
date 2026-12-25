import OMAReductions.R_oeis_a330775_R2_H2_R1_H2_R1
import Mathlib

/-!
Split tail 5300 < p at p = 5600.
-/

namespace OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 5300 < p → p ≤ 5600 → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

def H2 : Prop :=
  ∀ p : ℕ, 5600 < p → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

theorem main : H1 → H2 → OMA.R_oeis_a330775_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hpr
  by_cases hle : p ≤ 5600
  · exact h1 p hp hle hpr
  · exact h2 p (by omega) hpr

end OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1

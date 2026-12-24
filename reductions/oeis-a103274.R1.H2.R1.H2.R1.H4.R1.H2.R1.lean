import OMAReductions.R_oeis_a103274_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
Split tail 9150 < p at p = 9450.
-/

namespace OMA.R_oeis_a103274_R1_H2_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 9150 < p → p ≤ 9450 → p.Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

def H2 : Prop :=
  ∀ p : ℕ, 9450 < p → p.Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

theorem main : H1 → H2 → OMA.R_oeis_a103274_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 p hp hpr
  by_cases hle : p ≤ 9450
  · exact h1 p hp hle hpr
  · exact h2 p (by omega) hpr

end OMA.R_oeis_a103274_R1_H2_R1_H2_R1_H4_R1_H2_R1

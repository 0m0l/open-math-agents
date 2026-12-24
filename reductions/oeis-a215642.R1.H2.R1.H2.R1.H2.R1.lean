import OMAReductions.R_oeis_a215642_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 56450 < p at p = 56750.
-/

namespace OMA.R_oeis_a215642_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 56450 < p → p ≤ 56750 → p.Prime → ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime

def H2 : Prop :=
  ∀ p : ℕ, 56750 < p → p.Prime → ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime

theorem main : H1 → H2 → OMA.R_oeis_a215642_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hpr
  by_cases hle : p ≤ 56750
  · exact h1 p hp hle hpr
  · exact h2 p (by omega) hpr

end OMA.R_oeis_a215642_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a224962_R1_H2_R1
import Mathlib

/-!
Split tail 523 < p at p = 823.
-/

namespace OMA.R_oeis_a224962_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 523 < p → p ≤ 823 → p.Prime → ∃ q : ℕ, q.Prime ∧ q < p ∧ (p * q + (p + q)).Prime

def H2 : Prop :=
  ∀ p : ℕ, 823 < p → p.Prime → ∃ q : ℕ, q.Prime ∧ q < p ∧ (p * q + (p + q)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a224962_R1_H2_R1.H2 := by
  intro h1 h2 p hp hpr
  by_cases hle : p ≤ 823
  · exact h1 p hp hle hpr
  · exact h2 p (by omega) hpr

end OMA.R_oeis_a224962_R1_H2_R1_H2_R1

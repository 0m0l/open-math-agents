import OMAReductions.R_oeis_a224908_R1_H2_R1
import Mathlib

/-!
Split tail 25150 < p at p = 25450.
-/

namespace OMA.R_oeis_a224908_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 25150 < p → p ≤ 25450 → p.Prime → ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q + 1).Prime

def H2 : Prop :=
  ∀ p : ℕ, 25450 < p → p.Prime → ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a224908_R1_H2_R1.H2 := by
  intro h1 h2 p hp hpr
  by_cases hle : p ≤ 25450
  · exact h1 p hp hle hpr
  · exact h2 p (by omega) hpr

end OMA.R_oeis_a224908_R1_H2_R1_H2_R1

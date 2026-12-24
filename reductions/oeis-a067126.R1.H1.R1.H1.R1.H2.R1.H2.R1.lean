import OMAReductions.R_oeis_a067126_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 1150 < p at p = 1450.
-/

namespace OMA.R_oeis_a067126_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 1150 < p → p ≤ 1450 → p.Prime → 3 < p → ∃ q : ℕ, q.Prime ∧ p * (p - 1) + 1 < q ∧ q < p ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 1450 < p → p.Prime → 3 < p → ∃ q : ℕ, q.Prime ∧ p * (p - 1) + 1 < q ∧ q < p ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a067126_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hp hpr h3
  by_cases hle : p ≤ 1450
  · exact h1 p hp hle hpr h3
  · exact h2 p (by omega) hpr h3

end OMA.R_oeis_a067126_R1_H1_R1_H1_R1_H2_R1_H2_R1

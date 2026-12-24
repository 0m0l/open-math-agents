import OMAReductions.R_oeis_a124129_R2_H2_R1
import Mathlib

/-!
Split tail 10150 < p at p = 10450.
-/

namespace OMA.R_oeis_a124129_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 10150 < p → p ≤ 10450 → p.Prime → ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p

def H2 : Prop :=
  ∀ p : ℕ, 10450 < p → p.Prime → ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p

theorem main : H1 → H2 → OMA.R_oeis_a124129_R2_H2_R1.H2 := by
  intro h1 h2 p hp hpr
  by_cases hle : p ≤ 10450
  · exact h1 p hp hle hpr
  · exact h2 p (by omega) hpr

end OMA.R_oeis_a124129_R2_H2_R1_H2_R1

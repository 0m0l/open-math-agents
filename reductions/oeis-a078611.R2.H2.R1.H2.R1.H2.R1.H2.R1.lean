import OMAReductions.R_oeis_a078611_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 900 < p at p = 1200.
-/

namespace OMA.R_oeis_a078611_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 900 < p → p ≤ 1200 → p % 4 = 3 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p % 4 = 3 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a078611_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hm hpr h3
  by_cases hle : p ≤ 1200
  · exact h1 p hp hle hm hpr h3
  · exact h2 p (by omega) hm hpr h3

end OMA.R_oeis_a078611_R2_H2_R1_H2_R1_H2_R1_H2_R1

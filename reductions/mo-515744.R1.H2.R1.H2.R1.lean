import OMAReductions.R_mo_515744_R1_H2_R1
import Mathlib

/-!
Split tail 30150 < p at p = 30450.
-/

namespace OMA.R_mo_515744_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 30150 < p → p ≤ 30450 → p.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁

def H2 : Prop :=
  ∀ p : ℕ, 30450 < p → p.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁

theorem main : H1 → H2 → OMA.R_mo_515744_R1_H2_R1.H2 := by
  intro h1 h2 p hp hpr
  by_cases hle : p ≤ 30450
  · exact h1 p hp hle hpr
  · exact h2 p (by omega) hpr

end OMA.R_mo_515744_R1_H2_R1_H2_R1

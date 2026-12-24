import OMAReductions.R_oeis_a231635_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 250 < p at p = 550.
-/

namespace OMA.R_oeis_a231635_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 250 < p → p ≤ 550 → p.Prime → ¬ Nat.Prime (p - 2) → ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1)

def H2 : Prop :=
  ∀ p : ℕ, 550 < p → p.Prime → ¬ Nat.Prime (p - 2) → ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a231635_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hpr hnp
  by_cases hle : p ≤ 550
  · exact h1 p hp hle hpr hnp
  · exact h2 p (by omega) hpr hnp

end OMA.R_oeis_a231635_R1_H2_R1_H2_R1_H2_R1

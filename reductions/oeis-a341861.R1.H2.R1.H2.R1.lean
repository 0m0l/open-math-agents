import OMAReductions.R_oeis_a341861_R1_H2_R1
import Mathlib

/-!
Split tail 450 < p at p = 750.
-/

namespace OMA.R_oeis_a341861_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 450 < p → p ≤ 750 → p.Prime → 3 ≤ p → ∃ k : ℕ, 1 ≤ k ∧ (2 * k * p + 1).Prime ∧ 2 * k * p + 1 < p ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 750 < p → p.Prime → 3 ≤ p → ∃ k : ℕ, 1 ≤ k ∧ (2 * k * p + 1).Prime ∧ 2 * k * p + 1 < p ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a341861_R1_H2_R1.H2 := by
  intro h1 h2 p hp hp1 h3
  by_cases hle : p ≤ 750
  · exact h1 p hp hle hp1 h3
  · exact h2 p (by omega) hp1 h3

end OMA.R_oeis_a341861_R1_H2_R1_H2_R1

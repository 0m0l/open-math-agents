import OMAReductions.R_oeis_a063793_R1_H2_R1
import Mathlib

/-!
Split tail 172 < p at p = 222.
-/

namespace OMA.R_oeis_a063793_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 172 < p → p ≤ 222 → p.Prime → p ≠ 2 → ∃ q : ℕ, q.Prime ∧ (q + p + 1).Prime ∧ ∀ r : ℕ, q < r → r < q + p + 1 → ¬ r.Prime

def H2 : Prop :=
  ∀ p : ℕ, 222 < p → p.Prime → p ≠ 2 → ∃ q : ℕ, q.Prime ∧ (q + p + 1).Prime ∧ ∀ r : ℕ, q < r → r < q + p + 1 → ¬ r.Prime

theorem main : H1 → H2 → OMA.R_oeis_a063793_R1_H2_R1.H2 := by
  intro h1 h2 p hp hpr hne
  by_cases hle : p ≤ 222
  · exact h1 p hp hle hpr hne
  · exact h2 p (by omega) hpr hne

end OMA.R_oeis_a063793_R1_H2_R1_H2_R1

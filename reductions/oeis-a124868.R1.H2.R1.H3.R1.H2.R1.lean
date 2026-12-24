import OMAReductions.R_oeis_a124868_R1_H2_R1_H3_R1
import Mathlib

/-!
Split tail 5150 < r at r = 5450.
-/

namespace OMA.R_oeis_a124868_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 5150 < r → r ≤ 5450 → r.Prime → ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime

def H2 : Prop :=
  ∀ r : ℕ, 5450 < r → r.Prime → ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime

theorem main : H1 → H2 → OMA.R_oeis_a124868_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 r hr hp
  by_cases hle : r ≤ 5450
  · exact h1 r hr hle hp
  · exact h2 r (by omega) hp

end OMA.R_oeis_a124868_R1_H2_R1_H3_R1_H2_R1

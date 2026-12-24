import OMAReductions.R_oeis_a144590_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 30805 < D at D = 31105.
-/

namespace OMA.R_oeis_a144590_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ D : ℕ, 30805 < D → D ≤ 31105 → D % 8 = 5 → ∃ k r : ℕ, D = (2 * k + 1) ^ 2 + 4 * r ∧ (r.Prime ∨ ∃ y : ℕ, r = y ^ 2)

def H2 : Prop :=
  ∀ D : ℕ, 31105 < D → D % 8 = 5 → ∃ k r : ℕ, D = (2 * k + 1) ^ 2 + 4 * r ∧ (r.Prime ∨ ∃ y : ℕ, r = y ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a144590_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 D hD hm
  by_cases hle : D ≤ 31105
  · exact h1 D hD hle hm
  · exact h2 D (by omega) hm

end OMA.R_oeis_a144590_R1_H1_R1_H2_R1_H2_R1

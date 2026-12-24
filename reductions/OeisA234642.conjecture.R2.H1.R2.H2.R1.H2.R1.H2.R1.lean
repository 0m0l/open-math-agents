import OMAReductions.R_OeisA234642_conjecture_R2_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
Split tail 500 < r at r = 800.
-/

namespace OMA.R_OeisA234642_conjecture_R2_H1_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 500 < r → r ≤ 800 → r.Prime → ¬ ((r + 3) / 2).Prime → ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime

def H2 : Prop :=
  ∀ r : ℕ, 800 < r → r.Prime → ¬ ((r + 3) / 2).Prime → ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hr hp hnp
  by_cases hle : r ≤ 800
  · exact h1 r hr hle hp hnp
  · exact h2 r (by omega) hp hnp

end OMA.R_OeisA234642_conjecture_R2_H1_R2_H2_R1_H2_R1_H2_R1

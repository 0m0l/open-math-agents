import OMAReductions.R_OeisA234642_conjecture_R2_H1_R2_H1_R1_H2_R1
import Mathlib

/-!
Split tail 500 < t at t = 800.
-/

namespace OMA.R_OeisA234642_conjecture_R2_H1_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ t : ℕ, 500 < t → t ≤ 800 → ¬ t.Prime → ¬ (2 * t - 3).Prime → ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t

def H2 : Prop :=
  ∀ t : ℕ, 800 < t → ¬ t.Prime → ¬ (2 * t - 3).Prime → ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 t ht hnp1 hnp2
  by_cases hle : t ≤ 800
  · exact h1 t ht hle hnp1 hnp2
  · exact h2 t (by omega) hnp1 hnp2

end OMA.R_OeisA234642_conjecture_R2_H1_R2_H1_R1_H2_R1_H2_R1

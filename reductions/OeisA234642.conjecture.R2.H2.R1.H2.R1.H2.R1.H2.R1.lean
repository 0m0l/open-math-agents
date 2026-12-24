import OMAReductions.R_OeisA234642_conjecture_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 2450 < t at t = 2750.
-/

namespace OMA.R_OeisA234642_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ t : ℕ, 2450 < t → t ≤ 2750 → 11 ≤ t → t.Prime → ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime

def H2 : Prop :=
  ∀ t : ℕ, 2750 < t → 11 ≤ t → t.Prime → ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 t ht h11 hp
  by_cases hle : t ≤ 2750
  · exact h1 t ht hle h11 hp
  · exact h2 t (by omega) h11 hp

end OMA.R_OeisA234642_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

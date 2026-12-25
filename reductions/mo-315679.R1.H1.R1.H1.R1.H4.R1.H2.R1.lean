import OMAReductions.R_mo_315679_R1_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
Split tail 16150 < p at p = 16450.
-/

namespace OMA.R_mo_315679_R1_H1_R1_H1_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 16150 < p → p ≤ 16450 → p.Prime → p % 3 = 1 → ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime

def H2 : Prop :=
  ∀ p : ℕ, 16450 < p → p.Prime → p % 3 = 1 → ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime

theorem main : H1 → H2 → OMA.R_mo_315679_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 p hp hpr hm
  by_cases hle : p ≤ 16450
  · exact h1 p hp hle hpr hm
  · exact h2 p (by omega) hpr hm

end OMA.R_mo_315679_R1_H1_R1_H1_R1_H4_R1_H2_R1

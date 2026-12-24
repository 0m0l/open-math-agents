import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
Split tail 1250 < m at m = 1550.
-/

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 1250 < m → m ≤ 1550 → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1)

def H2 : Prop :=
  ∀ m : ℕ, 1550 < m → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 1550
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

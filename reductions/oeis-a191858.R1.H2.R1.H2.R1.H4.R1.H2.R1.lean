import OMAReductions.R_oeis_a191858_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
Split tail 2200 < m at m = 2500.
-/

namespace OMA.R_oeis_a191858_R1_H2_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 2200 < m → m ≤ 2500 → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

def H2 : Prop :=
  ∀ m : ℕ, 2500 < m → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a191858_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 2500
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a191858_R1_H2_R1_H2_R1_H4_R1_H2_R1

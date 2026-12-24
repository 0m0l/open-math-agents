import OMAReductions.R_oeis_a302564_R1_H2_R1_H1_R1
import Mathlib

/-!
Split tail 1866 < m at m = 2166.
-/

namespace OMA.R_oeis_a302564_R1_H2_R1_H1_R1_H2_R1

open OMA.R_oeis_a302564_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 1866 < m → m ≤ 2166 → ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 2166 < m → ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a302564_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 2166
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a302564_R1_H2_R1_H1_R1_H2_R1

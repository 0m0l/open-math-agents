import OMAReductions.R_oeis_a227898_R1_H2_R2_H3_R1
import Mathlib

/-!
Split tail 451 < m at m = 751.
-/

namespace OMA.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 451 < m → m ≤ 751 → ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime

def H2 : Prop :=
  ∀ m : ℕ, 751 < m → ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a227898_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 751
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1

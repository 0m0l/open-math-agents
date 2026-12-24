import OMAReductions.R_oeis_a254687_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 255 < m at m = 555.
-/

namespace OMA.R_oeis_a254687_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 255 < m → m ≤ 555 → ∃ j : ℕ, 0 < 6 * j + 3 ∧ 6 * j + 3 < 6 * m + 4 ∧ (6 * m + 4 - (6 * j + 3)).Prime ∧ (6 * m + 4 + (6 * j + 3)).Prime ∧ (2 * (6 * j + 3) - 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 555 < m → ∃ j : ℕ, 0 < 6 * j + 3 ∧ 6 * j + 3 < 6 * m + 4 ∧ (6 * m + 4 - (6 * j + 3)).Prime ∧ (6 * m + 4 + (6 * j + 3)).Prime ∧ (2 * (6 * j + 3) - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a254687_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 555
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a254687_R1_H1_R1_H2_R1_H2_R1

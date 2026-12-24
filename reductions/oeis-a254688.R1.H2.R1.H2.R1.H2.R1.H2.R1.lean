import OMAReductions.R_oeis_a254688_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1024 < m at m = 1324.
-/

namespace OMA.R_oeis_a254688_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 1024 < m → m ≤ 1324 → Odd m → ∃ d : ℕ, Even d ∧ 0 < d ∧ d < m ∧ (m - d).Prime ∧ (m + d).Prime ∧ (2 * d + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 1324 < m → Odd m → ∃ d : ℕ, Even d ∧ 0 < d ∧ d < m ∧ (m - d).Prime ∧ (m + d).Prime ∧ (2 * d + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a254688_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm ho
  by_cases hle : m ≤ 1324
  · exact h1 m hm hle ho
  · exact h2 m (by omega) ho

end OMA.R_oeis_a254688_R1_H2_R1_H2_R1_H2_R1_H2_R1

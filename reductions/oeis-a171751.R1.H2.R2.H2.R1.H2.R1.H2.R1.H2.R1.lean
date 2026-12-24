import OMAReductions.R_oeis_a171751_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 700 < m at m = 1000.
-/

namespace OMA.R_oeis_a171751_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 700 < m → m ≤ 1000 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 1000 < m → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 1000
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a171751_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

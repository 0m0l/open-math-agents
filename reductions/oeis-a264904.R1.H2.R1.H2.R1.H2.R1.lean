import OMAReductions.R_oeis_a264904_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 451 < m at m = 751.
-/

namespace OMA.R_oeis_a264904_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 451 < m → m ≤ 751 → Odd m → ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime

def H2 : Prop :=
  ∀ m : ℕ, 751 < m → Odd m → ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a264904_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm ho
  by_cases hle : m ≤ 751
  · exact h1 m hm hle ho
  · exact h2 m (by omega) ho

end OMA.R_oeis_a264904_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a343387_R1_H2_R1_H1_R1
import Mathlib

/-!
Split tail 500150 < m at m = 500450.
-/

namespace OMA.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 500150 < m → m ≤ 500450 → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m

def H2 : Prop :=
  ∀ m : ℕ, 500450 < m → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m

theorem main : H1 → H2 → OMA.R_oeis_a343387_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 500450
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1

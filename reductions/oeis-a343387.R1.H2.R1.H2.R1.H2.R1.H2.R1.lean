import OMAReductions.R_oeis_a343387_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 500449 < m at m = 500749.
-/

namespace OMA.R_oeis_a343387_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 500449 < m → m ≤ 500749 → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m

def H2 : Prop :=
  ∀ m : ℕ, 500749 < m → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m

theorem main : H1 → H2 → OMA.R_oeis_a343387_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 500749
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a343387_R1_H2_R1_H2_R1_H2_R1_H2_R1

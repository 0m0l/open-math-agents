import OMAReductions.R_oeis_a281229_R1_H1_R1
import Mathlib

/-!
Split tail 150 < m at m = 450.
-/

namespace OMA.R_oeis_a281229_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 450 → ∃ t ≤ m, ((m-t)^2 + (m+1+t)^2).Prime

def H2 : Prop :=
  ∀ m : ℕ, 450 < m → ∃ t ≤ m, ((m-t)^2 + (m+1+t)^2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a281229_R1_H1_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 450
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a281229_R1_H1_R1_H2_R1

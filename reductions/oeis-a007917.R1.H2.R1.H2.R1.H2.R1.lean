import OMAReductions.R_oeis_a007917_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 301 < m at m = 601.
-/

namespace OMA.R_oeis_a007917_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 301 < m → m ≤ 601 → ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime

def H2 : Prop :=
  ∀ m : ℕ, 601 < m → ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime

theorem main : H1 → H2 → OMA.R_oeis_a007917_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 601
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a007917_R1_H2_R1_H2_R1_H2_R1

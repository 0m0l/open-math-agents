import OMAReductions.R_oeis_a284024_R1_H2_R1_H2_R1

/-!
Split tail 22 ≤ t at t = 322.
-/

namespace OMA.R_oeis_a284024_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a284024

def H1 : Prop :=
  ∀ t : ℕ, 22 ≤ t → t ≤ 322 → t % 4 = 1 → cell 782 (t + 4) 4 1 = cell 782 t 4 1

def H2 : Prop :=
  ∀ t : ℕ, 322 < t → t % 4 = 1 → cell 782 (t + 4) 4 1 = cell 782 t 4 1

theorem main : H1 → H2 → OMA.R_oeis_a284024_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 t hlo
  by_cases hle : t ≤ 322
  · exact h1 t hlo hle
  · exact h2 t (by omega)

end OMA.R_oeis_a284024_R1_H2_R1_H2_R1_H2_R1

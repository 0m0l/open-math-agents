import OMAReductions.R_oeis_a284025_R1_H1_R1_H3_R1

/-!
Split tail 26 ≤ t at t = 326.
-/

namespace OMA.R_oeis_a284025_R1_H1_R1_H3_R1_H2_R1

open OMA.S_oeis_a284025

def H1 : Prop :=
  ∀ t : ℕ, 26 ≤ t → t ≤ 326 → cell 782 (t + 6) 3 2 = cell 782 t 3 2

def H2 : Prop :=
  ∀ t : ℕ, 326 < t → cell 782 (t + 6) 3 2 = cell 782 t 3 2

theorem main : H1 → H2 → OMA.R_oeis_a284025_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 t hlo
  by_cases hle : t ≤ 326
  · exact h1 t hlo hle
  · exact h2 t (by omega)

end OMA.R_oeis_a284025_R1_H1_R1_H3_R1_H2_R1

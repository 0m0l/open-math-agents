import OMAReductions.R_oeis_a279144_R1_H2_R3_H3_R1_H1_R1

/-!
Split tail 12 ≤ t at t = 312.
-/

namespace OMA.R_oeis_a279144_R1_H2_R3_H3_R1_H1_R1_H2_R1

open OMA.S_oeis_a279144

def H1 : Prop :=
  ∀ t : ℕ, 12 ≤ t → t ≤ 312 → t % 6 = 2 →
    (cell 137 (t + 6) 10 0 || cell 137 (t + 6) 9 1) =
      (cell 137 t 10 0 || cell 137 t 9 1)

def H2 : Prop :=
  ∀ t : ℕ, 312 < t → t % 6 = 2 →
    (cell 137 (t + 6) 10 0 || cell 137 (t + 6) 9 1) =
      (cell 137 t 10 0 || cell 137 t 9 1)

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R3_H3_R1_H1_R1.H2 := by
  intro h1 h2 t hlo
  by_cases hle : t ≤ 312
  · exact h1 t hlo hle
  · exact h2 t (by omega)

end OMA.R_oeis_a279144_R1_H2_R3_H3_R1_H1_R1_H2_R1

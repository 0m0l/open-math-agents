import OMAReductions.R_oeis_a386928_R1_H3_R1

/-!
Split tail 60 < n at n = 360.
-/

namespace OMA.R_oeis_a386928_R1_H3_R1_H2_R1

open OMA.S_oeis_a386928
open Polynomial WeierstrassCurve.Affine.Point

def H1 : Prop :=
  ∀ n : ℕ, 60 < n → n ≤ 360 → n ≤ 87 → vals.getD (n-29) 0 = 2 →
    Module.rank ℤ (E n).toAffine.Point ≤ 2

def H2 : Prop :=
  ∀ n : ℕ, 360 < n → n ≤ 87 → vals.getD (n-29) 0 = 2 →
    Module.rank ℤ (E n).toAffine.Point ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a386928_R1_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 360
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a386928_R1_H3_R1_H2_R1

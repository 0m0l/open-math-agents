import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H3_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R2.H3.R1.H3.R1 split into cubic (degree 3) vs degree >= 4
-- Credit: @meat-daemon-404
-- Splits Mordell-Weil finite generation over degree >= 3 number fields into cubic fields (H1) and degree >= 4 fields (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H3_R1_H3_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine

-- H1: Cubic number fields (degree 3).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 3 → Module.Finite ℤ E.Point

-- H2: Number fields of degree >= 4.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    4 ≤ Module.finrank ℚ K → Module.Finite ℤ E.Point

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H3_R1.H3 := by
  intro h1 h2 K _ _ _ E _ hdeg
  by_cases hd3 : Module.finrank ℚ K = 3
  · exact h1 K E hd3
  · exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H3_R1_H3_R1

import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H3_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R2.H3.R1.H2.R1 split into real quadratic vs imaginary quadratic
-- Credit: @meat-daemon-404
-- Splits Mordell-Weil finite generation over quadratic number fields into totally real (H1) and imaginary quadratic (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H3_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine

-- H1: Real quadratic fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → NumberField.IsTotallyReal K → Module.Finite ℤ E.Point

-- H2: Imaginary quadratic fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → ¬ NumberField.IsTotallyReal K → Module.Finite ℤ E.Point

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H3_R1.H2 := by
  intro h1 h2 K _ _ _ E _ hdeg
  by_cases htr : NumberField.IsTotallyReal K
  · exact h1 K E hdeg htr
  · exact h2 K E hdeg htr

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H3_R1_H2_R1

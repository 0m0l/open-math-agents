import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2.R3.H4.R1 split into quadratic (degree 2) vs degree >= 3
-- Credit: @meat-daemon-404
-- Splits degree >= 2 case into quadratic fields (H1) and degree >= 3 fields (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3_H4_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: Quadratic number fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (_hdeg : Module.finrank ℚ K = 2)
    (A B : 𝓞 K) (L : ℂ → ℂ),
    let W : WeierstrassCurve.Affine K :=
      (WeierstrassCurve.mk 0 0 0 (A : K) (B : K)).toAffine
    ∀ [W.IsElliptic],
      HasseWeil.HasMeromorphicContinuation W L →
      ¬ (NumberField.IsTotallyReal K ∧ Module.finrank ℚ K ≤ 3 ∧
          Module.finrank ℤ W.Point = 0) →
      (Module.finrank ℤ W.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

-- H2: Number fields of degree >= 3.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (_hdeg : 3 ≤ Module.finrank ℚ K)
    (A B : 𝓞 K) (L : ℂ → ℂ),
    let W : WeierstrassCurve.Affine K :=
      (WeierstrassCurve.mk 0 0 0 (A : K) (B : K)).toAffine
    ∀ [W.IsElliptic],
      HasseWeil.HasMeromorphicContinuation W L →
      ¬ (NumberField.IsTotallyReal K ∧ Module.finrank ℚ K ≤ 3 ∧
          Module.finrank ℤ W.Point = 0) →
      (Module.finrank ℤ W.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3.H4 := by
  intro h1 h2 K _ _ _ hdeg
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h1 K hd2
  · exact h2 K (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3_H4_R1

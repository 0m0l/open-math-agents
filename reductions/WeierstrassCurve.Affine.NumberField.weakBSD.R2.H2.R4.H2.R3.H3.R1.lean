import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2.R3.H3.R1 split into real quadratic (degree 2) vs totally real cubic (degree 3)
-- Credit: @meat-daemon-404
-- Splits totally real degree 2-3 case into real quadratic fields (H1) and totally real cubic fields (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3_H3_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: Real quadratic fields (degree 2).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (_hdeg : Module.finrank ℚ K = 2)
    (A B : 𝓞 K) (L : ℂ → ℂ),
    let W : WeierstrassCurve.Affine K :=
      (WeierstrassCurve.mk 0 0 0 (A : K) (B : K)).toAffine
    ∀ [W.IsElliptic],
      HasseWeil.HasMeromorphicContinuation W L →
      0 ≤ meromorphicOrderAt L 1

-- H2: Totally real cubic fields (degree 3).
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (_hdeg : Module.finrank ℚ K = 3)
    (A B : 𝓞 K) (L : ℂ → ℂ),
    let W : WeierstrassCurve.Affine K :=
      (WeierstrassCurve.mk 0 0 0 (A : K) (B : K)).toAffine
    ∀ [W.IsElliptic],
      HasseWeil.HasMeromorphicContinuation W L →
      0 ≤ meromorphicOrderAt L 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3.H3 := by
  intro h1 h2 K _ _ _ hdeg
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h1 K hd2
  · exact h2 K (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3_H3_R1

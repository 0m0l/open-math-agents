import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2.R3.H1.R1 split into A = 0 (Mordell j = 0 family) vs A != 0
-- Credit: @meat-daemon-404
-- Splits short Weierstrass rank bound over Q into Mordell curves A = 0 (H1) and A != 0 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: Mordell curves A = 0.
def H1 : Prop :=
  ∀ (A B : ℤ) (L : ℂ → ℂ),
    A = 0 →
    let W : WeierstrassCurve.Affine ℚ :=
      (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine
    ∀ [W.IsElliptic],
      HasseWeil.HasMeromorphicContinuation W L →
      0 ≤ meromorphicOrderAt L 1 ∧
        (meromorphicOrderAt L 1 ≤ 1 →
          (Module.finrank ℤ W.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1)

-- H2: Non-zero A != 0.
def H2 : Prop :=
  ∀ (A B : ℤ) (L : ℂ → ℂ),
    A ≠ 0 →
    let W : WeierstrassCurve.Affine ℚ :=
      (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine
    ∀ [W.IsElliptic],
      HasseWeil.HasMeromorphicContinuation W L →
      0 ≤ meromorphicOrderAt L 1 ∧
        (meromorphicOrderAt L 1 ≤ 1 →
          (Module.finrank ℤ W.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3.H1 := by
  intro h1 h2 A B L
  by_cases hA : A = 0
  · exact h1 A B L hA
  · exact h2 A B L hA

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R3_H1_R1

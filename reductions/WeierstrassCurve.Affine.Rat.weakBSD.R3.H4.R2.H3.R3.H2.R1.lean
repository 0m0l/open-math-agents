import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R3.H2.R1 split into CM j in {0, 1728} vs generic j over Q
-- Credit: @meat-daemon-404
-- Splits higher-rank analytic continuation substep over Q into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ),
    (E.j = 0 ∨ E.j = 1728) →
    HasseWeil.HasAnalyticContinuation E F → F 1 = 0 → deriv F 1 = 0 →
    ∃ j ≤ Module.finrank ℤ E.Point, iteratedDeriv j F 1 ≠ 0

-- H2: Generic curves j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ),
    E.j ≠ 0 → E.j ≠ 1728 →
    HasseWeil.HasAnalyticContinuation E F → F 1 = 0 → deriv F 1 = 0 →
    ∃ j ≤ Module.finrank ℤ E.Point, iteratedDeriv j F 1 ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3.H2 := by
  intro h1 h2 E _ F
  by_cases hj0 : E.j = 0
  · exact h1 E F (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E F (Or.inr hj1728)
  exact h2 E F hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3_H2_R1

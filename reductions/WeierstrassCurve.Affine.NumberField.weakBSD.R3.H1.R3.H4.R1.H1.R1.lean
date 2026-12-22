import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R1.H1.R1 split into CM j in {0, 1728} vs generic j
-- Credit: @meat-daemon-404
-- Splits non-totally-real non-CM-field case into CM curves j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
 ¬ IsTotallyReal K → ¬ IsCMField K →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3

-- H2: Generic curves j outside {0, 1728}.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
 ¬ IsTotallyReal K → ¬ IsCMField K →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  by_cases hj0 : E.j = 0
  · exact h1 K E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 K E (Or.inr hj1728)
  exact h2 K E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H1_R1

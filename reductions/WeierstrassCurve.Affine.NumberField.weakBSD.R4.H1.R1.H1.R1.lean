import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1.R1 split into CM j in {0, 1728} vs generic j over degree-1 number fields
-- Credit: @meat-daemon-404
-- Splits degree-1 weak BSD analytic continuation into CM curves j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → (E.j = 0 ∨ E.j = 1728) →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

-- H2: Generic curves j outside {0, 1728}.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → E.j ≠ 0 → E.j ≠ 1728 →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1.H1 := by
  intro h1 h2 K _ _ _ E _ hd1
  by_cases hj0 : E.j = 0
  · exact h1 K E hd1 (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 K E hd1 (Or.inr hj1728)
  exact h2 K E hd1 hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1

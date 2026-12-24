import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R1.H2.R1.H1.R1 split into CM j in {0, 1728} vs generic j
-- Credit: @meat-daemon-404
-- Splits analytic identity into CM curves j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    (E.j = 0 ∨ E.j = 1728) →
    Module.finrank ℚ K = 1 →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 → (F =ᶠ[𝓝 (1 : ℂ)] fun z => (z-1)^n * G z) →
    ∃ a : ℝ, ∀ᶠ z in 𝓝 (1 : ℂ), logDeriv G z + logDeriv G (2-z) = -(a:ℂ)

-- H2: Generic curves j outside {0, 1728}.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    E.j ≠ 0 → E.j ≠ 1728 →
    Module.finrank ℚ K = 1 →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 → (F =ᶠ[𝓝 (1 : ℂ)] fun z => (z-1)^n * G z) →
    ∃ a : ℝ, ∀ᶠ z in 𝓝 (1 : ℂ), logDeriv G z + logDeriv G (2-z) = -(a:ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _ F G n
  by_cases hj0 : E.j = 0
  · exact h1 K E F G n (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 K E F G n (Or.inr hj1728)
  exact h2 K E F G n hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R1_H1_R1

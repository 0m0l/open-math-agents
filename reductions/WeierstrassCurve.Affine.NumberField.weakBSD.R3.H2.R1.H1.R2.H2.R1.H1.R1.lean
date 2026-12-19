import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1.H1.R2.H2.R1.H1.R1 stratified by number field degree
-- Credit: @meat-daemon-404
-- Stratifies rank-zero / order bound by number field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: Degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 1 →
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ (c : ℝ) (w : ℂ), 0 < c ∧
      ∀ᶠ z : ℂ in 𝓝[≠] 1,
        (c : ℂ) ^ (-(2 - z)) * Complex.Gamma (2 - z) ^ Module.finrank ℚ K * L (2 - z) =
          w * ((c : ℂ) ^ (-z) * Complex.Gamma z ^ Module.finrank ℚ K * L z)

-- H2: Quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 2 →
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ (c : ℝ) (w : ℂ), 0 < c ∧
      ∀ᶠ z : ℂ in 𝓝[≠] 1,
        (c : ℂ) ^ (-(2 - z)) * Complex.Gamma (2 - z) ^ Module.finrank ℚ K * L (2 - z) =
          w * ((c : ℂ) ^ (-z) * Complex.Gamma z ^ Module.finrank ℚ K * L z)

-- H3: Number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    3 ≤ Module.finrank ℚ K →
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ (c : ℝ) (w : ℂ), 0 < c ∧
      ∀ᶠ z : ℂ in 𝓝[≠] 1,
        (c : ℂ) ^ (-(2 - z)) * Complex.Gamma (2 - z) ^ Module.finrank ℚ K * L (2 - z) =
          w * ((c : ℂ) ^ (-z) * Complex.Gamma z ^ Module.finrank ℚ K * L z)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 h3 K _ _ _ E _ L
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E L hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E L hd2
  exact h3 K E L (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1_H1_R1

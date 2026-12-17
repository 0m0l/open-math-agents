import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R1.H2.R1 stratified by number field degree
-- Credit: @meat-daemon-404
-- Stratifies weak BSD substep by number field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: Degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 1 →
    ∀     (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → (0 : ℤ) ≤ a → a ≤ 1 →
      (Module.finrank ℤ E.Point : ℤ) ≤ a + 1

-- H2: Quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 2 →
    ∀     (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → (0 : ℤ) ≤ a → a ≤ 1 →
      (Module.finrank ℤ E.Point : ℤ) ≤ a + 1

-- H3: Number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    3 ≤ Module.finrank ℚ K →
    ∀     (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → (0 : ℤ) ≤ a → a ≤ 1 →
      (Module.finrank ℤ E.Point : ℤ) ≤ a + 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1.H2 := by
  intro h1 h2 h3 K _ _ _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K hd2
  exact h3 K (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H2_R1

import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R2.H2.R1.H2.R1 split into quadratic (degree 2) vs degree >= 3
-- Credit: @meat-daemon-404
-- Splits degree > 1 case into quadratic fields (H1) and degree >= 3 fields (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: Quadratic number fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 2 →
    ∀ r : ℝ≥0, r < 1 → Summable fun m : ℕ =>
      ‖(∑ c : OrderedFinpartition m, (-1:ℂ)^c.length *
        LSeries (LSeries.logMul^[c.length] (fun n : ℕ => (E.LFunction n : ℂ))) 2 *
        ∏ j, (3:ℂ)*(c.partSize j).factorial) / m.factorial‖ * (r:ℝ)^m

-- H2: Number fields of degree >= 3.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 3 ≤ Module.finrank ℚ K →
    ∀ r : ℝ≥0, r < 1 → Summable fun m : ℕ =>
      ‖(∑ c : OrderedFinpartition m, (-1:ℂ)^c.length *
        LSeries (LSeries.logMul^[c.length] (fun n : ℕ => (E.LFunction n : ℂ))) 2 *
        ∏ j, (3:ℂ)*(c.partSize j).factorial) / m.factorial‖ * (r:ℝ)^m

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ hgt
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h1 K E hd2
  · exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1_H2_R1

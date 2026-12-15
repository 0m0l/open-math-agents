import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H2.R1.H2.R1 split into quadratic (degree 2) vs degree >= 3
-- Credit: @meat-daemon-404
-- Splits degree > 1 analytic continuation into quadratic fields (H1) and degree >= 3 fields (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: Quadratic number fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let c : ℕ → ℂ := fun m ↦
      let v := (-1 : ℂ)^m * LSeries (LSeries.logMul^[m] a) 4
      (v + (-1 : ℂ)^m * v) / m.factorial
    ∃ b : ℕ → ℂ, b 0 = 1 ∧
      (∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) ∧
      ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n,
        ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * c ij.2‖ * (r : ℝ)^n ≤ C

-- H2: Number fields of degree >= 3.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let c : ℕ → ℂ := fun m ↦
      let v := (-1 : ℂ)^m * LSeries (LSeries.logMul^[m] a) 4
      (v + (-1 : ℂ)^m * v) / m.factorial
    ∃ b : ℕ → ℂ, b 0 = 1 ∧
      (∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) ∧
      ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n,
        ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * c ij.2‖ * (r : ℝ)^n ≤ C

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ hgt
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h1 K E hd2
  · exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R1.H2.R1.H1.R1 stratified by number field degree
-- Credit: @meat-daemon-404
-- Stratifies local Euler factor bound by number field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: Degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 1 →
    ∀     (E : WeierstrassCurve.Affine K) [E.IsElliptic] (p : HeightOneSpectrum (𝓞 K)) (k : ℕ),
    let R := p.adicCompletionIntegers K
    let q := Nat.card (IsLocalRing.ResidueField R)
    let F := (E.baseChange (p.adicCompletion K)).localPowerSeries R
    ‖((PowerSeries.coeff k F : ℤ) : ℂ)‖ ≤ ((k : ℝ) + 1) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ k

-- H2: Quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 2 →
    ∀     (E : WeierstrassCurve.Affine K) [E.IsElliptic] (p : HeightOneSpectrum (𝓞 K)) (k : ℕ),
    let R := p.adicCompletionIntegers K
    let q := Nat.card (IsLocalRing.ResidueField R)
    let F := (E.baseChange (p.adicCompletion K)).localPowerSeries R
    ‖((PowerSeries.coeff k F : ℤ) : ℂ)‖ ≤ ((k : ℝ) + 1) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ k

-- H3: Number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    3 ≤ Module.finrank ℚ K →
    ∀     (E : WeierstrassCurve.Affine K) [E.IsElliptic] (p : HeightOneSpectrum (𝓞 K)) (k : ℕ),
    let R := p.adicCompletionIntegers K
    let q := Nat.card (IsLocalRing.ResidueField R)
    let F := (E.baseChange (p.adicCompletion K)).localPowerSeries R
    ‖((PowerSeries.coeff k F : ℤ) : ℂ)‖ ≤ ((k : ℝ) + 1) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ k

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 K _ _ _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K hd2
  exact h3 K (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1_H1_R1

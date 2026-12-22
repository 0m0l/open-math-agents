import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R1.H2.R1.H2.R1 stratified by number field degree
-- Credit: @meat-daemon-404
-- Stratifies residue field norm bound by number field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: Degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)),
    Module.finrank ℚ K = 1 →
    Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = p.asIdeal.absNorm

-- H2: Quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)),
    Module.finrank ℚ K = 2 →
    Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = p.asIdeal.absNorm

-- H3: Number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)),
    3 ≤ Module.finrank ℚ K →
    Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = p.asIdeal.absNorm

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ p
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K p hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K p hd2
  exact h3 K p (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1_H2_R1

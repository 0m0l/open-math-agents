import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R1.H2.R1.H2.R1 stratified by number field degree
-- Credit: @meat-daemon-404
-- Stratifies prime descent substep by number field degree: 1 (H1), 2 (H2), >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: Degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 1 →
    ∀     (E : Affine K) [E.IsElliptic] (p : ℕ), p.Prime →
    let V (q : ℕ) := {x : E.tateShafarevich // q • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (q ^ j) • y = x}
    Nat.log 2 (Nat.card (V 2)) ≤ Nat.log p (Nat.card (V p))

-- H2: Quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 2 →
    ∀     (E : Affine K) [E.IsElliptic] (p : ℕ), p.Prime →
    let V (q : ℕ) := {x : E.tateShafarevich // q • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (q ^ j) • y = x}
    Nat.log 2 (Nat.card (V 2)) ≤ Nat.log p (Nat.card (V p))

-- H3: Number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    3 ≤ Module.finrank ℚ K →
    ∀     (E : Affine K) [E.IsElliptic] (p : ℕ), p.Prime →
    let V (q : ℕ) := {x : E.tateShafarevich // q • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (q ^ j) • y = x}
    Nat.log 2 (Nat.card (V 2)) ≤ Nat.log p (Nat.card (V p))

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K hd2
  exact h3 K (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1_H2_R1

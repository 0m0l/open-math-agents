import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H1.R1.H2.R1 split into CM j in {0, 1728} vs generic j over Q
-- Credit: @meat-daemon-404
-- Splits canonical height properties over Q into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H1_R1_H2_R1

open Complex Filter MeasureTheory WeierstrassCurve
open scoped Topology BigOperators WeierstrassCurve.Affine

-- H1: CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    ∃ h : E.Point → ℝ,
      (∀ P : E.Point, 0 ≤ h P) ∧
      (∀ B : ℝ, {P : E.Point | h P ≤ B}.Finite) ∧
      (∀ Q : E.Point, ∃ C₁ : ℝ, ∀ P : E.Point, h (P + Q) ≤ 2 * h P + C₁) ∧
      (∃ C₂ : ℝ, ∀ P : E.Point, 4 * h P - C₂ ≤ h ((2 : ℕ) • P))

-- H2: Generic curves j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    ∃ h : E.Point → ℝ,
      (∀ P : E.Point, 0 ≤ h P) ∧
      (∀ B : ℝ, {P : E.Point | h P ≤ B}.Finite) ∧
      (∀ Q : E.Point, ∃ C₁ : ℝ, ∀ P : E.Point, h (P + Q) ≤ 2 * h P + C₁) ∧
      (∃ C₂ : ℝ, ∀ P : E.Point, 4 * h P - C₂ ≤ h ((2 : ℕ) • P))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H1_R1.H2 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H1_R1_H2_R1

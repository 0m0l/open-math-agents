import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1.R1.H2.R1 split by rational 2-torsion
-- Credit: @meat-daemon-404
-- Splits Hasse-Weil meromorphic continuation for generic degree-1 curves into nontrivial 2-torsion (H1) and trivial 2-torsion (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1_H2_R1

open Complex Filter MeasureTheory WeierstrassCurve
open scoped Topology BigOperators WeierstrassCurve.Affine

-- H1: Generic curves with a nontrivial K-rational 2-torsion point.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → E.j ≠ 0 → E.j ≠ 1728 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

-- H2: Generic curves with no nontrivial K-rational 2-torsion point.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → E.j ≠ 0 → E.j ≠ 1728 →
    (∀ P : E.Point, (2 : ℕ) • P = 0 → P = 0) →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _ hdeg hj0 hj1728
  by_cases h2t : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 K E hdeg hj0 hj1728 h2t
  · apply h2 K E hdeg hj0 hj1728
    intro P hP
    by_contra hne
    exact h2t ⟨P, hne, hP⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1_H2_R1

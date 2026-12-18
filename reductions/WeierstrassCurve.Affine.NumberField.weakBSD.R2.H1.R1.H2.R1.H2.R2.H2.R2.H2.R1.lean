import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1

open MeasureTheory Filter
open scoped BigOperators Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    2 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let A := fun (c : ℝ) (m : ℕ) =>
      ∑' n : ℕ, (E.LFunction n : ℂ) *
        ((∫ u : Fin (d-1) → ℝ,
          let y := c * n * Real.exp (-(∑ i, u i))
          Real.exp (-(y + ∑ i, Real.exp (u i))) *
            (∑ j ∈ Finset.range (m+1), (Nat.stirlingSecond (m+1) (j+1) : ℝ) * (-y)^j)) : ℂ) /
          (m.factorial : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∀ j k : ℕ, A c (2*j) * A c (2*k+1) = 0

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    2 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let A := fun (c : ℝ) (m : ℕ) =>
      ∑' n : ℕ, (E.LFunction n : ℂ) *
        ((∫ u : Fin (d-1) → ℝ,
          let y := c * n * Real.exp (-(∑ i, u i))
          Real.exp (-(y + ∑ i, Real.exp (u i))) *
            (∑ j ∈ Finset.range (m+1), (Nat.stirlingSecond (m+1) (j+1) : ℝ) * (-y)^j)) : ℂ) /
          (m.factorial : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∀ j k : ℕ, A c (2*j) * A c (2*k+1) = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro h1 h2 K _ _ _ E _
  by_cases hj0 : E.j = 0
  · exact h1 K E (Or.inl hj0)
  · by_cases hj1728 : E.j = 1728
    · exact h1 K E (Or.inr hj1728)
    · exact h2 K E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1

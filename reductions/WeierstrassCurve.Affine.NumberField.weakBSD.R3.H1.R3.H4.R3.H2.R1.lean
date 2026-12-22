import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R3

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R3_H2_R1

open Filter Topology Complex NumberField
open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R3

def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    (E.j = 0 ∨ E.j = 1728) →
    ∃ f : ℂ → ℂ, (∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z) ∧
      ∀ z : ℂ, 3 / 2 < z.re → f z = LSeries (fun k : ℕ => (E.LFunction k : ℂ)) z

def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    E.j ≠ 0 → E.j ≠ 1728 →
    ∃ f : ℂ → ℂ, (∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z) ∧
      ∀ z : ℂ, 3 / 2 < z.re → f z = LSeries (fun k : ℕ => (E.LFunction k : ℂ)) z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R3.H2 := by
  intro h1 h2 K _ _ _ E _ htr hcm
  by_cases hj0 : E.j = 0
  · exact h1 K E htr hcm (Or.inl hj0)
  · by_cases hj1728 : E.j = 1728
    · exact h1 K E htr hcm (Or.inr hj1728)
    · exact h2 K E htr hcm hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R3_H2_R1

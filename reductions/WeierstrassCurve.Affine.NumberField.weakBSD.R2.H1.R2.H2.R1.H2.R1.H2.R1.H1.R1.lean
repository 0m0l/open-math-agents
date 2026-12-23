import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1_H2_R1

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    Module.finrank ℚ K = 1 →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    ∃ k : ℝ, 0 < k ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ n : ℕ, ((-1 : ℂ)^n - ε) *
        iteratedDeriv n (fun t : ℝ ↦ ((k * Real.exp t : ℝ) : ℂ) * θ (k * Real.exp t)) 0 = 0

def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    Module.finrank ℚ K = 1 →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    ∃ k : ℝ, 0 < k ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ n : ℕ, ((-1 : ℂ)^n - ε) *
        iteratedDeriv n (fun t : ℝ ↦ ((k * Real.exp t : ℝ) : ℂ) * θ (k * Real.exp t)) 0 = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  by_cases hj0 : E.j = 0
  · exact h1 K E (Or.inl hj0)
  · by_cases hj1728 : E.j = 1728
    · exact h1 K E (Or.inr hj1728)
    · exact h2 K E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1

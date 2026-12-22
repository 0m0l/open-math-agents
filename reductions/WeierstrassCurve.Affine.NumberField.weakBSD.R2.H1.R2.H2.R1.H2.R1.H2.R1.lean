import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R1.H2
-- Credit: @CrimsonSithria

/-!
The even or odd Taylor jet of the weighted log-theta profile splits by the degree of K over Q.
Degree one is the modular functional equation. Higher degree is the Hasse-Weil equation over a
proper extension. Neither case alone covers every number field, so both pieces are needed.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    ∃ k : ℝ, 0 < k ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ n : ℕ, ((-1 : ℂ)^n - ε) *
        iteratedDeriv n (fun t : ℝ ↦ ((k * Real.exp t : ℝ) : ℂ) * θ (k * Real.exp t)) 0 = 0

def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    ∃ k : ℝ, 0 < k ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ n : ℕ, ((-1 : ℂ)^n - ε) *
        iteratedDeriv n (fun t : ℝ ↦ ((k * Real.exp t : ℝ) : ℂ) * θ (k * Real.exp t)) 0 = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases h : Module.finrank ℚ K = 1
  · exact h1 K E h
  · exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1_H2_R1

import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R2.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R2.H2
-- Credit: @theopavlove

/-!
Separate the ordinary exponential (degree one) and the one-variable Bessel
kernel (degree two) from higher degrees. For the first two cases a weight-two
inversion suffices without a prescribed sign: the inversion is an involution,
so any scalar acting on a nonzero profile must square to one.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2_H2_R1

open MeasureTheory

/-- The ordinary Fricke inversion in degree one, after scaling the exponential. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 1 →
    let θ := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-((n : ℝ) * x)) : ℂ)
    ∃ (D : ℝ) (ε : ℂ), 0 < D ∧ ∀ x : ℝ, 0 < x →
      θ x = ε * ((D / x^2 : ℝ) : ℂ) * θ (D / x)

/-- The quadratic inversion for the Bessel kernel, with no assumed root number. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 2 →
    let W := fun t : ℝ => ∫ y : ℝ, Real.exp (-(t * Real.exp (-y) + Real.exp y))
    let θ := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (D : ℝ) (ε : ℂ), 0 < D ∧ ∀ x : ℝ, 0 < x →
      θ x = ε * ((D / x^2 : ℝ) : ℂ) * θ (D / x)

/-- In higher degrees retain just the identities on rational logarithms. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 3 ≤ Module.finrank ℚ K →
    let W := fun t : ℝ => ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ q : ℚ, θ (c / Real.exp (q : ℝ)) =
        (ε / (c : ℂ)) * (Real.exp (q : ℝ) : ℂ)^2 * θ (Real.exp (q : ℝ))

lemma kernel_degree_one {d : ℕ} (hd : d = 1) (t : ℝ) :
    (∫ u : Fin (d - 1) → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) +
      ∑ i, Real.exp (u i)))) = Real.exp (-t) := by
  subst d
  change (∫ u : Fin 0 → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) +
    ∑ i, Real.exp (u i)))) = Real.exp (-t)
  have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 :=
    Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
  simp [integral_unique, measureReal_def, hvol]

-- The degree-two kernel comparison is from LiJiaHua1024, PR #149708.
lemma kernel_degree_two {d : ℕ} (hd : d = 2) (t : ℝ) :
    (∫ u : Fin (d - 1) → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) +
      ∑ i, Real.exp (u i)))) =
    ∫ y : ℝ, Real.exp (-(t * Real.exp (-y) + Real.exp y)) := by
  subst d
  change (∫ u : Fin 1 → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) +
    ∑ i, Real.exp (u i)))) = ∫ y : ℝ, Real.exp (-(t * Real.exp (-y) + Real.exp y))
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (fun y : ℝ => Real.exp (-(t * Real.exp (-y) + Real.exp y)))
  refine Eq.trans ?_ hmp
  congr 1
  ext u
  simp only [Fin.sum_univ_one]
  rfl

lemma rational_of_inversion {θ : ℝ → ℂ}
    (h : ∃ (D : ℝ) (ε : ℂ), 0 < D ∧ ∀ x : ℝ, 0 < x →
      θ x = ε * ((D / x^2 : ℝ) : ℂ) * θ (D / x)) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ q : ℚ, θ (c / Real.exp (q : ℝ)) =
        (ε / (c : ℂ)) * (Real.exp (q : ℝ) : ℂ)^2 * θ (Real.exp (q : ℝ)) := by
  obtain ⟨D, ε, hD, hInv⟩ := h
  refine ⟨D, hD, ?_⟩
  by_cases hzero : ∀ x : ℝ, 0 < x → θ x = 0
  · refine ⟨1, Or.inl rfl, fun q => ?_⟩
    rw [hzero _ (Real.exp_pos _), hzero _ (div_pos hD (Real.exp_pos _)), mul_zero]
  have hrec (x : ℝ) (hx : 0 < x) :
      θ (D / x) = ε * ((x^2 / D : ℝ) : ℂ) * θ x := by
    have ha : D / (D / x) = x := by field_simp [hD.ne', hx.ne']
    have hb : D / (D / x)^2 = x^2 / D := by field_simp [hD.ne', hx.ne']
    simpa only [ha, hb] using hInv (D / x) (div_pos hD hx)
  push Not at hzero
  obtain ⟨x, hx, hx0⟩ := hzero
  have hp : ((D / x^2 : ℝ) : ℂ) * ((x^2 / D : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, show D / x^2 * (x^2 / D) = 1 by field_simp [hD.ne', hx.ne'],
      Complex.ofReal_one]
  have hxx := (hInv x hx).trans (congrArg (fun v => ε * ((D / x^2 : ℝ) : ℂ) * v) (hrec x hx))
  have he : θ x = ε^2 * θ x := by
    calc
      _ = _ := hxx
      _ = (ε^2 * θ x) * (((D / x^2 : ℝ) : ℂ) * ((x^2 / D : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hp, mul_one]
  have hz : (ε - 1) * (ε + 1) * θ x = 0 := by linear_combination -he
  have hsign : ε = 1 ∨ ε = -1 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hx0) with ha | hb
    · exact Or.inl (sub_eq_zero.mp ha)
    · exact Or.inr (by linear_combination hb)
  refine ⟨ε, hsign, fun q => ?_⟩
  rw [hrec _ (Real.exp_pos _), Complex.ofReal_div, Complex.ofReal_pow]
  ring

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  let W := fun t : ℝ => ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let θ := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
  change ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
    ∀ q : ℚ, θ (c / Real.exp (q : ℝ)) =
      (ε / (c : ℂ)) * (Real.exp (q : ℝ) : ℂ)^2 * θ (Real.exp (q : ℝ))
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hdeg1 : Module.finrank ℚ K = 1
  · apply rational_of_inversion (θ := θ)
    simpa only [θ, W, kernel_degree_one hdeg1] using h1 K E hdeg1
  by_cases hdeg2 : Module.finrank ℚ K = 2
  · apply rational_of_inversion (θ := θ)
    simpa only [θ, W, kernel_degree_two hdeg2] using h2 K E hdeg2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2_H2_R1

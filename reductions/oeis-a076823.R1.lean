import OMAStatements.S_oeis_a076823

/-!
The centered sawtooth has the reciprocal differences as its nonconstant
Fourier coefficients up to a factor of i. Rayleigh's principle then
reduces the spectral gap to sharp concentration estimates for analytic
trigonometric polynomials. We target the specific constant 2 / π.
-/

namespace OMA.R_oeis_a076823_R1
open OMA.S_oeis_a076823 Filter Asymptotics
open scoped InnerProductSpace Topology

/-- Rayleigh's principle applied after multiplication by i. -/
def H1 : Prop := ∀ (R : ℕ) (M : ℝ), 0 ≤ M →
    (normT R ≤ M ↔ ∀ x : EuclideanSpace ℂ (Fin R),
      |(⟪x, Complex.I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R) x)⟫_ℂ).re| ≤ M * ‖x‖^2)

/-- The centered sawtooth quadratic form. -/
def H2 : Prop := ∀ (R : ℕ) (x : EuclideanSpace ℂ (Fin R)),
    (⟪x, Complex.I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R) x)⟫_ℂ).re =
    ((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi))

/-- Uniform estimate on both edges by reflection. -/
def H3 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
    ∀ x : EuclideanSpace ℂ (Fin R),
    |((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi))| ≤
      (Real.pi - (1-ε) * (2 / Real.pi * Real.log (R : ℝ) / R)) * ‖x‖^2

/-- Trial polynomials concentrated at the lower end of the interval. -/
def H4 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
    ∃ x : EuclideanSpace ℂ (Fin R), ‖x‖ = 1 ∧
    Real.pi - (1+ε) * (2 / Real.pi * Real.log (R : ℝ) / R) ≤
    ((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a076823.main := by
  intro ray four bound trial
  refine ⟨2 / Real.pi,by positivity,isEquivalent_of_tendsto_one ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/2 := by positivity
  filter_upwards [bound _ hp,trial _ hp,eventually_gt_atTop 1] with R b t hr
  obtain ⟨x,hx,est⟩ := t
  let z := (2 / Real.pi * Real.log (R : ℝ) / R)
  have hz : 0 < z := by
    have := Real.log_pos (show 1 < (R:ℝ) by exact_mod_cast hr)
    unfold z
    positivity
  have nn : 0 ≤ normT R := norm_nonneg _
  have aux := b x
  rw [hx,one_pow,mul_one] at aux
  have high : normT R ≤ Real.pi - (1-ε/2) * z := by
    apply (ray R _ ((abs_nonneg _).trans aux)).mpr
    intro v
    rw [four]
    exact b v
  have low : Real.pi - (1+ε/2) * z ≤ normT R := by
    have le := (ray R _ nn).mp le_rfl x
    rw [hx,one_pow,mul_one,four] at le
    exact est.trans ((le_abs_self _).trans le)
  change dist ((Real.pi - normT R) / z) 1 < ε
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hz]
    nlinarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hz]
    nlinarith

end OMA.R_oeis_a076823_R1

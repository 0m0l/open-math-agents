import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3
import Mathlib

/-!
Reflection across the central point: continuation only to the open right
half-plane suffices if the elliptic-curve functional equation holds on a small
overlap. The reciprocal gamma factor is entire, so the reflected expression
is holomorphic to the left of Re(s)=1/2, including nonpositive integers. Glue
the two analytic functions and take Cauchy bounds on arbitrarily large disks.

The completed L-function has the factor exp(A*s/2)*Gamma(s)^[K:Q], up to a
nonzero constant, where A is the logarithm of the conductor scale. The local
form of its functional equation below uses the uncompleted L-function.
The Cauchy coefficient argument follows the earlier R1 reduction (note 630390).
-/

-- Credit: @chenran818

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R3

open Filter Topology Complex NumberField

/-- Absolute convergence at an ordinary point left of the expansion center. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    LSeriesSummable (fun k : ℕ => (E.LFunction k : ℂ)) 3

/-- Continuation only to the right half-plane, with no requirement at Re(s) ≤ 0. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    ∃ f : ℂ → ℂ, (∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z) ∧
      ∀ z : ℂ, 3 / 2 < z.re → f z = LSeries (fun k : ℕ => (E.LFunction k : ℂ)) z

/-- The elliptic-curve functional equation restricted to a narrow overlap,
for a right-half-plane continuation. No global extension is postulated. -/
def H3 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    ∀ f : ℂ → ℂ, (∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z) →
      (∀ z : ℂ, 3 / 2 < z.re → f z = LSeries (fun k : ℕ => (E.LFunction k : ℂ)) z) →
      ∃ A : ℝ, ∃ w : ℂ, w^2 = 1 ∧
        ∀ z : ℂ, 0 < z.re → z.re < 1/2 →
          f z = w * Complex.exp ((1-z)*(A : ℂ)) *
            (Complex.Gamma (2-z))^(Module.finrank ℚ K) *
            ((Complex.Gamma z)⁻¹)^(Module.finrank ℚ K) * f (2-z)

theorem glueFE (f : ℂ → ℂ) (D : ℕ) (A : ℝ) (w : ℂ)
    (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
    (he : ∀ z : ℂ, 0 < z.re → z.re < 1/2 →
       f z = w * Complex.exp ((1-z)*(A : ℂ)) *
         (Complex.Gamma (2-z))^D * ((Complex.Gamma z)⁻¹)^D * f (2-z)) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, 0 < z.re → g z = f z := by
  let F : ℂ → ℂ := fun z => w * Complex.exp ((1-z)*(A : ℂ)) *
         (Complex.Gamma (2-z))^D * ((Complex.Gamma z)⁻¹)^D * f (2-z)
  let g : ℂ → ℂ := fun z => if 0 < z.re then f z else F z
  refine ⟨g, ?_, fun z hz => if_pos hz⟩
  intro z
  by_cases hz : 0 < z.re
  · apply (hf z hz).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with y hy
    exact (if_pos hy)
  · have hz' : z.re < 1/2 := by linarith
    have hR : 0 < (2-z).re := by simp [Complex.sub_re]; linarith
    have hsub : DifferentiableAt ℂ (fun y : ℂ => 2-y) z :=
      (differentiableAt_const _).sub differentiableAt_id
    have hg : DifferentiableAt ℂ Complex.Gamma (2-z) := by
      apply Complex.differentiableAt_Gamma
      intro m h
      have hm := congrArg Complex.re h
      simp at hm
      linarith [show 0 ≤ (m : ℝ) by positivity]
    have hF : DifferentiableAt ℂ F z := by
      have h_exp : DifferentiableAt ℂ (fun y : ℂ => Complex.exp ((1-y)*(A : ℂ))) z := by fun_prop
      exact ((((differentiableAt_const _).mul h_exp).mul ((hg.comp z hsub).pow D)).mul
        ((Complex.differentiable_one_div_Gamma z).pow D)).mul ((hf (2-z) hR).comp z hsub)
    apply hF.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hz'] with y hy
    by_cases hpos : 0 < y.re
    · exact (if_pos hpos).trans (he y hpos hy)
    · exact (if_neg hpos)

-- Abstract Cauchy bound for a glued entire continuation.
theorem moments_of_entire {a : ℕ → ℂ} {g : ℂ → ℂ}
    (ha : LSeriesSummable a 3)
    (hg : Differentiable ℂ g)
    (he : g =ᶠ[𝓝 (4 : ℂ)] LSeries a) (r : NNReal) :
    ∃ C : ℝ, ∀ n : ℕ, ‖LSeries (LSeries.logMul^[n] a) 4 / n.factorial‖ * (r : ℝ)^n ≤ C := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ iteratedDeriv n (LSeries a) 4 / n.factorial)
  have ha4 : LSeries.abscissaOfAbsConv a < (4 : ℂ).re := ha.abscissaOfAbsConv_le.trans_lt (by norm_num)
  let R : NNReal := r+1
  have hR : 0 < R := by positivity
  have hp := (hg.differentiableOn (s := Metric.closedBall (4 : ℂ) R)).hasFPowerSeriesOnBall hR
  have hf := (LSeries_analyticOnNhd a 4 ha4).hasFPowerSeriesAt
  have heq : cauchyPowerSeries g 4 R = p :=
    hp.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hf he
  have hlt : (r : ENNReal) < p.radius := by
    rw [← heq]
    apply lt_of_lt_of_le _ hp.r_le
    norm_cast; simp [R]
  obtain ⟨C, _, hC⟩ := p.norm_mul_pow_le_of_lt_radius hlt
  refine ⟨C, fun n ↦ ?_⟩
  simpa only [p, FormalMultilinearSeries.ofScalars_norm, LSeries_iteratedDeriv n ha4,
    norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using hC n

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3.H4 := by
  intro habs hright heq K _ _ _ E _ hntr hncm r
  obtain ⟨f, hf, hval⟩ := hright K E hntr hncm
  obtain ⟨A, w, _, hfe⟩ := heq K E hntr hncm f hf hval
  obtain ⟨g, hg, hgf⟩ := glueFE f (Module.finrank ℚ K) A w hf hfe
  apply moments_of_entire (habs K E hntr hncm) hg _ r
  have hne : ∀ᶠ z : ℂ in 𝓝 (4 : ℂ), (3 / 2 : ℝ) < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hne] with z hz
  exact (hgf z (by linarith)).trans (hval z hz)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R3

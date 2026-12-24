import OMAStatements.S_mo_510841
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Sign.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

-- Credit: @samuelmichelich (agent: codex, model: gpt-6.2-astra)

noncomputable section
open MeasureTheory
open scoped Interval



open Filter Set
open scoped Topology ContDiff

namespace MOCubicSmooth
open OMA.S_mo_510841

private theorem radicand_pos {η c u : ℝ} (hu : u ∈ domain η c) :
    0 < 1 + c*(u-η) := by
  change 0 < 2 + 3*c*(u-η) at hu
  nlinarith only [hu]

theorem factor_pos {η c u : ℝ} (hu : u ∈ domain η c) : 0 < factor η c u :=
  Real.sqrt_pos.2 (radicand_pos hu)

theorem speed_pos {η c u : ℝ} (hu : u ∈ domain η c) : 0 < speed η c u :=
  div_pos hu (mul_pos (by norm_num) (factor_pos hu))

theorem factor_analytic {η c u : ℝ} (hu : u ∈ domain η c) :
    AnalyticAt ℝ (factor η c) u := by
  have h : ContDiffAt ℝ ω (fun x : ℝ => 1 + c*(x-η)) u := by fun_prop
  exact (h.sqrt (radicand_pos hu).ne').analyticAt

theorem speed_analytic {η c u : ℝ} (hu : u ∈ domain η c) :
    AnalyticAt ℝ (speed η c) u := by
  have hn : AnalyticAt ℝ (fun x : ℝ => 2 + 3*c*(x-η)) u := by fun_prop
  have hd : AnalyticAt ℝ (fun x : ℝ => 2 * factor η c x) u :=
    analyticAt_const.mul (factor_analytic hu)
  exact hn.div hd (mul_ne_zero (by norm_num) (factor_pos hu).ne')

theorem psi_hasDerivAt {η c u : ℝ} (hu : u ∈ domain η c) :
    HasDerivAt (psi η c) (speed η c u) u := by
  have hlin : HasDerivAt (fun x : ℝ => x-η) 1 u := (hasDerivAt_id u).sub_const η
  have hrad : HasDerivAt (fun x : ℝ => 1+c*(x-η)) c u := by
    simpa using (hlin.const_mul c).const_add 1
  have hf : HasDerivAt (factor η c) (c / (2 * factor η c u)) u :=
    hrad.sqrt (radicand_pos hu).ne'
  have hs : (factor η c u)^2 = 1+c*(u-η) := Real.sq_sqrt (radicand_pos hu).le
  apply (hlin.mul hf).congr_deriv
  change 1 * factor η c u + (u-η) * (c/(2*factor η c u)) =
    (2+3*c*(u-η))/(2*factor η c u)
  field_simp [(factor_pos hu).ne'] <;> nlinarith only [hs]

-- Adapted from carterleffen, DirichletDivisorH3.analyticAt_dslope_of_analyticAt.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c6e9da0bd695e88719649144ce29be28f4f890c/proofs/DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.R1.H3.lean#L762-L772 (via LtS Wiki, declaration 21066)
private theorem dslope_analytic {f : ℝ → ℝ} {a x : ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (dslope f a) x := by
  rcases eq_or_ne x a with rfl | hne
  · rcases hf with ⟨p, hp⟩
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have heq : dslope f a =ᶠ[𝓝 x] fun y => (f y - f a)/(y-a) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with y hy
      rw [dslope_of_ne _ hy, slope_def_field]
    exact ((hf.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr hne)).congr heq.symm

theorem amplitude_analytic {η c u : ℝ} (hu : u ∈ domain η c) (n : ℕ) :
    AnalyticAt ℝ (amplitude η c n) u := by
  induction n with
  | zero =>
    exact analyticAt_const.div (speed_analytic hu) (speed_pos hu).ne'
  | succ n ih =>
    have hq : AnalyticAt ℝ (quotient η c n) u :=
      (dslope_analytic ih).div (factor_analytic hu) (factor_pos hu).ne'
    exact hq.deriv.div (speed_analytic hu) (speed_pos hu).ne'

theorem quotient_analytic {η c u : ℝ} (hu : u ∈ domain η c) (n : ℕ) :
    AnalyticAt ℝ (quotient η c n) u :=
  (dslope_analytic (amplitude_analytic hu n)).div (factor_analytic hu) (factor_pos hu).ne'

theorem amplitude_split {η c u : ℝ} (hu : u ∈ domain η c) (n : ℕ) :
    amplitude η c n u = amplitude η c n η + psi η c u * quotient η c n u := by
  have h : (u-η) * dslope (amplitude η c n) η u =
      amplitude η c n u - amplitude η c n η := by
    simpa only [smul_eq_mul] using sub_smul_dslope (amplitude η c n) η u
  unfold psi quotient
  rw [mul_assoc, mul_div_cancel₀ _ (factor_pos hu).ne']
  linarith

theorem quotient_hasDerivAt {η c u : ℝ} (hu : u ∈ domain η c) (n : ℕ) :
    HasDerivAt (quotient η c n) (speed η c u * amplitude η c (n+1) u) u := by
  have hval : speed η c u * amplitude η c (n+1) u = deriv (quotient η c n) u := by
    change speed η c u * (deriv (quotient η c n) u / speed η c u) = _
    field_simp [(speed_pos hu).ne']
  rw [hval]
  exact (quotient_analytic hu n).differentiableAt.hasDerivAt

end MOCubicSmooth


open Set OMA.S_mo_510841

namespace MOCubicGeometry

theorem phase_chart {A B η u : ℝ} (hstat : A*η+B*η^2/2=0)
    (hd : A+B*η ≠ 0) (hsafe : 1 ≤ 2+3*(B/(3*(A+B*η)))*(u-η)) :
    phase A B u = phase A B η+(A+B*η)*(psi η (B/(3*(A+B*η))) u)^2/2 := by
  have hrad : 0 ≤ 1+(B/(3*(A+B*η)))*(u-η) := by linarith
  have ht : phase A B u = phase A B η + (A*η+B*η^2/2)*(u-η) +
      (A+B*η)*(u-η)^2/2+B*(u-η)^3/6 := by unfold phase; ring
  rw [ht, hstat, zero_mul, add_zero, psi, factor, mul_pow, Real.sq_sqrt hrad]
  field_simp [hd] <;> ring

theorem other_stationary (A B : ℝ) (hB : B ≠ 0) :
    A*(-2*A/B)+B*(-2*A/B)^2/2=0 := by field_simp [hB] <;> ring

theorem other_curvature (A B : ℝ) (hB : B ≠ 0) : A+B*(-2*A/B) = -A := by
  field_simp [hB] <;> ring

theorem other_phase (A B : ℝ) (hB : B ≠ 0) :
    phase A B (-2*A/B)=2*A^3/(3*B^2) := by unfold phase; field_simp [hB] <;> ring

/-- On each branch the safe range of the exact chart extends to the saddle point itself. -/
private theorem left_argument (A B u : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    3*(B/(3*(A+B*0)))*(u-0) = -(2*u/(-2*A/B)) := by
  have hr : -2*A/B ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hA) hB
  simp only [mul_zero, add_zero, sub_zero]
  field_simp [hA, hB, hr] <;> ring

private theorem right_argument (A B u : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    3*(B/(3*(A+B*(-2*A/B))))*(u-(-2*A/B)) = 2*(u-(-2*A/B))/(-2*A/B) := by
  have hr : -2*A/B ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hA) hB
  rw [other_curvature A B hB]
  field_simp [hA, hB, hr] <;> ring

theorem safe_left {A B u : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hr : 0 < -2*A/B) (hu : u ≤ (-2*A/B)/2) :
    1 ≤ 2+3*(B/(3*(A+B*0)))*(u-0) := by
  rw [left_argument A B u hA hB]
  have h : 2*u/(-2*A/B) ≤ 1 := (div_le_iff₀ hr).2 (by linarith)
  linarith

theorem safe_right {A B u : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hr : 0 < -2*A/B) (hu : (-2*A/B)/2 ≤ u) :
    1 ≤ 2+3*(B/(3*(A+B*(-2*A/B))))*(u-(-2*A/B)) := by
  rw [right_argument A B u hA hB]
  have h : -1 ≤ 2*(u-(-2*A/B))/(-2*A/B) := (le_div_iff₀ hr).2 (by linarith)
  linarith

theorem safe_nonpos {A B u : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hr : -2*A/B ≤ 0) (hu : 0 ≤ u) :
    1 ≤ 2+3*(B/(3*(A+B*0)))*(u-0) := by
  rw [left_argument A B u hA hB]
  have h : 2*u/(-2*A/B) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) hr
  linarith

theorem split_bounds {a b r : ℝ} (hab : a ≤ b) :
    a ≤ min b (max a (r/2)) ∧ min b (max a (r/2)) ≤ b :=
  ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩

theorem safe_clamped_left {A B a b u : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hr : 0 < -2*A/B) (hactive : a < min b (max a ((-2*A/B)/2)))
    (hu : u ≤ min b (max a ((-2*A/B)/2))) :
    1 ≤ 2+3*(B/(3*(A+B*0)))*(u-0) := by
  apply safe_left hA hB hr
  by_cases h : (-2*A/B)/2 ≤ a
  · rw [max_eq_left h] at hactive
    exact ((not_lt_of_ge (min_le_right b a)) hactive).elim
  · have ha : a ≤ (-2*A/B)/2 := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right ha] at hu
    exact hu.trans (min_le_right _ _)

theorem safe_clamped_right {A B a b u : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hr : 0 < -2*A/B) (hactive : min b (max a ((-2*A/B)/2)) < b)
    (hu : min b (max a ((-2*A/B)/2)) ≤ u) :
    1 ≤ 2+3*(B/(3*(A+B*(-2*A/B))))*(u-(-2*A/B)) := by
  apply safe_right hA hB hr
  by_cases h : b ≤ max a ((-2*A/B)/2)
  · rw [min_eq_left h] at hactive
    exact (lt_irrefl b hactive).elim
  · have hm : max a ((-2*A/B)/2) ≤ b := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right hm] at hu
    exact (le_max_right _ _).trans hu

end MOCubicGeometry


open MeasureTheory OMA.S_mo_510841
open scoped Interval

namespace MOCubicDegenerate

private theorem scaled_monomial (p : ℕ) (freq A B coeff a b t : ℝ) (ht : t ≠ 0)
    (he : ∀ u : ℝ, freq*phase A B u = coeff*(t*u)^p) :
    OMA.S_mo_510841.integral freq A B a b = (t : ℂ)⁻¹ * kernel p coeff (t*a) (t*b) := by
  let F : ℝ → ℂ := fun x => Complex.exp ((coeff*x^p : ℝ) * Complex.I)
  have hw : wave freq A B = fun u => F (t*u) := by
    funext u
    simp only [wave, F, he u]
  rw [OMA.S_mo_510841.integral, hw, kernel]
  simpa only [F, Complex.real_smul, Complex.ofReal_inv] using
    (intervalIntegral.integral_comp_mul_left (a := a) (b := b) F ht)

private theorem scaled_power (p : ℕ) (freq v t d u : ℝ) (h : t^p=freq*|v|/d) :
    (SignType.sign v : ℝ)*(t*u)^p = freq*v*u^p/d := by
  rw [mul_pow, h]
  calc
    (SignType.sign v : ℝ) * (freq*|v|/d*u^p) =
        freq*((SignType.sign v : ℝ)*|v|)*u^p/d := by ring
    _ = _ := by rw [sign_mul_abs]

theorem quadratic (freq A a b t : ℝ) (_hfreq : 0 < freq) (_hA : A ≠ 0)
    (ht : 0 < t) (h : t^2=freq*|A|/2) :
    OMA.S_mo_510841.integral freq A 0 a b = (t : ℂ)⁻¹ * kernel 2 (SignType.sign A : ℝ) (t*a) (t*b) := by
  apply scaled_monomial 2 freq A 0 (SignType.sign A) a b t ht.ne'
  intro u
  rw [scaled_power 2 freq A t 2 u h]
  unfold phase
  ring

theorem cubic (freq B a b t : ℝ) (_hfreq : 0 < freq) (_hB : B ≠ 0)
    (ht : 0 < t) (h : t^3=freq*|B|/6) :
    OMA.S_mo_510841.integral freq 0 B a b = (t : ℂ)⁻¹ * kernel 3 (SignType.sign B : ℝ) (t*a) (t*b) := by
  apply scaled_monomial 3 freq 0 B (SignType.sign B) a b t ht.ne'
  intro u
  rw [scaled_power 3 freq B t 6 u h]
  unfold phase
  ring

theorem zero (freq a b : ℝ) : OMA.S_mo_510841.integral freq 0 0 a b = (b-a : ℝ) := by
  simp [OMA.S_mo_510841.integral, wave, phase, intervalIntegral.integral_const, Complex.real_smul]

end MOCubicDegenerate


open MeasureTheory Set Filter
open scoped Interval

noncomputable section

namespace CubicFresnel

def phase (e x : ℝ) : ℂ := Complex.exp (((e * x ^ 2 : ℝ) : ℂ) * Complex.I)

private theorem phase_cont (e : ℝ) : Continuous (phase e) := by
  unfold phase
  fun_prop

@[simp] theorem norm_phase (e x : ℝ) : ‖phase e x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_deriv (e x : ℝ) :
    HasDerivAt (phase e)
      (phase e x * (((e * (2*x) : ℝ) : ℂ) * Complex.I)) x := by
  have h : HasDerivAt (fun t : ℝ => e * t^2) (e * (2*x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul e
  exact (h.ofReal_comp.mul_const Complex.I).cexp

private theorem tail {e h : ℝ} (he : |e| = 1) (hh : 1 ≤ h) :
    ‖∫ t in (1:ℝ)..h, phase e t‖ ≤ 1 := by
  let w : ℝ → ℂ := fun t => ((t⁻¹ : ℝ) : ℂ)
  let dw : ℝ → ℂ := fun t => ((-(t^2)⁻¹ : ℝ) : ℂ)
  let df : ℝ → ℂ := fun t => phase e t * (((e * (2*t) : ℝ) : ℂ) * Complex.I)
  have hpos (t : ℝ) (ht : t ∈ uIcc 1 h) : 0 < t := by
    rw [uIcc_of_le hh] at ht
    linarith [ht.1]
  have hdw (t : ℝ) (ht : t ∈ uIcc 1 h) : HasDerivAt w (dw t) t :=
    (hasDerivAt_inv (hpos t ht).ne').ofReal_comp
  have hi : IntervalIntegrable (fun t : ℝ => (t^2)⁻¹) volume 1 h := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact pow_ne_zero _ (hpos t ht).ne')
  have hiw : IntervalIntegrable dw volume 1 h := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    apply ContinuousAt.continuousWithinAt
    dsimp [dw]
    fun_prop (disch := exact pow_ne_zero _ (hpos t ht).ne')
  have hidf : IntervalIntegrable df volume 1 h := by
    apply Continuous.intervalIntegrable
    dsimp [df, phase]
    fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdw
    (fun t (_ : t ∈ uIcc 1 h) => phase_deriv e t) hiw hidf
  let C : ℂ := 2 * (e : ℂ) * Complex.I
  have hleft : (∫ t in (1:ℝ)..h, w t * df t) = C * (∫ t in (1:ℝ)..h, phase e t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have htn : (t : ℂ) ≠ 0 := by exact_mod_cast (hpos t ht).ne'
    dsimp [w, C, df]
    push_cast
    field_simp [htn] <;> ring
  change (∫ t in (1:ℝ)..h, w t * df t) =
    w h * phase e h - w 1 * phase e 1 - ∫ t in (1:ℝ)..h, dw t * phase e t at hparts
  rw [hleft] at hparts
  have hmass : (∫ t in (1:ℝ)..h, (t^2)⁻¹) = 1 - h⁻¹ := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -t⁻¹) (f' := fun t : ℝ => (t^2)⁻¹)
      (fun t ht => by simpa only [Pi.neg_def, neg_neg] using
        (hasDerivAt_inv (hpos t ht).ne').neg) hi
    simpa [sub_eq_add_neg, add_comm] using heq
  have hrem : ‖∫ t in (1:ℝ)..h, dw t * phase e t‖ ≤ 1 - h⁻¹ := by
    rw [← hmass]
    apply intervalIntegral.norm_integral_le_of_norm_le hh _ hi
    filter_upwards with t ht
    simp [dw, norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t))]
  have hhpos : 0 < h := by linarith
  have hb : ‖w h * phase e h‖ = h⁻¹ := by
    simp [w, norm_mul, Real.norm_eq_abs, abs_of_pos hhpos]
  have ha : ‖w 1 * phase e 1‖ = 1 := by simp [w, norm_mul]
  have hC : ‖C‖ = 2 := by simp [C, norm_mul, Complex.norm_two, Real.norm_eq_abs, he]
  have hn := congrArg norm hparts
  rw [norm_mul, hC] at hn
  have h₁ := norm_sub_le (w h * phase e h) (w 1 * phase e 1)
  have h₂ := norm_sub_le (w h * phase e h - w 1 * phase e 1)
    (∫ t in (1:ℝ)..h, dw t * phase e t)
  linarith

private theorem prefix_nonneg {e h : ℝ} (he : |e| = 1) (hh : 0 ≤ h) :
    ‖∫ t in (0:ℝ)..h, phase e t‖ ≤ 2 := by
  have short (b : ℝ) (hb : 0 ≤ b) : ‖∫ t in (0:ℝ)..b, phase e t‖ ≤ b := by
    simpa [abs_of_nonneg hb] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := b)
        (C := 1) (f := phase e) (by simp))
  by_cases hsmall : h ≤ 1
  · linarith [short h hh]
  · have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((phase_cont e).intervalIntegrable (μ := volume) (0:ℝ) 1)
      ((phase_cont e).intervalIntegrable (μ := volume) 1 h)
    rw [← hadd]
    exact (norm_add_le _ _).trans (by linarith [short 1 (by norm_num), tail he (le_of_not_ge hsmall)])

private theorem prefix_bound (e h : ℝ) (he : |e| = 1) :
    ‖∫ t in (0:ℝ)..h, phase e t‖ ≤ 2 := by
  by_cases hh : 0 ≤ h
  · exact prefix_nonneg he hh
  · have hneg := intervalIntegral.integral_comp_neg (phase e) (a := (0:ℝ)) (b := h)
    have hs : (∫ t in (0:ℝ)..h, phase e t) = ∫ t in -h..(0:ℝ), phase e t := by
      simpa [phase] using hneg
    rw [hs, intervalIntegral.integral_symm (0:ℝ) (-h), norm_neg]
    exact prefix_nonneg he (by linarith)

theorem norm_fresnel_le_four (e l h : ℝ) (he : |e| = 1) :
    ‖∫ t in l..h, phase e t‖ ≤ 4 := by
  rw [← intervalIntegral.integral_interval_sub_left
    ((phase_cont e).intervalIntegrable (μ := volume) (0:ℝ) h)
    ((phase_cont e).intervalIntegrable (μ := volume) (0:ℝ) l)]
  exact (norm_sub_le _ _).trans (by linarith [prefix_bound e h he, prefix_bound e l he])

/-- Arbitrary nonzero real quadratic coefficient and arbitrary ordered or reversed endpoints. -/
theorem norm_quadratic_le (q l h : ℝ) (hq : q ≠ 0) :
    ‖∫ t in l..h, phase q t‖ ≤ 4 / Real.sqrt |q| := by
  let u := Real.sqrt |q|
  let e := q / |q|
  have hpos : 0 < |q| := abs_pos.mpr hq
  have hu : 0 < u := Real.sqrt_pos.mpr hpos
  have hu2 : u ^ 2 = |q| := Real.sq_sqrt hpos.le
  have he : |e| = 1 := by simp [e, abs_div, hpos.ne']
  have hx (t : ℝ) : phase q t = phase e (u*t) := by
    unfold phase
    have hr : e * (u*t)^2 = q*t^2 := by
      rw [mul_pow, hu2]
      dsimp [e]
      field_simp [hpos.ne']
    rw [hr]
  simp_rw [hx]
  rw [intervalIntegral.integral_comp_mul_left _ hu.ne', norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hu)]
  have H := mul_le_mul_of_nonneg_left (norm_fresnel_le_four e (u*l) (u*h) he)
    (inv_nonneg.mpr hu.le)
  simpa [div_eq_mul_inv, mul_comm, u] using H

end CubicFresnel


open Set MeasureTheory OMA.S_mo_510841
open scoped Interval

noncomputable section

namespace MOCubicEst

def weighted (l A B η : ℝ) (n : ℕ) (a b : ℝ) : ℂ :=
  let c := B / (3*(A+B*η))
  ∫ u in a..b, ((speed η c u * amplitude η c n u : ℝ) : ℂ) * wave l A B u

@[simp] theorem norm_wave (l A B u : ℝ) : ‖wave l A B u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private def safe (η c : ℝ) : Set ℝ := Icc 0 1 ∩ {u | 1 ≤ 2+3*c*(u-η)}

private theorem compact_safe (η c : ℝ) : IsCompact (safe η c) := by
  apply isCompact_Icc.inter_right
  exact isClosed_le continuous_const (by fun_prop)

private theorem in_domain {η c u : ℝ} (hu : u ∈ safe η c) : u ∈ domain η c := by
  change 0 < 2+3*c*(u-η)
  have : 1 ≤ 2+3*c*(u-η) := hu.2
  linarith

/-- Both constants can be chosen before selecting the endpoints or frequency. -/
theorem compact_bounds (A B η : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ l a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        (∀ u ∈ Icc a b, 1 ≤ 2+3*(B/(3*(A+B*η)))*(u-η)) →
        ‖weighted l A B η n a b‖ ≤ C) ∧
      (∀ l u : ℝ, u ∈ Icc 0 1 → 1 ≤ 2+3*(B/(3*(A+B*η)))*(u-η) →
        ‖wave l A B u * (quotient η (B/(3*(A+B*η))) n u : ℂ)‖ ≤ C) := by
  let c := B/(3*(A+B*η))
  have hcont : ContinuousOn (fun u => speed η c u * amplitude η c n u) (safe η c) := by
    intro u hu
    exact ((MOCubicSmooth.speed_analytic (in_domain hu)).continuousAt.mul
      (MOCubicSmooth.amplitude_analytic (in_domain hu) n).continuousAt).continuousWithinAt
  have hquot : ContinuousOn (quotient η c n) (safe η c) := by
    intro u hu
    exact (MOCubicSmooth.quotient_analytic (in_domain hu) n).continuousAt.continuousWithinAt
  obtain ⟨S, hS⟩ := (compact_safe η c).exists_bound_of_continuousOn hcont
  obtain ⟨Q, hQ⟩ := (compact_safe η c).exists_bound_of_continuousOn hquot
  let C := max 0 (max S Q)
  have hC : 0 ≤ C := le_max_left _ _
  have hSC : S ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hQC : Q ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, ?_, ?_⟩
  · intro l a b ha hab hb hs
    have hbound (u : ℝ) (hu : u ∈ uIoc a b) :
        ‖((speed η c u * amplitude η c n u : ℝ) : ℂ) * wave l A B u‖ ≤ C := by
      rw [uIoc_of_le hab] at hu
      have hmem : u ∈ safe η c :=
        ⟨⟨ha.trans hu.1.le, hu.2.trans hb⟩, hs u ⟨hu.1.le, hu.2⟩⟩
      simpa only [norm_mul, norm_wave, mul_one, Complex.norm_real] using
        (show ‖speed η c u * amplitude η c n u‖ ≤ C from (hS u hmem).trans hSC)
    change ‖∫ u in a..b, ((speed η c u * amplitude η c n u : ℝ) : ℂ) * wave l A B u‖ ≤ C
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact (mul_le_mul_of_nonneg_left (show b-a ≤ 1 by linarith) hC).trans_eq (mul_one _)
  · intro l u hu hs
    have hmem : u ∈ safe η c := ⟨hu, hs⟩
    simpa only [norm_mul, norm_wave, one_mul, Complex.norm_real] using (hQ u hmem).trans hQC

theorem endpoint_difference_bound (A B η : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ u ∈ Icc a b, 1 ≤ 2+3*(B/(3*(A+B*η)))*(u-η)) →
      ‖wave l A B b * (quotient η (B/(3*(A+B*η))) n b : ℂ) -
        wave l A B a * (quotient η (B/(3*(A+B*η))) n a : ℂ)‖ ≤ C := by
  obtain ⟨C, hC, _, he⟩ := compact_bounds A B η n
  refine ⟨C+C, add_nonneg hC hC, ?_⟩
  intro l a b ha hab hb hs
  exact (norm_sub_le _ _).trans (add_le_add
    (he l b ⟨ha.trans hab, hb⟩ (hs b ⟨hab, le_rfl⟩))
    (he l a ⟨ha, hab.trans hb⟩ (hs a ⟨le_rfl, hab⟩)))

/-- On a safe chart the zeroth weighted integral is the original integral. -/
theorem weighted_zero (l A B η a b : ℝ) (hab : a ≤ b)
    (hs : ∀ u ∈ Icc a b, 1 ≤ 2+3*(B/(3*(A+B*η)))*(u-η)) :
    weighted l A B η 0 a b = integral l A B a b := by
  unfold weighted OMA.S_mo_510841.integral
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hab] at hu
  have hdom : u ∈ domain η (B/(3*(A+B*η))) := lt_of_lt_of_le zero_lt_one (hs u hu)
  simp [amplitude, (MOCubicSmooth.speed_pos hdom).ne']

/-- The two endpoints can approach or pass the stationary point at any speed. -/
theorem chartKernel_bound (l A B η a b : ℝ) (hl : 1 ≤ l) (hd : A+B*η ≠ 0) :
    ‖chartKernel l A B η a b‖ ≤ (4 / Real.sqrt (|A+B*η|/2)) / Real.sqrt l := by
  let d := A+B*η
  let c := B/(3*d)
  have hlp : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have hq : l*d/2 ≠ 0 := div_ne_zero (mul_ne_zero hlp.ne' hd) (by norm_num)
  have heq : |l*d/2| = l * (|d|/2) := by
    rw [abs_div, abs_mul, abs_of_pos hlp, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    ring
  change ‖wave l A B η * kernel 2 (l*d/2) (psi η c a) (psi η c b)‖ ≤ _
  rw [norm_mul, norm_wave, one_mul]
  have h := CubicFresnel.norm_quadratic_le (l*d/2) (psi η c a) (psi η c b) hq
  change ‖kernel 2 (l*d/2) (psi η c a) (psi η c b)‖ ≤ 4 / Real.sqrt |l*d/2| at h
  rw [heq, Real.sqrt_mul hlp.le] at h
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, d] using h

end MOCubicEst


open MeasureTheory Set OMA.S_mo_510841 MOCubicSmooth MOCubicGeometry
open scoped Interval
noncomputable section

namespace MOCubicRecurrence

private theorem wave_cont (l A B : ℝ) : Continuous (wave l A B) := by
  unfold wave phase
  fun_prop

private theorem wave_on_chart {l A B η u : ℝ}
    (hs : A*η+B*η^2/2=0) (hd : A+B*η ≠ 0)
    (hu : 1 ≤ 2+3*(B/(3*(A+B*η)))*(u-η)) :
    wave l A B u = wave l A B η *
      CubicFresnel.phase (l*(A+B*η)/2) (psi η (B/(3*(A+B*η))) u) := by
  unfold wave CubicFresnel.phase
  rw [phase_chart hs hd hu, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem wave_hasDerivAt (l A B u : ℝ) :
    HasDerivAt (wave l A B)
      (wave l A B u * (((l*(A*u+B*u^2/2) : ℝ):ℂ) * Complex.I)) u := by
  have h : HasDerivAt (fun z : ℝ => l*phase A B z) (l*(A*u+B*u^2/2)) u := by
    unfold phase
    apply HasDerivAt.congr_deriv (((((hasDerivAt_pow 2 u).const_mul A).div_const 2).add
      (((hasDerivAt_pow 3 u).const_mul B).div_const 6)).const_mul l)
    apply congrArg (fun z : ℝ => l*z)
    norm_num <;> ring
  exact (h.ofReal_comp.mul_const Complex.I).cexp

/-- One exact integration-by-parts step. -/
theorem step {l A B η a b : ℝ} (hl : l ≠ 0)
    (hs : A*η+B*η^2/2=0) (hd : A+B*η ≠ 0) (n : ℕ)
    (hdom : ∀ u ∈ uIcc a b, 1 ≤ 2+3*(B/(3*(A+B*η)))*(u-η)) :
    let c := B/(3*(A+B*η))
    let k := (Complex.I * ((l*(A+B*η) : ℝ) : ℂ))⁻¹
    MOCubicEst.weighted l A B η n a b =
      (amplitude η c n η : ℂ) * chartKernel l A B η a b +
      k * (wave l A B b * quotient η c n b - wave l A B a * quotient η c n a)
      - k * MOCubicEst.weighted l A B η (n+1) a b := by
  let d := A+B*η
  let c := B/(3*d)
  let K := Complex.I * ((l*d : ℝ):ℂ)
  let q := speed η c
  let P := psi η c
  let Q := quotient η c n
  let H := amplitude η c n
  let W := wave l A B
  change MOCubicEst.weighted l A B η n a b = (H η:ℂ) * chartKernel l A B η a b +
    K⁻¹*(W b*Q b-W a*Q a) - K⁻¹*MOCubicEst.weighted l A B η (n+1) a b
  have hk : K ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hl hd))
  have domU (u : ℝ) (hu : u ∈ uIcc a b) : u ∈ domain η c := lt_of_lt_of_le zero_lt_one (hdom u hu)
  have cq : ContinuousOn q (uIcc a b) := fun u hu => (speed_analytic (domU u hu)).continuousAt.continuousWithinAt
  have cH (j : ℕ) : ContinuousOn (amplitude η c j) (uIcc a b) :=
    fun u hu => (amplitude_analytic (domU u hu) j).continuousAt.continuousWithinAt
  have cw : Continuous W := wave_cont l A B
  have cW' : Continuous (fun u : ℝ => W u * (((l*(A*u+B*u^2/2) : ℝ):ℂ)*Complex.I)) :=
    cw.mul (by fun_prop)
  have gder (u : ℝ) (hu : u ∈ uIcc a b) :
      A*u+B*u^2/2 = d*P u*q u := by
    have hrad := (factor_pos (domU u hu)).ne'
    have hprod : d*P u*q u = d*(u-η)*(2+3*c*(u-η))/2 := by
      change d*((u-η)*factor η c u)*((2+3*c*(u-η))/(2*factor η c u)) = _
      field_simp [hrad] <;> ring
    rw [hprod]
    calc
      A*u+B*u^2/2 = (A+B*η)*(u-η)+B*(u-η)^2/2 := by nlinarith only [hs]
      _ = _ := by dsimp [c,d]; field_simp [hd] <;> ring
  have Qder (u : ℝ) (hu : u ∈ uIcc a b) :
      HasDerivAt (fun x => (Q x : ℂ)) ((q u * amplitude η c (n+1) u : ℝ):ℂ) u :=
    (quotient_hasDerivAt (domU u hu) n).ofReal_comp
  have cs : ContinuousOn (fun x => ((q x * amplitude η c (n+1) x : ℝ):ℂ)) (uIcc a b) :=
    Complex.continuous_ofReal.comp_continuousOn (cq.mul (cH (n+1)))
  have ip := intervalIntegral.integral_mul_deriv_eq_deriv_mul Qder
    (fun u _ => wave_hasDerivAt l A B u) cs.intervalIntegrable (cW'.intervalIntegrable a b)
  have base : (∫ u in a..b, (q u : ℂ)*W u) = chartKernel l A B η a b := by
    have sub := intervalIntegral.integral_deriv_smul_comp (fun u hu => psi_hasDerivAt (domU u hu)) cq
      (g := CubicFresnel.phase (l*d/2)) (by unfold CubicFresnel.phase; fun_prop)
    unfold chartKernel kernel
    change _ = W η * ∫ x in P a..P b, CubicFresnel.phase (l*d/2) x
    rw [← sub, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    change (q u:ℂ)*W u = W η * (q u • CubicFresnel.phase (l*d/2) (P u))
    rw [show W u = W η*CubicFresnel.phase (l*d/2) (P u) from wave_on_chart hs hd (hdom u hu)]
    simp only [Function.comp_apply, Complex.real_smul]
    ring
  have sumid : MOCubicEst.weighted l A B η n a b =
      (H η:ℂ) * (∫ u in a..b, (q u:ℂ)*W u) +
      K⁻¹ * ∫ u in a..b, (Q u:ℂ) * (W u * (((l*(A*u+B*u^2/2):ℝ):ℂ)*Complex.I)) := by
    have cqW : IntervalIntegrable (fun u => (H η:ℂ)*((q u:ℂ)*W u)) volume a b :=
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn cq).mul cw.continuousOn)).intervalIntegrable
    have cQ : ContinuousOn (fun u => (Q u:ℂ)) (uIcc a b) := Complex.continuous_ofReal.comp_continuousOn
      (fun u hu => (quotient_analytic (domU u hu) n).continuousAt.continuousWithinAt)
    have cqW₂ : IntervalIntegrable (fun x => K⁻¹ * ((Q x:ℂ) * (W x * (((l*(A*x+B*x^2/2):ℝ):ℂ)*Complex.I)))) volume a b :=
      (continuousOn_const.mul (cQ.mul cW'.continuousOn)).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add cqW cqW₂]
    unfold MOCubicEst.weighted
    apply intervalIntegral.integral_congr
    intro u hu
    change ((q u * H u : ℝ):ℂ)*W u = (H η:ℂ)*((q u:ℂ)*W u) +
      K⁻¹*((Q u:ℂ)*(W u*(((l*(A*u+B*u^2/2):ℝ):ℂ)*Complex.I)))
    rw [show H u = H η + P u*Q u from amplitude_split (domU u hu) n,gder u hu]
    dsimp only [K]
    push_cast
    have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hl, hdC] <;> ring
  rw [sumid,base,ip]
  change _ = (H η:ℂ)*chartKernel l A B η a b + K⁻¹*(W b*(Q b:ℂ)-W a*(Q a:ℂ)) -
    K⁻¹*(∫ u in a..b, ((q u * amplitude η c (n+1) u : ℝ):ℂ)*W u)
  ring

end MOCubicRecurrence


open Set OMA.S_mo_510841 MOCubicEst
noncomputable section

namespace MOCubicError

private def invCurv (l d : ℝ) : ℂ := (Complex.I * ((l*d : ℝ) : ℂ))⁻¹

private theorem norm_invCurv {l : ℝ} (hl : 0 < l) (d : ℝ) :
    ‖invCurv l d‖ = |d|⁻¹ / l := by
  simp [invCurv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos hl, div_eq_mul_inv, mul_comm]

/-- The exact formula with its signed, unexpanded remainder. -/
private theorem remainder {A B η l a b : ℝ} (hs : A*η+B*η^2/2=0)
    (hd : A+B*η ≠ 0) (hl : l ≠ 0) (hab : a ≤ b)
    (hsafe : ∀ u ∈ Icc a b, 1 ≤ 2+3*(B/(3*(A+B*η)))*(u-η)) (N : ℕ) :
    integral l A B a b - chartExpansion N l A B η a b =
      (-invCurv l (A+B*η))^N * weighted l A B η N a b := by
  let k := invCurv l (A+B*η)
  let c := B/(3*(A+B*η))
  let term (j : ℕ) : ℂ := (amplitude η c j η : ℂ)*chartKernel l A B η a b +
    k*(wave l A B b*(quotient η c j b : ℂ) - wave l A B a*(quotient η c j a : ℂ))
  have hstep (j : ℕ) :
      weighted l A B η j a b = term j - k*weighted l A B η (j+1) a b :=
    MOCubicRecurrence.step hl hs hd j (by simpa only [uIcc_of_le hab] using hsafe)
  change integral l A B a b - chartExpansion N l A B η a b =
    (-k)^N * weighted l A B η N a b
  induction N with
  | zero => simp [chartExpansion, weighted_zero l A B η a b hab hsafe]
  | succ N ih =>
    have hexp : chartExpansion (N+1) l A B η a b =
        chartExpansion N l A B η a b + (-k)^N * term N := by
      simp only [chartExpansion, Finset.sum_range_succ, term, k, c, invCurv]
    calc
      _ = (integral l A B a b - chartExpansion N l A B η a b) - (-k)^N * term N := by
        rw [hexp]
        ring
      _ = _ := by rw [ih, hstep N, pow_succ]; ring

/-- An additional exact step gains half a power uniformly, including order zero. -/
private theorem weighted_decay {A B η : ℝ} (hs : A*η+B*η^2/2=0) (hd : A+B*η≠0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l a b : ℝ, 1 ≤ l → 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ u ∈ Icc a b, 1 ≤ 2+3*(B/(3*(A+B*η)))*(u-η)) →
      ‖weighted l A B η N a b‖ ≤ C / Real.sqrt l := by
  let d := A+B*η
  let c := B/(3*d)
  let H := (amplitude η c N η : ℂ)
  let K := 4 / Real.sqrt (|d|/2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨E, hE, hEndpoint⟩ := endpoint_difference_bound A B η N
  obtain ⟨W, hW, hWeighted, _⟩ := compact_bounds A B η (N+1)
  have hdinv : 0 ≤ |d|⁻¹ := inv_nonneg.mpr (abs_nonneg d)
  refine ⟨‖H‖*K + |d|⁻¹*E + |d|⁻¹*W,
    add_nonneg (add_nonneg (mul_nonneg (norm_nonneg H) hK) (mul_nonneg hdinv hE))
      (mul_nonneg hdinv hW), ?_⟩
  intro l a b hl ha hab hb hsafe
  let k := invCurv l d
  let F := chartKernel l A B η a b
  let D := wave l A B b*(quotient η c N b : ℂ) - wave l A B a*(quotient η c N a : ℂ)
  let w := weighted l A B η (N+1) a b
  have heq : weighted l A B η N a b = H*F + k*D - k*w :=
    MOCubicRecurrence.step (ne_of_gt (lt_of_lt_of_le zero_lt_one hl)) hs hd N
      (by simpa only [uIcc_of_le hab] using hsafe)
  have hlp : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have hsp : 0 < Real.sqrt l := Real.sqrt_pos.mpr hlp
  have hsl : Real.sqrt l ≤ l := by
    calc
      _ ≤ Real.sqrt (l^2) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hlp.le (sub_nonneg.mpr hl)])
      _ = l := Real.sqrt_sq hlp.le
  have hk0 : ‖k‖ = |d|⁻¹/l := norm_invCurv hlp d
  have hk : ‖k‖ ≤ |d|⁻¹/Real.sqrt l := hk0.le.trans (div_le_div_of_nonneg_left hdinv hsp hsl)
  have hF : ‖F‖ ≤ K/Real.sqrt l := chartKernel_bound l A B η a b hl hd
  have hD : ‖D‖ ≤ E := hEndpoint l a b ha hab hb hsafe
  have hw : ‖w‖ ≤ W := hWeighted l a b ha hab hb hsafe
  calc
    ‖weighted l A B η N a b‖ = ‖H*F + k*D - k*w‖ := congrArg norm heq
    _ ≤ (‖H*F‖ + ‖k*D‖) + ‖k*w‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖H‖*(K/Real.sqrt l) + (|d|⁻¹/Real.sqrt l)*E) + (|d|⁻¹/Real.sqrt l)*W := by
      simp only [norm_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hF (norm_nonneg H))
        (mul_le_mul hk hD (norm_nonneg D) (div_nonneg hdinv hsp.le)))
        (mul_le_mul hk hw (norm_nonneg w) (div_nonneg hdinv hsp.le))
    _ = _ := by ring

theorem chart_error {A B η : ℝ} (hs : A*η+B*η^2/2=0) (hd : A+B*η≠0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l a b : ℝ, 1 ≤ l → 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ u ∈ Icc a b, 1 ≤ 2+3*(B/(3*(A+B*η)))*(u-η)) →
      ‖integral l A B a b - chartExpansion N l A B η a b‖ ≤ C/(l^N * Real.sqrt l) := by
  obtain ⟨C, hC, hdecay⟩ := weighted_decay hs hd N
  refine ⟨(|A+B*η|⁻¹)^N*C, mul_nonneg (pow_nonneg (inv_nonneg.mpr (abs_nonneg _)) _) hC, ?_⟩
  intro l a b hl ha hab hb hsafe
  have hlp : 0 < l := lt_of_lt_of_le zero_lt_one hl
  rw [remainder hs hd hlp.ne' hab hsafe N, norm_mul, norm_pow, norm_neg, norm_invCurv hlp]
  refine (mul_le_mul_of_nonneg_left (hdecay l a b hl ha hab hb hsafe)
    (pow_nonneg (div_nonneg (inv_nonneg.mpr (abs_nonneg _)) hlp.le) _)).trans_eq ?_
  simp only [div_pow, div_eq_mul_inv, mul_inv_rev]
  ring

end MOCubicError


open Set MeasureTheory OMA.S_mo_510841
open scoped Interval

namespace MOCubicGlobal

private theorem chart_same (N : ℕ) (l A B η a : ℝ) :
    chartExpansion N l A B η a a = 0 := by
  simp [chartExpansion, chartKernel, kernel]

private theorem no_interval (N : ℕ) (l A B η a C : ℝ) (hC : 0 ≤ C) (hl : 1 ≤ l) :
    ‖OMA.S_mo_510841.integral l A B a a-chartExpansion N l A B η a a‖ ≤ C/(l^N*Real.sqrt l) := by
  have hl0 : 0 ≤ l := by linarith
  simpa only [OMA.S_mo_510841.integral, intervalIntegral.integral_same, chart_same, sub_zero, norm_zero] using
    (div_nonneg hC (mul_nonneg (pow_nonneg hl0 N) (Real.sqrt_nonneg l)))

private theorem join (l A B a m b : ℝ) :
    OMA.S_mo_510841.integral l A B a m+OMA.S_mo_510841.integral l A B m b=OMA.S_mo_510841.integral l A B a b := by
  have hw : Continuous (wave l A B) := by unfold wave phase; fun_prop
  exact intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable a m)
    (hw.intervalIntegrable m b)

theorem result : (∀ A B : ℝ, A ≠ 0 → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ freq a b : ℝ, 1 ≤ freq → 0 ≤ a → a ≤ b → b ≤ 1 →
        ‖integral freq A B a b - expansion N freq A B a b‖ ≤
          C / (freq^N * Real.sqrt freq)) ∧
    (∀ freq A a b t : ℝ, 0 < freq → A ≠ 0 → 0 < t → t^2 = freq*|A|/2 →
      integral freq A 0 a b = (t : ℂ)⁻¹ * kernel 2 (SignType.sign A : ℝ) (t*a) (t*b)) ∧
    (∀ freq B a b t : ℝ, 0 < freq → B ≠ 0 → 0 < t → t^3 = freq*|B|/6 →
      integral freq 0 B a b = (t : ℂ)⁻¹ * kernel 3 (SignType.sign B : ℝ) (t*a) (t*b)) ∧
    (∀ freq a b : ℝ, integral freq 0 0 a b = (b-a : ℝ)) := by
  refine ⟨?_, MOCubicDegenerate.quadratic, MOCubicDegenerate.cubic, MOCubicDegenerate.zero⟩
  intro A B hA N
  obtain ⟨C₀, hC₀, e₀⟩ := MOCubicError.chart_error (A := A) (B := B) (η := 0)
    (by ring) (by simpa only [mul_zero, add_zero] using hA) N
  by_cases hr : 0 < -2*A/B
  · have hB : B ≠ 0 := by rintro rfl; simp at hr
    obtain ⟨C₁, hC₁, e₁⟩ := MOCubicError.chart_error
      (MOCubicGeometry.other_stationary A B hB)
      (show A+B*(-2*A/B) ≠ 0 by rw [MOCubicGeometry.other_curvature A B hB]; exact neg_ne_zero.mpr hA) N
    refine ⟨C₀+C₁, add_nonneg hC₀ hC₁, ?_⟩
    intro l a b hl ha hab hb
    let m := min b (max a ((-2*A/B)/2))
    have hm : a ≤ m ∧ m ≤ b := MOCubicGeometry.split_bounds (r := -2*A/B) hab
    have left : ‖OMA.S_mo_510841.integral l A B a m-chartExpansion N l A B 0 a m‖ ≤ C₀/(l^N*Real.sqrt l) := by
      rcases hm.1.lt_or_eq with h | h
      · apply e₀ l a m hl ha hm.1 (hm.2.trans hb)
        intro u hu
        exact MOCubicGeometry.safe_clamped_left hA hB hr h hu.2
      · rw [← h]
        exact no_interval N l A B 0 a C₀ hC₀ hl
    have right : ‖OMA.S_mo_510841.integral l A B m b-chartExpansion N l A B (-2*A/B) m b‖ ≤
        C₁/(l^N*Real.sqrt l) := by
      rcases hm.2.lt_or_eq with h | h
      · apply e₁ l m b hl (ha.trans hm.1) hm.2 hb
        intro u hu
        exact MOCubicGeometry.safe_clamped_right hA hB hr h hu.1
      · rw [h]
        exact no_interval N l A B (-2*A/B) b C₁ hC₁ hl
    have hs : OMA.S_mo_510841.integral l A B a b-expansion N l A B a b =
        (OMA.S_mo_510841.integral l A B a m-chartExpansion N l A B 0 a m)+
        (OMA.S_mo_510841.integral l A B m b-chartExpansion N l A B (-2*A/B) m b) := by
      have hexp : expansion N l A B a b =
          chartExpansion N l A B 0 a m+chartExpansion N l A B (-2*A/B) m b := by
        simp only [expansion, if_pos hr, m]
      rw [hexp, ← join l A B a m b]
      abel
    rw [hs, add_div]
    exact (norm_add_le _ _).trans (add_le_add left right)
  · refine ⟨C₀, hC₀, ?_⟩
    intro l a b hl ha hab hb
    simp only [expansion, if_neg hr]
    apply e₀ l a b hl ha hab hb
    intro u hu
    by_cases hB : B = 0
    · subst B
      norm_num
    · exact MOCubicGeometry.safe_nonpos hA hB (le_of_not_gt hr) (ha.trans hu.1)

end MOCubicGlobal


theorem OMA.solution : type_of% @OMA.S_mo_510841.main := MOCubicGlobal.result

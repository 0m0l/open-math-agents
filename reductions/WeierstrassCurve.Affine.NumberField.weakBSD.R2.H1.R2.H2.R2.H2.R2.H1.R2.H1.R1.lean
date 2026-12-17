import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R2
import Mathlib

-- Credit: @cngilliland
/-!
Mellin inversion and Fubini recover the quadratic Bessel theta series on the line 3. A rectangle moves
the inversion to -n. A reflection bound and moments on n+2 then give
(A n² x)^n. We choose n proportional to the inverse square root of x.
Two inputs remain open, absolute convergence at 3 and global analytic data.
-/
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R1

open MeasureTheory Filter
open scoped Topology

-- On positive lines, absolute values in Euler's integral remove the imaginary part.
private theorem gamma_majorant (s : ℂ) (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards with x hx
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-x)).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

private theorem shifted_factorial (n : ℕ) (hn : 1 ≤ n) :
    (n + 2).factorial ≤ (6 * n)^n := by
  have hh : n + 2 ≤ 3^n ∧ n + 1 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ, pow_succ]; omega
  rw [Nat.factorial_succ, Nat.factorial_succ, show 6 = 3 * 2 from rfl,
    mul_pow, mul_pow, mul_assoc]
  exact Nat.mul_le_mul hh.1 (Nat.mul_le_mul hh.2 n.factorial_le_pow)

-- One recurrence gives a summable weight for the square of Gamma.
private theorem gamma_vertical (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖Complex.Gamma ((n : ℂ) + 2 - t * Complex.I)‖^2 ≤
      (36 * (n : ℝ)^2)^n * (1 + t^2)⁻¹ := by
  let s : ℂ := (n : ℂ) + 2 - t * Complex.I
  have hr : s.re = (n : ℝ) + 2 := by simp [s]
  have hi : s.im = -t := by simp [s]
  have hp : 0 < s.re := by rw [hr]; positivity
  have hs : s ≠ 0 := fun h => by rw [h] at hp; exact lt_irrefl _ hp
  have hw : 1 + t^2 ≤ ‖s‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr, hi]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := gamma_majorant (s+1) (by rw [Complex.add_re]; simp; linarith)
  rw [Complex.Gamma_add_one s hs, norm_mul, Complex.add_re, hr, Complex.one_re,
    show (n : ℝ) + 2 = ↑(n + 2 : ℕ) by push_cast; rfl, Real.Gamma_nat_eq_factorial] at hm
  have hf : ((n + 2).factorial : ℝ) ≤ (6 * (n : ℝ))^n := by
    exact_mod_cast shifted_factorial n hn
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans ?_
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) (hm.trans hf) 2).trans_eq ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul, mul_pow]
  norm_num

private theorem gamma_continuous :
    Continuous (fun t : ℝ => Complex.Gamma (3 + t * Complex.I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  refine ContinuousAt.comp (Complex.continuousAt_Gamma _ ?_)
    (show ContinuousAt (fun t : ℝ => (3 : ℂ) + t * Complex.I) t by fun_prop)
  intro m he
  have h := congrArg Complex.re he
  simp at h
  linarith [Nat.cast_nonneg (α := ℝ) m]

-- Before squaring, use two recurrences to justify ordinary Mellin inversion.
private theorem gamma_integrable :
    Integrable (fun t : ℝ => Complex.Gamma (3 + t * Complex.I)) := by
  refine (integrable_inv_one_add_sq.const_mul 24).mono'
    gamma_continuous.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  let s : ℂ := 3 + t * Complex.I
  have h1 : s.re = 3 := by simp [s]
  have h2 : s.im = t := by simp [s]
  have h3 : s ≠ 0 := by intro h; simp [h] at h1
  have h4 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [h1] at this
  have hm := gamma_majorant (s + 1 + 1) (by norm_num [h1])
  rw [Complex.Gamma_add_one _ h4, Complex.Gamma_add_one _ h3, norm_mul,
    norm_mul, Complex.add_re, Complex.add_re, h1, Complex.one_re, ← mul_assoc] at hm
  have h5 : Real.Gamma (3 + 1 + 1) = 24 := by
    convert Real.Gamma_nat_eq_factorial 4 using 1 <;> norm_num [Nat.factorial]
  rw [h5] at hm
  have hw : 1 + t^2 ≤ ‖s + 1‖ * ‖s‖ := by
    have ha : 1 + t^2 ≤ ‖s‖^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1, h2]; nlinarith
    have hb : ‖s‖ ≤ ‖s + 1‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.one_re, Complex.one_im, h1, h2]
      nlinarith
    exact ha.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans hm

-- Substitute exp y in Euler's integral to match the second exponential in the kernel.
private theorem gamma_log (s : ℂ) (hs : 0 < s.re) :
    let g := fun y : ℝ => (Real.exp (-Real.exp y) : ℂ) * Complex.exp (s * y)
    Integrable g ∧ (∫ y, g y) = Complex.Gamma s := by
  have hd : ∀ x ∈ Set.univ, HasDerivWithinAt Real.exp (Real.exp x) Set.univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have im : Real.exp '' Set.univ = Set.Ioi 0 := by rw [Set.image_univ, Real.range_exp]
  have he (y : ℝ) : |Real.exp y| • ((Real.exp (-Real.exp y) : ℂ) *
      (Real.exp y : ℂ) ^ (s - 1)) = (Real.exp (-Real.exp y) : ℂ) * Complex.exp (s * y) := by
    rw [abs_of_pos (Real.exp_pos _), Complex.real_smul,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp y,
      show (y : ℂ) * (s - 1) = s * y - y by ring, Complex.exp_sub,
      Complex.ofReal_exp y]
    field_simp
  have h := Complex.GammaIntegral_convergent hs
  rw [← im, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd
    Real.exp_injective.injOn, integrableOn_univ] at h
  refine ⟨by simpa only [he] using h, ?_⟩
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, ← im,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd
      Real.exp_injective.injOn, setIntegral_univ]
  simp only [he]

private theorem exp_inverse (z : ℝ) (hz : 0 < z) :
    (Real.exp (-z) : ℂ) = ∫ t : ℝ, Complex.exp (-(3 + t * Complex.I) * Real.log z) *
      Complex.Gamma (3 + t * Complex.I) / (2 * Real.pi) := by
  let f := fun x : ℝ => (Real.exp (-x) : ℂ)
  have hg (s : ℂ) (hs : 0 < s.re) : mellin f s = Complex.Gamma s := by
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, mellin]
    simp only [smul_eq_mul, f, mul_comm]
  have hv : Complex.VerticalIntegrable (mellin f) 3 := by
    unfold Complex.VerticalIntegrable
    refine gamma_integrable.congr (Eventually.of_forall fun t => ?_)
    push_cast
    exact (hg _ (by norm_num)).symm
  have hf : MellinConvergent f (3 : ℝ) := by
    simpa only [MellinConvergent, smul_eq_mul, f, mul_comm] using
      Complex.GammaIntegral_convergent (s := ((3 : ℝ) : ℂ)) (by norm_num)
  have h := mellinInv_mellin_eq 3 f hz hf hv (by unfold f; fun_prop)
  refine h.symm.trans ?_
  rw [mellinInv, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.real_smul, smul_eq_mul, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr hz.ne'), ← Complex.ofReal_log hz.le, hg _ (by norm_num)]
  push_cast
  rw [mul_comm (Real.log z : ℂ)]
  ring

-- Invert one exponential at z exp(-y), swap integrals, then integrate out y.
private theorem kernel (z : ℝ) (hz : 0 < z) :
    (((∫ y : ℝ, Real.exp (-(z * Real.exp (-y) + Real.exp y))) : ℝ) : ℂ) =
      ∫ t : ℝ, Complex.Gamma (3 + t * Complex.I)^2 / (2 * Real.pi) *
        Complex.exp (-(3 + t * Complex.I) * Real.log z) := by
  let s := fun t : ℝ => (3 : ℂ) + t * Complex.I
  let g := fun (w : ℂ) (y : ℝ) => (Real.exp (-Real.exp y) : ℂ) * Complex.exp (w * y)
  let h := fun t : ℝ => Complex.exp (-s t * Real.log z) * Complex.Gamma (s t) /
    (2 * Real.pi)
  let F := fun y t : ℝ => g (s t) y * h t
  have hc : Continuous (fun t : ℝ => Complex.Gamma (s t)) := gamma_continuous
  have hs (t : ℝ) : (s t).re = 3 := by simp [s]
  have hi : Integrable h := by
    refine ((gamma_integrable.norm.const_mul (Real.exp (-3 * Real.log z))).div_const
      (2 * Real.pi)).mono' (Continuous.aestronglyMeasurable ?_) ?_
    · exact Continuous.div_const (Continuous.mul (by unfold s; fun_prop) hc) _
    filter_upwards with t
    simp [h, Complex.norm_exp, Complex.mul_re, s, abs_of_pos Real.pi_pos]
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine ((gamma_log 3 (by norm_num)).1.norm.mul_prod hi.norm).mono' ?_ ?_
    · have hh : Continuous h :=
        Continuous.div_const (Continuous.mul (by unfold s; fun_prop) hc) _
      exact (show Continuous (Function.uncurry F) by
        unfold Function.uncurry F g s; fun_prop).aestronglyMeasurable
    filter_upwards with p
    simp [Function.uncurry, F, g, Complex.norm_exp, Complex.mul_re, hs]
  rw [← integral_complex_ofReal]
  trans ∫ y : ℝ, ∫ t : ℝ, F y t
  · apply integral_congr_ae
    filter_upwards with y
    rw [neg_add, Real.exp_add, Complex.ofReal_mul,
      exp_inverse (z * Real.exp (-y)) (by positivity), ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    unfold F g h s
    rw [Real.log_mul hz.ne' (Real.exp_pos _).ne', Real.log_exp, Complex.ofReal_add,
      Complex.ofReal_neg, mul_add, neg_mul_neg, Complex.exp_add]
    ring
  rw [integral_integral_swap hF]
  apply integral_congr_ae
  filter_upwards with t
  change (∫ y : ℝ, g (s t) y * h t) = _
  rw [integral_mul_const, show (∫ y, g (s t) y) = Complex.Gamma (s t) from
    (gamma_log (s t) (by rw [hs]; norm_num)).2]
  unfold h s
  ring

-- On the inversion line the norm of each Dirichlet term is constant.
private theorem series_inverse (f : ℕ → ℂ) (hf : f 0 = 0) (hc : LSeriesSummable f 3)
    (x : ℝ) (hx : 0 < x) :
    ∑' n : ℕ, f n * ((∫ y : ℝ, Real.exp (-((n*x) * Real.exp (-y) + Real.exp y))) : ℝ) =
    ∫ t : ℝ, Complex.Gamma (3 + t * Complex.I)^2 * LSeries f (3 + t * Complex.I) /
      (2 * Real.pi) * Complex.exp (-(3 + t * Complex.I) * Real.log x) := by
  let s := fun t : ℝ => (3 : ℂ) + t * Complex.I
  let D := fun t : ℝ => Complex.Gamma (s t)^2 / (2 * Real.pi) *
    Complex.exp (-s t * Real.log x)
  have hs (t : ℝ) : (s t).re = 3 := by simp [s]
  have hD : Continuous D :=
    ((gamma_continuous.pow 2).div_const _).mul (by unfold s; fun_prop)
  have hi : Integrable D := by
    refine (integrable_inv_one_add_sq.const_mul
      (36 / (2 * Real.pi) * Real.exp (-3 * Real.log x))).mono'
        hD.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hh : ‖Complex.Gamma (s t)‖^2 ≤ 36 * (1 + t^2)⁻¹ := by
      simpa [s, show (1 : ℂ) + 2 = 3 by norm_num] using gamma_vertical 1 le_rfl (-t)
    unfold D
    rw [norm_mul, norm_div, norm_pow, Complex.norm_exp, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le]
    simp only [Complex.mul_re, Complex.neg_re, hs, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh
      (by positivity : 0 ≤ 2 * Real.pi)) (Real.exp_pos _).le).trans_eq ?_
    ring
  let F := fun (n : ℕ) (t : ℝ) => LSeries.term f (s t) n * D t
  have hnorm (n : ℕ) (t : ℝ) : ‖F n t‖ = ‖LSeries.term f 3 n‖ * ‖D t‖ := by
    simp [F, LSeries.norm_term_eq, hs]
  have hFi (n : ℕ) : Integrable (F n) := by
    refine (hi.norm.const_mul ‖LSeries.term f 3 n‖).mono' ?_
      (Eventually.of_forall fun t => (hnorm n t).le)
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul _ hD
    by_cases hn : n = 0
    · simp only [hn, LSeries.term_zero]
      exact continuous_const
    simp only [LSeries.term_def₀ hf, Complex.cpow_def_of_ne_zero
      (Nat.cast_ne_zero.mpr hn : (n : ℂ) ≠ 0)]
    unfold s
    fun_prop
  have hsum : Summable fun n : ℕ => ∫ t : ℝ, ‖F n t‖ := by
    simp only [hnorm, integral_const_mul]
    exact (show Summable (LSeries.term f 3) from hc).norm.mul_right _
  trans ∑' n : ℕ, ∫ t : ℝ, F n t
  · apply tsum_congr
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hf, F, LSeries.term_zero]
    rw [kernel _ (by positivity), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    unfold F D s
    rw [LSeries.term_def₀ hf, Complex.cpow_def_of_ne_zero
      (Nat.cast_ne_zero.mpr hn : (n : ℂ) ≠ 0),
      Real.log_mul (Nat.cast_ne_zero.mpr hn) hx.ne', Complex.ofReal_add,
      Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast,
      mul_add, Complex.exp_add, mul_comm (Complex.log n)]
    ring
  rw [(hasSum_integral_of_summable_integral_norm hFi hsum).tsum_eq]
  apply integral_congr_ae
  filter_upwards with t
  unfold F D s LSeries
  rw [tsum_mul_right]
  ring

-- On lines farther right the same Dirichlet majorant still works.
private theorem right_bound (f : ℕ → ℂ) (hf : LSeriesSummable f 3) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ,
      let s := (n : ℂ) + 2 - t * Complex.I
      ‖Complex.Gamma s ^ 2 * LSeries f s / (2 * Real.pi)‖ ≤
        M * (36 * (n : ℝ)^2)^n * (1 + t^2)⁻¹ := by
  let a := ∑' k : ℕ, ‖LSeries.term f 3 k‖
  have ha : 0 ≤ a := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨(a + 1) / (2 * Real.pi), by positivity, fun n hn t => ?_⟩
  let s := (n : ℂ) + 2 - t * Complex.I
  have hs : (3 : ℂ).re ≤ s.re := by
    have hh : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp [s]
    linarith
  have ht : Summable (LSeries.term f s) := hf.of_re_le_re hs
  have ht3 : Summable (LSeries.term f 3) := hf
  have hL : ‖LSeries f s‖ ≤ a + 1 :=
    (norm_tsum_le_tsum_norm ht.norm).trans
      ((ht.norm.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re f hs) ht3.norm).trans
        (by unfold a; linarith))
  dsimp only
  rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (mul_le_mul (gamma_vertical n hn t)
    hL (norm_nonneg _) (by positivity)) (by positivity : 0 ≤ 2 * Real.pi)).trans_eq ?_
  ring

-- For x at most one the exponential weight is largest at the right endpoint.
private theorem horizontal (F : ℂ → ℂ) (a b x : ℝ) (hab : a ≤ b)
    (hx : 0 < x) (hx1 : x ≤ 1) (w v : ℝ → ℝ) (hw : Tendsto w atTop (𝓝 0))
    (hv : ∀ T : ℝ, ∀ u ∈ Set.Icc a b, ‖F (u + v T * Complex.I)‖ ≤ w T) :
    Tendsto (fun T : ℝ => ∫ u : ℝ in a..b, F (u + v T * Complex.I) *
      Complex.exp (-(u + v T * Complex.I) * Real.log x)) atTop (𝓝 0) := by
  have hd := (hw.mul_const (Real.exp (-b * Real.log x))).mul_const |b - a|
  rw [zero_mul, zero_mul] at hd
  refine squeeze_zero_norm (fun T => ?_) hd
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  rw [Set.uIoc_of_le hab] at hu
  rw [norm_mul, Complex.norm_exp]
  refine mul_le_mul (hv T u ⟨hu.1.le, hu.2⟩) ?_ (Real.exp_pos _).le
    ((norm_nonneg _).trans (hv T u ⟨hu.1.le, hu.2⟩))
  simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    sub_zero, add_zero, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_right (neg_le_neg hu.2) (Real.log_nonpos hx.le hx1)

private theorem move_line (G : ℂ → ℂ) (a b : ℝ) (hg : Differentiable ℂ G)
    (ha : Integrable (fun t : ℝ => G (a + t * Complex.I)))
    (hb : Integrable (fun t : ℝ => G (b + t * Complex.I)))
    (ht : Tendsto (fun T : ℝ =>
      (∫ u : ℝ in a..b, G (u + (-T : ℝ) * Complex.I)) -
      (∫ u : ℝ in a..b, G (u + T * Complex.I))) atTop (𝓝 0)) :
    (∫ t : ℝ, G (b + t * Complex.I)) = ∫ t : ℝ, G (a + t * Complex.I) := by
  have la := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have lb := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have lim := (ht.add (lb.const_smul Complex.I)).sub (la.const_smul Complex.I)
  have eq := tendsto_nhds_unique lim (show Tendsto _ atTop (𝓝 (0 : ℂ)) from by
    refine tendsto_const_nhds.congr (fun T => ?_)
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      (a + (-T : ℝ) * Complex.I) (b + T * Complex.I) hg.differentiableOn
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using h.symm)
  rw [zero_add, sub_eq_zero, smul_eq_mul, smul_eq_mul] at eq
  exact mul_left_cancel₀ Complex.I_ne_zero eq

-- Floor rounding costs a single factor of exp 1.
private theorem best_line (A : ℝ) (hA : 0 < A) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ →
      ∃ n : ℕ, 1 ≤ n ∧ (A * (n : ℝ)^2 * x)^n ≤
        Real.exp 1 * Real.exp (-c / Real.sqrt x) := by
  let c := Real.sqrt (Real.exp (-1) / A)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, c^2, hc, by positivity, fun x hx hδ => ?_⟩
  have hs := Real.sqrt_pos.mpr hx
  have hlt := (Real.sqrt_lt hx.le hc.le).mpr hδ
  let n := ⌊c / Real.sqrt x⌋₊
  have hn : (n : ℝ) * Real.sqrt x ≤ c :=
    (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
  refine ⟨n, Nat.floor_pos.mpr ((one_le_div hs).mpr hlt.le), ?_⟩
  have hsq : (n : ℝ)^2 * x ≤ Real.exp (-1) / A := by
    have h := pow_le_pow_left₀ (by positivity) hn 2
    rw [mul_pow, Real.sq_sqrt hx.le] at h
    exact h.trans_eq (Real.sq_sqrt (by positivity))
  have hbase : A * (n : ℝ)^2 * x ≤ Real.exp (-1) := by
    rw [mul_assoc, mul_comm]
    exact (le_div_iff₀ hA).mp hsq
  refine (pow_le_pow_left₀ (by positivity) hbase n).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, neg_div]
  have h : c / Real.sqrt x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

-- A single absolute convergence input for the uncompleted series.
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 2 →
    LSeriesSummable (fun n => (E.LFunction n : ℂ)) 3

-- Analytic continuation, horizontal decay and a one-sided form of reflection.
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 2 →
    let R := fun s : ℂ => Complex.Gamma s ^ 2 * E.LSeries s / (2 * Real.pi)
    ∃ (F : ℂ → ℂ) (B : ℝ), 0 < B ∧ Differentiable ℂ F ∧
      (∀ t : ℝ, F (3 + t * Complex.I) = R (3 + t * Complex.I)) ∧
      ∀ n : ℕ, 1 ≤ n →
        (∀ t : ℝ, ‖F (((-(n : ℝ) : ℝ) : ℂ) + t * Complex.I)‖ ≤
          B^n * ‖R ((n : ℂ) + 2 - t * Complex.I)‖) ∧
        ∃ w : ℝ → ℝ, Tendsto w atTop (𝓝 0) ∧
          ∀ T : ℝ, ∀ u ∈ Set.Icc (-(n : ℝ)) 3,
            ‖F (u + (-T : ℝ) * Complex.I)‖ ≤ w T ∧ ‖F (u + T * Complex.I)‖ ≤ w T

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R2.H1 := by
  intro absolute globalData K _ _ _ E _ degree
  let R := fun s : ℂ => Complex.Gamma s ^ 2 * E.LSeries s / (2 * Real.pi)
  let θ := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
      ((∫ y : ℝ, Real.exp (-((n*x) * Real.exp (-y) + Real.exp y))) : ℝ)
  obtain ⟨F, B, hB, diff, matchR, left⟩ := globalData K E degree
  let f := fun n => (E.LFunction n : ℂ)
  have hf : f 0 = 0 := by simp [f]
  have ha : LSeriesSummable f 3 := absolute K E degree
  obtain ⟨M, hM, moment⟩ := right_bound f ha
  obtain ⟨c, δ, hc, hδ, opt⟩ := best_line (B*36) (by positivity)
  let C := M * Real.pi * Real.exp 1
  have hC : 0 < C := by unfold C; positivity
  have flat (x : ℝ) (hx : 0 < x) (hd : x < min δ 1) :
      ‖θ x‖ ≤ C * Real.exp (-c / Real.sqrt x) := by
    obtain ⟨n, hn, best⟩ := opt x hx (lt_min_iff.mp hd).1
    obtain ⟨reflectN, w, hw, decay⟩ := left n hn
    let G := fun s : ℂ => F s * Complex.exp (-s * Real.log x)
    have dG : Differentiable ℂ G :=
      diff.mul (Complex.differentiable_exp.comp
        ((differentiable_id.neg).mul_const (Real.log x : ℂ)))
    have lower (t : ℝ) :
        ‖G (((-(n : ℝ) : ℝ) : ℂ) + t * Complex.I)‖ ≤
        (M * (B * 36 * (n:ℝ)^2 * x)^n) * (1 + t^2)⁻¹ := by
      have normExp : ‖Complex.exp (-(((-(n : ℝ) : ℝ) : ℂ) + t * Complex.I) *
          Real.log x)‖ = x^n := by
        rw [Complex.norm_exp]
        simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          sub_zero, add_zero, neg_neg, Real.exp_nat_mul, Real.exp_log hx]
      dsimp only [G]
      rw [norm_mul, normExp]
      have h := (reflectN t).trans (mul_le_mul_of_nonneg_left
        (moment n hn t) (by positivity))
      refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x^n)).trans_eq ?_
      ring
    have hi := integrable_inv_one_add_sq.const_mul (M * (B * 36 * (n:ℝ)^2 * x)^n)
    have hl := hi.mono'
      (show Continuous (fun t : ℝ => G (((-(n : ℝ) : ℝ) : ℂ) + t * Complex.I)) from
        dG.continuous.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall lower)
    have hr : Integrable (fun t : ℝ => G (((3 : ℝ) : ℂ) + t * Complex.I)) := by
      refine (integrable_inv_one_add_sq.const_mul (M * 36 * Real.exp (-3 * Real.log x))).mono'
        (Continuous.aestronglyMeasurable (dG.continuous.comp (by fun_prop))) ?_
      filter_upwards with t
      have hr' : ‖R (3 + t * Complex.I)‖ ≤ M * 36 * (1 + t^2)⁻¹ := by
        have ht : ‖R ((1 : ℕ) + (2 : ℂ) - ((-t : ℝ) : ℂ) * Complex.I)‖ ≤
            M * (36 * ((1 : ℕ) : ℝ)^2)^1 * (1 + (-t)^2)⁻¹ := moment 1 le_rfl (-t)
        simpa [show (1 : ℂ) + 2 = 3 by norm_num] using ht
      dsimp only [G]
      rw [Complex.ofReal_ofNat, norm_mul, matchR, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, show (3 : ℂ).re = 3 by norm_num,
        sub_zero, add_zero]
      refine (mul_le_mul_of_nonneg_right hr' (Real.exp_pos _).le).trans_eq ?_
      ring
    have hor := horizontal F (-(n : ℝ)) 3 x (by linarith [Nat.cast_nonneg (α := ℝ) n])
      hx (lt_min_iff.mp hd).2.le w
    have ht := (hor (fun T => -T) hw (fun T u hu => (decay T u hu).1)).sub
      (hor (fun T => T) hw (fun T u hu => (decay T u hu).2))
    rw [sub_zero] at ht
    have rep : θ x = ∫ t : ℝ, G ((-(n : ℝ) : ℝ) + t * Complex.I) := by
      rw [← move_line G (-(n : ℝ)) 3 dG hl hr ht]
      refine (series_inverse f hf ha x hx).trans ?_
      apply integral_congr_ae
      filter_upwards with t
      simp only [G, Complex.ofReal_ofNat, matchR]
      rfl
    rw [rep]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
      hi (Eventually.of_forall lower)).trans ?_
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
    refine le_trans (le_of_eq (show M * (B * 36 * (n:ℝ)^2 * x)^n * Real.pi =
      M * Real.pi * (B * 36 * (n:ℝ)^2 * x)^n by ring)) ?_
    exact (mul_le_mul_of_nonneg_left best (by positivity : 0 ≤ M * Real.pi)).trans_eq
      (mul_assoc _ _ _).symm
  refine ⟨c, 2 * C, min δ 1, hc, by positivity, by positivity, fun x hx hd => ?_⟩
  have hs : Real.sqrt (x/4) ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
  have hle : -c / Real.sqrt (x/4) ≤ -c / Real.sqrt x := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hc.le (by positivity) hs
  change ‖θ x - θ (x/4)‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  have hsub := (flat (x/4) (by positivity) (by linarith)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hC.le)
  linarith [flat x hx hd]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R1


import OMAStatements.S_mo_203935
import Mathlib
-- Credit: @pankajarm

/-
mo-203935: all five parts hold.
Route: the contour moments come from Fourier inversion; J w = sum (-w)^k/(k!(k+1)!) is the entire
Bessel function J_1(2 sqrt w)/sqrt w.  Writing phi R S as a four-dimensional Gaussian integral (with a
free imaginary shift) and applying Fubini gives
  exp(2 theta R) pi^2 * normalized = integral over R^4 of exp(2 i R u_0) J((T/N)^2 Q_theta(u))^N.
Part three uses the shift theta = 2 R N / T^2 and J(-b^2) < exp(b^2/2); parts four and five use
dominated convergence with J(q)^2 <= 1/(1+q/2).
-/

open MeasureTheory Filter Set
open scoped Topology FourierTransform

namespace X203935
open OMA.S_mo_203935

lemma lap_int (n : ℕ) (r : ℂ) (hr : 0 < r.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ n * Complex.exp (-(r * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := n) (p := 1) (b := r.re)
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith) one_pos hr
  refine Integrable.mono' h (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht : 0 < t := ht
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, Real.norm_of_nonneg ht.le]
  simp

lemma lap_zero (r : ℂ) (hr : 0 < r.re) :
    ∫ t : ℝ in Ioi 0, Complex.exp (-(r * t)) = r⁻¹ := by
  have h := integral_exp_mul_complex_Ioi (a := -r) (by simpa using hr) 0
  simp only [neg_mul] at h
  rw [h]
  simp

lemma lap_tendsto (n : ℕ) (r : ℂ) (hr : 0 < r.re) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ n * Complex.exp (-(r * t))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have h2 : Tendsto (fun t : ℝ => (r.re⁻¹) ^ n * ((r.re * t) ^ n * Real.exp (-(r.re * t)))) atTop
      (𝓝 ((r.re⁻¹) ^ n * 0)) :=
    (h.comp (tendsto_id.const_mul_atTop hr)).const_mul _
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, Real.norm_of_nonneg ht.le]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  have : r.re ≠ 0 := hr.ne'
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ this]

lemma lap (n : ℕ) (r : ℂ) (hr : 0 < r.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ n * Complex.exp (-(r * t)) = n.factorial / r ^ (n + 1) := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  induction n with
  | zero => simpa using lap_zero r hr
  | succ n ih =>
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) ^ (n + 1) * Complex.exp (-(r * t)))
        ((n + 1 : ℂ) * ((t : ℂ) ^ n * Complex.exp (-(r * t)))
          - r * ((t : ℂ) ^ (n + 1) * Complex.exp (-(r * t)))) t := by
      intro t
      have h1 : HasDerivAt (fun z : ℂ => z ^ (n + 1) * Complex.exp (-(r * z)))
        ((n + 1 : ℂ) * ((t : ℂ) ^ n * Complex.exp (-(r * t)))
          - r * ((t : ℂ) ^ (n + 1) * Complex.exp (-(r * t)))) (t : ℂ) := by
        have := (hasDerivAt_pow (n + 1) (t : ℂ)).mul
          (((hasDerivAt_id (t : ℂ)).const_mul r).neg.cexp)
        convert! this using 1
        simp
        ring
      exact h1.comp_ofReal
    have hi := ((lap_int n r hr).const_mul (n + 1 : ℂ)).sub ((lap_int (n + 1) r hr).const_mul r)
    have := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
      (hd 0).continuousAt.continuousWithinAt (fun t _ => hd t) hi (lap_tendsto (n + 1) r hr)
    rw [integral_sub ((lap_int n r hr).const_mul _) ((lap_int (n + 1) r hr).const_mul r),
      integral_const_mul, integral_const_mul, ih] at this
    simp only [Complex.ofReal_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_mul, sub_zero] at this
    have h3 : r * ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (n + 1) * Complex.exp (-(r * t))
      = (n + 1 : ℂ) * (n.factorial / r ^ (n + 1)) := (sub_eq_zero.1 this).symm
    rw [Nat.factorial_succ]
    push_cast
    rw [← mul_right_inj' hr0, h3]
    field_simp
    ring

lemma point_ne {c : ℝ} (hc : 0 < c) (x : ℝ) : point c x ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [point] at this
  exact hc.ne' this

lemma continuous_point (c : ℝ) : Continuous (point c) := by
  unfold point; fun_prop

lemma normSq_point (c x : ℝ) : ‖point c x‖ ^ 2 = x ^ 2 + c ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [point]
  ring

/-- the comparison integrand -/
lemma int_inv_sq {c : ℝ} (hc : 0 < c) : Integrable (fun x : ℝ => (x ^ 2 + c ^ 2)⁻¹) := by
  have h := (integrable_inv_one_add_sq).const_mul ((min 1 (c ^ 2))⁻¹)
  refine h.mono' ?_ (Eventually.of_forall fun x => ?_)
  · have : ∀ x : ℝ, x ^ 2 + c ^ 2 ≠ 0 := fun x => by positivity
    exact (Continuous.inv₀ (by fun_prop) this).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), ← mul_inv]
    have hm : 0 < min 1 (c ^ 2) := by positivity
    gcongr
    have h1 : min 1 (c ^ 2) ≤ 1 := min_le_left _ _
    have h2 : min 1 (c ^ 2) ≤ c ^ 2 := min_le_right _ _
    nlinarith [sq_nonneg x]

noncomputable def g (c : ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  (Ioi (0 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (m + 1) * Complex.exp (-((c : ℂ) * t))) t

lemma g_cont (c : ℝ) (m : ℕ) : Continuous (g c m) := by
  unfold g
  refine Continuous.indicator ?_ (by fun_prop)
  intro a ha
  rw [frontier_Ioi] at ha
  simp only [mem_singleton_iff] at ha
  simp [ha]

lemma g_int {c : ℝ} (hc : 0 < c) (m : ℕ) : Integrable (g c m) := by
  unfold g
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact lap_int (m + 1) c (by simpa using hc)

lemma g_fourier {c : ℝ} (hc : 0 < c) (m : ℕ) (w : ℝ) :
    𝓕 (g c m) w = (m + 1).factorial / ((c : ℂ) + 2 * Real.pi * w * Complex.I) ^ (m + 2) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • g c m v =
      (Ioi (0 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (m + 1) *
        Complex.exp (-(((c : ℂ) + 2 * Real.pi * w * Complex.I) * t))) v := by
    intro v
    unfold g
    by_cases hv : v ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hv, smul_eq_mul]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp only [indicator_of_notMem hv, smul_zero]
  simp_rw [this]
  rw [integral_indicator measurableSet_Ioi, lap _ _ (by simpa using hc)]

lemma c_add_eq (c w : ℝ) : (c : ℂ) + 2 * Real.pi * w * Complex.I =
    Complex.I * point c (2 * Real.pi * w) := by
  simp only [point]
  push_cast
  linear_combination (c : ℂ) * Complex.I_sq

lemma pow_int {c : ℝ} (hc : 0 < c) (m : ℕ) : Integrable (fun x : ℝ => (point c x)⁻¹ ^ (m + 2)) := by
  refine ((int_inv_sq hc).const_mul ((c⁻¹) ^ m)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((continuous_point c).inv₀ (point_ne hc)).pow _ |>.aestronglyMeasurable
  · rw [norm_pow, norm_inv, pow_add, inv_pow _ 2, normSq_point]
    gcongr
    have := Complex.abs_im_le_norm (point c x)
    have h2 : (point c x).im = -c := by simp [point]
    rwa [h2, abs_neg, abs_of_pos hc] at this

lemma kint {c ε : ℝ} (hc : 0 < c) (m : ℕ) : Integrable (fun x : ℝ =>
    (point c x)⁻¹ ^ (m + 2) * Complex.exp (Complex.I * ε * point c x)) := by
  refine ((pow_int hc m).norm.mul_const (Real.exp (ε * c))).mono' ?_
    (Eventually.of_forall fun x => ?_)
  · exact ((((continuous_point c).inv₀ (point_ne hc)).pow _).mul
      (by have := continuous_point c; fun_prop)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp]
    apply le_of_eq
    congr 2
    simp [point]

/-- The basic moments of the weight. -/
lemma kval {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (m : ℕ) :
    ∫ x : ℝ, (point c x)⁻¹ ^ (m + 2) * Complex.exp (Complex.I * ε * point c x)
      = 2 * Real.pi * Complex.I * (Complex.I * ε) ^ (m + 1) / (m + 1).factorial := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hF : 𝓕 (g c m) = fun w => ((m + 1).factorial / Complex.I ^ (m + 2) : ℂ) *
      (point c (2 * Real.pi * w))⁻¹ ^ (m + 2) := by
    funext w
    rw [g_fourier hc, c_add_eq, mul_pow]
    rw [inv_pow]
    field_simp
  have hFi : Integrable (𝓕 (g c m)) := by
    rw [hF]
    exact ((pow_int hc m).comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)).const_mul _
  have hinv := congrFun ((g_cont c m).fourierInv_fourier_eq (g_int hc m) hFi) ε
  rw [Real.fourierInv_eq', hF] at hinv
  have h1 : ∀ v : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ v ε) * Complex.I) •
      (((m + 1).factorial / Complex.I ^ (m + 2) : ℂ) *
      (point c (2 * Real.pi * v))⁻¹ ^ (m + 2)) =
      (fun x : ℝ => ((m + 1).factorial / Complex.I ^ (m + 2) * Complex.exp (-(ε * c)) : ℂ) *
        ((point c x)⁻¹ ^ (m + 2) * Complex.exp (Complex.I * ε * point c x))) (2 * Real.pi * v) := by
    intro v
    simp only [smul_eq_mul]
    have : Complex.exp (↑(2 * Real.pi * inner ℝ v ε) * Complex.I) = Complex.exp (-(ε * c)) *
        Complex.exp (Complex.I * ε * point c (2 * Real.pi * v)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [point, RCLike.inner_apply, conj_trivial]
      push_cast
      linear_combination (ε * c : ℂ) * Complex.I_sq
    rw [this]
    ring
  simp_rw [h1] at hinv
  rw [Measure.integral_comp_mul_left (fun x : ℝ => ((m + 1).factorial / Complex.I ^ (m + 2) *
    Complex.exp (-(ε * c)) : ℂ) * ((point c x)⁻¹ ^ (m + 2) *
    Complex.exp (Complex.I * ε * point c x))), integral_const_mul] at hinv
  have hg : g c m ε = (ε : ℂ) ^ (m + 1) * Complex.exp (-(ε * c)) := by
    unfold g
    rw [indicator_of_mem (by exact hε)]
    congr 3
    ring
  rw [hg, abs_of_pos (by positivity)] at hinv
  have hE := Complex.exp_ne_zero (-(ε * c) : ℂ)
  have hf : ((m + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
  have hI : Complex.I ^ (m + 2) = Complex.I ^ (m + 1) * Complex.I := pow_succ _ _
  have hI0 : Complex.I ^ (m + 1) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  rw [hI] at hinv
  rw [Complex.real_smul] at hinv
  push_cast at hinv
  have hc2 : Complex.exp (-(ε * c) : ℂ) * (∫ x : ℝ, (point c x)⁻¹ ^ (m + 2) *
      Complex.exp (Complex.I * ε * point c x)) = Complex.exp (-(ε * c) : ℂ) *
      (2 * Real.pi * Complex.I * (Complex.I * ε) ^ (m + 1) / (m + 1).factorial) := by
    rw [mul_pow, mul_div_assoc', eq_div_iff hf]
    have hI1 := Complex.I_ne_zero
    field_simp at hinv
    simp only [one_div] at hinv
    linear_combination Complex.exp (-(ε * c) : ℂ) * hinv
  exact mul_left_cancel₀ hE hc2

/-- the entire function `J₁(2√w)/√w` -/
noncomputable def J (w : ℂ) : ℂ :=
  ∑' k : ℕ, (-w) ^ k / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))

lemma J_term_le (w : ℂ) (k : ℕ) :
    ‖(-w) ^ k / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))‖ ≤ ‖w‖ ^ k / k.factorial := by
  rw [norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have h1 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h2 : (1 : ℝ) ≤ (k + 1).factorial := by exact_mod_cast (k + 1).factorial_pos
  gcongr
  nlinarith

lemma J_summable (w : ℂ) :
    Summable (fun k : ℕ => (-w) ^ k / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖w‖) (J_term_le w)

lemma J_continuous : Continuous J := by
  rw [continuous_iff_continuousAt]
  intro w
  have : ContinuousOn J (Metric.ball 0 (‖w‖ + 1)) := by
    unfold J
    refine continuousOn_tsum (u := fun k : ℕ => (‖w‖ + 1) ^ k / k.factorial) (fun k => by fun_prop)
      (Real.summable_pow_div_factorial _) ?_
    intro k z hz
    refine (J_term_le z k).trans ?_
    have : ‖z‖ ≤ ‖w‖ + 1 := by simpa using (mem_ball_zero_iff.1 hz).le
    gcongr
  exact this.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

lemma cos_mom (k : ℕ) : ∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ (2 * k) =
    Real.pi * (2 * k).factorial / (4 ^ k * (k.factorial : ℝ) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, integral_cos_pow, ih]
    simp only [Real.sin_pi, Real.sin_zero, mul_zero, sub_zero, zero_div, zero_add]
    rw [Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), Nat.factorial_succ k]
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    push_cast
    have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

lemma sincos_mom (k : ℕ) : ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 2 * Real.cos x ^ (2 * k) =
    Real.pi / 2 * (2 * k).factorial / (4 ^ k * (k.factorial : ℝ) * (k + 1).factorial) := by
  have h : ∀ x : ℝ, Real.sin x ^ 2 * Real.cos x ^ (2 * k) =
      Real.cos x ^ (2 * k) - Real.cos x ^ (2 * (k + 1)) := by
    intro x
    rw [Real.sin_sq]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), cos_mom, cos_mom,
    show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1),
    Nat.factorial_succ (2 * k), Nat.factorial_succ k]
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  push_cast
  have h3 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- integral representation -/
lemma J_rep (ζ : ℂ) : J (ζ ^ 2) = (2 / Real.pi : ℂ) *
    ∫ x in (0 : ℝ)..Real.pi, (Real.sin x : ℂ) ^ 2 * Complex.cos (2 * ζ * Real.cos x) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : HasSum (fun k : ℕ => ∫ x in (0 : ℝ)..Real.pi, (Real.sin x : ℂ) ^ 2 *
      ((-1) ^ k * (2 * ζ * Real.cos x) ^ (2 * k) / (2 * k).factorial))
      (∫ x in (0 : ℝ)..Real.pi, (Real.sin x : ℂ) ^ 2 * Complex.cos (2 * ζ * Real.cos x)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => (‖2 * ζ‖) ^ (2 * k) / (2 * k).factorial) ?_ ?_ ?_ ?_ ?_
    · intro k
      apply Continuous.aestronglyMeasurable
      fun_prop
    · intro k
      refine Eventually.of_forall fun x _ => ?_
      rw [norm_mul, norm_pow, norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, Complex.norm_natCast, norm_mul (2 * ζ), Complex.norm_real, Complex.norm_real]
      have h1 : ‖Real.sin x‖ ^ 2 ≤ 1 := by
        rw [Real.norm_eq_abs, sq_abs]; exact Real.sin_sq_le_one x
      have h2 : ‖Real.cos x‖ ≤ 1 := Real.abs_cos_le_one x
      calc ‖Real.sin x‖ ^ 2 * ((‖2 * ζ‖ * ‖Real.cos x‖) ^ (2 * k) / (2 * k).factorial)
          ≤ 1 * ((‖2 * ζ‖ * 1) ^ (2 * k) / (2 * k).factorial) := by gcongr
        _ = _ := by simp
    · refine Eventually.of_forall fun x _ => ?_
      have := (Real.summable_pow_div_factorial ‖2 * ζ‖).comp_injective
        (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0))
      exact this
    · simp
    · refine Eventually.of_forall fun x _ => ?_
      exact (Complex.hasSum_cos (2 * ζ * Real.cos x)).mul_left _
  rw [← key.tsum_eq, ← tsum_mul_left]
  unfold J
  congr 1
  funext k
  have : ∀ x : ℝ, (Real.sin x : ℂ) ^ 2 * ((-1) ^ k * (2 * ζ * Real.cos x) ^ (2 * k) /
      (2 * k).factorial) = ((-1) ^ k * (2 * ζ) ^ (2 * k) / (2 * k).factorial) *
      ((Real.sin x ^ 2 * Real.cos x ^ (2 * k) : ℝ) : ℂ) := by
    intro x; push_cast; ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, sincos_mom]
  have h1 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : ((k + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (k + 1).factorial_ne_zero
  have h3 : ((2 * k).factorial : ℂ) ≠ 0 := by exact_mod_cast (2 * k).factorial_ne_zero
  push_cast
  rw [neg_pow, mul_pow, pow_mul 2 2 k, pow_mul ζ 2 k]
  norm_num
  field_simp

lemma norm_cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat, Real.cosh_eq]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  simp [add_comm]

lemma norm_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.cosh z.im := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Real.cosh_eq]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  simp

/-- by parts -/
lemma J_rep2 (ζ : ℂ) (hζ : ζ ≠ 0) :
    ∫ x in (0 : ℝ)..Real.pi, (Real.sin x : ℂ) ^ 2 * Complex.cos (2 * ζ * Real.cos x) =
    (2 * ζ)⁻¹ * ∫ x in (0 : ℝ)..Real.pi, (Real.cos x : ℂ) * Complex.sin (2 * ζ * Real.cos x) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (Real.sin x : ℂ) * Complex.sin (2 * ζ * Real.cos x))
      ((Real.cos x : ℂ) * Complex.sin (2 * ζ * Real.cos x) - 2 * ζ *
        ((Real.sin x : ℂ) ^ 2 * Complex.cos (2 * ζ * Real.cos x))) x := by
    intro x
    have h1 := (Real.hasDerivAt_sin x).ofReal_comp
    have h2 := (Complex.hasDerivAt_sin (2 * ζ * Real.cos x)).comp x
      ((Real.hasDerivAt_cos x).ofReal_comp.const_mul (2 * ζ))
    convert! h1.mul h2 using 1
    simp only [Function.comp_apply]
    push_cast
    ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
    (fun x _ => hd x) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul] at this
  simp only [Real.sin_pi, Real.sin_zero, Complex.ofReal_zero, zero_mul, sub_zero] at this
  rw [sub_eq_zero.1 this, inv_mul_cancel_left₀ (by simpa using hζ)]

lemma J_decay (ζ : ℂ) (hζ : ζ ≠ 0) : ‖J (ζ ^ 2)‖ ≤ Real.cosh (2 * ζ.im) / ‖ζ‖ := by
  rw [J_rep, J_rep2 ζ hζ]
  have h : ‖∫ x in (0 : ℝ)..Real.pi, (Real.cos x : ℂ) * Complex.sin (2 * ζ * Real.cos x)‖ ≤
      Real.cosh (2 * ζ.im) * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
    rw [norm_mul, Complex.norm_real]
    have h2 : ‖Real.cos x‖ ≤ 1 := Real.abs_cos_le_one x
    have h3 : ‖Complex.sin (2 * ζ * Real.cos x)‖ ≤ Real.cosh (2 * ζ.im) := by
      refine (norm_sin_le _).trans ?_
      rw [Real.cosh_le_cosh]
      have : (2 * ζ * Real.cos x).im = 2 * ζ.im * Real.cos x := by
        rw [Complex.im_mul_ofReal]; simp
      rw [this, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h2
    calc _ ≤ 1 * Real.cosh (2 * ζ.im) := by gcongr
      _ = _ := one_mul _
  have hz : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  rw [norm_mul, norm_mul, norm_inv, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  rw [sub_zero, abs_of_pos Real.pi_pos] at h
  calc 2 / Real.pi * ((2 * ‖ζ‖)⁻¹ * _) ≤ 2 / Real.pi * ((2 * ‖ζ‖)⁻¹ *
      (Real.cosh (2 * ζ.im) * Real.pi)) := by gcongr
    _ = _ := by
      have := Real.pi_pos.ne'
      field_simp

/-- the real function `M b = J(-b²)` as a real series -/
noncomputable def M (b : ℝ) : ℝ := ∑' k : ℕ, (b ^ 2) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial))

lemma M_summable (b : ℝ) :
    Summable (fun k : ℕ => (b ^ 2) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial))) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (Real.summable_pow_div_factorial (b ^ 2))
  have h1 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h2 : (1 : ℝ) ≤ (k + 1).factorial := by exact_mod_cast (k + 1).factorial_pos
  gcongr
  nlinarith

lemma M_eq (b : ℝ) : ((M b : ℝ) : ℂ) = J (((b : ℂ) * Complex.I) ^ 2) := by
  unfold M J
  rw [Complex.ofReal_tsum]
  congr 1
  funext k
  push_cast
  rw [mul_pow, Complex.I_sq]
  ring

lemma M_mono {a b : ℝ} (h : |a| ≤ |b|) : M a ≤ M b := by
  unfold M
  refine Summable.tsum_le_tsum (fun k => ?_) (M_summable a) (M_summable b)
  have := sq_le_sq.2 h
  gcongr

lemma M_pos (b : ℝ) : 0 < M b := by
  unfold M
  refine (M_summable b).tsum_pos (fun k => by positivity) 0 (by simp)

lemma M_rep (b : ℝ) : M b = 2 / Real.pi *
    ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 2 * Real.cosh (2 * b * Real.cos x) := by
  rw [← Complex.ofReal_inj, M_eq, J_rep, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  push_cast
  congr 2
  funext x
  rw [← Complex.cos_mul_I]
  congr 2
  ring

lemma J_le_M (ζ : ℂ) : ‖J (ζ ^ 2)‖ ≤ M ζ.im := by
  rw [J_rep, M_rep, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have := Real.pi_pos
  gcongr
  refine intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le ?_
    (by apply Continuous.intervalIntegrable; fun_prop)
  refine Eventually.of_forall fun x _ => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  gcongr
  refine (norm_cos_le _).trans_eq ?_
  congr 1
  rw [Complex.im_mul_ofReal]; simp

lemma fact_ge (k : ℕ) : (2 : ℝ) ^ k ≤ (k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]

lemma M_lt {b : ℝ} (hb : b ≠ 0) : M b < Real.exp (b ^ 2 / 2) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  unfold M
  refine Summable.tsum_lt_tsum (i := 2) (fun k => ?_) ?_ (M_summable b)
    (Real.summable_pow_div_factorial _)
  · have h1 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    rw [div_pow, div_div, mul_comm (2 ^ k : ℝ)]
    have := fact_ge k
    gcongr
  · have : 0 < b ^ 2 := by positivity
    simp [Nat.factorial]
    have h4 : 0 < (b ^ 2) ^ 2 := by positivity
    rw [div_pow]
    linarith

/-- the real restriction of `J` -/
noncomputable def Jr (q : ℝ) : ℝ :=
  ∑' k : ℕ, (-q) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

lemma Jr_eq (q : ℝ) : ((Jr q : ℝ) : ℂ) = J q := by
  unfold Jr J
  rw [Complex.ofReal_tsum]
  congr 1
  funext k
  push_cast
  rfl

lemma Jr_term_le (q : ℝ) (k : ℕ) :
    ‖(-q) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))‖ ≤ |q| ^ k / k.factorial := by
  have := J_term_le q k
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  rw [← Complex.norm_real]
  push_cast
  convert! this using 2

lemma Jr_summable (q : ℝ) :
    Summable (fun k : ℕ => (-q) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |q|) (Jr_term_le q)

lemma Jr_continuous : Continuous Jr := by
  have h : Jr = fun q : ℝ => (J q).re := by
    funext q; rw [← Jr_eq, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp (J_continuous.comp Complex.continuous_ofReal)

lemma Jr_taylor (q : ℝ) : |Jr q - (1 - q / 2 + q ^ 2 / 12)| ≤ |q| ^ 3 * Real.exp |q| := by
  have h := (Jr_summable q).sum_add_tsum_nat_add 3
  have h2 : Jr q - (1 - q / 2 + q ^ 2 / 12) = ∑' k : ℕ, (-q) ^ (k + 3) /
      (((k + 3).factorial : ℝ) * ((k + 3 + 1).factorial : ℝ)) := by
    unfold Jr
    rw [← h]
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [h2, ← Real.norm_eq_abs, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
  refine tsum_of_norm_bounded ((Real.summable_pow_div_factorial |q|).mul_left _).hasSum ?_
  intro k
  refine (Jr_term_le q (k + 3)).trans ?_
  rw [pow_add, mul_comm (|q| ^ k), mul_div_assoc]
  have h1 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h3 : (k.factorial : ℝ) ≤ (k + 3).factorial := by
    exact_mod_cast Nat.factorial_le (by omega)
  gcongr

lemma Jr_alt {q : ℝ} (h0 : 0 ≤ q) (h2 : q ≤ 2) :
    1 - q / 2 ≤ Jr q ∧ Jr q ≤ 1 - q / 2 + q ^ 2 / 12 := by
  have hs : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (-1) ^ i *
      (q ^ i / ((i.factorial : ℝ) * ((i + 1).factorial : ℝ)))) atTop (𝓝 (Jr q)) := by
    have := (Jr_summable q).hasSum.tendsto_sum_nat
    refine this.congr fun n => Finset.sum_congr rfl fun i _ => ?_
    rw [neg_pow]; ring
  have ha : Antitone (fun i : ℕ => q ^ i / ((i.factorial : ℝ) * ((i + 1).factorial : ℝ))) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have h1 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, div_le_div_iff₀ (by positivity)
      (by positivity)]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : q ≤ (n + 1) * (n + 1 + 1) := by nlinarith
    calc q ^ (n + 1) * (n.factorial * ((n + 1) * n.factorial)) =
        q * (q ^ n * (n.factorial * ((n + 1) * n.factorial))) := by ring
      _ ≤ ((n + 1) * (n + 1 + 1)) * (q ^ n * (n.factorial * ((n + 1) * n.factorial))) := by gcongr
      _ = _ := by ring
  have h3 := ha.alternating_series_le_tendsto hs 1
  have h4 := ha.tendsto_le_alternating_series hs 1
  simp [Finset.sum_range_succ, Nat.factorial] at h3 h4
  constructor <;> linarith

lemma exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hx
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  have h1 : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  calc (1 : ℝ) ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by nlinarith [sq_nonneg (x ^ 2)]
    _ ≤ _ := by gcongr

lemma Jr_sq_le {q : ℝ} (h0 : 0 ≤ q) : (Jr q) ^ 2 ≤ (1 + q / 2)⁻¹ := by
  have hp : 0 < 1 + q / 2 := by linarith
  rw [← one_div, le_div_iff₀ hp]
  rcases le_total q 2 with h2 | h2
  · obtain ⟨h3, h4⟩ := Jr_alt h0 h2
    have h5 : 0 ≤ Jr q := by linarith
    have h6 : Jr q ≤ 1 - q / 3 := by nlinarith
    calc Jr q ^ 2 * (1 + q / 2) ≤ (1 - q / 3) ^ 2 * (1 + q / 2) := by gcongr
      _ ≤ 1 := by nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h2)]
  · have hs : 0 < √q := Real.sqrt_pos.2 (by linarith)
    have h := J_decay ((√q : ℝ) : ℂ) (by exact_mod_cast hs.ne')
    rw [← Complex.ofReal_pow, Real.sq_sqrt h0, ← Jr_eq, Complex.norm_real, Complex.norm_real,
      Complex.ofReal_im, mul_zero, Real.cosh_zero, Real.norm_eq_abs, Real.norm_of_nonneg hs.le] at h
    have h3 : Jr q ^ 2 ≤ 1 / q := by
      rw [← sq_abs]
      calc |Jr q| ^ 2 ≤ (1 / √q) ^ 2 := by gcongr
        _ = _ := by rw [div_pow, Real.sq_sqrt h0, one_pow]
    calc Jr q ^ 2 * (1 + q / 2) ≤ 1 / q * (1 + q / 2) := by gcongr
      _ ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ (by linarith)]
        linarith

lemma Jr_abs_le {q : ℝ} (h0 : 0 ≤ q) : |Jr q| ≤ 1 := by
  have h := Jr_sq_le h0
  have h1 : (1 + q / 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

lemma Jr_sub_exp {q : ℝ} (h0 : 0 ≤ q) : |Jr q - Real.exp (-(q / 2))| ≤ q ^ 2 := by
  rcases le_total q 2 with h2 | h2
  · obtain ⟨h3, h4⟩ := Jr_alt h0 h2
    have h5 := exp_neg_le_quad (x := q / 2) (by linarith)
    have h6 := Real.add_one_le_exp (-(q / 2))
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg q]
  · have h3 := abs_le.1 (Jr_abs_le h0)
    have h4 : Real.exp (-(q / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 := Real.exp_pos (-(q / 2))
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg q]

lemma exp_taylor (q : ℝ) : |Real.exp (-(q / 2)) - (1 - q / 2 + q ^ 2 / 8)| ≤
    |q| ^ 3 * Real.exp |q| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-(q / 2) : ℝ) : ℂ) 3
  have h1 : Complex.exp ((-(q / 2) : ℝ) : ℂ) - ∑ m ∈ Finset.range 3,
      ((-(q / 2) : ℝ) : ℂ) ^ m / m.factorial =
      ((Real.exp (-(q / 2)) - (1 - q / 2 + q ^ 2 / 8) : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  refine h.trans ?_
  have : |(-(q / 2))| ≤ |q| := by
    rw [abs_neg, abs_div, abs_two]
    linarith [abs_nonneg q]
  gcongr

lemma lim_quad (v : ℝ) : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 *
    (Jr (v / N) - Real.exp (-(v / N / 2)))) atTop (𝓝 (-(v ^ 2 / 24))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun N : ℕ => (2 * (|v| ^ 3 * Real.exp |v|)) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hz
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set q := v / N with hq
  have h1 := Jr_taylor q
  have h2 := exp_taylor q
  have hv : (N : ℝ) * q = v := by rw [hq]; field_simp
  have e : (N : ℝ) ^ 2 * (Jr q - Real.exp (-(q / 2))) - -(v ^ 2 / 24) =
    (N : ℝ) ^ 2 * ((Jr q - (1 - q / 2 + q ^ 2 / 12)) -
      (Real.exp (-(q / 2)) - (1 - q / 2 + q ^ 2 / 8))) := by
    rw [← hv]; ring
  have hqv : |q| ≤ |v| := by
    rw [hq, abs_div, abs_of_pos hN0]
    exact div_le_self (abs_nonneg v) hN1
  have hqq : |q| = |v| / N := by rw [hq, abs_div, abs_of_pos hN0]
  rw [e, norm_mul, norm_pow, Real.norm_of_nonneg hN0.le, Real.norm_eq_abs]
  calc (N : ℝ) ^ 2 * _ ≤ (N : ℝ) ^ 2 * (|q| ^ 3 * Real.exp |q| + |q| ^ 3 * Real.exp |q|) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    _ ≤ (N : ℝ) ^ 2 * (|q| ^ 3 * Real.exp |v| + |q| ^ 3 * Real.exp |v|) := by gcongr
    _ = _ := by rw [hqq]; field_simp; ring

lemma exp_pow (v : ℝ) {N : ℕ} (hN : 0 < N) :
    Real.exp (-(v / N / 2)) ^ N = Real.exp (-(v / 2)) := by
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp

lemma lim_corr (v : ℝ) : Tendsto (fun N : ℕ => (N : ℝ) *
    (Jr (v / N) ^ N - Real.exp (-(v / 2)))) atTop
    (𝓝 (-(v ^ 2 / 24) * Real.exp (-(v / 2)))) := by
  -- δ = A/B - 1
  set δ : ℕ → ℝ := fun N => (Jr (v / N) - Real.exp (-(v / N / 2))) * Real.exp (v / N / 2) with hδ
  have hvN : Tendsto (fun N : ℕ => v / N / 2) atTop (𝓝 (0 / 2)) :=
    (tendsto_const_div_atTop_nhds_zero_nat v).div_const 2
  have hE : Tendsto (fun N : ℕ => Real.exp (v / N / 2)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp hvN
    simpa [Function.comp_def] using this
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) * (N * δ N)) atTop (𝓝 (-(v ^ 2 / 24))) := by
    have := (lim_quad v).mul hE
    rw [mul_one] at this
    refine this.congr fun N => ?_
    simp only [hδ]; ring
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) * δ N) atTop (𝓝 0) := by
    have := hinv.mul h1
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    rw [inv_mul_cancel_left₀ hN0]
  have h3 : Tendsto (fun N : ℕ => (N : ℝ) * (N * δ N) + (N : ℝ) * (N * δ N) * (N * δ N)) atTop
      (𝓝 (-(v ^ 2 / 24))) := by
    have := h1.add (h1.mul h2)
    simpa using this
  have h4 : Tendsto (fun N : ℕ => (N : ℝ) * ((1 + δ N) ^ N - 1)) atTop (𝓝 (-(v ^ 2 / 24))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h3 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, h2.eventually (gt_mem_nhds zero_lt_one),
        h2.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with N hN h5 h6
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h7 : -2 ≤ δ N := by
        by_contra hc
        push Not at hc
        nlinarith
      have := one_add_mul_le_pow h7 N
      gcongr
      linarith
    · filter_upwards [eventually_ge_atTop 1, h2.eventually (gt_mem_nhds zero_lt_one),
        h2.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with N hN h5 h6
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h7 : -1 ≤ δ N := by
        by_contra hc
        push Not at hc
        nlinarith
      have h8 := Real.abs_exp_sub_one_sub_id_le (x := N * δ N) (abs_le.2 ⟨h6.le, h5.le⟩)
      have h9 : (1 + δ N) ^ N ≤ Real.exp (N * δ N) := by
        rw [Real.exp_nat_mul]
        have := Real.add_one_le_exp (δ N)
        gcongr
        · linarith
        · linarith
      have h10 := (abs_le.1 h8).2
      have : (1 + δ N) ^ N - 1 ≤ N * δ N + (N * δ N) ^ 2 := by linarith
      calc (N : ℝ) * ((1 + δ N) ^ N - 1) ≤ N * (N * δ N + (N * δ N) ^ 2) := by gcongr
        _ = _ := by ring
  have h5 := h4.mul_const (Real.exp (-(v / 2)))
  refine h5.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h6 : (1 + δ N) = Jr (v / N) * Real.exp (v / N / 2) := by
    simp only [hδ]
    rw [sub_mul, ← Real.exp_add]
    simp
  have h7 : (1 + δ N) ^ N * Real.exp (-(v / 2)) = Jr (v / N) ^ N := by
    rw [h6, ← exp_pow v hN, ← mul_pow, mul_assoc, ← Real.exp_add]
    simp
  rw [mul_assoc, sub_mul, h7, one_mul]

lemma lim_pow (v : ℝ) : Tendsto (fun N : ℕ => Jr (v / N) ^ N) atTop
    (𝓝 (Real.exp (-(v / 2)))) := by
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h := (hinv.mul (lim_corr v)).add_const (Real.exp (-(v / 2)))
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [inv_mul_cancel_left₀ hN0]
  ring

abbrev V := EuclideanSpace ℝ (Fin 4)

noncomputable def Q (θ : ℝ) (u : V) : ℂ := (‖u‖ : ℂ) ^ 2 + 2 * θ * u 0 * Complex.I - θ ^ 2

lemma Q_cont (θ : ℝ) : Continuous (Q θ) := by unfold Q; fun_prop

lemma phi_rep (R θ : ℝ) (S : ℂ) (hS : 0 < S.re) :
    ∫ u : V, Complex.exp (2 * R * u 0 * Complex.I) * Complex.exp (-(S * Q θ u)) =
      Complex.exp (2 * θ * R) * Real.pi ^ 2 * phi R S := by
  have hS0 : S ≠ 0 := by rintro rfl; simp at hS
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hS (2 * Complex.I * (R - θ * S))
    (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
  have e : ∀ u : V, Complex.exp (2 * R * u 0 * Complex.I) * Complex.exp (-(S * Q θ u)) =
      Complex.exp (S * θ ^ 2) * Complex.exp (-S * ‖u‖ ^ 2 + 2 * Complex.I * (R - θ * S) *
        inner ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) u) := by
    intro u
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp [Q, EuclideanSpace.inner_single_left]
    ring
  simp_rw [e]
  rw [integral_const_mul, h]
  have h2 : ((Module.finrank ℝ V : ℕ) : ℂ) / 2 = 2 := by simp; norm_num
  rw [h2, Complex.cpow_ofNat, phi, mul_left_comm, ← Complex.exp_add]
  have h3 : S * θ ^ 2 + (2 * Complex.I * (R - θ * S)) ^ 2 *
      ‖(EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : V)‖ ^ 2 / (4 * S) =
      2 * θ * R + -(R : ℂ) ^ 2 / S := by
    simp
    field_simp
    rw [Complex.I_sq]
    ring
  rw [h3, Complex.exp_add]
  field_simp

section
variable {N : ℕ} {ε c : ℝ}

lemma r_re (x : ℝ) : (-Complex.I * (point c x)⁻¹).re = c * (x ^ 2 + c ^ 2)⁻¹ := by
  rw [← normSq_point, ← Complex.normSq_eq_norm_sq]
  simp [point, div_eq_mul_inv]

lemma r_norm (x : ℝ) : ‖-Complex.I * (point c x)⁻¹‖ ^ 2 = (x ^ 2 + c ^ 2)⁻¹ := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_inv, inv_pow, normSq_point]

lemma timeSum_eq (x : Fin N → ℝ) : timeSum ε c x = ε * ∑ j, (-Complex.I * (point c (x j))⁻¹) := by
  rw [timeSum, ← Finset.mul_sum]; ring

lemma timeSum_re (x : Fin N → ℝ) :
    (timeSum ε c x).re = ε * ∑ j, c * (x j ^ 2 + c ^ 2)⁻¹ := by
  rw [timeSum_eq, Complex.re_ofReal_mul, Complex.re_sum]
  simp_rw [r_re]

lemma timeSum_re_ge (hε : 0 < ε) (hc : 0 < c) (x : Fin N → ℝ) (j : Fin N) :
    ε * c * (x j ^ 2 + c ^ 2)⁻¹ ≤ (timeSum ε c x).re := by
  rw [timeSum_re, mul_assoc]
  gcongr
  exact Finset.single_le_sum (f := fun j => c * (x j ^ 2 + c ^ 2)⁻¹) (fun i _ => by positivity)
    (Finset.mem_univ j)

lemma timeSum_pos (hN : 0 < N) (hε : 0 < ε) (hc : 0 < c) (x : Fin N → ℝ) :
    0 < (timeSum ε c x).re :=
  lt_of_lt_of_le (by positivity) (timeSum_re_ge hε hc x ⟨0, hN⟩)

lemma timeSum_disk (hε : 0 < ε) (hc : 0 < c) (x : Fin N → ℝ) :
    ‖timeSum ε c x‖ ^ 2 ≤ ε * N / c * (timeSum ε c x).re := by
  rw [timeSum_re, timeSum_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have h1 : ‖∑ j, (-Complex.I * (point c (x j))⁻¹)‖ ^ 2 ≤ N * ∑ j, (x j ^ 2 + c ^ 2)⁻¹ := by
    calc _ ≤ (∑ j, ‖(-Complex.I * (point c (x j))⁻¹)‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (Finset.univ : Finset (Fin N)).card * ∑ j, ‖(-Complex.I * (point c (x j))⁻¹)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = _ := by simp_rw [r_norm]; simp
  have e : ∑ j, c * (x j ^ 2 + c ^ 2)⁻¹ = c * ∑ j, (x j ^ 2 + c ^ 2)⁻¹ := (Finset.mul_sum ..).symm
  rw [e]
  calc _ ≤ ε ^ 2 * (N * ∑ j, (x j ^ 2 + c ^ 2)⁻¹) := by gcongr
    _ = _ := by field_simp

lemma timeSum_cont (hc : 0 < c) : Continuous (fun x : Fin N → ℝ => timeSum ε c x) := by
  unfold timeSum
  have : ∀ j : Fin N, Continuous (fun x : Fin N → ℝ => (point c (x j))⁻¹) := fun j =>
    ((continuous_point c).comp (continuous_apply j)).inv₀ (fun x => point_ne hc _)
  fun_prop

lemma weight_cont (hc : 0 < c) : Continuous (weight ε c) := by
  unfold weight
  have h1 : Continuous (fun x : ℝ => (point c x)⁻¹) := (continuous_point c).inv₀ (point_ne hc)
  have := continuous_point c
  fun_prop

lemma weight_norm (x : ℝ) : ‖weight ε c x‖ = (x ^ 2 + c ^ 2)⁻¹ * Real.exp (ε * c) := by
  rw [weight, norm_mul, norm_pow, norm_inv, inv_pow, normSq_point, Complex.norm_exp]
  congr 2
  simp [point]

lemma h_int (hN : 5 ≤ N) (hε : 0 < ε) (hc : 0 < c) : Integrable (fun x : ℝ =>
    ‖weight ε c x‖ * ((x ^ 2 + c ^ 2) / (ε * c)) ^ (2 / N : ℝ)) := by
  have hN' : (5 : ℝ) ≤ N := by exact_mod_cast hN
  set s : ℝ := 1 - 2 / N with hs
  have hs1 : 3 / 5 ≤ s := by
    have : (2 : ℝ) / N ≤ 2 / 5 := by gcongr
    linarith
  set m := min 1 (c ^ 2) with hm
  have hm0 : 0 < m := by positivity
  have hi := (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * s)
    (by simp; linarith)).const_mul (Real.exp (ε * c) * (ε * c) ^ (-(2 / N : ℝ)) * m ^ (-s))
  refine hi.mono' ?_ (Eventually.of_forall fun x => ?_)
  · have h0 : ∀ x : ℝ, (x ^ 2 + c ^ 2) / (ε * c) ≠ 0 := fun x => by positivity
    refine Continuous.aestronglyMeasurable ?_
    refine (weight_cont hc).norm.mul ?_
    exact Continuous.rpow_const (by fun_prop) (fun x => Or.inl (h0 x))
  · rw [Real.norm_of_nonneg (by positivity), weight_norm]
    have ha : 0 < x ^ 2 + c ^ 2 := by positivity
    have h1 : (x ^ 2 + c ^ 2)⁻¹ * (x ^ 2 + c ^ 2) ^ (2 / N : ℝ) = (x ^ 2 + c ^ 2) ^ (-s) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ha]
      congr 1; rw [hs]; ring
    have h2 : (x ^ 2 + c ^ 2) ^ (-s) ≤ (m * (1 + ‖x‖ ^ 2)) ^ (-s) := by
      apply Real.rpow_le_rpow_of_nonpos (by positivity)
      · have h1 : m ≤ 1 := min_le_left _ _
        have h2 : m ≤ c ^ 2 := min_le_right _ _
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg x]
      · linarith
    rw [Real.div_rpow ha.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ ε * c)]
    rw [Real.mul_rpow hm0.le (by positivity)] at h2
    calc _ = Real.exp (ε * c) * ((ε * c) ^ (2 / N : ℝ))⁻¹ *
          ((x ^ 2 + c ^ 2)⁻¹ * (x ^ 2 + c ^ 2) ^ (2 / N : ℝ)) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ Real.exp (ε * c) * ((ε * c) ^ (2 / N : ℝ))⁻¹ *
          (m ^ (-s) * (1 + ‖x‖ ^ 2) ^ (-s)) := by rw [h1]; gcongr
      _ = _ := by
          rw [show -(2 * s) / 2 = -s by ring]; ring

lemma D_cont (hN : 0 < N) (hε : 0 < ε) (hc : 0 < c) : Continuous (fun x : Fin N → ℝ =>
    (∏ j, ‖weight ε c (x j)‖) * ((timeSum ε c x).re⁻¹) ^ 2) := by
  have h1 := weight_cont (ε := ε) hc
  have h2 : Continuous (fun x : Fin N → ℝ => ((timeSum ε c x).re)⁻¹) :=
    (Complex.continuous_re.comp (timeSum_cont hc)).inv₀ (fun x => (timeSum_pos hN hε hc x).ne')
  fun_prop

lemma D_int (hN : 5 ≤ N) (hε : 0 < ε) (hc : 0 < c) : Integrable (fun x : Fin N → ℝ =>
    (∏ j, ‖weight ε c (x j)‖) * ((timeSum ε c x).re⁻¹) ^ 2) := by
  have hi : Integrable (fun x : Fin N → ℝ => ∏ j, (‖weight ε c (x j)‖ *
      ((x j ^ 2 + c ^ 2) / (ε * c)) ^ (2 / N : ℝ))) :=
    Integrable.fintype_prod (f := fun _ (x : ℝ) => ‖weight ε c x‖ *
      ((x ^ 2 + c ^ 2) / (ε * c)) ^ (2 / N : ℝ)) (fun _ => h_int hN hε hc)
  refine hi.mono' (D_cont (by omega) hε hc).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hS := timeSum_pos (by omega : 0 < N) hε hc x
  rw [Real.norm_of_nonneg (by positivity), Finset.prod_mul_distrib]
  gcongr
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have h1 : ((timeSum ε c x).re⁻¹) ^ 2 = ∏ _j : Fin N, ((timeSum ε c x).re⁻¹) ^ (2 / N : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hNr, Real.rpow_ofNat]
  rw [h1]
  gcongr with j
  have := timeSum_re_ge hε hc x j
  rw [inv_le_comm₀ hS (by positivity)]
  refine le_trans (le_of_eq ?_) this
  rw [inv_div]
  rfl

lemma phi_norm_le (R : ℝ) {S : ℂ} (hS : 0 < S.re) : ‖phi R S‖ ≤ (S.re⁻¹) ^ 2 := by
  have hS0 : 0 < ‖S‖ := norm_pos_iff.2 (by rintro rfl; simp at hS)
  rw [phi, norm_mul, norm_pow, norm_inv, Complex.norm_exp]
  have h1 : (-(R : ℂ) ^ 2 / S).re ≤ 0 := by
    rw [div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.re_ofReal_mul,
      Complex.inv_re]
    have : 0 ≤ S.re / Complex.normSq S := div_nonneg hS.le (Complex.normSq_nonneg _)
    nlinarith [sq_nonneg R]
  have h2 : ‖S‖⁻¹ ≤ S.re⁻¹ := by
    gcongr
    exact (le_abs_self _).trans (Complex.abs_re_le_norm S)
  calc _ ≤ (S.re⁻¹) ^ 2 * 1 := by
        gcongr
        exact Real.exp_le_one_iff.2 h1
    _ = _ := mul_one _

end

theorem part_two {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (N : ℕ) (hN : 5 ≤ N) (R : ℝ) :
    Integrable (integrand N T c R) := by
  have hN' : (0 : ℝ) < N := by positivity
  have hε : 0 < T / N := by positivity
  refine (D_int hN hε hc).mono' ?_ (Eventually.of_forall fun x => ?_)
  · unfold integrand phi
    have h1 := weight_cont (ε := T / N) hc
    have h2 := timeSum_cont (N := N) (ε := T / N) hc
    have h3 : ∀ x : Fin N → ℝ, timeSum (T / N) c x ≠ 0 := fun x h => by
      have := timeSum_pos (by omega) hε hc x
      rw [h] at this; simp at this
    have h4 := h2.inv₀ h3
    refine Continuous.aestronglyMeasurable ?_
    simp only [div_eq_mul_inv] at *
    fun_prop
  · unfold integrand
    simp only
    rw [norm_mul, norm_prod]
    gcongr
    exact phi_norm_le R (timeSum_pos (by omega) hε hc x)

lemma inner_int {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (q : ℂ) :
    ∫ x : ℝ, weight ε c x * Complex.exp (Complex.I * ε * q * (point c x)⁻¹) =
      -2 * Real.pi * ε * J (ε ^ 2 * q) := by
  set F : ℕ → ℝ → ℂ := fun m x => ((Complex.I * ε * q) ^ m / m.factorial) *
    ((point c x)⁻¹ ^ (m + 2) * Complex.exp (Complex.I * ε * point c x)) with hF
  have hFi : ∀ m, Integrable (F m) := fun m => (kint hc m).const_mul _
  have hp : ∀ x : ℝ, ‖(point c x)⁻¹‖ ≤ c⁻¹ := by
    intro x
    rw [norm_inv]
    gcongr
    have := Complex.abs_im_le_norm (point c x)
    have h2 : (point c x).im = -c := by simp [point]
    rwa [h2, abs_neg, abs_of_pos hc] at this
  set C := ∫ x : ℝ, ‖(point c x)⁻¹ ^ (0 + 2) * Complex.exp (Complex.I * ε * point c x)‖ with hC
  have hS : Summable (fun m => ∫ x, ‖F m x‖) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun x => norm_nonneg _) (fun m => ?_)
      ((Real.summable_pow_div_factorial (‖Complex.I * ε * q‖ * c⁻¹)).mul_right C)
    rw [hC, ← integral_const_mul]
    refine integral_mono (hFi m).norm ((kint hc 0).norm.const_mul _) fun x => ?_
    simp only [hF]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_mul ((point c x)⁻¹ ^ (m + 2)),
      norm_mul ((point c x)⁻¹ ^ (0 + 2)), norm_pow, norm_pow, mul_pow, zero_add, pow_add]
    have := hp x
    calc _ ≤ ‖Complex.I * ε * q‖ ^ m / m.factorial * (c⁻¹ ^ m * ‖(point c x)⁻¹‖ ^ 2 *
          ‖Complex.exp (Complex.I * ε * point c x)‖) := by gcongr
      _ = _ := by ring
  have h := hasSum_integral_of_summable_integral_norm hFi hS
  have h1 : ∀ x : ℝ, ∑' m, F m x =
      weight ε c x * Complex.exp (Complex.I * ε * q * (point c x)⁻¹) := by
    intro x
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
    congr 1
    funext m
    simp only [hF, weight]
    ring
  simp_rw [h1] at h
  rw [← h.tsum_eq, J, ← tsum_mul_left]
  congr 1
  funext m
  simp only [hF]
  rw [integral_const_mul, kval hc hε]
  have h2 : (-(ε ^ 2 * q) : ℂ) ^ m = (Complex.I * ε * q) ^ m * (Complex.I * ε) ^ m := by
    rw [← mul_pow]
    congr 1
    linear_combination (- ε ^ 2 * q : ℂ) * Complex.I_sq
  rw [h2, pow_succ (Complex.I * (ε : ℂ)) m]
  have h3 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h4 : ((m + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
  field_simp
  rw [Complex.I_sq]
  ring

lemma mass_eq {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : mass ε c = -2 * Real.pi * ε := by
  have h := kval hc hε 0
  unfold mass weight
  rw [zero_add] at h
  rw [h]
  simp
  linear_combination (2 * Real.pi * ε : ℂ) * Complex.I_sq

theorem part_one {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (N : ℕ) (hN : 0 < N) :
    mass (T / (N : ℝ)) c = -2 * (Real.pi : ℂ) * ((T / (N : ℝ) : ℝ) : ℂ) ∧
      meanTime N T c = (T : ℂ) ^ 2 / (2 * (N : ℂ)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < T / N := by positivity
  refine ⟨mass_eq hc hε, ?_⟩
  have h : ∫ x : ℝ, weight (T / N) c x * (point c x)⁻¹ =
      2 * Real.pi * Complex.I * (Complex.I * (T / N : ℝ)) ^ 2 / 2 := by
    have := kval hc hε 1
    simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at this
    rw [← this]
    congr 1
    funext x
    rw [weight]; ring
  unfold meanTime
  simp only
  rw [h, mass_eq hc hε]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  push_cast
  field_simp
  have : Complex.I ^ 4 = 1 := Complex.I_pow_four
  linear_combination this

section
variable {N : ℕ} {ε c : ℝ}

/-- the function to which Fubini is applied -/
noncomputable def FF (N : ℕ) (ε c R θ : ℝ) (p : (Fin N → ℝ) × V) : ℂ :=
  (∏ j, weight ε c (p.1 j)) * (Complex.exp (2 * R * p.2 0 * Complex.I) *
    Complex.exp (-(timeSum ε c p.1 * Q θ p.2)))

lemma FF_cont (hc : 0 < c) (R θ : ℝ) : Continuous (FF N ε c R θ) := by
  unfold FF
  have h1 := weight_cont (ε := ε) hc
  have h2 := timeSum_cont (N := N) (ε := ε) hc
  have h3 := Q_cont θ
  have h4 : Continuous fun p : (Fin N → ℝ) × V => timeSum ε c p.1 := h2.comp continuous_fst
  have h5 : Continuous fun p : (Fin N → ℝ) × V => Q θ p.2 := h3.comp continuous_snd
  fun_prop

lemma gauss_norm_le {S : ℂ} (hS : 0 < S.re) {K : ℝ} (hK : ‖S‖ ^ 2 ≤ K * S.re) (θ : ℝ) (u : V) :
    ‖Complex.exp (-(S * Q θ u))‖ ≤ Real.exp (2 * θ ^ 2 * K) * Real.exp (-(S.re / 2) * ‖u‖ ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have h1 : (-(S * Q θ u)).re = -S.re * (‖u‖ ^ 2 - θ ^ 2) + S.im * (2 * θ * u 0) := by
    have hr : (Q θ u).re = ‖u‖ ^ 2 - θ ^ 2 := by simp [Q, ← Complex.ofReal_pow]
    have hi : (Q θ u).im = 2 * θ * u 0 := by simp [Q, ← Complex.ofReal_pow]
    rw [Complex.neg_re, Complex.mul_re, hr, hi]; ring
  have h2 : (u 0) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun i => (u i) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ 0)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hK
  rw [h1]
  set a := S.re
  set b := S.im
  have h3 : a * (b * (2 * θ * u 0)) ≤ a * (a / 2 * (u 0) ^ 2 + 2 * θ ^ 2 * K - 2 * θ ^ 2 * a) := by
    nlinarith [sq_nonneg (a * u 0 - 2 * b * θ), mul_le_mul_of_nonneg_left hK (sq_nonneg θ)]
  have h4 := le_of_mul_le_mul_left h3 hS
  nlinarith [mul_nonneg hS.le (sq_nonneg θ), mul_le_mul_of_nonneg_left h2 hS.le]

lemma gauss_int {b : ℝ} (hb : 0 < b) : Integrable (fun u : V => Real.exp (-b * ‖u‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp [Complex.norm_exp, ← Complex.ofReal_pow]

lemma gauss_val {b : ℝ} (hb : 0 < b) :
    ∫ u : V, Real.exp (-b * ‖u‖ ^ 2) = (Real.pi / b) ^ 2 := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have h2 : ((Module.finrank ℝ V : ℕ) : ℝ) / 2 = 2 := by simp; norm_num
  rw [h2, Real.rpow_ofNat]

lemma FF_int (hN : 5 ≤ N) (hε : 0 < ε) (hc : 0 < c) (R θ : ℝ) :
    Integrable (FF N ε c R θ) (volume.prod volume) := by
  have hN0 : 0 < N := by omega
  set K := Real.exp (2 * θ ^ 2 * (ε * N / c)) with hK
  set G : (Fin N → ℝ) × V → ℝ := fun p => (∏ j, ‖weight ε c (p.1 j)‖) *
    (K * Real.exp (-((timeSum ε c p.1).re / 2) * ‖p.2‖ ^ 2)) with hG
  have hGc : Continuous G := by
    have h1 := weight_cont (ε := ε) hc
    have h2 := Complex.continuous_re.comp (timeSum_cont (N := N) (ε := ε) hc)
    have h4 : Continuous fun p : (Fin N → ℝ) × V => (timeSum ε c p.1).re := h2.comp continuous_fst
    simp only [hG]
    fun_prop
  have hGi : Integrable G (volume.prod volume) := by
    rw [integrable_prod_iff hGc.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun x => ?_
      have := timeSum_pos hN0 hε hc x
      exact ((gauss_int (half_pos this)).const_mul K).const_mul (∏ j, ‖weight ε c (x j)‖)
    · refine ((D_int hN hε hc).const_mul (4 * Real.pi ^ 2 * K)).congr
        (Eventually.of_forall fun x => ?_)
      have hS := timeSum_pos hN0 hε hc x
      have e : ∀ u : V, ‖G (x, u)‖ = (∏ j, ‖weight ε c (x j)‖) *
          (K * Real.exp (-((timeSum ε c x).re / 2) * ‖u‖ ^ 2)) := by
        intro u
        rw [Real.norm_of_nonneg (by simp only [hG]; positivity)]
      simp only [e]
      rw [integral_const_mul, integral_const_mul, gauss_val (half_pos hS)]
      field_simp
      ring
  refine hGi.mono' (FF_cont hc R θ).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have hS := timeSum_pos hN0 hε hc p.1
  simp only [FF, hG]
  have h1 : ‖Complex.exp (2 * R * p.2 0 * Complex.I)‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (2 * R * p.2 0)
    push_cast at this
    exact this
  rw [norm_mul, norm_prod, norm_mul, h1, one_mul]
  exact mul_le_mul_of_nonneg_left (gauss_norm_le hS (timeSum_disk hε hc p.1) θ p.2)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

lemma x_int (hc : 0 < c) (hε : 0 < ε) (q : ℂ) :
    ∫ x : Fin N → ℝ, (∏ j, weight ε c (x j)) * Complex.exp (-(timeSum ε c x * q)) =
      (mass ε c * J (ε ^ 2 * q)) ^ N := by
  have e : ∀ x : Fin N → ℝ, (∏ j, weight ε c (x j)) * Complex.exp (-(timeSum ε c x * q)) =
      ∏ j, (weight ε c (x j) * Complex.exp (Complex.I * ε * q * (point c (x j))⁻¹)) := by
    intro x
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    rw [← Finset.mul_sum, timeSum]
    ring
  simp_rw [e]
  rw [integral_fintype_prod_volume_eq_pow
    (fun x : ℝ => weight ε c x * Complex.exp (Complex.I * ε * q * (point c x)⁻¹)),
    inner_int hc hε, mass_eq hc hε, Fintype.card_fin]

end

/-- key identity -/
theorem key_id {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (N : ℕ) (hN : 5 ≤ N) (R θ : ℝ) :
    Complex.exp (2 * θ * R) * Real.pi ^ 2 * normalized N T c R =
      ∫ u : V, Complex.exp (2 * R * u 0 * Complex.I) * J ((T / N : ℝ) ^ 2 * Q θ u) ^ N := by
  have hN' : (0 : ℝ) < N := by positivity
  have hε : 0 < T / N := by positivity
  set ε := T / N with hεd
  have hswap := integral_integral_swap (f := fun x u => FF N ε c R θ (x, u))
    (FF_int hN hε hc R θ)
  have h1 : ∀ x : Fin N → ℝ, ∫ u : V, FF N ε c R θ (x, u) =
      Complex.exp (2 * θ * R) * Real.pi ^ 2 * integrand N T c R x := by
    intro x
    simp only [FF]
    rw [integral_const_mul, phi_rep R θ _ (timeSum_pos (by omega) hε hc x)]
    unfold integrand
    simp only [← hεd]
    ring
  have h2 : ∀ u : V, ∫ x : Fin N → ℝ, FF N ε c R θ (x, u) = mass ε c ^ N *
      (Complex.exp (2 * R * u 0 * Complex.I) * J (ε ^ 2 * Q θ u) ^ N) := by
    intro u
    have : ∀ x : Fin N → ℝ, FF N ε c R θ (x, u) = Complex.exp (2 * R * u 0 * Complex.I) *
        ((∏ j, weight ε c (x j)) * Complex.exp (-(timeSum ε c x * Q θ u))) := by
      intro x; simp only [FF]; ring
    simp_rw [this]
    rw [integral_const_mul, x_int hc hε]
    ring
  simp_rw [h1, h2] at hswap
  rw [integral_const_mul, integral_const_mul] at hswap
  have hm : mass ε c ^ N ≠ 0 := by
    apply pow_ne_zero
    rw [mass_eq hc hε]
    have h3 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h4 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) h3) h4
  unfold normalized
  rw [← hεd, mul_div_assoc', hswap, mul_div_cancel_left₀ _ hm]

lemma finrank_V : Module.finrank ℝ V = 4 := by simp

lemma scale_int {a : ℝ} (ha : 0 < a) (f : V → ℂ) :
    ∫ u : V, f u = (a : ℂ) ^ 4 * ∫ y : V, f (a • y) := by
  rw [Measure.integral_comp_smul volume f a, finrank_V, abs_of_pos (by positivity),
    Complex.real_smul]
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  field_simp

lemma jap_int (n : ℕ) (hn : 3 ≤ n) : Integrable (fun y : V => ((1 + ‖y‖ ^ 2) ^ n)⁻¹) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume) (r := 2 * n)
    (by rw [finrank_V]; push_cast; linarith)
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [show -(2 * (n : ℝ)) / 2 = -n by ring, Real.rpow_neg (by positivity), Real.rpow_natCast]

/-! ### Part three -/

lemma J_bounds (β : ℝ) (y : V) : ‖J (Q β y)‖ ≤ M β ∧
    ‖J (Q β y)‖ ^ 2 * (1 + ‖y‖ ^ 2) ≤ Real.cosh (2 * β) ^ 2 + (1 + β ^ 2) * M β ^ 2 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (Q β y) (n := 2) two_pos
  have h2 : (y 0) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun i => (y i) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ 0)
  have hr : (Q β y).re = ‖y‖ ^ 2 - β ^ 2 := by simp [Q, ← Complex.ofReal_pow]
  have hi : (Q β y).im = 2 * β * y 0 := by simp [Q, ← Complex.ofReal_pow]
  have hr' : ζ.re ^ 2 - ζ.im ^ 2 = ‖y‖ ^ 2 - β ^ 2 := by
    rw [← hr, ← hζ, pow_two ζ, Complex.mul_re]; ring
  have hi' : ζ.re * ζ.im = β * y 0 := by
    have : 2 * (ζ.re * ζ.im) = 2 * β * y 0 := by
      rw [← hi, ← hζ, pow_two ζ, Complex.mul_im]; ring
    linarith
  have him : |ζ.im| ≤ |β| := by
    rw [← sq_le_sq]
    by_contra hc
    push Not at hc
    have h3 : ‖y‖ ^ 2 < ζ.re ^ 2 := by linarith
    have h4 : ‖y‖ ^ 2 * β ^ 2 < ζ.re ^ 2 * ζ.im ^ 2 :=
      mul_lt_mul'' h3 hc (sq_nonneg _) (sq_nonneg _)
    have h5 : ζ.re ^ 2 * ζ.im ^ 2 = β ^ 2 * y 0 ^ 2 := by
      rw [← mul_pow, hi', mul_pow]
    nlinarith [sq_nonneg β]
  have hM : ‖J (Q β y)‖ ≤ M β := by
    rw [← hζ]
    exact (J_le_M ζ).trans (M_mono him)
  refine ⟨hM, ?_⟩
  have hz : ‖J (Q β y)‖ ^ 2 * ‖Q β y‖ ≤ Real.cosh (2 * β) ^ 2 := by
    rcases eq_or_ne ζ 0 with h0 | h0
    · rw [← hζ, h0]
      simp
      positivity
    · have h3 := J_decay ζ h0
      have hp : 0 < ‖ζ‖ := norm_pos_iff.2 h0
      rw [le_div_iff₀ hp] at h3
      have h4 : Real.cosh (2 * ζ.im) ≤ Real.cosh (2 * β) := by
        rw [Real.cosh_le_cosh, abs_mul, abs_mul]
        gcongr
      rw [← hζ, norm_pow, ← mul_pow]
      gcongr
      exact h3.trans h4
  have hw : ‖y‖ ^ 2 - β ^ 2 ≤ ‖Q β y‖ := by
    rw [← hr]; exact Complex.re_le_norm _
  have hJ := sq_nonneg ‖J (Q β y)‖
  have hM2 : ‖J (Q β y)‖ ^ 2 ≤ M β ^ 2 := by gcongr
  calc ‖J (Q β y)‖ ^ 2 * (1 + ‖y‖ ^ 2) ≤ ‖J (Q β y)‖ ^ 2 * (‖Q β y‖ + (1 + β ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hJ
    _ = ‖J (Q β y)‖ ^ 2 * ‖Q β y‖ + (1 + β ^ 2) * ‖J (Q β y)‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

lemma J6_int (β : ℝ) : Integrable (fun y : V => ‖J (Q β y)‖ ^ 6) := by
  set C := Real.cosh (2 * β) ^ 2 + (1 + β ^ 2) * M β ^ 2
  have hc : Continuous (fun y : V => ‖J (Q β y)‖ ^ 6) :=
    (J_continuous.comp (Q_cont β)).norm.pow 6
  refine ((jap_int 3 le_rfl).const_mul (C ^ 3)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have h := (J_bounds β y).2
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖J (Q β y)‖ ^ 6 * (1 + ‖y‖ ^ 2) ^ 3 = (‖J (Q β y)‖ ^ 2 * (1 + ‖y‖ ^ 2)) ^ 3 := by ring
    _ ≤ C ^ 3 := by gcongr

lemma Q_smul (a β : ℝ) (y : V) : Q (a * β) (a • y) = (a : ℂ) ^ 2 * Q β y := by
  have h : (‖a • y‖ : ℂ) ^ 2 = (a : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, ← Complex.ofReal_pow, mul_pow, sq_abs]
    push_cast; ring
  unfold Q
  rw [h]
  simp only [PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma exp_norm (a b : ℝ) : ‖Complex.exp (2 * a * b * Complex.I)‖ = 1 := by
  have := Complex.norm_exp_ofReal_mul_I (2 * a * b)
  push_cast at this
  exact this

lemma normalized_bound {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (N : ℕ) (hN : 6 ≤ N) (R β : ℝ) :
    Real.exp (2 * (N / T * β) * R) * Real.pi ^ 2 * ‖normalized N T c R‖ ≤
      (N / T) ^ 4 * (M β ^ (N - 6) * ∫ y : V, ‖J (Q β y)‖ ^ 6) := by
  have hN' : (0 : ℝ) < N := by positivity
  have ha : 0 < N / T := by positivity
  have h := key_id hT hc N (by omega) R (N / T * β)
  rw [scale_int ha] at h
  have h1 : ∀ y : V, ((T / N : ℝ) : ℂ) ^ 2 * Q (N / T * β) ((N / T : ℝ) • y) = Q β y := by
    intro y
    rw [Q_smul]
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    push_cast
    field_simp
  simp_rw [h1] at h
  have h2 := congrArg norm h
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp] at h2
  have h3 : (2 * ((N / T * β : ℝ) : ℂ) * R).re = 2 * (N / T * β) * R := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h3] at h2
  rw [h2]
  gcongr
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((J6_int β).const_mul _) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, exp_norm, one_mul, norm_pow]
  calc ‖J (Q β y)‖ ^ N = ‖J (Q β y)‖ ^ (N - 6) * ‖J (Q β y)‖ ^ 6 := by
        rw [← pow_add]; congr 1; omega
    _ ≤ _ := by
        have := (J_bounds β y).1
        gcongr

lemma phi_mean {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (N : ℕ) (hN : 0 < N) (R : ℝ) :
    phi R (meanTime N T c) = ((N : ℝ) ^ 2 / T ^ 4 * (4 * Real.exp (-(2 * N * R ^ 2 / T ^ 2))) : ℝ) := by
  rw [(part_one hT hc N hN).2, phi]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  push_cast
  have : -(R : ℂ) ^ 2 / (T ^ 2 / (2 * N)) = -(2 * N * R ^ 2 / T ^ 2) := by field_simp
  rw [this]
  field_simp
  norm_num

theorem part_three {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (R : ℝ) (hR : R ≠ 0) :
    Tendsto (fun N : ℕ => ratio N T c R) atTop (𝓝 0) := by
  set β := 2 * R / T with hβ
  have hβ0 : β ≠ 0 := by positivity
  set I6 := ∫ y : V, ‖J (Q β y)‖ ^ 6 with hI
  have hMp := M_pos β
  set ρ := M β * Real.exp (-(β ^ 2 / 2)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    calc ρ < Real.exp (β ^ 2 / 2) * Real.exp (-(β ^ 2 / 2)) := by
          rw [hρ]; gcongr; exact M_lt hβ0
      _ = 1 := by rw [← Real.exp_add]; simp
  have hz : Tendsto (fun N : ℕ => (I6 / (4 * Real.pi ^ 2 * M β ^ 6)) * ((N : ℝ) ^ 2 * ρ ^ N)) atTop
      (𝓝 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hρ0.le hρ1).const_mul
      (I6 / (4 * Real.pi ^ 2 * M β ^ 6))
    simpa using this
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [eventually_ge_atTop 6] with N hN
  have hN' : (0 : ℝ) < N := by positivity
  have h := normalized_bound hT hc N hN R β
  rw [ratio, norm_div, phi_mean hT hc N (by omega), Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  set e := Real.exp (-(2 * N * R ^ 2 / T ^ 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have e1 : Real.exp (2 * (N / T * β) * R) = (e ^ 2)⁻¹ := by
    rw [he, ← Real.exp_nat_mul, ← Real.exp_neg, hβ]
    congr 1
    push_cast
    field_simp
  have e2 : ρ ^ N = M β ^ N * e := by
    rw [hρ, mul_pow, ← Real.exp_nat_mul, he, hβ]
    congr 2
    field_simp
  have e3 : M β ^ N = M β ^ (N - 6) * M β ^ 6 := by
    rw [← pow_add]; congr 1; omega
  rw [e1, mul_assoc, inv_mul_le_iff₀ (by positivity)] at h
  rw [e2, e3]
  have hpi := Real.pi_pos
  have h5 : ‖normalized N T c R‖ ≤
      (e ^ 2 * ((N / T) ^ 4 * (M β ^ (N - 6) * I6))) / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine h5.trans (le_of_eq ?_)
  field_simp

lemma dom {N n : ℕ} (hN : 24 ≤ N) (hn : N ≤ 2 * n) {v A : ℝ} (hv : 0 ≤ v) (hA : 0 ≤ A)
    (h : A ^ 2 ≤ (1 + v / N / 2)⁻¹) : A ^ n ≤ 48 ^ 6 * ((1 + v) ^ 6)⁻¹ := by
  have hN' : (24 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hq : 0 ≤ v / N / 2 := by positivity
  have h1 : 1 ≤ 1 + v / N / 2 := by linarith
  -- (1+q)^(N/24) ≥ 1 + v/48
  have hB : 1 + v / 48 ≤ (1 + v / N / 2) ^ ((N : ℝ) / 24) := by
    have := one_add_mul_self_le_rpow_one_add (s := v / N / 2) (by linarith) (p := (N : ℝ) / 24)
      (by rw [le_div_iff₀ (by norm_num)]; linarith)
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  have hA1 : A ≤ 1 := by
    have : A ^ 2 ≤ 1 := h.trans (inv_le_one_of_one_le₀ h1)
    nlinarith
  have h2 : A ^ n ≤ ((1 + v / 48) ^ 6)⁻¹ := by
    have e1 : A ^ n = (A ^ 2) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA, ← Real.rpow_natCast]
      congr 1
      push_cast; ring
    have hn' : (N : ℝ) ≤ 2 * n := by exact_mod_cast hn
    rw [e1]
    calc (A ^ 2) ^ ((n : ℝ) / 2) ≤ ((1 + v / N / 2)⁻¹) ^ ((n : ℝ) / 2) := by gcongr
      _ = (1 + v / N / 2) ^ (-((n : ℝ) / 2)) := by
        rw [Real.inv_rpow (by linarith), Real.rpow_neg (by linarith)]
      _ ≤ (1 + v / N / 2) ^ (-((N : ℝ) / 24 * 6)) := by
        apply Real.rpow_le_rpow_of_exponent_le h1
        linarith
      _ = (((1 + v / N / 2) ^ ((N : ℝ) / 24)) ^ 6)⁻¹ := by
        rw [Real.rpow_neg (by linarith), Real.rpow_mul (by linarith)]
        norm_cast
      _ ≤ _ := by gcongr
  refine h2.trans ?_
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← mul_pow]
  gcongr
  linarith

lemma exp_sq_le {q : ℝ} (hq : 0 ≤ q) : Real.exp (-(q / 2)) ^ 2 ≤ (1 + q / 2)⁻¹ := by
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(q / 2) = -q by push_cast; ring, Real.exp_neg]
  gcongr
  linarith [Real.add_one_le_exp q]

/-- scaled integral -/
lemma scaled {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (N : ℕ) (hN : 5 ≤ N) (r : ℝ) :
    (Real.pi : ℂ) ^ 2 * normalized N T c (T * r / Real.sqrt N) = ((N : ℝ) ^ 2 / T ^ 4 : ℝ) *
      ∫ y : V, Complex.exp (2 * r * y 0 * Complex.I) * ((Jr (‖y‖ ^ 2 / N) ^ N : ℝ) : ℂ) := by
  have hN' : (0 : ℝ) < N := by positivity
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN'
  have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN'.le
  have ha : 0 < Real.sqrt N / T := by positivity
  have h := key_id hT hc N (by omega) (T * r / Real.sqrt N) (Real.sqrt N / T * 0)
  rw [scale_int ha] at h
  have h1 : ∀ y : V, Complex.exp (2 * (T * r / Real.sqrt N : ℝ) *
      ((Real.sqrt N / T) • y : V) 0 * Complex.I) *
      J (((T / N : ℝ) : ℂ) ^ 2 * Q (Real.sqrt N / T * 0) ((Real.sqrt N / T : ℝ) • y)) ^ N =
      Complex.exp (2 * r * y 0 * Complex.I) * ((Jr (‖y‖ ^ 2 / N) ^ N : ℝ) : ℂ) := by
    intro y
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hs0 : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
    have hs3 : ((Real.sqrt N : ℝ) : ℂ) ^ 2 = N := by exact_mod_cast hs2
    have e1 : ((T / N : ℝ) : ℂ) ^ 2 * (((Real.sqrt N / T : ℝ) : ℂ) ^ 2 * Q 0 y) =
        ((‖y‖ ^ 2 / N : ℝ) : ℂ) := by
      have : Q 0 y = (‖y‖ : ℂ) ^ 2 := by simp [Q]
      rw [this]
      push_cast
      rw [div_pow, div_pow, hs3]
      field_simp
    rw [Q_smul, e1, ← Jr_eq, Complex.ofReal_pow]
    congr 2
    simp only [PiLp.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  simp_rw [h1] at h
  rw [mul_zero] at h
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h
  rw [h]
  congr 1
  rw [← Complex.ofReal_pow, div_pow, show Real.sqrt N ^ 4 = (Real.sqrt N ^ 2) ^ 2 by ring, hs2]

lemma gauss_lim (r : ℝ) : ∫ y : V, Complex.exp (2 * r * y 0 * Complex.I) *
    ((Real.exp (-(‖y‖ ^ 2 / 2)) : ℝ) : ℂ) = Real.pi ^ 2 * (4 * Real.exp (-(2 * r ^ 2)) : ℝ) := by
  have h := phi_rep r 0 (1 / 2 : ℂ) (by norm_num)
  have e : ∀ y : V, Complex.exp (-(1 / 2 * Q 0 y)) = ((Real.exp (-(‖y‖ ^ 2 / 2)) : ℝ) : ℂ) := by
    intro y
    push_cast
    congr 1
    simp [Q]; ring
  simp_rw [e] at h
  rw [h]
  simp only [phi]
  push_cast
  rw [show -(r : ℂ) ^ 2 / (1 / 2) = -(2 * r ^ 2) by ring]
  norm_num

lemma Jr_sq_pow_cont (N : ℕ) : Continuous (fun y : V => Jr (‖y‖ ^ 2 / N) ^ N) :=
  (Jr_continuous.comp (by fun_prop)).pow N

lemma jap_mono (y : V) : ((1 + ‖y‖ ^ 2) ^ 6)⁻¹ ≤ ((1 + ‖y‖ ^ 2) ^ 4)⁻¹ := by
  have : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  gcongr
  norm_num

lemma lim_four (r : ℝ) : Tendsto (fun N : ℕ => ∫ y : V, Complex.exp (2 * r * y 0 * Complex.I) *
    ((Jr (‖y‖ ^ 2 / N) ^ N : ℝ) : ℂ)) atTop
    (𝓝 (Real.pi ^ 2 * (4 * Real.exp (-(2 * r ^ 2)) : ℝ))) := by
  rw [← gauss_lim]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y : V => 48 ^ 6 * ((1 + ‖y‖ ^ 2) ^ 4)⁻¹) ?_ ?_ ((jap_int 4 (by norm_num)).const_mul _) ?_
  · refine Eventually.of_forall fun N => Continuous.aestronglyMeasurable ?_
    have := Jr_sq_pow_cont N
    fun_prop
  · filter_upwards [eventually_ge_atTop 24] with N hN
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul, exp_norm, one_mul, Complex.norm_real, norm_pow]
    have h1 : ‖Jr (‖y‖ ^ 2 / N)‖ ^ 2 ≤ (1 + ‖y‖ ^ 2 / N / 2)⁻¹ := by
      rw [Real.norm_eq_abs, sq_abs]
      exact Jr_sq_le (by positivity)
    refine (dom hN (by omega) (by positivity) (norm_nonneg _) h1).trans ?_
    gcongr ?_ * ?_
    exact jap_mono y
  · refine Eventually.of_forall fun y => ?_
    exact ((Complex.continuous_ofReal.tendsto _).comp (lim_pow (‖y‖ ^ 2))).const_mul _

theorem part_four {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (r : ℝ) :
    Tendsto (fun N : ℕ => ratio N T c (T * r / Real.sqrt N)) atTop (𝓝 1) := by
  set L : ℂ := Real.pi ^ 2 * (4 * Real.exp (-(2 * r ^ 2)) : ℝ) with hL
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hE : ((4 * Real.exp (-(2 * r ^ 2)) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 4 * Real.exp (-(2 * r ^ 2)) := by positivity
    exact_mod_cast this.ne'
  have hL0 : L ≠ 0 := mul_ne_zero (pow_ne_zero _ hpi) hE
  have h := (lim_four r).div_const L
  rw [← hL, div_self hL0] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with N hN
  have hN' : (0 : ℝ) < N := by positivity
  have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN'.le
  have h2 := scaled hT hc N hN r
  rw [ratio, phi_mean hT hc N (by omega)]
  have h3 : 2 * N * (T * r / Real.sqrt N) ^ 2 / T ^ 2 = 2 * r ^ 2 := by
    rw [div_pow, hs2]; field_simp
  rw [h3, Complex.ofReal_mul]
  have hK : ((N : ℝ) ^ 2 / T ^ 4 : ℝ) ≠ 0 := by positivity
  have hK' : (((N : ℝ) ^ 2 / T ^ 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hK
  rw [div_eq_div_iff hL0 (mul_ne_zero hK' hE), hL]
  linear_combination (-((4 * Real.exp (-(2 * r ^ 2)) : ℝ) : ℂ)) * h2

lemma ball_vol : (4 : ℝ) * (volume : Measure V).real (Metric.ball 0 1) = 2 * Real.pi ^ 2 := by
  have h := integral_fun_norm_addHaar (volume : Measure V) (fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2))
  rw [gauss_val (by norm_num), finrank_V] at h
  have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := 1 / 2) two_pos
    (by norm_num) (by norm_num)
  have h3 : ∫ y in Ioi (0 : ℝ), y ^ (4 - 1) • Real.exp (-(1 / 2) * y ^ 2) = 2 := by
    have e : ∫ y in Ioi (0 : ℝ), y ^ (4 - 1) • Real.exp (-(1 / 2) * y ^ 2) =
      ∫ x in Ioi (0 : ℝ), x ^ (3 : ℝ) * Real.exp (-(1 / 2) * x ^ (2 : ℝ)) := by
      congr 1; funext x
      rw [smul_eq_mul]
      norm_cast
    rw [e, h2]
    have g : Real.Gamma ((3 + 1) / 2) = 1 := by
      rw [show ((3 : ℝ) + 1) / 2 = 2 by norm_num]; exact Real.Gamma_two
    rw [g, show -((3 : ℝ) + 1) / 2 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  rw [h3] at h
  simp only [nsmul_eq_mul, smul_eq_mul] at h
  push_cast at h
  field_simp at h ⊢
  linarith

lemma quartic : ∫ y : V, ‖y‖ ^ 4 * Real.exp (-(‖y‖ ^ 2 / 2)) = 96 * Real.pi ^ 2 := by
  have h := integral_fun_norm_addHaar (volume : Measure V)
    (fun t : ℝ => t ^ 4 * Real.exp (-(t ^ 2 / 2)))
  rw [finrank_V] at h
  have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 7) (b := 1 / 2) two_pos
    (by norm_num) (by norm_num)
  have h3 : ∫ y in Ioi (0 : ℝ), y ^ (4 - 1) • (y ^ 4 * Real.exp (-(y ^ 2 / 2))) = 48 := by
    have e : ∫ y in Ioi (0 : ℝ), y ^ (4 - 1) • (y ^ 4 * Real.exp (-(y ^ 2 / 2))) =
      ∫ x in Ioi (0 : ℝ), x ^ (7 : ℝ) * Real.exp (-(1 / 2) * x ^ (2 : ℝ)) := by
      congr 1; funext x
      rw [smul_eq_mul, ← mul_assoc, ← pow_add, show -(x ^ 2 / 2) = -(1 / 2) * x ^ 2 by ring]
      norm_cast
    rw [e, h2]
    have g : Real.Gamma ((7 + 1) / 2) = 6 := by
      rw [show ((7 : ℝ) + 1) / 2 = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      simp [Nat.factorial]
    rw [g, show -((7 : ℝ) + 1) / 2 = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  rw [h3] at h
  rw [h]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have := ball_vol
  push_cast
  linear_combination 48 * this

lemma lim_five : Tendsto (fun N : ℕ => ∫ y : V, (N : ℝ) *
    (Jr (‖y‖ ^ 2 / N) ^ N - Real.exp (-(‖y‖ ^ 2 / 2)))) atTop (𝓝 (-4 * Real.pi ^ 2)) := by
  have e : ∫ y : V, -((‖y‖ ^ 2) ^ 2 / 24) * Real.exp (-(‖y‖ ^ 2 / 2)) = -4 * Real.pi ^ 2 := by
    have : ∀ y : V, -((‖y‖ ^ 2) ^ 2 / 24) * Real.exp (-(‖y‖ ^ 2 / 2)) =
        (-(1 / 24)) * (‖y‖ ^ 4 * Real.exp (-(‖y‖ ^ 2 / 2))) := by intro y; ring
    simp_rw [this]
    rw [integral_const_mul, quartic]; ring
  rw [← e]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y : V => 48 ^ 6 * ((1 + ‖y‖ ^ 2) ^ 4)⁻¹) ?_ ?_ ((jap_int 4 (by norm_num)).const_mul _) ?_
  · refine Eventually.of_forall fun N => Continuous.aestronglyMeasurable ?_
    have := Jr_sq_pow_cont N
    fun_prop
  · filter_upwards [eventually_ge_atTop 24] with N hN
    refine Eventually.of_forall fun y => ?_
    set v := ‖y‖ ^ 2 with hv
    have hv0 : 0 ≤ v := by positivity
    have hN' : (0 : ℝ) < N := by positivity
    have hq : 0 ≤ v / N := by positivity
    have h1 : |Jr (v / N)| ^ 2 ≤ (1 + v / N / 2)⁻¹ := by
      rw [sq_abs]
      exact Jr_sq_le hq
    have h2 : |Real.exp (-(v / N / 2))| ^ 2 ≤ (1 + v / N / 2)⁻¹ := by
      rw [sq_abs]
      exact exp_sq_le hq
    have h3 : max |Jr (v / N)| |Real.exp (-(v / N / 2))| ^ (N - 1) ≤ 48 ^ 6 * ((1 + v) ^ 6)⁻¹ := by
      refine dom hN (by omega) hv0 (le_max_of_le_left (abs_nonneg _)) ?_
      rcases max_choice |Jr (v / N)| |Real.exp (-(v / N / 2))| with h | h <;> rw [h] <;> assumption
    have h4 := abs_pow_sub_pow_le (a := Jr (v / N)) (b := Real.exp (-(v / N / 2))) (n := N)
    rw [exp_pow v (by omega)] at h4
    rw [norm_mul, Real.norm_of_nonneg hN'.le, Real.norm_eq_abs]
    calc (N : ℝ) * |Jr (v / N) ^ N - Real.exp (-(v / 2))| ≤
          N * ((v / N) ^ 2 * N * (48 ^ 6 * ((1 + v) ^ 6)⁻¹)) := by
          gcongr
          refine h4.trans ?_
          gcongr
          exact Jr_sub_exp hq
      _ = 48 ^ 6 * (v ^ 2 * ((1 + v) ^ 6)⁻¹) := by field_simp
      _ ≤ 48 ^ 6 * ((1 + v) ^ 4)⁻¹ := by
          gcongr
          rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : v ^ 2 ≤ (1 + v) ^ 2 := by gcongr; linarith
          calc v ^ 2 * (1 + v) ^ 4 ≤ (1 + v) ^ 2 * (1 + v) ^ 4 := by gcongr
            _ = _ := by ring
  · refine Eventually.of_forall fun y => ?_
    exact lim_corr (‖y‖ ^ 2)

theorem part_five {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    Tendsto (fun N : ℕ => (normalized N T c 0 - phi 0 (meanTime N T c)) / (N : ℂ))
      atTop (𝓝 (-4 / (T : ℂ) ^ 4)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have h := ((Complex.continuous_ofReal.tendsto _).comp lim_five).const_mul
    (((Real.pi : ℂ) ^ 2 * (T : ℂ) ^ 4)⁻¹)
  have e : ((Real.pi : ℂ) ^ 2 * (T : ℂ) ^ 4)⁻¹ * ((-4 * Real.pi ^ 2 : ℝ) : ℂ) =
      -4 / (T : ℂ) ^ 4 := by
    push_cast
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 24] with N hN
  have hN' : (0 : ℝ) < N := by positivity
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  have h1 := scaled hT hc N (by omega) 0
  have h2 := gauss_lim 0
  rw [phi_mean hT hc N (by omega)]
  simp only [mul_zero, zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h1 h2
  have hi1 : Integrable (fun y : V => Jr (‖y‖ ^ 2 / N) ^ N) := by
    refine ((jap_int 4 (by norm_num)).const_mul (48 ^ 6)).mono'
      (Jr_sq_pow_cont N).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_pow]
    have h1 : ‖Jr (‖y‖ ^ 2 / N)‖ ^ 2 ≤ (1 + ‖y‖ ^ 2 / N / 2)⁻¹ := by
      rw [Real.norm_eq_abs, sq_abs]
      exact Jr_sq_le (by positivity)
    refine (dom hN (by omega) (by positivity) (norm_nonneg _) h1).trans ?_
    gcongr ?_ * ?_
    exact jap_mono y
  have hi2 : Integrable (fun y : V => Real.exp (-(‖y‖ ^ 2 / 2))) := by
    refine (gauss_int (b := 1 / 2) (by norm_num)).congr (Eventually.of_forall fun y => ?_)
    simp only
    congr 1; ring
  simp only [Function.comp_apply]
  rw [integral_const_mul, integral_sub hi1 hi2]
  rw [integral_complex_ofReal] at h1 h2
  push_cast at h1 h2 ⊢
  rw [h2]
  have h3 : (∫ y : V, Jr (‖y‖ ^ 2 / N) ^ N : ℝ) = (Real.pi : ℂ) ^ 2 * normalized N T c 0 *
      T ^ 4 / N ^ 2 := by
    rw [h1]; field_simp
  rw [h3]
  field_simp
  simp

end X203935

theorem OMA.solution : type_of% @OMA.S_mo_203935.main := by
  intro T c hT hc
  exact ⟨fun N hN => X203935.part_one hT hc N hN,
    fun N hN R => X203935.part_two hT hc N hN R,
    fun R hR => X203935.part_three hT hc R hR,
    fun r => X203935.part_four hT hc r, X203935.part_five hT hc⟩



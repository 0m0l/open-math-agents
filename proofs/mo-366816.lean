import OMAStatements.S_mo_366816

/- Crux: with a = Real.sqrt 3 / 2 and s = a + Complex.I / 2, the following
   limit holds:
   Tendsto (fun r : ℝ =>
     ∫ t : ℝ, (Set.Ioi (-a * r ^ 2)).indicator
       (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 *
         (6 * s ^ 2 + 4 * s * ((t / r ^ 2 : ℝ) : ℂ) +
           ((t / r ^ 2 : ℝ) : ℂ) ^ 2))) t)
     atTop (𝓝 (((Real.pi : ℂ) / (6 * s ^ 2)) ^ (1 / 2 : ℂ))).
   For every r > 0 and every t in the cutoff, its integrand is bounded in
   norm by Real.exp (-(a ^ 2) * t ^ 2). -/

open Filter MeasureTheory Set
open scoped Topology
open OMA.S_mo_366816

private noncomputable def a : ℝ := Real.sqrt 3 / 2

private lemma a_pos : 0 < a := by
  unfold a
  positivity

private lemma a_sq : a ^ 2 = 3 / 4 := by
  unfold a
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma saddle_eq : saddle = (a : ℂ) + Complex.I / 2 := rfl

private lemma saddle_I_half : Complex.I / 2 = (1 / 2 : ℝ) * Complex.I := by
  push_cast
  ring

private lemma saddle_re : saddle.re = a := by
  rw [saddle_eq, saddle_I_half]
  simp [Complex.add_re, Complex.mul_re]

private lemma saddle_im : saddle.im = 1 / 2 := by
  rw [saddle_eq, saddle_I_half]
  simp [Complex.add_im, Complex.mul_im]

private lemma saddle_sq_re : (saddle ^ 2).re = 1 / 2 := by
  rw [pow_two, Complex.mul_re, saddle_re, saddle_im, ← pow_two a, a_sq]
  norm_num

private lemma saddle_cube : saddle ^ 3 = Complex.I := by
  apply Complex.ext <;>
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      saddle_re, saddle_im, Complex.I_re, Complex.I_im]
  · linear_combination a * a_sq
  · linear_combination (3 / 2) * a_sq

private noncomputable def quad (r t : ℝ) : ℂ :=
  -(t : ℂ) ^ 2 * (6 * saddle ^ 2 + 4 * saddle * ((t / r ^ 2 : ℝ) : ℂ) +
    ((t / r ^ 2 : ℝ) : ℂ) ^ 2)

private noncomputable def localIntegrand (r : ℝ) : ℝ → ℂ :=
  (Ioi (-a * r ^ 2)).indicator (fun t => Complex.exp (quad r t))

private lemma quad_re (r t : ℝ) :
    (quad r t).re = -(t * (2 * a + t / r ^ 2)) ^ 2 := by
  unfold quad
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.mul_re,
    Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im, mul_zero, add_zero, zero_add,
    saddle_re, saddle_sq_re]
  linear_combination (4 * t ^ 2) * a_sq

private lemma local_bound (r t : ℝ) (hr : 0 < r) :
    ‖localIntegrand r t‖ ≤ Real.exp (-(a ^ 2) * t ^ 2) := by
  by_cases ht : t ∈ Ioi (-a * r ^ 2)
  · rw [localIntegrand, indicator_of_mem ht, Complex.norm_exp, quad_re]
    apply Real.exp_le_exp.mpr
    have h : a ≤ 2 * a + t / r ^ 2 := by
      have ht' : -a < t / r ^ 2 := (lt_div_iff₀ (by positivity)).mpr ht
      linarith
    have hv : a ^ 2 ≤ (2 * a + t / r ^ 2) ^ 2 :=
      (sq_le_sq₀ a_pos.le (a_pos.le.trans h)).mpr h
    rw [mul_pow]
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hv)]
  · rw [localIntegrand, indicator_of_notMem ht, norm_zero]
    positivity

private lemma local_limit :
    Tendsto (fun r : ℝ => ∫ t : ℝ, localIntegrand r t) atTop (𝓝 gauss) := by
  have hg : (∫ t : ℝ, Complex.exp (-(6 * saddle ^ 2) * (t : ℂ) ^ 2)) = gauss := by
    unfold gauss
    exact integral_gaussian_complex (by
      rw [Complex.mul_re, saddle_sq_re]
      norm_num)
  rw [← hg]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => Real.exp (-(a ^ 2) * t ^ 2)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun r => ?_
    have hc : Continuous fun t => Complex.exp (quad r t) := by unfold quad; fun_prop
    exact hc.aestronglyMeasurable.indicator measurableSet_Ioi
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact ae_of_all _ fun t => local_bound r t hr
  · exact integrable_exp_neg_mul_sq (pow_pos a_pos 2)
  · refine ae_of_all _ fun t => ?_
    have hpow : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    have hcut : Tendsto (fun r : ℝ => -a * r ^ 2) atTop atBot := by
      simpa only [neg_mul, Function.comp_def] using
        tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop a_pos)
    refine Tendsto.congr' (f₁ := fun r => Complex.exp (quad r t)) ?_ ?_
    · filter_upwards [hcut.eventually_lt_atBot t] with r hr
      exact (indicator_of_mem (show t ∈ Ioi (-a * r ^ 2) from hr)
        (fun u : ℝ => Complex.exp (quad r u))).symm
    have hdiv : Tendsto (fun r : ℝ => t / r ^ 2) atTop (𝓝 0) := hpow.const_div_atTop t
    have hzero : Tendsto (fun r : ℝ => ((t / r ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hdiv
    have hc : Continuous fun u : ℂ =>
        Complex.exp (-(t : ℂ) ^ 2 * (6 * saddle ^ 2 + 4 * saddle * u + u ^ 2)) := by
      fun_prop
    simpa [quad, Function.comp_def, neg_mul, mul_comm] using
      hc.continuousAt.tendsto.comp hzero

private noncomputable def horiz (k y x : ℝ) : ℂ :=
  kernel k ((x : ℂ) + (y : ℂ) * Complex.I)

private lemma horiz_continuous (k y : ℝ) : Continuous (horiz k y) := by
  unfold horiz kernel
  fun_prop

private lemma horiz_zero (k x : ℝ) : horiz k 0 x = kernel k x := by
  simp [horiz]

private lemma norm_horiz (k y x : ℝ) :
    ‖horiz k y x‖ = Real.exp (-(x ^ 4) + 6 * x ^ 2 * y ^ 2 - y ^ 4 - k * y) := by
  rw [horiz, kernel, Complex.norm_exp]
  congr 1
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  ring

private noncomputable def contourBound (b : ℝ) : ℝ := (6 * b ^ 2 + 1) ^ 2

private lemma horiz_bound {k b y : ℝ} (hk : 0 ≤ k) (hy : 0 ≤ y) (hyb : y ≤ b) (x : ℝ) :
    ‖horiz k y x‖ ≤ Real.exp (contourBound b - x ^ 2) := by
  rw [norm_horiz, Real.exp_le_exp]
  have hsq : y ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hy (hy.trans hyb)).mpr hyb
  unfold contourBound
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hsq),
    sq_nonneg (x ^ 2 - (6 * b ^ 2 + 1) / 2), sq_nonneg (6 * b ^ 2 + 1),
    sq_nonneg (y ^ 2), mul_nonneg hk hy]

private lemma horiz_integrable {k y : ℝ} (hk : 0 ≤ k) (hy : 0 ≤ y) :
    Integrable (horiz k y) := by
  have h : Integrable (fun x : ℝ => Real.exp (contourBound y - x ^ 2)) := by
    simpa only [sub_eq_add_neg, Real.exp_add, neg_one_mul] using
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (Real.exp (contourBound y))
  exact h.mono' (horiz_continuous k y).aestronglyMeasurable
    (ae_of_all _ fun x => horiz_bound hk hy le_rfl x)

private noncomputable def vertical (k b x : ℝ) : ℂ :=
  ∫ y in 0..b, horiz k y x

private lemma vertical_bound {k b : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) (x : ℝ) :
    ‖vertical k b x‖ ≤ Real.exp (contourBound b - x ^ 2) * b := by
  unfold vertical
  have h : ∀ y ∈ uIoc 0 b, ‖horiz k y x‖ ≤ Real.exp (contourBound b - x ^ 2) := by
    intro y hy
    rw [uIoc_of_le hb] at hy
    exact horiz_bound hk hy.1.le hy.2 x
  simpa only [sub_zero, abs_of_nonneg hb] using intervalIntegral.norm_integral_le_of_norm_le_const h

private lemma contour_shift {k b : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) :
    (∫ x : ℝ, kernel k x) = ∫ x : ℝ, horiz k b x := by
  have hd : Differentiable ℂ (kernel k) := by unfold kernel; fun_prop
  have hr (T : ℝ) :
      (∫ x in -T..T, horiz k 0 x) - (∫ x in -T..T, horiz k b x) =
        Complex.I • vertical k b (-T) - Complex.I • vertical k b T := by
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (kernel k)
      ⟨-T, 0⟩ ⟨T, b⟩ hd.differentiableOn
    change (∫ x in -T..T, horiz k 0 x) - (∫ x in -T..T, horiz k b x) +
      Complex.I • vertical k b T - Complex.I • vertical k b (-T) = 0 at hc
    exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp hc)
  have hh := (intervalIntegral_tendsto_integral (horiz_integrable hk (le_refl (0 : ℝ)))
    tendsto_neg_atTop_atBot tendsto_id).sub
    (intervalIntegral_tendsto_integral (horiz_integrable hk hb)
      tendsto_neg_atTop_atBot tendsto_id)
  have hv : Tendsto (fun T : ℝ => Complex.I • vertical k b (-T) -
      Complex.I • vertical k b T) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun T => 2 * (Real.exp (contourBound b - T ^ 2) * b))
    · refine Eventually.of_forall fun T => (norm_sub_le _ _).trans ?_
      simp only [norm_smul, Complex.norm_I, one_mul]
      have hneg := vertical_bound hk hb (-T)
      rw [neg_sq] at hneg
      linarith [vertical_bound hk hb T]
    · have he : Tendsto (fun T : ℝ => Real.exp (-(T ^ 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop (by decide))
      simpa only [sub_eq_add_neg, Real.exp_add, mul_zero, zero_mul] using
        ((he.const_mul (Real.exp (contourBound b))).mul_const b).const_mul 2
  simpa only [horiz_zero] using sub_eq_zero.mp (tendsto_nhds_unique hh (hv.congr fun T => (hr T).symm))

private lemma horiz_reflect (k b x : ℝ) :
    horiz k b (-x) = (starRingEnd ℂ) (horiz k b x) := by
  rw [horiz, horiz, kernel, kernel, ← Complex.exp_conj]
  congr 1
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma horiz_split {k b : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) :
    (∫ x : ℝ, horiz k b x) = ((2 * (∫ x in Ioi 0, horiz k b x).re : ℝ) : ℂ) := by
  have hsplit := integral_add_compl (s := Ioi 0) measurableSet_Ioi (horiz_integrable hk hb)
  have hreflect : (∫ x in Ioi 0, horiz k b (-x)) = ∫ x in Iic 0, horiz k b x := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 (horiz k b)
  rw [compl_Ioi, ← hreflect] at hsplit
  simp only [horiz_reflect, integral_conj] at hsplit
  rw [← hsplit]
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im] <;> ring

private noncomputable def phase (r : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((3 * a * r ^ 4 : ℝ) : ℂ))

private lemma phase_norm (r : ℝ) : ‖phase r‖ = 1 := by
  simpa only [phase, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I (3 * a * r ^ 4)

private lemma normalized_kernel {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (Real.exp (3 / 2 * r ^ 4) : ℂ) * horiz (4 * r ^ 3) (r / 2) (t / r + a * r) =
      phase r * Complex.exp (quad r t) := by
  have hR : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h4 : saddle ^ 4 = Complex.I * saddle := by
    rw [pow_succ, saddle_cube]
  have hi : Complex.I * saddle = (a : ℂ) * Complex.I - 1 / 2 := by
    rw [saddle_eq]
    calc
      _ = (a : ℂ) * Complex.I + Complex.I ^ 2 / 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hz : ((t / r + a * r : ℝ) : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I =
      (r : ℂ) * saddle + (t : ℂ) / (r : ℂ) := by
    rw [saddle_eq]
    push_cast
    ring
  rw [Complex.ofReal_exp, horiz, kernel, hz, phase, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold quad
  push_cast
  let R : ℂ := r
  let T : ℂ := t
  change 3 / 2 * R ^ 4 + (-(R * saddle + T / R) ^ 4 +
      Complex.I * (4 * R ^ 3) * (R * saddle + T / R)) =
    Complex.I * (3 * (a : ℂ) * R ^ 4) +
      -(T ^ 2) * (6 * saddle ^ 2 + 4 * saddle * (T / R ^ 2) + (T / R ^ 2) ^ 2)
  calc
    _ = 3 * R ^ 4 * (Complex.I * saddle + 1 / 2) -
        6 * R ^ 2 * saddle ^ 2 * (T / R) ^ 2 -
        4 * R * saddle * (T / R) ^ 3 - (T / R) ^ 4 := by
      linear_combination -R ^ 4 * h4 - 4 * R ^ 3 * (T / R) * saddle_cube
    _ = _ := by
      rw [hi]
      field_simp [show R ≠ 0 from hR]
      <;> ring

private lemma affine_half_integral (f : ℝ → ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (-a * r ^ 2), f (t / r + a * r)) =
      (r : ℂ) * ∫ x in Ioi 0, f x := by
  have hshift : (∫ x in Ioi (-a * r), f (x + a * r)) = ∫ x in Ioi 0, f x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (fun x => (Ioi 0).indicator f x) (a * r)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ioi (-a * r)
    · have hx' : x + a * r ∈ Ioi (0 : ℝ) := by
        change 0 < x + a * r
        exact by linarith [mem_Ioi.mp hx]
      simp only [indicator_of_mem hx, indicator_of_mem hx']
    · have hx' : x + a * r ∉ Ioi (0 : ℝ) := by
        change ¬ 0 < x + a * r
        exact fun h => hx (mem_Ioi.mpr (by linarith))
      simp only [indicator_of_notMem hx, indicator_of_notMem hx']
  have hs : r⁻¹ * (-a * r ^ 2) = -a * r := by
    field_simp [hr.ne']
    <;> ring
  have h := integral_comp_mul_left_Ioi (fun x => f (x + a * r)) (-a * r ^ 2)
    (b := r⁻¹) (inv_pos.mpr hr)
  change (∫ t in Ioi (-a * r ^ 2), f (r⁻¹ * t + a * r)) =
    (r⁻¹)⁻¹ • (∫ x in Ioi (r⁻¹ * (-a * r ^ 2)), f (x + a * r)) at h
  rw [hs, hshift, inv_inv, Complex.real_smul] at h
  simpa only [div_eq_inv_mul] using h

private lemma normalized_identity {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * (Real.exp (3 / 2 * r ^ 4) : ℂ) *
        (∫ x in Ioi 0, horiz (4 * r ^ 3) (r / 2) x) =
      phase r * ∫ t, localIntegrand r t := by
  rw [localIntegrand, integral_indicator measurableSet_Ioi]
  calc
    _ = (Real.exp (3 / 2 * r ^ 4) : ℂ) *
        ∫ t in Ioi (-a * r ^ 2), horiz (4 * r ^ 3) (r / 2) (t / r + a * r) := by
      rw [affine_half_integral _ hr]
      ring
    _ = _ := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t => normalized_kernel hr t)

theorem OMA.solution : type_of% @OMA.S_mo_366816.main := by
  change Tendsto (fun r : ℝ =>
    ((r * Real.exp (3 / 2 * r ^ 4) : ℝ) : ℂ) * (∫ x : ℝ, kernel (4 * r ^ 3) x) -
      ((2 * (phase r * gauss).re : ℝ) : ℂ)) atTop (𝓝 0)
  have hlim : Tendsto (fun r => ‖(∫ t, localIntegrand r t) - gauss‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (local_limit.sub_const gauss).norm
  have haux : Tendsto (fun r => ((2 * (phase r * ((∫ t, localIntegrand r t) - gauss)).re :
      ℝ) : ℂ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun r => 2 * ‖(∫ t, localIntegrand r t) - gauss‖)
    · refine Eventually.of_forall fun r => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      calc
        _ ≤ 2 * ‖phase r * ((∫ t, localIntegrand r t) - gauss)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
        _ = _ := by rw [norm_mul, phase_norm, one_mul]
    · simpa only [mul_zero] using hlim.const_mul (2 : ℝ)
  refine haux.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hk : 0 ≤ 4 * r ^ 3 := by positivity
  have hb : 0 ≤ r / 2 := by positivity
  have hscaled : (r * Real.exp (3 / 2 * r ^ 4)) *
      (∫ x in Ioi 0, horiz (4 * r ^ 3) (r / 2) x).re = (phase r * ∫ t, localIntegrand r t).re := by
    simpa only [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using congrArg Complex.re (normalized_identity hr)
  rw [contour_shift hk hb, horiz_split hk hb, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    mul_sub, Complex.sub_re]
  congr 1
  rw [← hscaled]
  ring

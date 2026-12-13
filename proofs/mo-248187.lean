import OMAStatements.S_mo_248187

-- Credit: @deetilya

open MeasureTheory Filter
open scoped Topology
open OMA.S_mo_248187

private theorem base_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private theorem amp_nonneg (x : ℝ) : 0 ≤ amp x :=
  Real.rpow_nonneg (base_pos x).le _

private theorem amp_le_one (x : ℝ) : amp x ≤ 1 := by
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg x]) (by norm_num)

private theorem continuous_amp : Continuous amp := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (Real.continuousAt_rpow_const (1 + x ^ 2) _ (Or.inl (base_pos x).ne')).comp
    (f := fun y : ℝ => 1 + y ^ 2)
    (show ContinuousAt (fun y : ℝ => 1 + y ^ 2) x by fun_prop)

private theorem integrable_amp : Integrable amp := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ))
    (r := (3 : ℝ) / 2) (by simp; norm_num)
  convert h using 1
  ext x
  simp [amp, Real.norm_eq_abs, sq_abs]
  congr 1
  ring

private theorem norm_osc (t a x : ℝ) : ‖osc t a x‖ ≤ amp x := by
  rw [osc, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (amp_nonneg _) (amp_nonneg _))]
  simpa using mul_le_mul_of_nonneg_left (amp_le_one (x + a / t)) (amp_nonneg x)

-- Rationalize the phase difference before taking the large-parameter limit.
private theorem osc_tendsto (a x : ℝ) :
    Tendsto (fun t => osc t a x) atTop (𝓝 (model a x)) := by
  have positive (y : ℝ) : 0 < phase y := Real.sqrt_pos.2 (base_pos y)
  have square (y : ℝ) : phase y ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (base_pos y).le
  have contPhase : Continuous phase := by unfold phase; fun_prop
  have hShift : Tendsto (fun t : ℝ => x + a / t) atTop (𝓝 x) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul a) :
        Tendsto (fun t : ℝ => x + a * t⁻¹) atTop (𝓝 (x + a * 0)))
  have hPhase : Tendsto (fun t : ℝ => t * (phase (x + a / t) - phase x)) atTop
      (𝓝 (a * vel x)) := by
    have h₁ := contPhase.continuousAt.tendsto.comp hShift
    have h₂ := (hShift.add_const x).const_mul a
    have h₃ : phase x + phase x ≠ 0 := (add_pos (positive x) (positive x)).ne'
    have he : a * (x + x) / (phase x + phase x) = a * vel x := by
      unfold vel
      field_simp [(positive x).ne', h₃]
    rw [← he]
    refine (h₂.div (h₁.add_const (phase x)) h₃).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change (a * ((x + a / t) + x)) / (phase (x + a / t) + phase x) =
      t * (phase (x + a / t) - phase x)
    have hs : phase (x + a / t) + phase x ≠ 0 :=
      (add_pos (positive _) (positive _)).ne'
    apply (div_eq_iff hs).2
    calc
      _ = t * ((1 + (x + a / t) ^ 2) - (1 + x ^ 2)) := by
        field_simp [ht.ne']
        ring
      _ = _ := by rw [← square (x + a / t), ← square x]; ring
  have hAmp := (continuous_amp.continuousAt.tendsto.comp hShift).const_mul (amp x)
  have hExp : Continuous (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ))) := by fun_prop
  simpa [osc, model, pow_two] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hAmp).mul
      (hExp.continuousAt.tendsto.comp hPhase)

private theorem amp_sq (x : ℝ) : amp x ^ 2 = (phase x ^ 3)⁻¹ := by
  unfold amp phase
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (base_pos x).le,
    ← Real.rpow_mul_natCast (base_pos x).le, ← Real.rpow_neg (base_pos x).le]
  congr 1
  norm_num

-- The derivative of the substitution is the square of the amplitude.
private theorem vel_deriv (x : ℝ) : HasDerivAt vel (amp x ^ 2) x := by
  have hs : 0 < phase x := Real.sqrt_pos.2 (base_pos x)
  have hsq : phase x ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (base_pos x).le
  have hbase : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  have hphase : HasDerivAt phase ((2 * x) / (2 * phase x)) x :=
    hbase.sqrt (base_pos x).ne'
  have he : (1 * phase x - x * ((2 * x) / (2 * phase x))) / phase x ^ 2 =
      amp x ^ 2 := by
    rw [amp_sq]
    field_simp [hs.ne']
    nlinarith [hsq]
  rw [← he]
  exact (hasDerivAt_id x).div hphase hs.ne'

private theorem vel_eq (x : ℝ) (hx : x ≠ 0) :
    vel x = (x / |x|) / Real.sqrt (1 + (x⁻¹) ^ 2) := by
  have h : 1 + x ^ 2 = x ^ 2 * (1 + (x⁻¹) ^ 2) := by
    field_simp [hx]
    ring
  rw [vel, phase, h, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq_eq_abs, div_div]

private theorem vel_top : Tendsto vel atTop (𝓝 1) := by
  have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_add 1
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).div hs (by norm_num)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_one, div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [vel_eq x hx.ne', abs_of_pos hx, div_self hx.ne']
  rfl

private theorem vel_bot : Tendsto vel atBot (𝓝 (-1)) := by
  have h := ((tendsto_inv_atBot_zero (𝕜 := ℝ)).pow 2).const_add 1
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
  have ht := (tendsto_const_nhds (x := (-1 : ℝ))).div hs (by norm_num)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_one, div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  rw [vel_eq x hx.ne, abs_of_neg hx, div_neg, div_self hx.ne]
  rfl

private theorem integral_model (a : ℝ) : (∫ x : ℝ, model a x) = ((2 * Real.sinc a : ℝ) : ℂ) := by
  have hi : Integrable (model a) := by
    refine integrable_amp.mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hA : Continuous amp := continuous_amp
      have hc : Continuous vel := continuous_iff_continuousAt.mpr
        fun x => (vel_deriv x).continuousAt
      unfold model
      exact (show Continuous (fun x : ℝ =>
        (((amp x)^2 : ℝ) : ℂ) * Complex.exp (Complex.I * (a * vel x : ℝ))) by
          fun_prop).aestronglyMeasurable
    rw [model, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
    simpa using mul_le_mul_of_nonneg_left (amp_le_one x) (amp_nonneg x)
  by_cases ha : a = 0
  · subst a
    have hd (x : ℝ) : HasDerivAt (fun y => (vel y : ℂ)) (model 0 x) x := by
      simpa [model] using (vel_deriv x).ofReal_comp
    have h := integral_of_hasDerivAt_of_tendsto hd hi vel_bot.ofReal vel_top.ofReal
    simpa [Real.sinc_zero, ← two_mul] using h
  · let c : ℂ := Complex.I * (a : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ha)
    let F : ℝ → ℂ := fun x => Complex.exp (c * (vel x : ℂ)) / c
    have hd (x : ℝ) : HasDerivAt F (model a x) x := by
      have he : Complex.exp (c * (vel x : ℂ)) * (c * ((amp x ^ 2 : ℝ) : ℂ)) / c =
          model a x := by
        rw [mul_comm c ((amp x ^ 2 : ℝ) : ℂ), ← mul_assoc, mul_div_cancel_right₀ _ hc]
        simp only [model, c, Complex.ofReal_mul, mul_assoc]
        exact mul_comm _ _
      rw [← he]
      exact ((vel_deriv x).ofReal_comp.const_mul c).cexp.div_const c
    have hF : Continuous (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) := by fun_prop
    rw [integral_of_hasDerivAt_of_tendsto hd hi
      (hF.continuousAt.tendsto.comp vel_bot) (hF.continuousAt.tendsto.comp vel_top)]
    change Complex.exp (c * ((1 : ℝ) : ℂ)) / c -
      Complex.exp (c * ((-1 : ℝ) : ℂ)) / c = _
    have hpos : c * ((1 : ℝ) : ℂ) = (a : ℂ) * Complex.I := by simp [c, mul_comm]
    have hneg : c * ((-1 : ℝ) : ℂ) = ((-a : ℝ) : ℂ) * Complex.I := by
      simp [c, mul_comm]
    rw [hpos, hneg, ← sub_div, div_eq_iff hc, Real.sinc_of_ne_zero ha,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    unfold c
    push_cast
    field_simp [ha]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_248187.main := by
  intro a
  rw [← integral_model a]
  refine tendsto_integral_filter_of_dominated_convergence amp ?_ ?_ integrable_amp
    (Eventually.of_forall (osc_tendsto a))
  · have hA : Continuous amp := continuous_amp
    exact Eventually.of_forall fun t =>
      (show Continuous (osc t a) by unfold osc phase; fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall (norm_osc t a)

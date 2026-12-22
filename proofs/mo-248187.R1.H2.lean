import OMAReductions.R_mo_248187_R1

open OMA.S_mo_248187 MeasureTheory Filter
open scoped Topology

private lemma phase_pos (x : ℝ) : 0 < phase x :=
  Real.sqrt_pos.mpr (by positivity)

private lemma amp_sq_eq_rpow (x : ℝ) : (amp x) ^ 2 = (1 + x ^ 2) ^ (-(3 : ℝ) / 2) := by
  have hpos : (0 : ℝ) ≤ 1 + x ^ 2 := by positivity
  dsimp only [amp]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
  norm_num

private lemma amp_sq_eq_inv_phase_cube (x : ℝ) : (amp x) ^ 2 = 1 / (phase x) ^ 3 := by
  have hpos : (0 : ℝ) ≤ 1 + x ^ 2 := by positivity
  rw [amp_sq_eq_rpow]
  dsimp only [phase]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 + x ^ 2) ^ ((1 : ℝ) / 2)) 3,
    ← Real.rpow_mul hpos, one_div, ← Real.rpow_neg hpos]
  norm_num

private lemma hasDerivAt_vel (x : ℝ) : HasDerivAt vel ((amp x) ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
    have hp := hasDerivAt_pow 2 x
    rw [show ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x by norm_num] at hp
    exact hp.const_add 1
  have hne1 : 1 + x ^ 2 ≠ 0 := by positivity
  have hph_raw : HasDerivAt phase ((2 * x) / (2 * Real.sqrt (1 + x ^ 2))) x :=
    h1.sqrt hne1
  have hph_pos : 0 < phase x := phase_pos x
  have hph_ne : phase x ≠ 0 := hph_pos.ne'
  have hph : HasDerivAt phase (x / phase x) x := by
    convert hph_raw using 1
    dsimp only [phase]
    field_simp [hph_ne]
  have hdiv : HasDerivAt vel ((1 * phase x - x * (x / phase x)) / (phase x) ^ 2) x :=
    (hasDerivAt_id x).div hph hph_ne
  convert hdiv using 1
  rw [amp_sq_eq_inv_phase_cube]
  have hsq : (phase x) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hph_ne]
  nlinarith

private lemma tendsto_vel_atTop : Tendsto vel atTop (𝓝 (1 : ℝ)) := by
  have haux : Tendsto (fun x : ℝ => (Real.sqrt (1 / x ^ 2 + 1))⁻¹) atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun x : ℝ => 1 / x ^ 2) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).congr
        (fun x => by simp [one_div])
    have h1 : Tendsto (fun x : ℝ => Real.sqrt (1 / x ^ 2 + 1)) atTop (𝓝 (Real.sqrt (0 + 1))) :=
      (Real.continuous_sqrt.tendsto _).comp (h0.add tendsto_const_nhds)
    simpa using h1.inv₀ (by norm_num)
  refine haux.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [vel, phase]
  have hmul : 1 + x ^ 2 = x ^ 2 * (1 / x ^ 2 + 1) := by field_simp [hx.ne']
  rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq hx.le]
  field_simp [hx.ne']

private lemma tendsto_vel_atBot : Tendsto vel atBot (𝓝 (-1 : ℝ)) := by
  have hneg : Tendsto (fun x : ℝ => -vel (-x)) atBot (𝓝 (-1 : ℝ)) :=
    (tendsto_vel_atTop.comp tendsto_neg_atBot_atTop).neg
  refine hneg.congr (fun x => ?_)
  dsimp only [vel, phase]
  simp [neg_div]

private lemma continuous_vel : Continuous vel :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_vel x).continuousAt)

private lemma continuous_amp_sq : Continuous (fun x : ℝ => (amp x) ^ 2) := by
  have h : (fun x : ℝ => (amp x) ^ 2) = fun x : ℝ => 1 / (phase x) ^ 3 := by
    funext x; exact amp_sq_eq_inv_phase_cube x
  rw [h]
  exact continuous_const.div
    ((Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).pow 3)
    (fun x => pow_ne_zero 3 (phase_pos x).ne')

private lemma integrable_model (a : ℝ) : Integrable (model a) := by
  have hcont : Continuous (model a) := by
    unfold model
    exact (Complex.continuous_ofReal.comp continuous_amp_sq).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_vel))))
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  unfold model
  rw [norm_mul, Complex.norm_real, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), amp_sq_eq_rpow]
  have hge1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith
  calc (1 + x ^ 2) ^ (-(3 : ℝ) / 2)
      ≤ (1 + x ^ 2) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
    _ = (1 + x ^ 2)⁻¹ := Real.rpow_neg_one (1 + x ^ 2)

theorem OMA.solution : OMA.R_mo_248187_R1.H2 := by
  intro a
  by_cases ha : a = 0
  · subst ha
    have hF : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (vel t : ℂ)) (model 0 x) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => (vel t : ℂ)) (((amp x) ^ 2 : ℝ) • (1 : ℂ)) x :=
        (Complex.ofRealCLM.hasDerivAt (x := vel x)).scomp x (hasDerivAt_vel x)
      simpa [model, Complex.real_smul] using h1
    have hbot : Tendsto (fun t : ℝ => (vel t : ℂ)) atBot (𝓝 ((-1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp tendsto_vel_atBot
    have htop : Tendsto (fun t : ℝ => (vel t : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp tendsto_vel_atTop
    have hL : (∫ x : ℝ, model 0 x) = ((1 : ℝ) : ℂ) - ((-1 : ℝ) : ℂ) :=
      integral_of_hasDerivAt_of_tendsto hF (integrable_model 0) hbot htop
    rw [hL]
    norm_num
  · let c : ℂ := Complex.I * (a : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
    let G : ℝ → ℂ := fun y => Complex.exp (c * (y : ℂ)) / c
    have hG_deriv : ∀ y : ℝ, HasDerivAt G (Complex.exp (c * (y : ℂ))) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (y : ℂ)) * c) y := h1.cexp
      have h3 : HasDerivAt G ((Complex.exp (c * (y : ℂ)) * c) / c) y := h2.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h3
    have hG_cont : Continuous G :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div_const c
    have hcomp_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => G (vel t)) (model a x) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => G (vel t))
          (((amp x) ^ 2 : ℝ) • Complex.exp (c * (vel x : ℂ))) x :=
        (hG_deriv (vel x)).scomp x (hasDerivAt_vel x)
      have hEq : ((amp x) ^ 2 : ℝ) • Complex.exp (c * (vel x : ℂ)) = model a x := by
        unfold model
        dsimp only [c]
        rw [Complex.real_smul]
        push_cast
        ring_nf
      rwa [hEq] at h1
    have hbot : Tendsto (fun t : ℝ => G (vel t)) atBot (𝓝 (G (-1))) :=
      (hG_cont.tendsto _).comp tendsto_vel_atBot
    have htop : Tendsto (fun t : ℝ => G (vel t)) atTop (𝓝 (G 1)) :=
      (hG_cont.tendsto _).comp tendsto_vel_atTop
    have hL : (∫ x : ℝ, model a x) = G 1 - G (-1) :=
      integral_of_hasDerivAt_of_tendsto hcomp_deriv (integrable_model a) hbot htop
    have hR : (∫ y in (-1 : ℝ)..1, Complex.exp ((Complex.I * (a : ℂ)) * (y : ℂ))) = G 1 - G (-1) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hG_deriv y) ?_
      exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable (-1) 1
    rw [hL, hR]

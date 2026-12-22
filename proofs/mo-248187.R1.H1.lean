import OMAReductions.R_mo_248187_R1

open OMA.S_mo_248187 MeasureTheory Filter
open scoped Topology

private lemma phase_pos (x : ℝ) : 0 < phase x :=
  Real.sqrt_pos.mpr (by positivity)

private lemma amp_nonneg (x : ℝ) : 0 ≤ amp x :=
  Real.rpow_nonneg (by positivity) _

private lemma continuous_phase : Continuous phase :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))

private lemma continuous_amp : Continuous amp :=
  Continuous.rpow_const (continuous_const.add (continuous_pow 2))
    (fun x => Or.inl (by positivity))

private lemma amp_shift_le {x h : ℝ} (hh : |h| ≤ 1 / 2) : amp (x + h) ≤ 4 * amp x := by
  have h1 : 1 + x ^ 2 ≤ 4 * (1 + (x + h) ^ 2) := by
    have hab := abs_le.mp hh
    nlinarith [sq_nonneg (3 * x + 4 * h)]
  have hpos_x : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hpos_xh : (0 : ℝ) < 1 + (x + h) ^ 2 := by positivity
  have hdiv : (1 + x ^ 2) / 4 ≤ 1 + (x + h) ^ 2 := by linarith
  dsimp only [amp]
  have hrpow : (1 + (x + h) ^ 2) ^ (-(3 : ℝ) / 4) ≤ ((1 + x ^ 2) / 4) ^ (-(3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hdiv (by norm_num)
  have hsplit : ((1 + x ^ 2) / 4) ^ (-(3 : ℝ) / 4) =
      (4 : ℝ) ^ ((3 : ℝ) / 4) * (1 + x ^ 2) ^ (-(3 : ℝ) / 4) := by
    rw [Real.div_rpow hpos_x.le (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
    ring
  have h4 : (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ (4 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_one] at h4
  calc (1 + (x + h) ^ 2) ^ (-(3 : ℝ) / 4)
      ≤ (4 : ℝ) ^ ((3 : ℝ) / 4) * (1 + x ^ 2) ^ (-(3 : ℝ) / 4) := hsplit ▸ hrpow
    _ ≤ 4 * (1 + x ^ 2) ^ (-(3 : ℝ) / 4) := by
        exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hpos_x.le _)

private lemma amp_sq_le_inv (x : ℝ) : (amp x) ^ 2 ≤ (1 + x ^ 2)⁻¹ := by
  have hpos : (0 : ℝ) ≤ 1 + x ^ 2 := by positivity
  dsimp only [amp]
  rw [← Real.rpow_natCast ((1 + x ^ 2) ^ (-(3 : ℝ) / 4)) 2, ← Real.rpow_mul hpos]
  have hge1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith
  calc (1 + x ^ 2) ^ (-(3 : ℝ) / 4 * (2 : ℕ))
      = (1 + x ^ 2) ^ (-(3 : ℝ) / 2) := by norm_num
    _ ≤ (1 + x ^ 2) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
    _ = (1 + x ^ 2)⁻¹ := Real.rpow_neg_one (1 + x ^ 2)

private lemma tendsto_phase_diff (a x : ℝ) :
    Tendsto (fun t : ℝ => t * (phase (x + a / t) - phase x)) atTop (𝓝 (a * vel x)) := by
  have h0 : Tendsto (fun t : ℝ => a / t) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hx : Tendsto (fun t : ℝ => x + a / t) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add h0
  have hnum : Tendsto (fun t : ℝ => a * (2 * x + a / t)) atTop (𝓝 (a * (2 * x + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add h0)
  have hden : Tendsto (fun t : ℝ => phase (x + a / t) + phase x) atTop
      (𝓝 (phase x + phase x)) :=
    ((continuous_phase.tendsto x).comp hx).add tendsto_const_nhds
  have hden_ne : phase x + phase x ≠ 0 := (add_pos (phase_pos x) (phase_pos x)).ne'
  have hq : Tendsto (fun t : ℝ => a * (2 * x + a / t) / (phase (x + a / t) + phase x))
      atTop (𝓝 (a * vel x)) := by
    have hlim : a * (2 * x + 0) / (phase x + phase x) = a * vel x := by
      dsimp only [vel]
      have hpne : phase x ≠ 0 := (phase_pos x).ne'
      field_simp [hpne]
      ring
    rw [← hlim]
    exact hnum.div hden hden_ne
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hsum_ne : phase (x + a / t) + phase x ≠ 0 :=
    (add_pos (phase_pos _) (phase_pos _)).ne'
  have hdiff_sq : (phase (x + a / t) - phase x) * (phase (x + a / t) + phase x) =
      (a / t) * (2 * x + a / t) := by
    have h1 : phase (x + a / t) ^ 2 = 1 + (x + a / t) ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : phase x ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hrat : phase (x + a / t) - phase x =
      (a / t) * (2 * x + a / t) / (phase (x + a / t) + phase x) :=
    eq_div_of_mul_eq hsum_ne hdiff_sq
  rw [hrat]
  field_simp [ht.ne', hsum_ne]

theorem OMA.solution : OMA.R_mo_248187_R1.H1 := by
  intro a
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => 4 * (1 + x ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall (fun t => ?_)
    have hcont : Continuous (osc t a) := by
      unfold osc
      have hshift : Continuous (fun x : ℝ => x + a / t) := continuous_id.add continuous_const
      have h1 : Continuous (fun x : ℝ => ((amp x * amp (x + a / t) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_amp.mul (continuous_amp.comp hshift))
      have h2 : Continuous (fun x : ℝ =>
          Complex.exp (Complex.I * (t * (phase (x + a / t) - phase x) : ℝ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul
            (Complex.continuous_ofReal.comp
              (continuous_const.mul ((continuous_phase.comp hshift).sub continuous_phase))))
      exact h1.mul h2
    exact hcont.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (max 1 (2 * |a|))] with t ht
    refine ae_of_all _ (fun x => ?_)
    have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : 2 * |a| ≤ t := le_trans (le_max_right _ _) ht
    have htpos : (0 : ℝ) < t := by linarith
    have habs : |a / t| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos htpos, div_le_iff₀ htpos]
      linarith
    unfold osc
    rw [norm_mul, Complex.norm_real, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (amp_nonneg x) (amp_nonneg _))]
    calc amp x * amp (x + a / t)
        ≤ amp x * (4 * amp x) :=
          mul_le_mul_of_nonneg_left (amp_shift_le habs) (amp_nonneg x)
      _ = 4 * (amp x) ^ 2 := by ring
      _ ≤ 4 * (1 + x ^ 2)⁻¹ := by linarith [amp_sq_le_inv x]
  · exact integrable_inv_one_add_sq.const_mul 4
  · refine ae_of_all _ (fun x => ?_)
    have h0 : Tendsto (fun t : ℝ => a / t) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hx : Tendsto (fun t : ℝ => x + a / t) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add h0
    have hamp : Tendsto (fun t : ℝ => ((amp x * amp (x + a / t) : ℝ) : ℂ)) atTop
        (𝓝 (((amp x) ^ 2 : ℝ) : ℂ)) := by
      have hR : Tendsto (fun t : ℝ => amp x * amp (x + a / t)) atTop (𝓝 ((amp x) ^ 2)) := by
        simpa [sq] using tendsto_const_nhds.mul ((continuous_amp.tendsto x).comp hx)
      exact (Complex.continuous_ofReal.tendsto _).comp hR
    have hexp : Tendsto
        (fun t : ℝ => Complex.exp (Complex.I * (t * (phase (x + a / t) - phase x) : ℝ)))
        atTop (𝓝 (Complex.exp (Complex.I * (a * vel x : ℝ)))) :=
      (Complex.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.mul
          ((Complex.continuous_ofReal.tendsto _).comp (tendsto_phase_diff a x)))
    exact hamp.mul hexp

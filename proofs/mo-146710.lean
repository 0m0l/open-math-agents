import OMAStatements.S_mo_146710

open Filter MeasureTheory Topology OMA.S_mo_146710

private theorem average_neg_one : Average (fun _ => -1) (-1) := by
  unfold Average
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [intervalIntegral.integral_const, smul_eq_mul, ht.ne']

private theorem average_two_cos : Average (fun s => 2 * Real.cos s) 0 := by
  simp only [Average, intervalIntegral.integral_const_mul, integral_cos,
    Real.sin_zero, sub_zero]
  have hlim : Tendsto (fun t : ℝ => 2 * t⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by linarith [Real.abs_sin_le_one t]) ht.le

private theorem growth_integral (e t : ℝ) (he : 0 < e) :
    (∫ s in 0..t, 2 * (-1 : ℝ) + (2 * Real.cos (s / e)) ^ 2) =
      e * Real.sin (2 / e * t) := by
  calc
    _ = ∫ s in 0..t, 2 * Real.cos (2 / e * s) := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [show 2 / e * s = 2 * (s / e) by ring, Real.cos_two_mul]
      ring
    _ = e * Real.sin (2 / e * t) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.cos (div_ne_zero two_ne_zero he.ne')]
      simp [smul_eq_mul, inv_div]
      ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146710.main) := by
  intro h
  obtain ⟨d, hd, hdecay⟩ := h (fun _ => -1) (fun s => 2 * Real.cos s)
    continuous_const (by fun_prop) (-1) 0 average_neg_one average_two_cos (by norm_num)
  let e := d / 2
  have he : 0 < e := by dsimp [e]; linarith
  have hed : e < d := by dsimp [e]; linarith
  obtain ⟨t, ht⟩ := (tendsto_atBot.1 (hdecay e ⟨he, hed⟩) (-e - 1)).exists
  change (∫ s in 0..t, 2 * (-1 : ℝ) + (2 * Real.cos (s / e)) ^ 2) ≤ -e - 1 at ht
  rw [growth_integral e t he] at ht
  linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (2 / e * t)) he.le]

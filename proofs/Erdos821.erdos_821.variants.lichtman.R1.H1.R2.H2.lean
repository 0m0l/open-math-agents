import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R2

-- Credit: @vavo

open Filter
theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R2.H2 := by
  intro k
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 1000000)).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop (1 : ℕ)] with n hn hn1
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn1
  have hp : (0 : ℝ) < n := by positivity
  have hl := Real.log_pos hn'
  simp only [Real.norm_eq_abs, Real.rpow_natCast,
    abs_of_pos (pow_pos hl k), abs_of_pos (Real.rpow_pos_of_pos hp _)] at hn
  rw [le_div_iff₀ (pow_pos hl k)]
  calc
    _ ≤ (n : ℝ) ^ ((999999 : ℝ)/1000000) * (n : ℝ) ^ ((1 : ℝ)/1000000) :=
      mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hp.le _)
    _ = n := by rw [← Real.rpow_add hp]; norm_num

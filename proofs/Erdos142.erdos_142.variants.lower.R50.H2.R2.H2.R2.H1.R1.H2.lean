import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R50.H2.R2.H2.R2.H1.R1.H2
-- Credit: @AttaQ

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R1.H2 := by
  intro A B hA hB
  -- Reserve half of the logarithmic bound for the factor 2 in 2N/s.
  let D : ℝ := (A⁻¹) ^ B⁻¹
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D / 2, B⁻¹, by positivity, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => (log (n : ℝ)) ^ B⁻¹) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < B⁻¹)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_gt_atTop (log 2 / (D / 2))),
    eventually_gt_atTop (1 : ℕ)] with N htN hN
  intro s hs hdense
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := zero_lt_one.trans hN'
  have hl := log_pos hN'
  have hsp : 0 < s := lt_trans (by positivity) hdense
  have hlog := log_lt_log (by positivity) hdense
  rw [log_mul (by positivity) hn.ne', log_exp] at hlog
  have hsmall := (div_lt_iff₀ (by positivity : 0 < D / 2)).mp htN
  have hupper : log (2 * (N : ℝ) / s) < D * (log (N : ℝ)) ^ B⁻¹ := by
    rw [log_div (by positivity) hsp.ne', log_mul (by norm_num) hn.ne']
    linarith
  have hlo : 0 ≤ log (2 * (N : ℝ) / s) :=
    log_nonneg ((le_div_iff₀ hsp).2 (by linarith))
  have hp := Real.rpow_lt_rpow hlo hupper hB
  rw [Real.mul_rpow hD.le (by positivity : 0 ≤ (log (N : ℝ)) ^ B⁻¹),
    show D ^ B = A⁻¹ from Real.rpow_inv_rpow (by positivity) hB.ne',
    Real.rpow_inv_rpow hl.le hB.ne', ← div_eq_inv_mul] at hp
  have hlt := (lt_div_iff₀' hA).mp hp
  have hex := Real.exp_lt_exp.mpr (neg_lt_neg hlt)
  rw [exp_neg (log (N : ℝ)), exp_log hn, ← neg_mul] at hex
  calc
    (N : ℝ) = (N : ℝ)⁻¹ * (N : ℝ) ^ 2 := by field_simp
    _ < _ := mul_lt_mul_of_pos_right hex (by positivity)

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3
open Filter
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3.H1 := by
  intro C δ hC hδ
  filter_upwards [eventually_gt_atTop 1, ((tendsto_rpow_atTop (half_pos hδ)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop C] with p hp (h : C ≤ Real.log p ^ (δ / 2))
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  rw [show 1 + δ = 1 + δ / 2 + δ / 2 by ring, Real.rpow_add hl, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ p * Real.log p ^ (1 + δ / 2))]

import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1

-- Shorter proof (the first solve keeps its credit).
-- Uses isLittleO_log_rpow_atTop with le_inv_mul_iff₀.

open Filter Real Asymptotics in
theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R1.H3 := fun c a hc ha => by
  filter_upwards [(isLittleO_log_rpow_atTop hc).bound (inv_pos.2 ha), eventually_gt_atTop 1] with t h h1
  rw [norm_of_nonneg (log_nonneg h1.le), norm_of_nonneg (by positivity)] at h
  rw [rpow_def_of_pos (by linarith) (-a), exp_le_exp]
  linarith [(le_inv_mul_iff₀ ha).1 h]

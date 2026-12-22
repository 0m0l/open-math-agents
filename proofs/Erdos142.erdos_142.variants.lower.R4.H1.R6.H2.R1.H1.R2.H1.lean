import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R2
import Mathlib
open Real

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R1.H1.R2.H1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R2.H1 := by
  intro x y δ hx hy hxy
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlogx : 0 < log x := log_pos hx
  have hfirst := log_le_log (rpow_pos_of_pos hx0 _) hxy
  rw [log_rpow hx0] at hfirst
  have hpos : 0 < exp (-δ) * log x := mul_pos (exp_pos _) hlogx
  have hsecond := log_le_log hpos hfirst
  rw [log_mul (exp_ne_zero _) hlogx.ne', log_exp] at hsecond
  linarith

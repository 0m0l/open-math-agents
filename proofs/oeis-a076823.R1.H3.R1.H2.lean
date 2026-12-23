import OMAReductions.R_oeis_a076823_R1_H3_R1

open MeasureTheory Filter Real

theorem OMA.solution : OMA.R_oeis_a076823_R1_H3_R1.H2 := by
  intro ε C he hc
  have large : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have little := isLittleO_log_id_atTop.bound (show 0 < ε/2 by positivity)
  have hc' := large.eventually (eventually_ge_atTop ((log C + 2*π*C) / (ε/2)))
  filter_upwards [large.eventually little,hc',eventually_gt_atTop 1] with R sml big hr
  intro E h
  have hr' : 1 < (R:ℝ) := by exact_mod_cast hr
  have lr := log_pos hr'
  have r : 0 < (R:ℝ) := by linarith
  change ‖log (log (R:ℝ))‖ ≤ ε/2 * ‖log (R:ℝ)‖ at sml
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos lr] at sml
  have b := (le_abs_self _).trans sml
  have c := (div_le_iff₀ (by positivity : 0 < ε/2)).mp big
  have e := log_le_log (exp_pos _) h
  rw [log_exp,log_div (by positivity) r.ne',log_mul hc.ne' lr.ne'] at e
  apply le_of_mul_le_mul_left _ (show 0 < π*(R:ℝ) by positivity)
  rw [show π * R * ((1-ε) * (2 / π * log (R:ℝ) / R)) =
       (1-ε) * (2 * log (R:ℝ)) by field_simp]
  linarith

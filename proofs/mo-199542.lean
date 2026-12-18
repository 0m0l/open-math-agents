import OMAStatements.S_mo_199542

open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_199542.main := by
  intro f h k i ε e
  filter_upwards [(tendsto_integral_Ioi_zero (f := f) (μ := volume)
    (tendsto_id.const_mul_atTop (half_pos e))).eventually_lt_const (half_pos e),
    eventually_gt_atTop 0] with t a v x y z
  have b : 0 < ε / 2 * t := by positivity
  have j := i.mono_set fun _ => b.trans
  have c := ((setIntegral_ge_of_const_le measurableSet_Ioc (by simp)
    (fun _ q => h.antitoneOn (b.trans q.1) y q.2) (j.mono_set fun _ q => q.1)).trans
    (setIntegral_mono_set j ((ae_restrict_mem measurableSet_Ioi).mono
      fun _ q => (k _ (b.trans q)).1) (.of_forall fun _ q => q.1))).trans_lt a
  simp [z, field] at c
  grind

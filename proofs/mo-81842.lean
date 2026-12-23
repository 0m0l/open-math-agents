import OMAStatements.S_mo_81842

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_81842.main := by
  intro Ω _ μ t a w ht hae hw hew
  constructor
  · rw [← integral_const_mul]
    apply integral_mono_ae (hw.const_mul _) hew
    filter_upwards [hae] with x hx
    apply mul_le_mul_of_nonneg_right _ hx.2.2
    exact Real.exp_le_exp.mpr (by linarith [hx.2.1])
  · apply integral_mono_ae hew hw
    filter_upwards [hae] with x hx
    have : Real.exp (-a x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    nlinarith [hx.2.2]

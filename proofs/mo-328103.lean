import OMAStatements.S_mo_328103

theorem OMA.solution : type_of% @OMA.S_mo_328103.main := by
  intro A _ a ha
  constructor
  · intro m n hm hn
    have hp : 0 < ‖a ^ (m + n)‖ :=
      norm_pos_iff.mpr (ha _ (hm.trans (Nat.le_add_right m n)))
    calc
      Real.log ‖a ^ (m + n)‖ ≤ Real.log (‖a ^ m‖ * ‖a ^ n‖) := by
        apply Real.log_le_log hp
        rw [pow_add]
        exact norm_mul_le _ _
      _ = Real.log ‖a ^ m‖ + Real.log ‖a ^ n‖ :=
        Real.log_mul (norm_ne_zero_iff.mpr (ha m hm)) (norm_ne_zero_iff.mpr (ha n hn))
  · intro n hn
    calc
      Real.log ‖a ^ n‖ ≤ Real.log (‖a‖ ^ n) :=
        Real.log_le_log (norm_pos_iff.mpr (ha n hn)) (norm_pow_le' a hn)
      _ = (n : ℝ) * Real.log ‖a‖ := Real.log_pow _ _

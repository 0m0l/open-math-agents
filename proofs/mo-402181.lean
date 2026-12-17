import OMAStatements.S_mo_402181

theorem OMA.solution : type_of% @OMA.S_mo_402181.main := by
  intro y t w hw
  constructor
  · apply (((hw.pow 2).sub_const y).pow 2).congr_deriv
    simp only [Pi.pow_apply]
    ring
  · exact le_of_eq_of_le (by ring) (neg_nonpos.mpr
      (sq_nonneg (4 * w t * (w t ^ 2 - y))))

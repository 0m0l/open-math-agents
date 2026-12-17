import OMAStatements.S_mo_438422

open OMA.S_mo_438422

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hc : 0 < (Real.sqrt (4*Real.pi*t))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hxy : (x-y)^2 ≤ (x+y)^2 := by nlinarith [mul_pos hx hy]
  have hE : Real.exp (-((x+y)^2)/(4*t)) ≤ Real.exp (-((x-y)^2)/(4*t)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hxy) (by positivity))
  change 0 ≤ _ - _ ∧ _ - _ < _
  exact ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left hE hc.le), sub_lt_self _ (mul_pos hc (Real.exp_pos _))⟩

import OMAStatements.S_mo_431828

open OMA.S_mo_431828 in
theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t he hk ht
  have hk' : 0 < κ := he.trans_le hk
  have hd : 0 < 1 + t*κ := by positivity
  have he' : 0 < t + 1/ε := by positivity
  unfold parallel
  constructor
  · convert (hasDerivAt_const t κ).fun_div (((hasDerivAt_id t).mul_const κ).const_add 1) hd.ne' using 1 <;> (first | rfl | (simp only [id_eq, one_mul, zero_mul, zero_sub, neg_div, mul_one]; rw [div_pow]; ring))
  · rw [inv_eq_one_div, div_le_div_iff₀ he' hd]
    field_simp [he]
    nlinarith

import OMAStatements.S_mo_34341

open Matrix OMA.S_mo_34341

theorem OMA.solution : type_of% @OMA.S_mo_34341.main := by
  intro n d w x hd hw hw₀ hx hx₀ π
  have h z : quadratic (diagonal d - vecMulVec w w) z = ∑ i, d i * z i ^ 2 - (w ⬝ᵥ z) ^ 2 := by
    simp [quadratic, dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, sq, diagonal_apply, mul_sub, mul_comm, mul_left_comm]
  rw [h, h]
  exact sub_le_sub (hd.antivary fun i _ h => pow_le_pow_left₀ (hx₀ i) (hx h) 2).sum_mul_le_sum_mul_comp_perm
    (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (hx₀ (π i))) (hw.monovary hx).sum_mul_comp_perm_le_sum_mul 2)

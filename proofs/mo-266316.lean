import OMAStatements.S_mo_266316

theorem OMA.solution : type_of% @OMA.S_mo_266316.main := by
  intro R _ A hA
  let A' : Matrix.symplecticGroup (Fin 2) R := ⟨A, hA⟩
  refine ⟨((A'⁻¹ : Matrix.symplecticGroup (Fin 2) R) : Matrix _ _ R), ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (mul_inv_cancel A')
  · exact congrArg Subtype.val (inv_mul_cancel A')
  · rw [SymplecticGroup.coe_inv, Matrix.charpoly_mul_comm, ← mul_assoc]
    have hJ : Matrix.J (Fin 2) R * -Matrix.J (Fin 2) R = 1 := by
      rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
    rw [hJ, one_mul, Matrix.charpoly_transpose]

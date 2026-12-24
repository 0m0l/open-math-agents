import OMAStatements.S_mo_87132

theorem OMA.solution : type_of% @OMA.S_mo_87132.main := by
  intro k _ V _ _ _ Z B ⟨e⟩
  let f := (TensorProduct.lid (Polynomial k) (Polynomial k)).restrictScalars k
  apply Polynomial.not_finite (R := k)
  exact Module.Finite.equiv (e.trans f)

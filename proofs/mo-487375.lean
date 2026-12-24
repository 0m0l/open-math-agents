import OMAStatements.S_mo_487375

theorem OMA.solution : type_of% @OMA.S_mo_487375.main := by
  intro K V _ _ _ r g σ x
  induction x using PiTensorProduct.induction_on <;>
    simp_all only [map_zero, map_add, map_smul, PiTensorProduct.map_tprod,
      PiTensorProduct.reindex_tprod]

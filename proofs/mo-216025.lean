import OMAStatements.S_mo_216025

theorem OMA.solution : type_of% @OMA.S_mo_216025.main := by
  intro T h
  exact ⟨ComputablePred.to_re,
    fun ht => ComputablePred.computable_iff_re_compl_re'.mpr ⟨ht, h⟩⟩

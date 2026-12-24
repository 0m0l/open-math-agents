import OMAStatements.S_mo_163655

theorem OMA.solution : type_of% @OMA.S_mo_163655.main := by
  intro K _ V0 V1 V2 _ _ _ _ _ _ _ _ _ d0 d1 h
  have hle : LinearMap.range d0 ≤ LinearMap.ker d1 := LinearMap.range_le_ker_iff.mpr h
  refine ⟨hle, Submodule.finrank_mono hle, ?_⟩
  have e0 := LinearMap.finrank_range_add_finrank_ker d0
  have e1 := LinearMap.finrank_range_add_finrank_ker d1
  have e0' : ((Module.finrank K (LinearMap.range d0) : ℤ) + Module.finrank K (LinearMap.ker d0)) = Module.finrank K V0 := by
    exact_mod_cast e0
  have e1' : ((Module.finrank K (LinearMap.range d1) : ℤ) + Module.finrank K (LinearMap.ker d1)) = Module.finrank K V1 := by
    exact_mod_cast e1
  linarith

import OMAStatements.S_mo_143288

open OMA.S_mo_143288

theorem OMA.solution : type_of% @OMA.S_mo_143288.main := by
  intro V _ _ G _
  exact ⟨SimpleGraph.posSemidef_lapMatrix ℝ G, SimpleGraph.lapMatrix_mulVec_const_eq_zero G⟩

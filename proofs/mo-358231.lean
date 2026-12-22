import OMAStatements.S_mo_358231

open OMA.S_mo_358231 in
theorem OMA.solution : type_of% @OMA.S_mo_358231.main := by
  intro k KX KZ GX GY GZ ΩX ΩY ΩZ H1X H1Z
  intro _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _
  intro _ _ _ _ _ _ _
  intro D
  refine ⟨LinearMap.comp D.theta D.gstar, rfl, ?_, ?_⟩
  · intro η
    simp only [LinearMap.comp_apply]
    rw [D.theta_generic, D.hgGen]
  · intro η α
    simp only [LinearMap.comp_apply]
    exact D.hpair (D.gstar η) α

import OMAStatements.S_mo_509820

open OMA.S_mo_509820

theorem OMA.solution : type_of% @OMA.S_mo_509820.main := by
  intro I ColimCat DqcX DX D F
  obtain ⟨i, Fi, hFi⟩ := D.stageRep (D.colimEquiv.symm F)
  refine ⟨i, Fi, ?_⟩
  rw [hFi, D.colimMap_eq]
  exact D.colimEquiv.apply_symm_apply F

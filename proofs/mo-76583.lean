import OMAStatements.S_mo_76583

open CategoryTheory OMA.S_mo_76583 in
theorem OMA.solution : type_of% @OMA.S_mo_76583.main := by
  intro PreY PreX QY QX QCohY QCohX _ _ _ _ _ _ D
  refine ⟨D.colocal ⋙ D.fstar ⋙ D.qX, rfl, ?_⟩
  intro M
  exact ⟨D.hH0colocal M⟩

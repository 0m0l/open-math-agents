import OMAStatements.S_mo_241877

open OMA.S_mo_241877

theorem OMA.solution : type_of% @OMA.S_mo_241877.main := by
  intro M _ d hd
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x,y⟩
    simp [coneD, hd]
  · rintro ⟨x,y⟩
    simp [coneD, coneH]
  · intro x
    simp [coneD]

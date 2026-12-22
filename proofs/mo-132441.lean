import OMAStatements.S_mo_132441

open OMA.S_mo_132441

theorem OMA.solution : type_of% @OMA.S_mo_132441.main := by
  intro E _ _
  refine ⟨inferInstance, ?_⟩
  intro f x
  exact f.le_opNorm x

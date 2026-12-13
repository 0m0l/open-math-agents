import OMAStatements.S_mo_509860

open OMA.S_mo_509860

theorem OMA.solution : type_of% @OMA.S_mo_509860.main := by
  refine ⟨fun _ => 0, ?_⟩
  intro n N _ _ _ _ _ _ f g _ _ _ _
  refine ⟨Prod.snd, Prod.snd, contDiff_snd, contDiff_snd, ?_, ?_, ?_⟩
  · intro t x
    exact ⟨rfl, rfl⟩
  · intro x
    rfl
  · intro p
    exact Subsingleton.elim _ _

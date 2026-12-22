import OMAStatements.S_mo_436220

open OMA.S_mo_436220

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436220.main) := by
  intro h
  let D : InducedCohomologyData (fun _ => ℚ) (fun _ => ℚ) := ⟨fun _ => 0⟩
  exact (@h 2 _ _ _ _ _ _ D).2 rfl

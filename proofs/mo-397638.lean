import OMAStatements.S_mo_397638

open OMA.S_mo_397638

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397638.main) := by
  intro h
  let data : HomotopyData Empty :=
    ⟨fun _ => False, fun _ => 0, fun _ _ => True⟩
  obtain ⟨w, _⟩ := h data 0
  exact w.elim

import OMAStatements.S_mo_378654

open OMA.S_mo_378654

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378654.main) := by
  intro h
  exact h (W := PUnit) ⟨fun _ => 4, fun _ => True, fun _ => False⟩ PUnit.unit (le_refl 4) trivial

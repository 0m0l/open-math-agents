import OMAStatements.S_mo_461981

open OMA.S_mo_461981

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461981.main) := by
  intro h
  exact @h Unit ⟨fun _ => True, fun _ => False⟩ () trivial

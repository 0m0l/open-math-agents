import OMAStatements.S_mo_261461

open OMA.S_mo_261461

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261461.main) := by
  intro h
  obtain ⟨a, _⟩ := @h Unit Empty
    ⟨fun _ => True, fun _ => True, fun _ => False, fun _ => False, fun _ => False⟩
    () trivial trivial
  exact a.elim

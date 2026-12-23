import OMAStatements.S_mo_435350

open OMA.S_mo_435350

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435350.main) := by
  intro strict
  let D : HierarchyData := ⟨fun _ => ∅, fun _ => True⟩
  obtain ⟨z, hz, _⟩ := strict D (fun _ => True.intro) 0
  exact hz

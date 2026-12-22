import OMAStatements.S_mo_450856

open OMA.S_mo_450856

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450856.main) := by
  intro h
  let data : CMData Empty :=
    { smoothCompleteIntersection := fun _ => True
      codimension := fun _ => 0
      multidegreesAtLeast := fun _ _ => True
      mumfordTateAbelian := fun _ => True }
  obtain ⟨w, _⟩ := @h Empty data 0 0
  exact Empty.elim w

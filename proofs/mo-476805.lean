import OMAStatements.S_mo_476805

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476805.main) := by
  intro h
  have hc := (h (M := ℝ) (Cac := {x : ℝ // False}) ⟨fun _ => 0⟩).1
  obtain ⟨x⟩ := hc.toNonempty
  exact x.property

import OMAStatements.S_mo_62890

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62890.main) := by
  intro h
  exact h 3 (by decide) (fun _ => 0) (by decide)
    ⟨fun _ => 0, fun _ => zero_add 0⟩

import OMAStatements.S_mo_358231

open OMA.S_mo_358231

theorem OMA.solution : type_of% @OMA.S_mo_358231.main := by
  intros
  rename_i D
  refine ⟨D.theta.comp D.gstar, rfl, ?_, ?_⟩
  · intro η
    change D.inclX (D.theta (D.gstar η)) = _
    rw [D.theta_generic, D.hgGen]
  · intro η α
    exact D.hpair (D.gstar η) α

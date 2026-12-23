import OMAStatements.S_mo_226380

open OMA.S_mo_226380

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_226380.main) := by
  intro h
  obtain ⟨v, -, -, hne⟩ := h 0 (M := EuclideanSpace ℝ (Fin 0)) ⟨0⟩ rfl
  exact hne 0 (@Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) inferInstance (v 0).2 0)

import OMAStatements.S_mo_153994
/-- Mathlib isSymm_adjMatrix plus simp on adjMatrix_apply. -/
theorem OMA.solution : type_of% @OMA.S_mo_153994.main := fun _ _ _ G _ => ⟨G.isSymm_adjMatrix, fun v => by simp, fun u v h => by simp [h]⟩

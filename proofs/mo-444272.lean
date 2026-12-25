import OMAStatements.S_mo_444272

open OMA.S_mo_444272

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444272.main) := by
  intro h
  exact (h (V := ℝ) ⟨⊥, 0⟩ 4 (by omega)).2.2 rfl

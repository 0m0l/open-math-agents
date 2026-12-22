import OMAStatements.S_mo_445748

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  subst hdiv
  refine ⟨hne, by rw [← ht]; abel, fun h => hne (by rw [h, add_zero])⟩

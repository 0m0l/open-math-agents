import OMAStatements.S_mo_215895
theorem OMA.solution : type_of% @OMA.S_mo_215895.main := by
  intro edges h
  refine ⟨fun i => i % 2, fun i => ?_, ?_⟩
  · show i % 2 = 0 ∨ i % 2 = 1
    omega
  intro e he
  obtain ⟨i, rfl⟩ := h e he
  refine ⟨i, by simp, i+1, by simp, ?_⟩
  show i % 2 ≠ (i + 1) % 2
  omega

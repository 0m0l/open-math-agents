import OMAStatements.S_mo_462776

theorem OMA.solution : type_of% @OMA.S_mo_462776.main := by
  intro B _ _ W _ _ f hf
  refine ⟨fun n => Set.range (f n), fun n => (isCompact_range (hf n)).isClosed, ?_⟩
  ext b
  simp [Set.mem_iUnion, Set.mem_range]

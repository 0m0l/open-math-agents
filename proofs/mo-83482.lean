import OMAStatements.S_mo_83482

theorem OMA.solution : type_of% @OMA.S_mo_83482.main := by
  refine ⟨fun t ht => by simpa using ht.ne, fun z h0 hpos δ hδ => ⟨δ / 2, by linarith, by linarith, ?_⟩⟩
  rw [hpos _ (by linarith), h0]
  norm_num

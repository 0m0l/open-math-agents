import OMAStatements.S_mo_221884

theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by
  intro x y
  refine ⟨by ring, by ring, fun h => ?_⟩
  rcases h with h | h
  · nlinarith [mul_self_pos.mpr h, sq_nonneg y]
  · nlinarith [mul_self_pos.mpr h, sq_nonneg x]

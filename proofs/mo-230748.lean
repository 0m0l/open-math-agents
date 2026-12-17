import OMAStatements.S_mo_230748

theorem OMA.solution : type_of% @OMA.S_mo_230748.main := by
  intro a b c d e f h
  have h00 := h 0 0
  have h10 := h 1 0
  have hm10 := h (-1) 0
  have h01 := h 0 1
  have h0m1 := h 0 (-1)
  have h11 := h 1 1
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

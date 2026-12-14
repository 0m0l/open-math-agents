import OMAStatements.S_mo_194634

theorem OMA.solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x h
  refine ⟨?_, by ring⟩
  exact (h.neg.exp.const_mul c).congr_deriv (by simp only [Pi.neg_apply]; ring)

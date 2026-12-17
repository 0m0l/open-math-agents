import OMAStatements.S_mo_362083

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have h : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num
  refine ⟨h, ?_, ?_⟩
  · rw [h]
    congr 1
    norm_num
  · rw [h, ← Real.exp_add, Real.exp_injective.ne_iff]
    norm_num

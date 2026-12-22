import OMAStatements.S_mo_320044

theorem OMA.solution : type_of% @OMA.S_mo_320044.main := by
  have hpi := Real.pi_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [integral_id]
    field_simp
    ring
  · rw [integral_pow]
    field_simp
    ring

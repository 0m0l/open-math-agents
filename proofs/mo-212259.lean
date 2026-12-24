import OMAStatements.S_mo_212259

theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  refine ⟨fun x y hxy => ?_, by simp⟩
  have : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rw [div_eq_iff this]
  ring

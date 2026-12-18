import OMAStatements.S_mo_128231

theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c hφ hI hbound x y heq
  have h := hbound (φ x) (φ y)
  rw [hI, hI, add_sub_add_right_eq_sub, heq] at h
  exact le_antisymm (hφ x y) h

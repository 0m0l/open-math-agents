import OMAStatements.S_mo_338752

theorem OMA.solution : type_of% @OMA.S_mo_338752.main := by
  intro a b t u ha hb
  constructor
  · constructor
    · intro h
      have h0 := h 0
      simp at h0
      linear_combination h0
    · intro h z
      linear_combination h
  · constructor
    · intro hne h
      have hd : 1-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      refine ⟨t/(1-a), ?_, ?_⟩
      · field_simp
        <;> ring
      · field_simp
        <;> linear_combination -h
    · intro z w
      constructor
      · rw [dist_eq_norm, dist_eq_norm, show a*z+t-(a*w+t) = a*(z-w) by ring, norm_mul, ha, one_mul]
      · rw [dist_eq_norm, dist_eq_norm, show b*z+u-(b*w+u) = b*(z-w) by ring, norm_mul, hb, one_mul]
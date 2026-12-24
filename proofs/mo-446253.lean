import OMAStatements.S_mo_446253

theorem OMA.solution : type_of% @OMA.S_mo_446253.main := by
  intro G H _ _ _ π b
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro g
    apply isometry_iff_dist_eq.mpr
    intro x y
    simp only [dist_eq_norm_sub, add_sub_add_right_eq_sub, ← map_sub,
      LinearIsometryEquiv.norm_map]
  · rintro ⟨hm, _⟩ g h
    simpa [add_comm] using hm g h 0
  · intro hc
    constructor
    · intro g h v
      rw [map_mul, hc g h, map_add, add_comm (b g), ← add_assoc]
      rfl
    · intro v
      have hb := hc 1 1
      rw [one_mul, map_one] at hb
      change b 1 = b 1 + b 1 at hb
      have hz : b 1 = 0 := add_left_cancel (hb.symm.trans (add_zero (b 1)).symm)
      rw [map_one, hz, add_zero]
      rfl
  · simp only [eq_sub_iff_add_eq']

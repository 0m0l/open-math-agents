import OMAStatements.S_mo_370616

theorem OMA.solution : type_of% @OMA.S_mo_370616.main := by
  intro k L _ _ _
  constructor
  · intro f hf x y
    simp [hf]
  · intro ω ha hc x y z
    have skew (u v : L) : ω u v = -ω v u := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [map_add, LinearMap.add_apply, ha, zero_add, add_zero] using ha (v + u)
    have h := hc x y z
    rw [skew ⁅y, z⁆ x, ← lie_skew z x, map_neg, LinearMap.neg_apply,
      skew ⁅x, z⁆ y, neg_neg, add_right_comm] at h
    rw [sub_eq_add_neg, ← neg_add, eq_neg_of_add_eq_zero_left h, neg_neg]

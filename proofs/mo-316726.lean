import OMAStatements.S_mo_316726

/-!
# Proof for MO 316726

1. For `u ≠ 0` and `v = u`, `v * l = m * u` becomes `u * l = u * m`, hence `l = m`;
   conversely `u = v = 1` witnesses `l = l`.
2. Over `ℂ`, `u ^ 2 = u` implies `u * (u - 1) = 0`, so `u = 0` or `u = 1`, and `v = u`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  constructor
  · intro l m
    constructor
    · rintro ⟨u, v, hu, -, rfl, h⟩
      exact mul_left_cancel₀ hu (h.trans (mul_comm m v))
    · rintro rfl
      exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by simp⟩
  · intro l u v hvu _ hu2 _
    have hmul : u * (u - 1) = 0 := by linear_combination hu2
    rcases mul_eq_zero.mp hmul with rfl | h1
    · left
      exact ⟨rfl, hvu⟩
    · right
      have hu1 : u = 1 := sub_eq_zero.mp h1
      exact ⟨hu1, hvu.trans hu1⟩

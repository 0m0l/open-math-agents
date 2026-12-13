import OMAStatements.S_mo_236687

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨fun x y => ⟨fun h => ?_, ?_⟩, fun g z hz h => ?_, ⟨-1, by simp, by norm_num, by simp⟩,
    fun x y v w => ?_⟩
  · have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨by simpa using hx, by simpa using hy⟩
  · rintro ⟨rfl, rfl⟩
    norm_num
  · have h0 : (g - 1) * z = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hz)
  · have hx := ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add x
    have hy := ((hasDerivAt_id' (0:ℝ)).mul_const w).const_add y
    exact (((hx.pow 2).add (hy.pow 2)).div_const 2).congr_deriv
      (by rw [show (2:ℕ) - 1 = 1 from rfl]; push_cast; ring)

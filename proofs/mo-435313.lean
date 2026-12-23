import OMAStatements.S_mo_435313

theorem OMA.solution : type_of% @OMA.S_mo_435313.main := by
  intro x y
  have hp (a : ℝ) : Real.rpow |a| (3 / 2) = √|a| ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg a)]
    norm_num
  rw [hp, hp]
  exact ⟨fun h => ⟨_, _, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
      Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y), h⟩,
    fun ⟨u, v, hu, hv, hx, hy, h⟩ => by rwa [← hx, ← hy, Real.sqrt_sq hu, Real.sqrt_sq hv]⟩

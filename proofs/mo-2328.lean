import OMAStatements.S_mo_2328

theorem OMA.solution : type_of% @OMA.S_mo_2328.main := by
  constructor
  · intro f
    refine ⟨f 1, fun x => ?_, fun q h => by simpa using (h 1).symm⟩
    simpa [smul_eq_mul, mul_comm] using map_rat_smul f x (1 : ℚ)
  · refine ⟨(Algebra.linearMap ℤ ℚ).range, ?_, ?_⟩
    · intro h
      have := LinearMap.congr_fun (LinearMap.range_eq_bot.mp h) 1
      norm_num at this
    · intro h
      obtain ⟨z, hz⟩ := LinearMap.range_eq_top.mp h (1/2)
      have hd := congrArg Rat.den (show (z : ℚ) = 1/2 from hz)
      norm_num [one_div, Rat.den_inv] at hd


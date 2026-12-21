import OMAStatements.S_mo_309764

open Set

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
    ring
  · intro x y
    simpa only [Real.dist_eq, show 1 - |x-1| - (1 - |y-1|) = -(|x-1| - |y-1|) by ring,
      abs_neg, show (x-1)-(y-1)=x-y by ring] using abs_abs_sub_abs_le_abs_sub (x-1) (y-1)

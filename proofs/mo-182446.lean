import OMAStatements.S_mo_182446


open OMA.S_mo_182446 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182446.main) := by
  intro h
  let p (k : ℕ) : ℝ := if k = 1 then 1/4 else if k = 2 then 3/4 else 0
  specialize h 2 p 1 1 1 3 (by intro k; unfold p; split_ifs <;> norm_num)
  norm_num [p, Finset.sum_range_succ] at h
  obtain ⟨_, c⟩ := h
  have bad := c (x := 1/96) (y := 1/24) (a := 1/2) (b := 1/2)
  norm_num [Set.mem_Icc, f, f1, g, gd, Finset.sum_range_succ] at bad

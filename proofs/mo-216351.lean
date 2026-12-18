import OMAStatements.S_mo_216351

theorem OMA.solution : type_of% @OMA.S_mo_216351.main := by
  intro m hm _
  have hi : Finset.Ico 1 m = Finset.Icc 1 (m - 1) := by ext; simp; omega
  rw [hi, ArithmeticFunction.vonMangoldt_apply]
  split_ifs with hp
  · rw [Choose.gcd_choose_eq_minFac_of_isPrimePow hp, Real.exp_log]
    exact_mod_cast Nat.minFac_pos m
  · simp [Choose.gcd_choose_eq_one_of_not_isPrimePow hm hp]

import OMAStatements.S_mo_334436

/-!
Source: https://mathoverflow.net/questions/334436
Credit: @Kay0k1

Two unit atoms at distance one, p=q=s=1 and any positive alpha. On scales below one the truncated energy is exactly twice the image distance times the inverse-cutoff difference, forcing constant maps for bounded truncations. Only the exact truncation formula is formalized.
-/

open OMA.S_mo_334436

theorem OMA.solution : type_of% @OMA.S_mo_334436.main := by
  intro Y _ x y a b ha hab _
  have h : (∫ t in a..b, (t ^ 2)⁻¹) = -b⁻¹ - -a⁻¹ := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have hn : t ≠ 0 := (ha.trans_le ht.1).ne'
      have hd := ((hasDerivAt_id' t).inv hn).neg
      simp only [neg_div, neg_neg, one_div] at hd
      exact hd
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.inv₀ (by fun_prop)
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact pow_ne_zero _ (ha.trans_le ht.1).ne'
  rw [intervalIntegral.integral_const_mul, h, dist_comm y x]
  ring

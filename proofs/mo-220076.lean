import OMAStatements.S_mo_220076

-- Take T = 8C/r^2; exp(-rt) is at least 1 - rt, so 8 C exp(rt) is at most -r for t at least T.
theorem OMA.solution : type_of% @OMA.S_mo_220076.main := fun X r C R hr hC hR => by
  refine ⟨8 * C / r ^ 2, by positivity, fun t ht x => ?_⟩
  have h5 : 4 * R t x - 3 * r ≤ r / 2 := by
    nlinarith [(abs_le.1 (hR t (le_trans (by positivity) ht) x)).2, Real.exp_pos (r * t), (div_le_iff₀ (sq_pos_of_neg hr)).1 ht, mul_le_mul_of_nonpos_left (Real.add_one_le_exp (-(r * t))) hr.le, show Real.exp (-(r * t)) * Real.exp (r * t) = 1 by simp [← Real.exp_add]]
  exact ⟨h5, by intros; nlinarith⟩

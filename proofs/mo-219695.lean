import OMAStatements.S_mo_219695

theorem OMA.solution : type_of% @OMA.S_mo_219695.main := by
  constructor
  · intro Z Y _ _ _ _ _ B
    have h := (isCompact_closedBall (0 : Z) 1).image B.continuous
    exact ⟨h, h.closure⟩
  · intro X Z Y _ _ _ _ _ _ _ T A B hT
    subst T
    apply ((isCompact_closedBall (0 : Z) ‖A‖).image B.continuous).closure_of_subset
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨A x, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    simpa only [mul_one] using A.le_opNorm_of_le hx

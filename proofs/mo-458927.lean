import OMAStatements.S_mo_458927

-- Problem: mo-458927
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_458927.main := by
  rintro ⟨bound, h0, h⟩
  have h1 := h (fun _ _ => Set.univ) (fun _ _ => Set.univ) {0} {0} (fun _ => 0) (fun t => t)
    ⟨by simp, fun t _ => ⟨by fun_prop, Set.mem_univ _⟩⟩
    ⟨by simp, fun t _ => ⟨by fun_prop, Set.mem_univ _⟩⟩ 1 0 zero_le_one le_rfl (by intro x s; simp)
  rw [Metric.hausdorffDist_self_zero, dist_self, h0 1 zero_le_one] at h1
  norm_num [Real.dist_eq] at h1

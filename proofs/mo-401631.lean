import OMAStatements.S_mo_401631

-- Problem: mo-401631
-- Upstream: formal-conjectures statements/mo-401631.lean (declaration OMA.S_mo_401631.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sin is 1-Lipschitz; v = 1/2 on (0,1) so the right limit is 1/2 != v(0) = 1.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  intro v
  have hlim : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
    have : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_gt_three])
    simp [v, this] <;> norm_num
  have hv0 : v 0 = 1 := by simp [v]
  refine ⟨Real.lipschitzWith_sin, Real.abs_sin_le_one, hv0, hlim, fun hc => ?_⟩
  have h2 : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (v 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [hv0] at h2
  have := tendsto_nhds_unique h2 hlim
  norm_num at this

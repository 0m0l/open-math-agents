import OMAStatements.S_mo_401631

theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  intro v
  have hv : ∀ᶠ x in nhdsWithin (0:ℝ) (Set.Ioi 0), v x = 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
    simp only [v, if_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
    norm_num
  have h0 : v 0 = 1 := by simp [v]
  have ht : Filter.Tendsto v (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (1 / 2 : ℝ)) :=
    tendsto_const_nhds.congr' (hv.mono fun x hx => hx.symm)
  refine ⟨Real.lipschitzWith_sin, fun x => Real.abs_sin_le_one x, h0, ht, fun hc => ?_⟩
  have h1 : Filter.Tendsto v (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 1) := by
    rw [← h0]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique h1 ht
  norm_num at this

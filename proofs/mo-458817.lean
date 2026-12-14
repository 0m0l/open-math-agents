import OMAStatements.S_mo_458817

theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  intro F
  have hF0 : F 0 = 1 := by simp [F]
  have h1 : ∀ t, t ≠ 0 → F t = 0 := by
    intro t ht
    simp [F, ht]
  refine ⟨hF0, fun hc => ?_⟩
  have h2 : Filter.Tendsto F (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht using (h1 t ht).symm
  have h3 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [hF0] at h3
  exact one_ne_zero (tendsto_nhds_unique h3 h2)

import OMAStatements.S_mo_192070

theorem OMA.solution : type_of% @OMA.S_mo_192070.main := by
  intro M _ _ S ε hε cover L hL
  refine ⟨inferInstance, ?_, isometry_subtype_coe, ?_⟩
  · intro i j
    obtain ⟨γ, h0, h1, h⟩ := hL i j
    have := h ⟨0, by norm_num, by norm_num⟩ ⟨1, by norm_num, by norm_num⟩
    rw [h0, h1] at this
    rw [Subtype.dist_eq, this]
    norm_num
  · refine Metric.hausdorffDist_le_of_mem_dist hε.le ?_ ?_
    · intro x _
      exact ⟨x, Set.mem_univ _, by simp [hε.le]⟩
    · intro x _
      obtain ⟨s, hs⟩ := cover x
      exact ⟨s, Set.mem_range_self s, hs.le⟩

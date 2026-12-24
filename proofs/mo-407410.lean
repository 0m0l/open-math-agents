import OMAStatements.S_mo_407410

theorem OMA.solution : type_of% @OMA.S_mo_407410.main := by
  intro v K hK hv hmaps
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hbdd : BddAbove ((norm ∘ v) '' (Metric.ball (0 : ℂ) 1 \ {0})) := by
    refine ⟨r, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hmem_ball : v z ∈ Metric.closedBall (0 : ℂ) r := hr (hmaps hz)
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem_ball
  refine ⟨Function.update v 0 (Filter.limUnder (nhdsWithin (0 : ℂ) ({0}ᶜ)) v), ?_, ?_⟩
  · exact Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds 0 one_pos) hv hbdd
  · intro z hz
    exact Function.update_of_ne hz.2 _ _

import OMAStatements.S_mo_160553

theorem OMA.solution : type_of% @OMA.S_mo_160553.main := by
  intro A r hr h
  refine ⟨Set.infinite_range_of_injective hr.injective, fun i => ?_⟩
  obtain ⟨N, hN⟩ := h i
  refine ((Set.finite_Iio N).image r).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  refine ⟨n, ?_, rfl⟩
  by_contra hc
  exact hn (hN n (not_lt.mp hc))

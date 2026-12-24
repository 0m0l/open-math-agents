import OMAStatements.S_mo_335820

theorem OMA.solution : type_of% @OMA.S_mo_335820.main := by
  intro R _ M _ _ d hd K
  refine ⟨?_, ?_⟩
  · intro n x hx
    refine ⟨hx.2, ?_⟩
    show d (n + 1) (d n x) ∈ K (n + 2)
    rw [hd n x]
    exact (K (n + 2)).zero_mem
  · intro hint n
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_comap, and_iff_left_iff_imp]
    exact hint n x

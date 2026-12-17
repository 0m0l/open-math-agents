import OMAStatements.S_mo_200822

open OMA.S_mo_200822

theorem OMA.solution : type_of% @OMA.S_mo_200822.main := by
  intro m n q hn d h
  have key : (PMF.uniformOfFinset (colorings m n q) hn).toOuterMeasure {c | agrees d h c} =
      ((colorings m n q).filter (agrees d h)).card / ((colorings m n q).card : ENNReal) := by
    classical
    rw [PMF.toOuterMeasure_uniformOfFinset_apply]
    congr 3
    ext c
    simp [Finset.mem_filter]
  refine ⟨key, ?_⟩
  rw [key]
  rw [ENNReal.div_pos_iff]
  simp [← Finset.nonempty_iff_ne_empty, Finset.Nonempty, colorings]

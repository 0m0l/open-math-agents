import OMAStatements.S_mo_69590

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨Measure.dirac 0, inferInstance, ?_⟩
  rintro ⟨f, ν, hf, hac, hmap⟩
  have h1 : ν {f 0} = 1 := by
    rw [← hmap, Measure.map_apply_of_aemeasurable hf (measurableSet_singleton _)]
    simp [Measure.dirac_apply']
  have h2 : ((volume : Measure ℝ).comap Subtype.val) {f 0} = 0 := by
    show (volume : Measure (Set.Icc (0:ℝ) 1)) {f 0} = 0
    exact measure_singleton _
  have := hac h2
  rw [h1] at this
  simp at this

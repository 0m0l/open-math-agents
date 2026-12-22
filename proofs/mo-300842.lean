import OMAStatements.S_mo_300842
theorem OMA.solution : type_of% @OMA.S_mo_300842.main := by
  refine ⟨MeasureTheory.Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1), inferInstance, ?_⟩
  intro I
  exact MeasureTheory.Measure.infinitePi_map_restrict _

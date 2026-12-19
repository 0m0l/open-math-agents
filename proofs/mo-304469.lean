import OMAStatements.S_mo_304469

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ hp f
  have hu : μ Set.univ = ν Set.univ := by
    rw [← hp.map_eq, Measure.map_apply hp.measurable MeasurableSet.univ, Set.preimage_univ]
  rw [hp.integral_comp' f, hu]

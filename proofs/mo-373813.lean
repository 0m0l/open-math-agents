import OMAStatements.S_mo_373813

theorem OMA.solution : type_of% @OMA.S_mo_373813.main := by
  intro g hg d
  have hp : d.numPants = 2 * g - 2 := by
    have h := d.eulerChar
    omega
  have hc : d.numCurves = 3 * g - 3 := by
    have h := d.cuffPairing
    omega
  refine ⟨hp, hc, ?_⟩
  simp only [OMA.S_mo_373813.fenchelNielsenRealDim, OMA.S_mo_373813.moduliComplexDim]
  omega

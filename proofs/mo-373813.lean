import OMAStatements.S_mo_373813

open OMA.S_mo_373813

theorem OMA.solution : type_of% @OMA.S_mo_373813.main := by
  intro g hg d
  have hc := d.cuffPairing
  have he := d.eulerChar
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · unfold fenchelNielsenRealDim moduliComplexDim
    omega

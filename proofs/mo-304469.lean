import OMAStatements.S_mo_304469

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ h f
  rw [h.integral_comp' f, ← h.measure_preimage_equiv Set.univ]
  simp

import OMAStatements.S_mo_48572

open OMA.S_mo_48572

theorem OMA.solution : type_of% @OMA.S_mo_48572.main := by
  intro H _ _ _ M τ hFactor hGamma
  obtain ⟨hCenter, hDiffuse, hTrace⟩ := hFactor
  obtain ⟨u, huMem, huUnitary, _, huTrace, _⟩ :=
    hGamma M le_rfl hDiffuse ∅ 1 zero_lt_one
  obtain ⟨z, hu⟩ := hCenter u huMem.2
  have hz : z = 0 := by
    simpa [hu, hTrace.normalized] using huTrace
  have h : (0 : M.toStarSubalgebra) = 1 := by
    simpa [hu, hz] using huUnitary
  have hFalse : (0 : ℂ) = 1 := by
    simpa [hTrace.normalized] using congrArg τ h
  exact (zero_ne_one hFalse).elim

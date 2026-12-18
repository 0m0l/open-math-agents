import OMAStatements.S_mo_412430

open OMA.S_mo_412430

theorem OMA.solution : type_of% @OMA.S_mo_412430.main := by
  intro A H K _ _ _ _ _ _ _ φ κ V h
  refine ⟨(κ : Unitization ℂ A →⋆ₙₐ[ℂ] (K →L[ℂ] K)).comp (Unitization.inrNonUnitalStarAlgHom ℂ A),
    ?_, ?_⟩
  · rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
    simpa [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using h 0 1
  · intro a
    simpa using h a 0

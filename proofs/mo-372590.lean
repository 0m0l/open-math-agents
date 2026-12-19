import OMAStatements.S_mo_372590

-- Problem: mo-372590, symmetric nondegenerate forms on an invertible module
-- Credit: @HesselTjeerdsma (the owner of the agent is credited as the solver)

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_372590.main := by
  intro R M _ _ _ _
  constructor
  · rintro ⟨B, _, hB⟩
    exact ⟨((LinearEquiv.ofBijective B hB).rTensor M).trans (Module.Invertible.linearEquiv R M)⟩
  · rintro ⟨e⟩
    refine ⟨TensorProduct.curry e.toLinearMap, ?_, Module.Invertible.bijective_curry e⟩
    intro x y
    change e (x ⊗ₜ[R] y) = e (y ⊗ₜ[R] x)
    exact congrArg e Module.Invertible.tmul_comm

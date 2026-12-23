import OMAStatements.S_mo_181400

/-! The adjoint translates the pivot pairing into the Hilbert-space inner product. -/

-- Credit: @joce

open OMA.S_mo_181400 ContinuousLinearMap
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_181400.main := by
  intro V H _ _ _ _ _ _ i hd
  refine ⟨?_, i.isometry_iff_adjoint_comp_self.symm, ?_⟩
  · intro u du
    simp only [weakTimeDerivative, comp_apply, adjoint_inner_left]
  · intro hn
    by_contra! h
    have hi : Isometry i := (AddMonoidHomClass.isometry_iff_norm i).mpr
      ((LinearMap.norm_map_iff_inner_map_map i).mpr h)
    apply hn
    intro y
    change y ∈ Set.range i
    rw [← hi.isClosedEmbedding.isClosed_range.closure_eq]
    exact hd y

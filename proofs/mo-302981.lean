import OMAStatements.S_mo_302981

open OMA.S_mo_302981

theorem OMA.solution : type_of% @OMA.S_mo_302981.main := by
  intro 𝕜 _ H K _ _ _ _ _ _ T
  haveI : CompleteSpace (LinearMap.ker (T : H →ₗ[𝕜] K)) := T.isClosed_ker.completeSpace_coe
  refine ⟨LinearMap.ker (T : H →ₗ[𝕜] K), inferInstance, inferInstance, inferInstance,
    (LinearMap.ker (T : H →ₗ[𝕜] K)).subtypeL, ?_, ?_, ?_⟩
  · ext x
    simp
  · refine ContinuousLinearMap.ext fun x => ext_inner_right 𝕜 fun y => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    simp
  · intro X _ _ _ f hf
    have hmem : ∀ x, f x ∈ LinearMap.ker (T : H →ₗ[𝕜] K) := by
      intro x
      have := congrArg (fun F : X →L[𝕜] K => F x) hf
      simpa using this
    refine ⟨f.codRestrict (LinearMap.ker (T : H →ₗ[𝕜] K)) hmem, ?_, ?_⟩
    · ext x
      rfl
    · intro g hg
      ext x
      have := congrArg (fun F : X →L[𝕜] H => F x) hg
      simpa using this

import OMAStatements.S_mo_302981
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302981.main := by
  intro 𝕜 _ H K _ _ _ _ _ _ T
  let Lk : Submodule 𝕜 H := LinearMap.ker (T : H →ₗ[𝕜] K)
  haveI : CompleteSpace Lk := (ContinuousLinearMap.isClosed_ker T).completeSpace_coe
  refine ⟨Lk, inferInstance, inferInstance, inferInstance, Lk.subtypeL, ?_, ?_, ?_⟩
  · ext x
    simpa using x.2
  · rw [Submodule.adjoint_subtypeL]
    ext x
    simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  · intro X _ _ _ f hf
    have hmem : ∀ x, f x ∈ Lk := by
      intro x
      show f x ∈ LinearMap.ker (T : H →ₗ[𝕜] K)
      rw [LinearMap.mem_ker]
      have := congrArg (fun h => h x) hf
      simpa using this
    refine ⟨f.codRestrict Lk hmem, ?_, ?_⟩
    · ext x; rfl
    · intro g hg
      ext x
      have := congrArg (fun h => h x) hg
      simpa using this

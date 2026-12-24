import OMAStatements.S_mo_151909

open OMA.S_mo_151909

theorem OMA.solution : type_of% @OMA.S_mo_151909.main := by
  intro E _ _ _ H _ Ψ
  let k := (InnerProductSpace.toDual ℂ H).symm Ψ
  have hrep (f : H) : Ψ f = @inner ℂ _ _ k f :=
    InnerProductSpace.toDual_symm_apply.symm
  refine ⟨k, ⟨hrep, ?_⟩, ?_⟩
  · intro f
    rw [hrep]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := H) k f
  · intro y hy
    apply (InnerProductSpace.toDual ℂ H).injective
    apply ContinuousLinearMap.ext
    intro f
    simpa only [InnerProductSpace.toDual_apply_apply] using (hy.1 f).symm.trans (hrep f)

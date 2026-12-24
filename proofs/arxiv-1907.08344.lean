import OMAStatements.S_arxiv_1907_08344

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_08344.main := by
  intro R _ _ _ I _ N
  set J := IsLocalRing.maximalIdeal R ^ N
  let f : R →ₗ[R] (R ⧸ I) × (R ⧸ J) := (Submodule.mkQ I).prod (Submodule.mkQ J)
  have hker : LinearMap.ker f = I ⊓ J := by
    ext x
    simp [f]
  let g : (R ⧸ (I ⊓ J)) →ₗ[R] (R ⧸ I) × (R ⧸ J) := Submodule.liftQ (I ⊓ J) f hker.ge
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ hker.le
  calc Module.length R (R ⧸ (I ⊓ J)) ≤ Module.length R ((R ⧸ I) × (R ⧸ J)) :=
        Module.length_le_of_injective g hg
    _ = _ := Module.length_prod R _ _

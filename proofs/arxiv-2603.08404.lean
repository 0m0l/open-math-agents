import OMAStatements.S_arxiv_2603_08404

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08404.main := by
  intro E F G _ _ _ _ _ _ _ _ _ f g k ℓ μ hgf hF
  dsimp only
  have hle : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hgf, LinearMap.zero_apply]
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range f).comap (LinearMap.ker g).subtype)
  have h3 : Module.finrank ℝ ((LinearMap.range f).comap (LinearMap.ker g).subtype) =
      Module.finrank ℝ (LinearMap.range f) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  omega

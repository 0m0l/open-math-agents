import OMAStatements.S_mo_413454

theorem OMA.solution : type_of% @OMA.S_mo_413454.main := by
  intro K _ V _ _ φ hφ
  let L := Submodule.span K ({φ} : Set (Module.Dual K V))
  have hmem : φ ∈ L := Submodule.subset_span (Set.mem_singleton φ)
  let evalMap : V →ₗ[K] Module.Dual K L :=
    { toFun := fun v =>
        { toFun := fun ψ => ψ.1 v
          map_add' := fun ψ₁ ψ₂ => rfl
          map_smul' := fun c ψ => rfl }
      map_add' := fun v₁ v₂ => by
        ext ψ
        exact map_add ψ.1 v₁ v₂
      map_smul' := fun c v => by
        ext ψ
        exact map_smul ψ.1 c v }
  have hker : LinearMap.ker evalMap = LinearMap.ker φ := by
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro hv
      have h0 : evalMap v ⟨φ, hmem⟩ = 0 := by rw [hv]; rfl
      exact h0
    · intro hv
      ext ⟨ψ, hψ⟩
      rw [Submodule.mem_span_singleton] at hψ
      rcases hψ with ⟨c, rfl⟩
      show (c • φ) v = 0
      simp [hv]
  have hsurj : Function.Surjective evalMap := by
    intro α
    have hex : ∃ v : V, φ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ (LinearMap.ext h)
    rcases hex with ⟨v₀, hv₀⟩
    refine ⟨(α ⟨φ, hmem⟩ * (φ v₀)⁻¹) • v₀, ?_⟩
    ext ⟨ψ, hψ⟩
    rw [Submodule.mem_span_singleton] at hψ
    rcases hψ with ⟨c, rfl⟩
    have hψ_eq : (⟨c • φ, hψ⟩ : L) = c • ⟨φ, hmem⟩ := rfl
    rw [hψ_eq]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    change c * (α ⟨φ, hmem⟩ * (φ v₀)⁻¹ * φ v₀) = c * α ⟨φ, hmem⟩
    field_simp [hv₀]
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective evalMap hsurj)⟩

import OMAStatements.S_mo_121765

theorem OMA.solution : type_of% @OMA.S_mo_121765.main := by
  intro k K _ _ _ A _ _ N _ hN
  have hle : ∀ σ : K ≃ₐ[k] K, N ≤ N.comap (DistribMulAction.toAddMonoidHom A σ) :=
    fun σ x hx => hN σ x hx
  let qmap : (K ≃ₐ[k] K) → (A ⧸ N →+ A ⧸ N) := fun σ =>
    QuotientAddGroup.map N N (DistribMulAction.toAddMonoidHom A σ) (hle σ)
  letI : SMul (K ≃ₐ[k] K) (A ⧸ N) := ⟨fun σ y => qmap σ y⟩
  let instDMA : DistribMulAction (K ≃ₐ[k] K) (A ⧸ N) :=
    { one_smul := fun y => by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N y
        change QuotientAddGroup.mk' N ((1 : K ≃ₐ[k] K) • x) = QuotientAddGroup.mk' N x
        rw [one_smul]
      mul_smul := fun σ τ y => by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N y
        change QuotientAddGroup.mk' N ((σ * τ) • x) = QuotientAddGroup.mk' N (σ • (τ • x))
        rw [mul_smul]
      smul_zero := fun σ => (qmap σ).map_zero
      smul_add := fun σ y₁ y₂ => (qmap σ).map_add y₁ y₂ }
  refine ⟨A ⧸ N, inferInstance, instDMA, QuotientAddGroup.mk' N,
    QuotientAddGroup.mk'_surjective N, QuotientAddGroup.ker_mk' N, ?_⟩
  intro σ x
  rfl

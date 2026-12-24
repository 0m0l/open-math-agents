import OMAStatements.S_mo_439157

theorem OMA.solution : type_of% @OMA.S_mo_439157.main := by
  refine ⟨?_, ?_⟩
  · intro F _ I hI
    exact (Ideal.eq_bot_or_top I).resolve_left hI
  · intro H E₂₀ E₀₁ E₁₁ E₀₂ _ _ _ _ _ F₁ F₂ hF₂₁ d₂ e₀₂ e₁₁ e₂₀ h01 h11 h02
    have hrange : LinearMap.range d₂ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x 0, map_zero]
    have hmkQ_bij : Function.Bijective (Submodule.mkQ (LinearMap.range d₂)) := by
      constructor
      · intro x y hxy
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hrange,
          Submodule.mem_bot] at hxy
        exact sub_eq_zero.mp hxy
      · exact Submodule.mkQ_surjective _
    have hF₁_top : F₁ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hq : Submodule.Quotient.mk (p := F₁) x = 0 := by
        apply e₀₂.injective
        exact Subsingleton.elim _ _
      exact (Submodule.Quotient.mk_eq_zero F₁).mp hq
    have hF₂_eq_F₁ : F₂ = F₁ := by
      apply le_antisymm hF₂₁
      intro x hx
      have hq : Submodule.Quotient.mk (p := F₂.comap F₁.subtype) ⟨x, hx⟩ = 0 := by
        apply e₁₁.injective
        exact Subsingleton.elim _ _
      exact (Submodule.Quotient.mk_eq_zero (F₂.comap F₁.subtype)).mp hq
    have hF₂_top : F₂ = ⊤ := hF₂_eq_F₁.trans hF₁_top
    have hsub_bij : Function.Bijective F₂.subtype := by
      refine ⟨Subtype.val_injective, fun x => ⟨⟨x, hF₂_top ▸ Submodule.mem_top⟩, rfl⟩⟩
    exact hsub_bij.comp (e₂₀.bijective.comp hmkQ_bij)

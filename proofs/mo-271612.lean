import OMAStatements.S_mo_271612

theorem OMA.solution : type_of% @OMA.S_mo_271612.main := by
  intro K V₀ V₁ V₂ V₃ V₄ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro d₀ d₁ d₂ d₃ hinj h₀₁ h₁₂ _ _ h₀ h₁ h₂ _ _
  have hk := LinearMap.finrank_range_of_inj hinj
  rw [h₀₁, h₀] at hk
  have hr₁ := d₁.finrank_range_add_finrank_ker
  rw [hk, h₁] at hr₁
  have hr₂ := d₂.finrank_range_add_finrank_ker
  rw [← h₁₂, h₂] at hr₂
  exact ⟨hk, by omega, by omega⟩

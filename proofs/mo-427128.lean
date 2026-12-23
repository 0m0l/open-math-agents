import OMAStatements.S_mo_427128

open CategoryTheory OMA.S_mo_427128

theorem OMA.solution : type_of% @OMA.S_mo_427128.main := by
  intro C _ X I₁ I₂ f₁ f₂ hf₁ hf₂ hI₁ hI₂
  haveI : Mono f₁ := hf₁.1
  haveI : Mono f₂ := hf₂.1
  obtain ⟨g, hg⟩ := hI₂.factors f₂ f₁
  have hg_mono : Mono g := hf₁.2 g (by rwa [hg])
  haveI : Mono g := hg_mono
  obtain ⟨h, hh⟩ := hI₁.factors (𝟙 I₁) g
  have hf2h : f₂ ≫ h = f₁ := by
    rw [← hg, Category.assoc, hh, Category.comp_id]
  have hh_mono : Mono h := hf₂.2 h (by rwa [hf2h])
  haveI : Mono h := hh_mono
  have hhg : h ≫ g = 𝟙 I₂ := by
    apply (cancel_mono h).mp
    rw [Category.assoc, hh, Category.comp_id, Category.id_comp]
  exact ⟨⟨g, h, hh, hhg⟩, hg⟩

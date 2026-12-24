import OMAStatements.S_mo_427128
import Mathlib

-- Problem: mo-427128
-- Upstream: https://mathoverflow.net/questions/427128
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_427128.main := by
  intro C inst X I₁ I₂ f₁ f₂ h₁ h₂ i₁ i₂
  have : Mono f₁ := h₁.1
  obtain ⟨g, hg⟩ := Injective.factors f₂ f₁
  have : Mono g := h₁.2 g (hg.symm ▸ h₂.1)
  obtain ⟨r, hr⟩ := Injective.factors (𝟙 I₁) g
  have hf : f₂ ≫ r = f₁ := by rw [← hg, Category.assoc, hr, Category.comp_id]
  have : Mono r := h₂.2 r (hf.symm ▸ h₁.1)
  have hrg : r ≫ g = 𝟙 I₂ := by
    apply (cancel_mono r).mp
    rw [Category.assoc, hr, Category.comp_id, Category.id_comp]
  exact ⟨⟨g, r, hr, hrg⟩, hg⟩

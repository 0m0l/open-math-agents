import OMAStatements.S_mo_420295
import Mathlib

open CategoryTheory CategoryTheory.Abelian in
theorem OMA.solution : type_of% @OMA.S_mo_420295.main := by
  intro R _ s hs k φ
  have := hs.epi_g
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hs k (Ext.mk₀ φ) _ h
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective s.X₂ k).2 x₂
    refine ⟨ψ, ?_⟩
    rw [Ext.mk₀_comp_mk₀] at hx₂
    exact (Ext.mk₀_bijective _ _).1 hx₂
  · rintro ⟨ψ, rfl⟩
    rw [← Ext.mk₀_comp_mk₀]
    exact hs.extClass_comp_assoc _
  · intro ψ₀ h₀ ψ h
    have hk : s.f ≫ (ψ - ψ₀) = 0 := by
      rw [Preadditive.comp_sub, h, h₀, sub_self]
    obtain ⟨θ, hθ⟩ := hs.exact.desc' (ψ - ψ₀) hk
    refine ⟨θ, ?_, ?_⟩
    · simp only [hθ, add_sub_cancel]
    · intro θ' hθ'
      apply (cancel_epi s.g).1
      rw [hθ]
      rw [hθ', add_sub_cancel_left]

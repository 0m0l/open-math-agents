import OMAStatements.S_mo_404184
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_404184

theorem OMA.solution : type_of% @OMA.S_mo_404184.main := by
  intro k A _ _ _ m
  refine ⟨?_, ?_, ?_⟩
  · intro d
    constructor
    · intro h a b
      have := h a b
      unfold gerstenhaber10 at this
      exact (sub_eq_zero.mp this).symm
    · intro h a b
      unfold gerstenhaber10
      rw [h a b, sub_self]
  · intro d₁ d₂ h₁ h₂ a b
    have e₁ : ∀ a b, d₁ (m a b) = m (d₁ a) b + m a (d₁ b) := fun a b =>
      (sub_eq_zero.mp (h₁ a b)).symm
    have e₂ : ∀ a b, d₂ (m a b) = m (d₂ a) b + m a (d₂ b) := fun a b =>
      (sub_eq_zero.mp (h₂ a b)).symm
    unfold gerstenhaber10 commBracket
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, e₁, e₂,
      map_add]
    abel
  · intro d₁ d₂ d₃
    ext x
    simp only [commBracket, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      map_sub, LinearMap.zero_apply]
    abel

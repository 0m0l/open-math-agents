import OMAStatements.S_mo_350049
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_350049.main := by
  intro F₁ F₂ _ _ _ _
  classical
  constructor
  · rintro ⟨e⟩
    have h1 : Fintype.card F₁ˣ = Fintype.card F₂ˣ := Fintype.card_congr e.toEquiv
    rw [Fintype.card_units, Fintype.card_units] at h1
    have h2 : Fintype.card F₁ = Fintype.card F₂ := by
      have := Fintype.one_lt_card (α := F₁)
      have := Fintype.one_lt_card (α := F₂)
      omega
    exact ⟨FiniteField.ringEquivOfCardEq h2⟩
  · rintro ⟨e⟩
    exact ⟨Units.mapEquiv e.toMulEquiv⟩

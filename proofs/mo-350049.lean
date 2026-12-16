import OMAStatements.S_mo_350049
import Mathlib

namespace OMA.MO350049

open OMA.S_mo_350049

open OMA.S_mo_350049

theorem main' : 
    ∀ (F₁ F₂ : Type) [Field F₁] [Fintype F₁] [Field F₂] [Fintype F₂],
      Nonempty (F₁ˣ ≃* F₂ˣ) ↔ Nonempty (F₁ ≃+* F₂)
    := by
  intro F₁ F₂ _ _ _ _
  constructor
  · rintro ⟨e⟩
    classical
    have h1 : Fintype.card F₁ˣ = Fintype.card F₂ˣ := Fintype.card_congr e.toEquiv
    rw [Fintype.card_units, Fintype.card_units] at h1
    have h2 : 0 < Fintype.card F₁ := Fintype.card_pos
    have h3 : 0 < Fintype.card F₂ := Fintype.card_pos
    have h4 : Fintype.card F₁ = Fintype.card F₂ := by omega
    exact ⟨FiniteField.ringEquivOfCardEq h4⟩
  · rintro ⟨e⟩
    exact ⟨Units.mapEquiv e.toMulEquiv⟩

end OMA.MO350049

theorem OMA.solution : type_of% @OMA.S_mo_350049.main := by
  exact OMA.MO350049.main'

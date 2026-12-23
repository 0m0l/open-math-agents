import OMAStatements.S_mo_421221
import Mathlib.SetTheory.Cardinal.Ordinal

open OMA.S_mo_421221

theorem OMA.solution : type_of% @OMA.S_mo_421221.main := by
  intro γ δ
  constructor
  · rintro hle ⟨κ, hlt, hκγ⟩
    have hκcard : κ ≤ γ.card := by
      simpa [Cardinal.card_ord] using Ordinal.card_le_card hκγ
    have hκδ : κ.ord ≤ δ := Cardinal.ord_le.2 (hκcard.trans hle)
    exact not_lt_of_ge hκδ hlt
  · intro hno
    by_contra hlt
    rw [not_le] at hlt
    exact hno ⟨γ.card, Cardinal.lt_ord.2 hlt, Cardinal.ord_le.2 le_rfl⟩

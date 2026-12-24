import OMAStatements.S_mo_421221

open OMA.S_mo_421221

theorem OMA.solution : type_of% @OMA.S_mo_421221.main := by
  intro γ δ
  constructor
  · intro h hex
    obtain ⟨κ, hδ, hγ⟩ := hex
    exact (not_lt_of_ge ((Cardinal.ord_le.mp hγ).trans h)) (Cardinal.lt_ord.mp hδ)
  · intro h
    by_contra! hlt
    exact h ⟨γ.card, Cardinal.lt_ord.mpr hlt, Cardinal.ord_card_le γ⟩

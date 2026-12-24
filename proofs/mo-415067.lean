import OMAStatements.S_mo_415067

-- A generator a would make i ↦ φ i a injective (AlgHom.ext_of_adjoin_eq_top), so n ≤ card κ < n.
theorem OMA.solution : type_of% @OMA.S_mo_415067.main := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h φ hinj ⟨a, ha⟩ =>
  ((Fintype.card_le_of_injective (φ · a) fun _ _ e => hinj (AlgHom.ext_of_adjoin_eq_top ha fun _ hx => hx ▸ e)).trans_lt h).ne (Fintype.card_fin _)

import OMAStatements.S_mo_506997

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506997.main) := by
  rintro ⟨φ₁, φ₂, h⟩
  have hc : Nat.card (Multiplicative (ZMod 2)) = 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  rw [Nat.card_congr (SemidirectProduct.equivProd (φ := φ₂)), Nat.card_prod,
      Nat.card_congr (SemidirectProduct.equivProd (φ := φ₁)), Nat.card_prod,
      hc, Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin] at h
  exact (by decide : Nat.factorial 5 / 2 * 2 * 2 ≠ 14400) h

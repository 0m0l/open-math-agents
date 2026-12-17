import OMAStatements.S_mo_455676

theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child
  dsimp only
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin m => child i = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
  exact ⟨h, fun hn => by omega⟩

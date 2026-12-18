import OMAStatements.S_mo_513086
open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_513086.main := by
  rintro C _ P _ z h X Y ⟨f⟩
  by_contra hn
  rcases h with ⟨d, hd, hp⟩ | ⟨d, hd, hp⟩
  · exact (hp X Y hn).not_ge (hd Y ▸ leOfHom (d.map (show (X,Y) ⟶ (Y,Y) from ⟨f, 𝟙 Y⟩)))
  · apply (hp X Y hn).not_ge
    rw [← hd X]
    exact leOfHom (d.map (show (X,X) ⟶ (X,Y) from ⟨𝟙 X, f⟩).op)

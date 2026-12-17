import OMAStatements.S_mo_132646
open CategoryTheory MonoidalCategory
theorem OMA.solution : type_of% @OMA.S_mo_132646.main := by
  rintro V D _ _ _ _ _ _ F G U ⟨a⟩ ⟨b⟩ A
  let c := a.comp ((Closed.adj (X := A)).comp b)
  let d := Closed.adj (X := G.obj A)
  constructor <;> rintro ⟨e⟩
  · exact ⟨d.rightAdjointUniq (c.ofNatIsoLeft e.symm)⟩
  · exact ⟨d.leftAdjointUniq (c.ofNatIsoRight e.symm)⟩

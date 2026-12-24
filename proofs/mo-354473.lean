import OMAStatements.S_mo_354473

open OMA.S_mo_354473
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_354473.main := by
  constructor
  · intro G H _ _
    exact ⟨(SingleObj.mapHom G H).symm⟩
  · intro P Q _ _
    exact ⟨OrderHom.equivFunctor.symm⟩

import OMAStatements.S_mo_63172

open OMA.S_mo_63172

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_63172.main := by
  intro C _ J _ F c
  constructor
  · rintro ⟨h⟩ X
    exact ⟨(Cone.isLimitCoyonedaEquiv c h) (Opposite.op X)⟩
  · intro h
    exact ⟨(Cone.isLimitCoyonedaEquiv c).symm (fun X => (h X.unop).some)⟩

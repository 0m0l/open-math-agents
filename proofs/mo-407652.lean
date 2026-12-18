import OMAStatements.S_mo_407652

open OMA.S_mo_407652

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_407652.main := by
  intro C _ J U A _ _ _
  exact ⟨Adjunction.restrictFullyFaithful
    (((Over.forget U).op.lanAdjunction A).comp (sheafificationAdjunction J A))
    (fullyFaithfulSheafToPresheaf (J.over U) A)
    (Functor.FullyFaithful.id (Sheaf J A))
    (Functor.rightUnitor _).symm
    (Functor.leftUnitor _ ≪≫
      ((Over.forget U).sheafPushforwardContinuousCompSheafToPresheafIso A (J.over U) J).symm)⟩

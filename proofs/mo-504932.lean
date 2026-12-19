import OMAStatements.S_mo_504932

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_504932.main := by
  intro C _ D _ F hF
  have hE : ∀ X : Cᵒᵖ, (coyoneda (C := D)).essImage (F.obj X) := by
    intro X
    obtain ⟨Y, ⟨e⟩⟩ := hF X
    exact ⟨Opposite.op Y, ⟨e⟩⟩
  refine ⟨?_, ?_⟩
  · let G' : Cᵒᵖ ⥤ Dᵒᵖ := Functor.essImage.liftFunctor F coyoneda hE
    refine ⟨G'.unop, ⟨?_⟩⟩
    exact Functor.isoWhiskerRight (Functor.unopOpIso G') coyoneda ≪≫
      Functor.essImage.liftFunctorCompIso F coyoneda hE
  · rintro G G' ⟨e⟩ ⟨e'⟩
    exact ⟨(NatIso.removeOp (Functor.fullyFaithfulCancelRight coyoneda (e ≪≫ e'.symm))).symm⟩

import OMAStatements.S_mo_426657

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_426657.main := by
  intro C inst F hi ht hp
  constructor
  · let L : C → Grothendieck F := fun c => ⟨c, ⊥_ (F.obj c)⟩
    let I (c d : C) (f : c ⟶ d) :=
      IsInitial.isInitialObj (F.map f).toFunctor (⊥_ (F.obj c)) initialIsInitial
    let e (c : C) (Y : Grothendieck F) : (L c ⟶ Y) ≃ (c ⟶ Y.base) :=
      { toFun := fun f => f.base
        invFun := fun f => ⟨f, (I c Y.base f).to Y.fiber⟩
        left_inv := fun f => Grothendieck.ext _ _ rfl ((I c Y.base f.base).hom_ext _ _)
        right_inv := fun _ => rfl }
    have adj := Adjunction.adjunctionOfEquivLeft (G := Grothendieck.forget F)
      (F_obj := L) e (fun _ _ _ _ _ => rfl)
    exact ⟨_, fun c => ⟨rfl, ⟨initialIsInitial⟩⟩, ⟨adj⟩⟩
  · let R : C → Grothendieck F := fun c => ⟨c, ⊤_ (F.obj c)⟩
    let e (X : Grothendieck F) (c : C) : (X.base ⟶ c) ≃ (X ⟶ R c) :=
      { toFun := fun f => ⟨f, terminal.from _⟩
        invFun := fun f => f.base
        left_inv := fun _ => rfl
        right_inv := fun f => Grothendieck.ext _ _ rfl (terminalIsTerminal.hom_ext _ _) }
    have adj := Adjunction.adjunctionOfEquivRight (F := Grothendieck.forget F)
      (G_obj := R) e (fun _ _ _ _ _ => Grothendieck.ext _ _ rfl
        (terminalIsTerminal.hom_ext _ _))
    exact ⟨_, fun c => ⟨rfl, ⟨terminalIsTerminal⟩⟩, ⟨adj⟩⟩

import OMAStatements.S_mo_323409

open CategoryTheory

private def isotropyFunctor {G : Type} [Groupoid.{0} G] (x : G) :
    SingleObj (Aut x) ⥤ G where
  obj _ := x
  map f := (f : Aut x).hom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_323409.main := by
  intro G _ hne
  have hback : (∀ x y : G, Nonempty (x ⟶ y)) → ∀ x : G, Nonempty (SingleObj (Aut x) ≌ G) := by
    intro htrans x
    let F : SingleObj (Aut x) ⥤ G := isotropyFunctor x
    have : F.Faithful :=
      { map_injective := fun {X Y} {f g} hfg => by
          cases X; cases Y
          exact Iso.ext hfg }
    have : F.Full :=
      { map_surjective := fun {X Y} f => by
          cases X; cases Y
          exact ⟨(Groupoid.isoEquivHom x x).symm f, rfl⟩ }
    have : F.EssSurj :=
      { mem_essImage := fun y => by
          obtain ⟨f⟩ := htrans x y
          exact ⟨SingleObj.star (Aut x), ⟨(Groupoid.isoEquivHom x y).symm f⟩⟩ }
    have : F.IsEquivalence := {}
    exact ⟨F.asEquivalence⟩
  refine ⟨?_, hback⟩
  constructor
  · rintro ⟨H, _, ⟨e⟩⟩ x y
    have hx : x ≅ e.functor.obj (e.inverse.obj x) := (e.counitIso.app x).symm
    have hy : e.functor.obj (e.inverse.obj y) ≅ y := e.counitIso.app y
    have hstar : e.inverse.obj x = e.inverse.obj y := Subsingleton.elim _ _
    have hmid : e.functor.obj (e.inverse.obj x) ≅ e.functor.obj (e.inverse.obj y) :=
      eqToIso (congrArg e.functor.obj hstar)
    exact ⟨(hx.trans (hmid.trans hy)).hom⟩
  · intro htrans
    obtain ⟨x⟩ := hne
    exact ⟨Aut x, inferInstance, hback htrans x⟩

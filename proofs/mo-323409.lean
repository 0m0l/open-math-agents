import OMAStatements.S_mo_323409

open OMA.S_mo_323409
open CategoryTheory

namespace OMA.P_mo_323409

theorem hasEquivalence {G : Type} [Groupoid.{0} G]
    (transitive : ∀ x y : G, Nonempty (x ⟶ y)) (x : G) :
    Nonempty (SingleObj (Aut x) ≌ G) := by
  let F := SingleObj.functor (Aut.toEnd x)
  letI : F.IsEquivalence :=
    { faithful := ⟨by
        intro X Y f g h
        exact Iso.ext h⟩
      full := ⟨by
        intro X Y f
        change x ⟶ x at f
        exact ⟨asIso f, rfl⟩⟩
      essSurj := ⟨fun y => by
        obtain ⟨f⟩ := transitive x y
        exact ⟨SingleObj.star (Aut x), ⟨(asIso f : x ≅ y)⟩⟩⟩ }
  exact ⟨F.asEquivalence⟩

end OMA.P_mo_323409

theorem OMA.solution : type_of% @OMA.S_mo_323409.main := by
  intro G _ hG
  refine ⟨⟨?_, ?_⟩, OMA.P_mo_323409.hasEquivalence⟩
  · rintro ⟨H, _, ⟨e⟩⟩ x y
    have f : e.inverse.obj x ⟶ e.inverse.obj y := (1 : H)
    exact ⟨(e.counitIso.app x).inv ≫ e.functor.map f ≫ (e.counitIso.app y).hom⟩
  · intro transitive
    obtain ⟨x⟩ := hG
    exact ⟨Aut x, inferInstance, OMA.P_mo_323409.hasEquivalence transitive x⟩

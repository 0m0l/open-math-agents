import OMAStatements.S_mo_318996

open CategoryTheory CategoryTheory.Limits OMA.S_mo_318996

namespace Counterexample318996

abbrev I := Discrete (ULift.{1} Bool)
abbrev C := Iᵒᵖ ⥤ Type 1

def X : C :=
  (Discrete.opposite (ULift.{1} Bool)).functor ⋙
    Discrete.functor (fun i => ULift.{1} (PLift (i.down = true)))

def Y : C := (Functor.const Iᵒᵖ).obj (ULift.{1} Bool)

def arrow (b : Bool) : X ⟶ Y where
  app _ := TypeCat.ofHom (fun _ => ULift.up b)
  naturality _ _ _ := by rfl

lemma distinct : arrow false ≠ arrow true := by
  intro h
  have he : false = true := congrArg
    (fun f : X ⟶ Y => (f.app (Opposite.op ⟨⟨true⟩⟩) ⟨⟨rfl⟩⟩).down) h
  cases he

lemma emptyHom (f : Y ⟶ X) : False := by
  have he : false = true := (f.app (Opposite.op ⟨⟨false⟩⟩) ⟨true⟩).down.down
  cases he

lemma impossible (M : MaterialUniverse) (e : M.Obj ≌ C) : False := by
  have noElement (x : Elements M.mem (e.inverse.obj X).asSet) : False := by
    let f : MaterialUniverse.Hom (e.inverse.obj Y) (e.inverse.obj X) :=
      ⟨fun _ => x, M.constant _ x⟩
    exact emptyHom (e.inverse.preimage (X := Y) (Y := X) f)
  apply distinct
  apply e.inverse.map_injective
  change (e.inverse.map (arrow false) : MaterialUniverse.Hom _ _) = _
  apply Subtype.ext
  funext x
  exact (noElement x).elim

end Counterexample318996

open Counterexample318996

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_318996.main) := by
  intro h
  obtain ⟨M, ⟨e⟩⟩ := h C inferInstance
    (cartesianClosedFunctorToTypes.{1,1,1} (C := Iᵒᵖ)) inferInstance
  exact impossible M e

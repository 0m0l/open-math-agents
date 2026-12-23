import OMAStatements.S_mo_352712
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open Bicategory OMA.S_mo_352712
open scoped Pseudofunctor.StrongTrans

theorem OMA.solution : type_of% @OMA.S_mo_352712.main := by
  intro C _ D _ F G a b
  let I := cells a b
  let H := endDiagram a b
  let J := WalkingMulticospan (incidence C)
  have projection_naturality {i j : J} (f : i ⟶ j) (x : end_ H) :
      I.multicospan.map f (end_.π H i x) = end_.π H j x :=
    congrArg (fun (g : end_ H ⟶ I.multicospan.obj j) => g x) (end_.condition H f)
  let fromEnd (x : end_ H) : StrongTrans.Modification a b :=
    { app X := (end_.π H (.left X) x).down
      naturality := by
        intro X Y f
        let edge : (OMA.S_mo_352712.incidence C).R := ⟨X, Y, f⟩
        have hs := projection_naturality (WalkingMulticospan.Hom.snd edge) x
        have ht := projection_naturality (WalkingMulticospan.Hom.fst edge) x
        exact congrArg ULift.down (hs.trans ht.symm) }
  let value (m : StrongTrans.Modification a b) (j : J) : (H.obj (Opposite.op j)).obj j :=
    match j with
    | .left X => ⟨m.app X⟩
    | .right f => I.fst f ⟨m.app f.1⟩
  let leg (m : StrongTrans.Modification a b) (j : J) :
      PUnit ⟶ (H.obj (Opposite.op j)).obj j :=
    TypeCat.ofHom fun _ => value m j
  have compatible (m : StrongTrans.Modification a b) ⦃i j : J⦄ (f : i ⟶ j) :
      leg m i ≫ (H.obj (Opposite.op i)).map f =
        leg m j ≫ (H.map f.op).app j := by
    apply TypeCat.homEquiv.injective
    funext x
    change WalkingMulticospan.Hom i j at f
    cases f with
    | id => rfl
    | fst => rfl
    | snd f => exact congrArg ULift.up (m.naturality f.2.2)
  let toEnd (m : StrongTrans.Modification a b) : end_ H :=
    end_.lift (F := H) (leg m) (compatible m) PUnit.unit
  have toEnd_projection (m : StrongTrans.Modification a b) (j : J) :
      end_.π H j (toEnd m) = value m j :=
    congrArg (fun (g : PUnit ⟶ (H.obj (Opposite.op j)).obj j) => g PUnit.unit)
      (end_.lift_π (F := H) (leg m) (compatible m) j)
  have end_ext (x y : end_ H) (h : ∀ j : J, end_.π H j x = end_.π H j y) : x = y := by
    have hconst : TypeCat.ofHom (fun _ : PUnit => x) = TypeCat.ofHom (fun _ : PUnit => y) :=
      end_.hom_ext (F := H) fun j => TypeCat.homEquiv.injective (funext fun _ => h j)
    exact congrArg (fun (g : PUnit ⟶ end_ H) => g PUnit.unit) hconst
  refine ⟨⟨toEnd, fromEnd, ?_, ?_⟩, ?_⟩
  · intro m
    apply StrongTrans.Modification.ext
    funext X
    exact congrArg ULift.down (toEnd_projection m (.left X))
  · intro x
    apply end_ext
    intro j
    rw [toEnd_projection]
    cases j with
    | left X => rfl
    | right f => exact projection_naturality (WalkingMulticospan.Hom.fst f) x
  · intro m X
    exact toEnd_projection m (.left X)

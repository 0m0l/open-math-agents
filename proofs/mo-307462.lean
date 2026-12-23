import OMAStatements.S_mo_307462
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.S_mo_307462_endtriv (b : Bool)
    (α : End ((evaluation (Discrete Bool) Type).obj ⟨b⟩)) : α = 𝟙 _ := by
  apply NatTrans.ext
  funext X
  ext x
  let Y : Discrete Bool ⥤ Type := Discrete.functor (fun c : Bool => {_u : Unit // c = b})
  let η : Y ⟶ X := Discrete.natTrans (fun c => match c with
    | ⟨c⟩ => TypeCat.ofHom (fun (h : {_u : Unit // c = b}) =>
        (h.2.symm ▸ x : X.obj ⟨c⟩)))
  have h1 := NatTrans.naturality_apply α η (⟨(), rfl⟩ : {_u : Unit // b = b})
  have h2 : α.app Y (⟨(), rfl⟩ : {_u : Unit // b = b}) = ⟨(), rfl⟩ :=
    Subsingleton.elim (α := {_u : Unit // b = b}) _ _
  rw [h2] at h1
  exact h1

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_307462.main := by
  refine ⟨Discrete Bool ⥤ Type, inferInstance, (evaluation (Discrete Bool) Type).obj ⟨true⟩,
    (evaluation (Discrete Bool) Type).obj ⟨false⟩, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⟨?_⟩, ⟨fun i => ?_⟩⟩
  · exact { toFun := fun _ => 1, invFun := fun _ => 1,
            left_inv := fun a => (OMA.S_mo_307462_endtriv true a).symm,
            right_inv := fun a => (OMA.S_mo_307462_endtriv false a).symm,
            map_mul' := fun _ _ => (mul_one 1).symm }
  · let X : Discrete Bool ⥤ Type := Discrete.functor (fun c : Bool => {_u : Unit // c = true})
    have := (i.hom.app X (⟨(), rfl⟩ : {_u : Unit // true = true})).2
    exact Bool.false_ne_true this

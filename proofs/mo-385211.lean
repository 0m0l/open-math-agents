import OMAStatements.S_mo_385211

open OMA.S_mo_385211

open CategoryTheory AlgebraicGeometry

namespace OMA.P_mo_385211

def zeroHom (A B : UnitlessCommRing) : A ⟶ B :=
  show A.carrier →ₙ+* B.carrier from
  { toFun := fun _ => 0
    map_mul' := fun _ _ => by simp
    map_zero' := rfl
    map_add' := fun _ _ => by simp }

end OMA.P_mo_385211

theorem OMA.solution : type_of% @OMA.S_mo_385211.main := by
  rintro ⟨e⟩
  have key : ∀ (X Y : Scheme), (X ⟶ Y) → Nonempty X → Nonempty Y := fun X Y f ⟨x⟩ => ⟨f.base.hom x⟩
  let X := Spec (CommRingCat.of (ULift ℤ))
  let Y : Scheme := ∅
  let z : e.functor.obj X ⟶ e.functor.obj Y :=
    (OMA.P_mo_385211.zeroHom (e.functor.obj Y).unop (e.functor.obj X).unop).op
  let f : X ⟶ Y := e.unitIso.hom.app X ≫ e.inverse.map z ≫ e.unitIso.inv.app Y
  have hx : Nonempty X := inferInstanceAs (Nonempty (PrimeSpectrum (ULift ℤ)))
  obtain ⟨y⟩ := key X Y f hx
  exact (IsEmpty.false y : False)

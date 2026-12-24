import Mathlib

/-!
# Base change of the category fibred in groupoids
Source: https://mathoverflow.net/questions/486421

Yes. The base change over X is the category of pairs of an object z and
a lift of its map to X through X'. (In the Stacks 2-fibre product
Z ×_X X', with X and X' the categories Sch/X and Sch/X', the fibres of Sch/X are
sets, so the comparison isomorphism is an equality and the 2-fibre product is
isomorphic to this category of pairs; this identification is argued, not
formalized.) The presheaf of lifts is represented
in the slice over X and pulled back along the functor from Z. Mathlib's
category of elements is covariant, so we take its opposite for this
presheaf. The projection is fibred and every arrow is strongly Cartesian.
This is the standard all-arrows-Cartesian form of a category fibred in
groupoids. The comments suggest using slices but contain no proof.
-/

namespace OMA.S_mo_486421

open CategoryTheory AlgebraicGeometry

def fibredInGroupoids {C D : Type*} [Category C] [Category D] (p : C ⥤ D) : Prop :=
  p.IsFibered ∧ ∀ {x y : C} (h : x ⟶ y), p.IsStronglyCartesian (p.map h) h

def lifts {Z : Type*} [Category Z] {S : Scheme} {X X' : Over S}
    (F : Z ⥤ Over X) (f : X' ⟶ X) :=
  F.op ⋙ yoneda.obj (Over.mk f)

def projection {Z : Type*} [Category Z] {S : Scheme} {X X' : Over S}
    (F : Z ⥤ Over X) (f : X' ⟶ X) : (lifts F f).Elementsᵒᵖ ⥤ Z :=
  (CategoryOfElements.π (lifts F f)).leftOp

theorem main : ∀ {S : Scheme} {X X' : Over S} (f : X' ⟶ X)
    {Z : Type*} [Category Z] (F : Z ⥤ Over X),
    fibredInGroupoids (F ⋙ Over.forget X) → fibredInGroupoids (projection F f) := by
  sorry

end OMA.S_mo_486421

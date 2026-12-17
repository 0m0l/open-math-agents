import Mathlib

/-!
# Faithfulness from Yoneda extension and category of elements

Source: https://mathoverflow.net/questions/284791

The third question asks for conditions on the Yoneda extension and the
category of elements that characterize faithfulness of a set-valued functor.

## Formalization notes

The functor is covariant, as in the displayed source type. The Yoneda
embedding uses a universe lift of its hom sets. The extension condition
asks that the unit of its adjunction be monic on representable presheaves.
A left adjoint extending the original functor along Yoneda is a Yoneda
extension, since it preserves colimits and representables generate presheaves.
The condition on the category of elements says that parallel arrows with
identical lifting relations between the two fibers coincide.
-/

open CategoryTheory

universe u

namespace OMA.S_mo_284791

def HasLift {C : Type u} [SmallCategory C] (F : C ⥤ Type u) {X Y : C} (f : X ⟶ Y)
    (x : F.obj X) (y : F.obj Y) : Prop :=
  ∃ h : F.elementsMk X x ⟶ F.elementsMk Y y, (CategoryOfElements.π F).map h = f

def SeparatesParallel {C : Type u} [SmallCategory C] (F : C ⥤ Type u) : Prop :=
  ∀ ⦃X Y : C⦄ (f g : X ⟶ Y),
    (∀ (x : F.obj X) (y : F.obj Y), HasLift F f x y ↔ HasLift F g x y) → f = g

theorem main : ∀ (C : Type u) [SmallCategory C] (F : C ⥤ Type u)
    (L : (Cᵒᵖ ⥤ Type u) ⥤ Type u) (R : Type u ⥤ Cᵒᵖ ⥤ Type u)
    (adj : L ⊣ R) (e : F ≅ uliftYoneda.{u} ⋙ L),
    (F.Faithful ↔ ∀ X : C, Mono (adj.unit.app (uliftYoneda.{u}.obj X))) ∧
      (F.Faithful ↔ SeparatesParallel F) := by
  sorry

end OMA.S_mo_284791

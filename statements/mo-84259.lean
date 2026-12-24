import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.IsConnected

/-!
Source: https://mathoverflow.net/questions/84259
Credit: @Kay0k1

A structural test for the proposed Dwyer-Kan weak equivalences: they
satisfy two-out-of-three, even for pseudofunctors of small bicategories.
Object equivalence means isomorphism after identifying parallel arrows
connected by zigzags of 2-cells, not equivalence by invertible 2-cells.

The local notion of weak equivalence is a parameter. We isolate the
properties of nerve weak homotopy equivalences used here: two-out-of-three,
invariance under natural transformations, inclusion of functors invertible
up to zigzags of natural transformations, and bijection on components.
The point is that cancellation works even when the first functor hits
objects only up to the weaker object equivalence.

This proves a necessary stability property for the proposed model, not
an identification of its localization with infinity-categories. No nerve
comparison theorem or model structure is assumed for bicategories.
-/

namespace OMA.S_mo_84259

open CategoryTheory CategoryTheory.Bicategory

def TwoOfThree (p q r : Prop) : Prop :=
  (p → q → r) ∧ (p → r → q) ∧ (q → r → p)

structure LocalTheory where
  weak : ∀ {X Y : Type} [SmallCategory X] [SmallCategory Y], (X ⥤ Y) → Prop
  cancel : ∀ {X Y Z : Type} [SmallCategory X] [SmallCategory Y] [SmallCategory Z]
    (F : X ⥤ Y) (G : Y ⥤ Z), TwoOfThree (weak F) (weak G) (weak (F ⋙ G))
  deform : ∀ {X Y : Type} [SmallCategory X] [SmallCategory Y] {F G : X ⥤ Y},
    (F ⟶ G) → (weak F ↔ weak G)
  inverse : ∀ {X Y : Type} [SmallCategory X] [SmallCategory Y] (F : X ⥤ Y) (G : Y ⥤ X),
    Zigzag (F ⋙ G) (𝟭 X) → Zigzag (G ⋙ F) (𝟭 Y) → weak F
  onto : ∀ {X Y : Type} [SmallCategory X] [SmallCategory Y] (F : X ⥤ Y),
    weak F → ∀ y, ∃ x, Zigzag (F.obj x) y
  reflect : ∀ {X Y : Type} [SmallCategory X] [SmallCategory Y] (F : X ⥤ Y),
    weak F → ∀ x y, Zigzag (F.obj x) (F.obj y) → Zigzag x y

def Equivalent {B : Type} [Bicategory.{0,0} B] (x y : B) : Prop :=
  ∃ (f : x ⟶ y) (g : y ⟶ x), Zigzag (f ≫ g) (𝟙 x) ∧ Zigzag (g ≫ f) (𝟙 y)

def DK {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
    (W : LocalTheory) (F : A ⥤ᵖ B) : Prop :=
  (∀ x y, W.weak (F.mapFunctor x y)) ∧ ∀ y, ∃ x, Equivalent (F.obj x) y

theorem main :
    ∀ {A B C : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B] [Bicategory.{0,0} C]
      (W : LocalTheory) (F : A ⥤ᵖ B) (G : B ⥤ᵖ C),
      TwoOfThree (DK W F) (DK W G) (DK W (F.comp G)) := by
  sorry

end OMA.S_mo_84259

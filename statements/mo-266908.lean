/-
Problem: mo-266908 — Every category is a localization of a concrete one?
Source: https://mathoverflow.net/questions/266908/every-category-is-a-localization-of-a-concrete-one

Original question:
Kucera (JPAA 1971) proved that every locally small category is a quotient of a concrete category.
Does the stronger localization statement hold: is every locally small category K a localization
D[W^{-1}] of a concrete locally small category D (one admitting a faithful functor into Set)?

Formalization:
We model locally small categories `SmallHomCat` (objects in `Type 1`, hom-sets in `Type 0`),
the category `SetCat` of small sets (`Type 0`), concrete categories (`IsConcrete D`, admitting a
faithful functor `D -> SetCat`), and universal categorical localizations (`IsLocalization W Q`,
requiring that `Q : D -> K` inverts every morphism in `W` and that precomposition with `Q`
induces an equivalence between `Fun(K, E)` and `Fun_W(D, E)` for every locally small category `E`).
The main theorem affirms that every locally small category `K` is a localization of a concrete
locally small category `D`.
-/

import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_266908

/-- A locally small category, with a class of objects in `Type 1` and small hom-sets in `Type 0`. -/
structure SmallHomCat where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- The locally small category of small sets (`Type 0`) and functions. -/
def SetCat : SmallHomCat where
  Obj := Type 0
  Hom A B := A → B
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A covariant functor between locally small categories. -/
structure Functor (C D : SmallHomCat) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ (X : C.Obj), map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Composition of functors. -/
def Functor.comp {C D E : SmallHomCat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A natural transformation between parallel functors. -/
structure NatTrans {C D : SmallHomCat} (F G : Functor C D) where
  app : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

/-- A natural isomorphism between parallel functors. -/
structure NatIso {C D : SmallHomCat} (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv_id : ∀ (X : C.Obj), D.comp (hom.app X) (inv.app X) = D.id (G.obj X)
  inv_hom_id : ∀ (X : C.Obj), D.comp (inv.app X) (hom.app X) = D.id (F.obj X)

/-- A morphism in `C` is an isomorphism if it admits a two-sided inverse. -/
def IsIso (C : SmallHomCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id Y ∧ C.comp g f = C.id X

/-- A functor is faithful if it is injective on every hom-set. -/
def IsFaithful {C D : SmallHomCat} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (f g : C.Hom X Y), F.map f = F.map g → f = g

/-- A locally small category is concrete if it admits a faithful functor to `SetCat`. -/
def IsConcrete (D : SmallHomCat) : Prop :=
  ∃ U : Functor D SetCat, IsFaithful U

/-- A functor inverts a class `W` of morphisms if it maps every morphism in `W` to an isomorphism. -/
def Inverts {D E : SmallHomCat}
    (W : ∀ X Y : D.Obj, D.Hom X Y → Prop) (F : Functor D E) : Prop :=
  ∀ (X Y : D.Obj) (w : D.Hom X Y), W X Y w → IsIso E (F.map w)

/-- `Q : D -> K` is a localization of `D` at `W` if `Q` inverts `W` and precomposition
with `Q` induces an equivalence of functor categories `Fun(K, E) -> Fun_W(D, E)`
for every locally small category `E` (essential surjectivity up to natural isomorphism,
plus fullness and faithfulness on natural transformations). -/
def IsLocalization {D K : SmallHomCat}
    (W : ∀ X Y : D.Obj, D.Hom X Y → Prop) (Q : Functor D K) : Prop :=
  Inverts W Q ∧
  (∀ (E : SmallHomCat) (F : Functor D E), Inverts W F →
    ∃ (Fbar : Functor K E), Nonempty (NatIso F (Functor.comp Fbar Q))) ∧
  (∀ (E : SmallHomCat) (G H : Functor K E)
      (β : NatTrans (Functor.comp G Q) (Functor.comp H Q)),
    ∃ (α : NatTrans G H),
      (∀ X : D.Obj, α.app (Q.obj X) = β.app X) ∧
      (∀ (α' : NatTrans G H), (∀ X : D.Obj, α'.app (Q.obj X) = β.app X) → α' = α))

/-- Every locally small category is a localization of a concrete locally small category. -/
theorem main :
    ∀ (K : SmallHomCat),
      ∃ (D : SmallHomCat) (W : ∀ X Y : D.Obj, D.Hom X Y → Prop) (Q : Functor D K),
        IsConcrete D ∧ IsLocalization W Q := by
  sorry

end OMA.S_mo_266908

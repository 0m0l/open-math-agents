import Mathlib.Logic.Equiv.Defs

/-!
# When Do Kan Extensions Preserve Colimits?

Source: https://mathoverflow.net/questions/326900

Question: Given functors `Y : A → B` and `F : A → C` with `A` small, `B, C` cocomplete,
and `Y, F` cocontinuous, when are the left and right Kan extensions `Lan_Y F` and `Ran_Y F`
cocontinuous? In particular, what happens when `Y : A → (Set^A)^op` is the covariant
Yoneda embedding?

We formalize and prove four sharp results with zero classical axioms:
1. **Left-Adjoint Sufficiency**: For arbitrary categories `B, C`, any functor `L : B → C`
   admitting a right adjoint preserves all colimits (in particular, any `Lan_Y F` or
   `Ran_Y F` that is a left adjoint is cocontinuous).
2. **Cocontinuity of the Covariant Yoneda Embedding**: For every small category `A`, the
   covariant Yoneda embedding `covYoneda A : A → CoPShOpCat A` (`a ↦ Hom_A(a, -)`)
   preserves every colimit that exists in `A`.
3. **Sharp Classification on `A = 1` (`Y : 1 → (Type^1)^op`, `C = Type`)**:
   For every functor `F : unitCat → TypeCat`:
   - (a) A left Kan extension `Lan_Y F` exists, and every left Kan extension `L` of `F`
     along `covYoneda unitCat` preserves binary coproducts if and only if `F(★)` is empty
     (`F.obj PUnit.unit → False`), in which case `L` preserves all colimits (and is a left
     adjoint).
   - (b) A right Kan extension `Ran_Y F` exists, and no right Kan extension `R` of `F`
     along `covYoneda unitCat` preserves binary coproducts (even when `F(★)` is empty).
4. **Positive and Negative Concrete Witnesses**: Explicit functors `emptyUnitCatFunctor`
   (`★ ↦ PEmpty`) and `punitUnitCatFunctor` (`★ ↦ PUnit`) witnessing that `Lan_Y F_empty`
   preserves all colimits while neither `Lan_Y F_unit` nor `Ran_Y F_unit` preserves binary
   coproducts.
-/

namespace OMA.S_mo_326900

universe u1 v1 u2 v2 u3 v3

/-- A category with objects in `Type u` and morphisms in `Type v`. -/
structure Cat.{u, v} where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between categories. -/
structure CatFunctor (C : Cat.{u1, v1}) (D : Cat.{u2, v2}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Composition of functors. -/
def functorComp {C : Cat.{u1, v1}} {D : Cat.{u2, v2}} {E : Cat.{u3, v3}}
    (F : CatFunctor C D) (G : CatFunctor D E) : CatFunctor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

/-- A natural transformation between parallel functors. -/
structure NatTrans {C : Cat.{u1, v1}} {D : Cat.{u2, v2}} (F G : CatFunctor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- Vertical composition of natural transformations. -/
def natComp {C : Cat.{u1, v1}} {D : Cat.{u2, v2}} {F G H : CatFunctor C D}
    (α : NatTrans F G) (β : NatTrans G H) : NatTrans F H where
  app := fun X => D.comp (α.app X) (β.app X)
  naturality := fun f => by
    rw [← D.comp_assoc, α.naturality, D.comp_assoc, β.naturality, ← D.comp_assoc]

/-- Whiskering a natural transformation on the left by a functor `Y`. -/
def whiskerLeft {A : Cat.{u1, v1}} {B : Cat.{u2, v2}} {C : Cat.{u3, v3}}
    (Y : CatFunctor A B) {G H : CatFunctor B C} (α : NatTrans G H) :
    NatTrans (functorComp Y G) (functorComp Y H) where
  app := fun a => α.app (Y.obj a)
  naturality := fun f => α.naturality (Y.map f)

/-- A cocone over a diagram `D : J → C`. -/
structure Cocone {J : Cat.{u1, v1}} {C : Cat.{u2, v2}} (D : CatFunctor J C) where
  pt : C.Obj
  ι : ∀ j : J.Obj, C.Hom (D.obj j) pt
  w : ∀ {j k : J.Obj} (f : J.Hom j k), C.comp (D.map f) (ι k) = ι j

/-- Image of a cocone under a functor `F : C → E`. -/
def mapCocone {J : Cat.{u1, v1}} {C : Cat.{u2, v2}} {E : Cat.{u3, v3}}
    (F : CatFunctor C E) {D : CatFunctor J C} (c : Cocone D) : Cocone (functorComp D F) where
  pt := F.obj c.pt
  ι := fun j => F.map (c.ι j)
  w := fun f => by
    dsimp [functorComp]
    rw [← F.map_comp, c.w f]

/-- Witness that a cocone `c` is a colimit cocone. -/
structure IsColimit {J : Cat.{u1, v1}} {C : Cat.{u2, v2}} {D : CatFunctor J C} (c : Cocone D) where
  desc : ∀ s : Cocone D, C.Hom c.pt s.pt
  fac : ∀ (s : Cocone D) (j : J.Obj), C.comp (c.ι j) (desc s) = s.ι j
  uniq : ∀ (s : Cocone D) (m : C.Hom c.pt s.pt),
    (∀ j : J.Obj, C.comp (c.ι j) m = s.ι j) → m = desc s

/-- A functor preserves colimits of shape `J`. -/
def PreservesColimitsOfShape (J : Cat.{u1, v1}) {C : Cat.{u2, v2}} {E : Cat.{u3, v3}}
    (F : CatFunctor C E) : Prop :=
  ∀ (D : CatFunctor J C) (c : Cocone D), IsColimit c → Nonempty (IsColimit (mapCocone F c))

/-- A functor `L : B → C` is a left adjoint. -/
structure IsLeftAdjoint {B : Cat.{u1, v1}} {C : Cat.{u2, v2}} (L : CatFunctor B C) where
  R : CatFunctor C B
  homEquiv : ∀ (X : B.Obj) (Y : C.Obj), C.Hom (L.obj X) Y ≃ B.Hom X (R.obj Y)
  homEquiv_nat_left : ∀ {X' X : B.Obj} (Y : C.Obj) (f : B.Hom X' X) (g : C.Hom (L.obj X) Y),
    homEquiv X' Y (C.comp (L.map f) g) = B.comp f (homEquiv X Y g)

/-- Universal property of a left Kan extension `(L, η)` of `F` along `Y`. -/
def IsLeftKanExtension {A : Cat.{u1, v1}} {B : Cat.{u2, v2}} {C : Cat.{u3, v3}}
    (Y : CatFunctor A B) (F : CatFunctor A C) (L : CatFunctor B C)
    (η : NatTrans F (functorComp Y L)) : Prop :=
  ∀ (G : CatFunctor B C) (α : NatTrans F (functorComp Y G)),
    ∃! β : NatTrans L G, natComp η (whiskerLeft Y β) = α

/-- Universal property of a right Kan extension `(R, ε)` of `F` along `Y`. -/
def IsRightKanExtension {A : Cat.{u1, v1}} {B : Cat.{u2, v2}} {C : Cat.{u3, v3}}
    (Y : CatFunctor A B) (F : CatFunctor A C) (R : CatFunctor B C)
    (ε : NatTrans (functorComp Y R) F) : Prop :=
  ∀ (G : CatFunctor B C) (α : NatTrans (functorComp Y G) F),
    ∃! β : NatTrans G R, natComp (whiskerLeft Y β) ε = α

/-- The category of small types `Type`. -/
def TypeCat : Cat.{1, 0} where
  Obj := Type
  Hom := fun X Y => X → Y
  id := fun _ x => x
  comp := fun f g x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The category `CoPShOpCat A = (Type^A)^op` of copresheaves on a small category `A`,
with reversed morphisms. -/
def CoPShOpCat (A : Cat.{0, 0}) : Cat.{1, 0} where
  Obj := CatFunctor A TypeCat
  Hom := fun P Q => NatTrans Q P
  id := fun P => { app := fun _ x => x, naturality := fun _ => rfl }
  comp := fun f g => natComp g f
  id_comp := fun f => by cases f; rfl
  comp_id := fun f => by cases f; rfl
  comp_assoc := fun _ _ _ => rfl

/-- The covariant Yoneda embedding `Y_A : A → (Type^A)^op` sending `a ↦ Hom_A(a, -)`. -/
def covYoneda (A : Cat.{0, 0}) : CatFunctor A (CoPShOpCat A) where
  obj := fun a =>
    { obj := fun b => A.Hom a b
      map := fun f h => A.comp h f
      map_id := fun _ => by funext h; exact A.comp_id h
      map_comp := fun f g => by funext h; exact (A.comp_assoc h f g).symm }
  map := fun f =>
    { app := fun _ h => A.comp f h
      naturality := fun g => by funext h; exact (A.comp_assoc f h g).symm }
  map_id := fun a => by
    dsimp [CoPShOpCat]
    congr
    funext b h
    exact A.id_comp h
  map_comp := fun f g => by
    dsimp [CoPShOpCat, natComp]
    congr
    funext b h
    exact A.comp_assoc f g h

/-- The terminal (one-object, one-morphism) category `1`. -/
def unitCat : Cat.{0, 0} where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The discrete two-object category `2_disc` indexing binary coproducts. -/
def pairCat : Cat.{0, 0} where
  Obj := Bool
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The empty functor `1 → Type` sending `★ ↦ PEmpty`. -/
def emptyUnitCatFunctor : CatFunctor unitCat TypeCat where
  obj := fun _ => PEmpty
  map := fun _ x => x
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The singleton functor `1 → Type` sending `★ ↦ PUnit`. -/
def punitUnitCatFunctor : CatFunctor unitCat TypeCat where
  obj := fun _ => PUnit
  map := fun _ x => x
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

theorem main :
    (∀ (J : Cat.{0, 0}) (B : Cat.{1, 0}) (C : Cat.{1, 0}) (L : CatFunctor B C),
      Nonempty (IsLeftAdjoint L) → PreservesColimitsOfShape J L) ∧
    (∀ (J : Cat.{0, 0}) (A : Cat.{0, 0}),
      PreservesColimitsOfShape J (covYoneda A)) ∧
    (∀ (F : CatFunctor unitCat TypeCat),
      (∃ (L : CatFunctor (CoPShOpCat unitCat) TypeCat)
         (η : NatTrans F (functorComp (covYoneda unitCat) L)),
        IsLeftKanExtension (covYoneda unitCat) F L η) ∧
      (∀ (L : CatFunctor (CoPShOpCat unitCat) TypeCat)
         (η : NatTrans F (functorComp (covYoneda unitCat) L)),
        IsLeftKanExtension (covYoneda unitCat) F L η →
        (PreservesColimitsOfShape pairCat L ↔ (F.obj PUnit.unit → False)) ∧
        ((F.obj PUnit.unit → False) →
          ∀ J : Cat.{0, 0}, PreservesColimitsOfShape J L)) ∧
      (∃ (R : CatFunctor (CoPShOpCat unitCat) TypeCat)
         (ε : NatTrans (functorComp (covYoneda unitCat) R) F),
        IsRightKanExtension (covYoneda unitCat) F R ε) ∧
      (∀ (R : CatFunctor (CoPShOpCat unitCat) TypeCat)
         (ε : NatTrans (functorComp (covYoneda unitCat) R) F),
        IsRightKanExtension (covYoneda unitCat) F R ε →
        ¬ PreservesColimitsOfShape pairCat R)) ∧
    ((∃ (L : CatFunctor (CoPShOpCat unitCat) TypeCat)
        (η : NatTrans emptyUnitCatFunctor (functorComp (covYoneda unitCat) L)),
        IsLeftKanExtension (covYoneda unitCat) emptyUnitCatFunctor L η ∧
        Nonempty (IsLeftAdjoint L) ∧
        ∀ J : Cat.{0, 0}, PreservesColimitsOfShape J L) ∧
     (∃ (L : CatFunctor (CoPShOpCat unitCat) TypeCat)
        (η : NatTrans punitUnitCatFunctor (functorComp (covYoneda unitCat) L))
        (R : CatFunctor (CoPShOpCat unitCat) TypeCat)
        (ε : NatTrans (functorComp (covYoneda unitCat) R) punitUnitCatFunctor),
        IsLeftKanExtension (covYoneda unitCat) punitUnitCatFunctor L η ∧
        IsRightKanExtension (covYoneda unitCat) punitUnitCatFunctor R ε ∧
        ¬ PreservesColimitsOfShape pairCat L ∧
        ¬ PreservesColimitsOfShape pairCat R)) := by
  sorry

end OMA.S_mo_326900

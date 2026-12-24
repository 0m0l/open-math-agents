import Mathlib.Logic.Equiv.Defs

/-!
# Internal categories in an endofunctor category

Source: https://mathoverflow.net/questions/179798

In the strict monoidal category `Endo C` of endofunctors of a small category `C`
(with composition as the monoidal product and the identity endofunctor as the unit),
monoids are monads and comonoids are comonads. Following Aguiar's definition of an
internal category in a monoidal category, an internal category in `Endo C` consists of
a comonad `ob` of objects, an `ob`-bicomodule `arr` of morphisms, a cotensor product
`arr □_ob arr` given as an equalizer in `Endo C`, an identity morphism `ob ⇒ arr`, and
a composition morphism `arr □_ob arr ⇒ arr` satisfying the unit and associativity laws.

MathOverflow 179798 asks whether Frobenius monads (endofunctors carrying compatible
monad and comonad structures) are the internal categories in an endofunctor category.
We state the claim that every internal category in `Endo C` carries a Frobenius monad
structure on its morphism endofunctor `arr`.
-/

namespace OMA.S_mo_179798

/-- A small category (with morphisms composed in diagrammatic order). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An endofunctor on a small category `C`. -/
structure Endo (C : SmallCat) where
  obj : C.Obj → C.Obj
  map : {X Y : C.Obj} → C.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ (X : C.Obj), map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = C.comp (map f) (map g)

/-- The identity endofunctor on `C`. -/
def Endo.id (C : SmallCat) : Endo C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of endofunctors on `C` (the monoidal product in `Endo C`). -/
def Endo.comp (C : SmallCat) (F G : Endo C) : Endo C where
  obj X := F.obj (G.obj X)
  map f := F.map (G.map f)
  map_id X := (congrArg F.map (G.map_id X)).trans (F.map_id (G.obj X))
  map_comp f g := (congrArg F.map (G.map_comp f g)).trans (F.map_comp (G.map f) (G.map g))

/-- A natural transformation between two endofunctors on `C`. -/
structure NatTrans (C : SmallCat) (F G : Endo C) where
  app : (X : C.Obj) → C.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (F.map f) (app Y) = C.comp (app X) (G.map f)

/-- The identity natural transformation on an endofunctor `F`. -/
def NatTrans.id (C : SmallCat) (F : Endo C) : NatTrans C F F where
  app X := C.id (F.obj X)
  naturality f := (C.comp_id (F.map f)).trans (C.id_comp (F.map f)).symm

/-- Left whiskering of a natural transformation `α : G ⇒ H` by an endofunctor `F`. -/
def NatTrans.whiskerLeft {C : SmallCat} (F : Endo C) {G H : Endo C}
    (α : NatTrans C G H) : NatTrans C (Endo.comp C F G) (Endo.comp C F H) where
  app X := F.map (α.app X)
  naturality {X Y} f :=
    (F.map_comp (G.map f) (α.app Y)).symm.trans
      ((congrArg F.map (α.naturality f)).trans (F.map_comp (α.app X) (H.map f)))

/-- Right whiskering of a natural transformation `α : F ⇒ G` by an endofunctor `H`. -/
def NatTrans.whiskerRight {C : SmallCat} {F G : Endo C}
    (α : NatTrans C F G) (H : Endo C) : NatTrans C (Endo.comp C F H) (Endo.comp C G H) where
  app X := α.app (H.obj X)
  naturality f := α.naturality (H.map f)

/-- A monad (monoid in `Endo C`) on a given endofunctor `T`. -/
structure MonadOn (C : SmallCat) (T : Endo C) where
  unit : NatTrans C (Endo.id C) T
  mul : NatTrans C (Endo.comp C T T) T
  left_unit : ∀ (X : C.Obj),
    C.comp (unit.app (T.obj X)) (mul.app X) = C.id (T.obj X)
  right_unit : ∀ (X : C.Obj),
    C.comp (T.map (unit.app X)) (mul.app X) = C.id (T.obj X)
  assoc : ∀ (X : C.Obj),
    C.comp (mul.app (T.obj X)) (mul.app X) = C.comp (T.map (mul.app X)) (mul.app X)

/-- A comonad (comonoid in `Endo C`) on a given endofunctor `W`. -/
structure ComonadOn (C : SmallCat) (W : Endo C) where
  counit : NatTrans C W (Endo.id C)
  comul : NatTrans C W (Endo.comp C W W)
  left_counit : ∀ (X : C.Obj),
    C.comp (comul.app X) (counit.app (W.obj X)) = C.id (W.obj X)
  right_counit : ∀ (X : C.Obj),
    C.comp (comul.app X) (W.map (counit.app X)) = C.id (W.obj X)
  coassoc : ∀ (X : C.Obj),
    C.comp (comul.app X) (comul.app (W.obj X)) = C.comp (comul.app X) (W.map (comul.app X))

/-- A Frobenius monad on an endofunctor `T`: a monad and a comonad on `T`
satisfying the Frobenius compatibility equations. -/
structure FrobeniusMonadOn (C : SmallCat) (T : Endo C) where
  toMonad : MonadOn C T
  toComonad : ComonadOn C T
  frob_left : ∀ (X : C.Obj),
    C.comp (T.map (toComonad.comul.app X)) (toMonad.mul.app (T.obj X)) =
      C.comp (toMonad.mul.app X) (toComonad.comul.app X)
  frob_right : ∀ (X : C.Obj),
    C.comp (toComonad.comul.app (T.obj X)) (T.map (toMonad.mul.app X)) =
      C.comp (toMonad.mul.app X) (toComonad.comul.app X)

/-- A bicomodule over a comonad `(O, W)` in `Endo C`. -/
structure Bicomodule (C : SmallCat) (O : Endo C) (W : ComonadOn C O) (M : Endo C) where
  coactL : NatTrans C M (Endo.comp C O M)
  coactR : NatTrans C M (Endo.comp C M O)
  counitL : ∀ (X : C.Obj),
    C.comp (coactL.app X) (W.counit.app (M.obj X)) = C.id (M.obj X)
  counitR : ∀ (X : C.Obj),
    C.comp (coactR.app X) (M.map (W.counit.app X)) = C.id (M.obj X)
  coassocL : ∀ (X : C.Obj),
    C.comp (coactL.app X) (W.comul.app (M.obj X)) =
      C.comp (coactL.app X) (O.map (coactL.app X))
  coassocR : ∀ (X : C.Obj),
    C.comp (coactR.app X) (M.map (W.comul.app X)) =
      C.comp (coactR.app X) (coactR.app (O.obj X))
  compat : ∀ (X : C.Obj),
    C.comp (coactL.app X) (O.map (coactR.app X)) =
      C.comp (coactR.app X) (coactL.app (O.obj X))

/-- An equalizer of two parallel natural transformations in `Endo C`. -/
structure Equalizer (C : SmallCat) {X Y : Endo C} (f g : NatTrans C X Y) where
  obj : Endo C
  incl : NatTrans C obj X
  cond : ∀ (A : C.Obj), C.comp (incl.app A) (f.app A) = C.comp (incl.app A) (g.app A)
  lift : (Z : Endo C) → (h : NatTrans C Z X) →
    (∀ (A : C.Obj), C.comp (h.app A) (f.app A) = C.comp (h.app A) (g.app A)) →
    NatTrans C Z obj
  lift_fac : ∀ (Z : Endo C) (h : NatTrans C Z X)
    (hh : ∀ (A : C.Obj), C.comp (h.app A) (f.app A) = C.comp (h.app A) (g.app A))
    (A : C.Obj),
    C.comp ((lift Z h hh).app A) (incl.app A) = h.app A
  lift_uniq : ∀ (Z : Endo C) (k₁ k₂ : NatTrans C Z obj),
    (∀ (A : C.Obj), C.comp (k₁.app A) (incl.app A) = C.comp (k₂.app A) (incl.app A)) →
    ∀ (A : C.Obj), k₁.app A = k₂.app A

/-- An internal category in the monoidal category `(Endo C, ∘, Id)` (Aguiar's definition):
a comonad `ob` of objects and an `ob`-bicomodule `arr` of morphisms equipped with
identity arrows and associative, unital composition on the cotensor product `arr □_ob arr`. -/
structure InternalCategory (C : SmallCat) where
  ob : Endo C
  obComonad : ComonadOn C ob
  arr : Endo C
  arrBicom : Bicomodule C ob obComonad arr
  cotensor : Equalizer C
    (NatTrans.whiskerRight arrBicom.coactR arr)
    (NatTrans.whiskerLeft arr arrBicom.coactL)
  idArr : NatTrans C ob arr
  idArr_coactL : ∀ (X : C.Obj),
    C.comp (idArr.app X) (arrBicom.coactL.app X) =
      C.comp (obComonad.comul.app X) (ob.map (idArr.app X))
  idArr_coactR : ∀ (X : C.Obj),
    C.comp (idArr.app X) (arrBicom.coactR.app X) =
      C.comp (obComonad.comul.app X) (idArr.app (ob.obj X))
  compArr : NatTrans C cotensor.obj arr
  left_id : ∀ (X : C.Obj) (k : NatTrans C arr cotensor.obj),
    (∀ (Y : C.Obj),
      C.comp (k.app Y) (cotensor.incl.app Y) =
        C.comp (arrBicom.coactL.app Y) (idArr.app (arr.obj Y))) →
    C.comp (k.app X) (compArr.app X) = C.id (arr.obj X)
  right_id : ∀ (X : C.Obj) (k : NatTrans C arr cotensor.obj),
    (∀ (Y : C.Obj),
      C.comp (k.app Y) (cotensor.incl.app Y) =
        C.comp (arrBicom.coactR.app Y) (arr.map (idArr.app Y))) →
    C.comp (k.app X) (compArr.app X) = C.id (arr.obj X)
  assoc : ∀ (Z : Endo C)
    (t : NatTrans C Z (Endo.comp C arr (Endo.comp C arr arr)))
    (tL : NatTrans C Z (Endo.comp C cotensor.obj arr))
    (tR : NatTrans C Z (Endo.comp C arr cotensor.obj))
    (uL uR : NatTrans C Z cotensor.obj),
    (∀ (Y : C.Obj), C.comp (tL.app Y) (cotensor.incl.app (arr.obj Y)) = t.app Y) →
    (∀ (Y : C.Obj), C.comp (tR.app Y) (arr.map (cotensor.incl.app Y)) = t.app Y) →
    (∀ (Y : C.Obj),
      C.comp (uL.app Y) (cotensor.incl.app Y) = C.comp (tL.app Y) (compArr.app (arr.obj Y))) →
    (∀ (Y : C.Obj),
      C.comp (uR.app Y) (cotensor.incl.app Y) = C.comp (tR.app Y) (arr.map (compArr.app Y))) →
    ∀ (X : C.Obj), C.comp (uL.app X) (compArr.app X) = C.comp (uR.app X) (compArr.app X)

theorem main :
    ∀ (C : SmallCat) (I : InternalCategory C),
      Nonempty (FrobeniusMonadOn C I.arr) := by
  sorry

end OMA.S_mo_179798

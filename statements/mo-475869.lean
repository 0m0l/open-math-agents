import Mathlib.Init

/-!
# The shape of an (∞-)topos as a monad (mo-475869)

Given a geometric morphism `t : E → S` (an adjunction `t^* ⊣ t_*` whose inverse image
`t^*` preserves finite limits, i.e., terminal objects and pullbacks), its shape is the
induced monad `T = t_* ∘ t^*` on `S`.

This file formalizes four core aspects of the correspondence between geometric morphisms
and left-exact monads (Johnstone, *Cartesian monads on toposes*):
1. **Shape of a geometric morphism is a left-exact monad**: For every geometric morphism
   `t : E → S`, the induced monad `t_* ∘ t^*` preserves terminal objects and pullbacks.
2. **Johnstone realization via Eilenberg–Moore**: Every left-exact monad `T` on `S` arises
   as the shape monad of a geometric morphism `EM(T) → S`, whose inverse and direct images
   are the free and forgetful functors of the Eilenberg–Moore category `EM(T)`.
3. **Eilenberg–Moore comparison and connected geometric morphisms**: Every geometric morphism
   `t : E → S` factors through `EM(shape(t))` via a comparison functor `K : E → EM(shape(t))`
   satisfying `U ∘ K = t_*` and `K ∘ t^* = F`. When `t` is connected (unit is a natural
   isomorphism), `U : EM(shape(t)) → S` is an equivalence of categories.
4. **Non-triviality and necessity of left-exactness on `Set`**: There exists a non-connected
   geometric morphism `Set × Set → Set` (whose shape is the squaring monad `X ↦ X × X`), and
   there exists a monad on `Set` (`Option`) that does not preserve terminal objects and
   therefore cannot arise as the shape of any geometric morphism.
-/

namespace OMA.S_mo_475869

universe u u1 u2 u3

/-- A locally small category with objects in `Type (u + 1)` and morphisms in `Type u`. -/
structure Cat where
  Obj : Type (u + 1)
  Hom : Obj → Obj → Type u
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_comp : {X Y : Obj} → (f : Hom X Y) → comp (id X) f = f
  comp_id : {X Y : Obj} → (f : Hom X Y) → comp f (id Y) = f
  assoc : {W X Y Z : Obj} → (f : Hom W X) → (g : Hom X Y) → (h : Hom Y Z) →
    comp (comp f g) h = comp f (comp g h)

/-- A covariant functor between categories. -/
structure CatFunctor (C : Cat.{u1}) (D : Cat.{u2}) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : (X : C.Obj) → map (C.id X) = D.id (obj X)
  map_comp : {X Y Z : C.Obj} → (f : C.Hom X Y) → (g : C.Hom Y Z) →
    map (C.comp f g) = D.comp (map f) (map g)

/-- The identity functor on a category. -/
def idFunctor (C : Cat.{u}) : CatFunctor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors (`compFunctor G F` is `G ∘ F`). -/
def compFunctor {C : Cat.{u1}} {D : Cat.{u2}} {E : Cat.{u3}}
    (G : CatFunctor D E) (F : CatFunctor C D) : CatFunctor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => (congrArg G.map (F.map_id X)).trans (G.map_id (F.obj X))
  map_comp := fun f g => (congrArg G.map (F.map_comp f g)).trans (G.map_comp (F.map f) (F.map g))

/-- A natural transformation between parallel functors. -/
structure NatTrans {C : Cat.{u1}} {D : Cat.{u2}}
    (F G : CatFunctor C D) where
  app : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  naturality : {X Y : C.Obj} → (f : C.Hom X Y) →
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- Terminal object predicate in a category. -/
def IsTerminal (C : Cat.{u}) (T : C.Obj) : Prop :=
  ∀ X : C.Obj, Nonempty (C.Hom X T) ∧ ∀ f g : C.Hom X T, f = g

/-- Pullback square predicate for `p1 : P → X`, `p2 : P → Y` over `f : X → Z`, `g : Y → Z`. -/
def IsPullback (C : Cat.{u}) {P X Y Z : C.Obj}
    (p1 : C.Hom P X) (p2 : C.Hom P Y) (f : C.Hom X Z) (g : C.Hom Y Z) : Prop :=
  C.comp p1 f = C.comp p2 g ∧
  ∀ (W : C.Obj) (u : C.Hom W X) (v : C.Hom W Y),
    C.comp u f = C.comp v g →
    (∃ h : C.Hom W P, C.comp h p1 = u ∧ C.comp h p2 = v) ∧
    (∀ h1 h2 : C.Hom W P,
      C.comp h1 p1 = u → C.comp h1 p2 = v →
      C.comp h2 p1 = u → C.comp h2 p2 = v → h1 = h2)

/-- Preservation of terminal objects by a functor. -/
def PreservesTerminal {C : Cat.{u1}} {D : Cat.{u2}}
    (F : CatFunctor C D) : Prop :=
  ∀ T : C.Obj, IsTerminal C T → IsTerminal D (F.obj T)

/-- Preservation of pullbacks by a functor. -/
def PreservesPullbacks {C : Cat.{u1}} {D : Cat.{u2}}
    (F : CatFunctor C D) : Prop :=
  ∀ {P X Y Z : C.Obj} (p1 : C.Hom P X) (p2 : C.Hom P Y) (f : C.Hom X Z) (g : C.Hom Y Z),
    IsPullback C p1 p2 f g → IsPullback D (F.map p1) (F.map p2) (F.map f) (F.map g)

/-- An adjunction `L ⊣ R` given by unit, counit, and triangle identities. -/
structure CatAdjunction {C : Cat.{u1}} {D : Cat.{u2}}
    (L : CatFunctor D C) (R : CatFunctor C D) where
  unit : NatTrans (idFunctor D) (compFunctor R L)
  counit : NatTrans (compFunctor L R) (idFunctor C)
  left_triangle : (X : D.Obj) →
    C.comp (L.map (unit.app X)) (counit.app (L.obj X)) = C.id (L.obj X)
  right_triangle : (Y : C.Obj) →
    D.comp (unit.app (R.obj Y)) (R.map (counit.app Y)) = D.id (R.obj Y)

/-- A geometric morphism `E → S`: an adjunction `invImg ⊣ dirImg` whose inverse image
    preserves terminal objects and pullbacks. -/
structure GeomMorphism (E : Cat.{u1}) (S : Cat.{u2}) where
  invImg : CatFunctor S E
  dirImg : CatFunctor E S
  adj : CatAdjunction invImg dirImg
  invImg_preserves_terminal : PreservesTerminal invImg
  invImg_preserves_pullbacks : PreservesPullbacks invImg

/-- A monad on a category `S`. -/
structure CatMonad (S : Cat.{u}) where
  endofunctor : CatFunctor S S
  unit : NatTrans (idFunctor S) endofunctor
  mult : NatTrans (compFunctor endofunctor endofunctor) endofunctor
  assoc : (X : S.Obj) →
    S.comp (endofunctor.map (mult.app X)) (mult.app X) =
      S.comp (mult.app (endofunctor.obj X)) (mult.app X)
  left_unit : (X : S.Obj) →
    S.comp (unit.app (endofunctor.obj X)) (mult.app X) = S.id (endofunctor.obj X)
  right_unit : (X : S.Obj) →
    S.comp (endofunctor.map (unit.app X)) (mult.app X) = S.id (endofunctor.obj X)

/-- A left-exact monad on `S`: a monad whose underlying endofunctor preserves terminal
    objects and pullbacks. -/
structure LexMonad (S : Cat.{u}) where
  monad : CatMonad S
  preserves_terminal : PreservesTerminal monad.endofunctor
  preserves_pullbacks : PreservesPullbacks monad.endofunctor

/-- The shape monad `t_* ∘ t^*` induced by a geometric morphism `t : E → S`. -/
def shapeCatMonad {E : Cat.{u1}} {S : Cat.{u2}}
    (t : GeomMorphism E S) : CatMonad S where
  endofunctor := compFunctor t.dirImg t.invImg
  unit := t.adj.unit
  mult :=
    { app := fun X => t.dirImg.map (t.adj.counit.app (t.invImg.obj X))
      naturality := fun {X Y} f => by
        have h1 := t.adj.counit.naturality (t.invImg.map f)
        have h2 := congrArg t.dirImg.map h1
        have hL := t.dirImg.map_comp (t.invImg.map (t.dirImg.map (t.invImg.map f)))
          (t.adj.counit.app (t.invImg.obj Y))
        have hR := t.dirImg.map_comp (t.adj.counit.app (t.invImg.obj X)) (t.invImg.map f)
        exact hL.symm.trans (h2.trans hR) }
  assoc := fun X => by
    have h1 := t.adj.counit.naturality (t.adj.counit.app (t.invImg.obj X))
    have h2 := congrArg t.dirImg.map h1
    have hL := t.dirImg.map_comp (t.invImg.map (t.dirImg.map (t.adj.counit.app (t.invImg.obj X))))
      (t.adj.counit.app (t.invImg.obj X))
    have hR := t.dirImg.map_comp (t.adj.counit.app (t.invImg.obj (t.dirImg.obj (t.invImg.obj X))))
      (t.adj.counit.app (t.invImg.obj X))
    exact hL.symm.trans (h2.trans hR)
  left_unit := fun X => t.adj.right_triangle (t.invImg.obj X)
  right_unit := fun X => by
    have h1 := t.adj.left_triangle X
    have h2 := congrArg t.dirImg.map h1
    have hL := t.dirImg.map_comp (t.invImg.map (t.adj.unit.app X))
      (t.adj.counit.app (t.invImg.obj X))
    exact hL.symm.trans (h2.trans (t.dirImg.map_id (t.invImg.obj X)))

/-- An algebra for a monad `M` on `S`. -/
structure EMObj {S : Cat.{u}} (M : CatMonad S) where
  carrier : S.Obj
  act : S.Hom (M.endofunctor.obj carrier) carrier
  act_unit : S.comp (M.unit.app carrier) act = S.id carrier
  act_mult : S.comp (M.endofunctor.map act) act = S.comp (M.mult.app carrier) act

/-- A homomorphism of algebras for a monad `M` on `S`. -/
structure EMHom {S : Cat.{u}} (M : CatMonad S) (A B : EMObj M) where
  hom : S.Hom A.carrier B.carrier
  comm : S.comp A.act hom = S.comp (M.endofunctor.map hom) B.act

/-- The Eilenberg–Moore category `EM(M)` of algebras for a monad `M`. -/
def EMCat {S : Cat.{u}} (M : CatMonad S) : Cat.{u} where
  Obj := EMObj M
  Hom := EMHom M
  id := fun A =>
    { hom := S.id A.carrier
      comm := (S.comp_id A.act).trans
        ((S.id_comp A.act).symm.trans
          (congrArg (fun k => S.comp k A.act) (M.endofunctor.map_id A.carrier).symm)) }
  comp := fun {A B C} f g =>
    { hom := S.comp f.hom g.hom
      comm := by
        have h1 : S.comp A.act (S.comp f.hom g.hom) = S.comp (S.comp A.act f.hom) g.hom :=
          (S.assoc A.act f.hom g.hom).symm
        have h2 : S.comp (S.comp A.act f.hom) g.hom =
            S.comp (S.comp (M.endofunctor.map f.hom) B.act) g.hom :=
          congrArg (fun k => S.comp k g.hom) f.comm
        have h3 : S.comp (S.comp (M.endofunctor.map f.hom) B.act) g.hom =
            S.comp (M.endofunctor.map f.hom) (S.comp B.act g.hom) :=
          S.assoc (M.endofunctor.map f.hom) B.act g.hom
        have h4 : S.comp (M.endofunctor.map f.hom) (S.comp B.act g.hom) =
            S.comp (M.endofunctor.map f.hom) (S.comp (M.endofunctor.map g.hom) C.act) :=
          congrArg (S.comp (M.endofunctor.map f.hom)) g.comm
        have h5 : S.comp (M.endofunctor.map f.hom) (S.comp (M.endofunctor.map g.hom) C.act) =
            S.comp (S.comp (M.endofunctor.map f.hom) (M.endofunctor.map g.hom)) C.act :=
          (S.assoc (M.endofunctor.map f.hom) (M.endofunctor.map g.hom) C.act).symm
        have h6 : S.comp (S.comp (M.endofunctor.map f.hom) (M.endofunctor.map g.hom)) C.act =
            S.comp (M.endofunctor.map (S.comp f.hom g.hom)) C.act :=
          congrArg (fun k => S.comp k C.act) (M.endofunctor.map_comp f.hom g.hom).symm
        exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))) }
  id_comp := fun f => by
    cases f
    simp [S.id_comp]
  comp_id := fun f => by
    cases f
    simp [S.comp_id]
  assoc := fun f g h => by
    cases f
    cases g
    cases h
    simp [S.assoc]

/-- The free algebra functor `F : S → EM(M)`. -/
def emFree {S : Cat.{u}} (M : CatMonad S) : CatFunctor S (EMCat M) where
  obj := fun X =>
    { carrier := M.endofunctor.obj X
      act := M.mult.app X
      act_unit := M.left_unit X
      act_mult := M.assoc X }
  map := fun f =>
    { hom := M.endofunctor.map f
      comm := (M.mult.naturality f).symm }
  map_id := fun X => by
    dsimp [EMCat]
    congr 1
    exact M.endofunctor.map_id X
  map_comp := fun f g => by
    dsimp [EMCat]
    congr 1
    exact M.endofunctor.map_comp f g

/-- The forgetful functor `U : EM(M) → S`. -/
def emForget {S : Cat.{u}} (M : CatMonad S) : CatFunctor (EMCat M) S where
  obj := fun A => A.carrier
  map := fun f => f.hom
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- A geometric morphism is connected if its unit is a natural isomorphism. -/
def IsConnected {E : Cat.{u1}} {S : Cat.{u2}} (t : GeomMorphism E S) : Prop :=
  ∃ ηInv : NatTrans (compFunctor t.dirImg t.invImg) (idFunctor S),
    (∀ X : S.Obj, S.comp (t.adj.unit.app X) (ηInv.app X) = S.id X) ∧
    (∀ X : S.Obj, S.comp (ηInv.app X) (t.adj.unit.app X) = S.id (t.dirImg.obj (t.invImg.obj X)))

/-- Equivalence of categories witnessed by a quasi-inverse and natural isomorphisms. -/
def IsCatEquivalence {C : Cat.{u1}} {D : Cat.{u2}} (F : CatFunctor C D) : Prop :=
  ∃ (G : CatFunctor D C)
    (η : NatTrans (idFunctor C) (compFunctor G F))
    (ηInv : NatTrans (compFunctor G F) (idFunctor C))
    (ε : NatTrans (compFunctor F G) (idFunctor D))
    (εInv : NatTrans (idFunctor D) (compFunctor F G)),
    (∀ X : C.Obj, C.comp (η.app X) (ηInv.app X) = C.id X) ∧
    (∀ X : C.Obj, C.comp (ηInv.app X) (η.app X) = C.id (G.obj (F.obj X))) ∧
    (∀ Y : D.Obj, D.comp (ε.app Y) (εInv.app Y) = D.id (F.obj (G.obj Y))) ∧
    (∀ Y : D.Obj, D.comp (εInv.app Y) (ε.app Y) = D.id Y)

/-- The category of small sets (`Type 0`). -/
def SetCat : Cat.{0} where
  Obj := Type
  Hom := fun X Y => X → Y
  id := fun _ x => x
  comp := fun f g x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The product category `Set × Set`. -/
def SetProdCat : Cat.{0} where
  Obj := Type × Type
  Hom := fun X Y => (X.1 → Y.1) × (X.2 → Y.2)
  id := fun _ => (fun x => x, fun y => y)
  comp := fun f g => (fun x => g.1 (f.1 x), fun y => g.2 (f.2 y))
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- Main theorem (mo-475869):
1. Every geometric morphism `t : E → S` induces a left-exact shape monad `t_* ∘ t^*` on `S`.
2. Every left-exact monad `T` on `S` is realized as the shape monad of a geometric morphism
   `EM(T) → S` with inverse image `emFree` and direct image `emForget`.
3. Every geometric morphism `t : E → S` admits an Eilenberg–Moore comparison functor
   `K : E → EM(shape(t))` with `emForget ∘ K = t_*` and `K ∘ t^* = emFree`, and if `t` is
   connected then `emForget : EM(shape(t)) → S` is an equivalence of categories.
4. On `SetCat`, there is a non-connected geometric morphism `SetProdCat → SetCat` (giving a
   non-trivial shape monad), and there is a monad on `SetCat` that does not preserve terminal
   objects and hence cannot be the shape of any geometric morphism. -/
theorem main :
    (∀ {E : Cat.{u1}} {S : Cat.{u2}} (t : GeomMorphism E S),
      PreservesTerminal (shapeCatMonad t).endofunctor ∧
      PreservesPullbacks (shapeCatMonad t).endofunctor) ∧
    (∀ {S : Cat.{u}} (T : LexMonad S),
      ∃ g : GeomMorphism (EMCat T.monad) S,
        g.invImg = emFree T.monad ∧
        g.dirImg = emForget T.monad ∧
        shapeCatMonad g = T.monad) ∧
    (∀ {E : Cat.{u1}} {S : Cat.{u2}} (t : GeomMorphism E S),
      (∃ K : CatFunctor E (EMCat (shapeCatMonad t)),
        compFunctor (emForget (shapeCatMonad t)) K = t.dirImg ∧
        compFunctor K t.invImg = emFree (shapeCatMonad t)) ∧
      (IsConnected t → IsCatEquivalence (emForget (shapeCatMonad t)))) ∧
    (∃ t : GeomMorphism SetProdCat SetCat, ¬ IsConnected t) ∧
    (∃ M : CatMonad SetCat, ¬ PreservesTerminal M.endofunctor ∧
      ∀ {E : Cat.{0}} (t : GeomMorphism E SetCat), shapeCatMonad t ≠ M) := by
  sorry

end OMA.S_mo_475869

import Mathlib

/-!
Source: https://mathoverflow.net/questions/101499
Credit: @kent234535

Scope: the specific question about the graph-forgetful functor, with strict
pivotal functors. A left adjoint to this functor cannot induce a cartesian
monad. The comparison is for an actual pullback of directed graphs.
-/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open ExactPairing HasRightDual

namespace OMA.S_mo_101499

abbrev chosenDual {C : Type} [Category C] [MonoidalCategory C] [h : RightRigidCategory C]
    (X : C) : C := @rightDual C _ _ X (h.rightDual X)

abbrev chosenMate {C : Type} [Category C] [MonoidalCategory C] [h : RightRigidCategory C]
    {X Y : C} (f : X ⟶ Y) : chosenDual Y ⟶ chosenDual X :=
  @rightAdjointMate C _ _ X Y (h.rightDual X) (h.rightDual Y) f

def dualUnit {C : Type} [Category C] [MonoidalCategory C] [h : RightRigidCategory C] :
    chosenDual (𝟙_ C) ≅ 𝟙_ C :=
  rightDualIso (h.rightDual (𝟙_ C)).exact exactPairingUnit

structure Pivotal where
  obj : Type
  [category : Category obj]
  [monoidal : MonoidalCategory obj]
  [rigid : RightRigidCategory obj]
  pivotal : ∀ X : obj, X ≅ chosenDual (chosenDual X)
  naturality : ∀ {X Y : obj} (f : X ⟶ Y), f ≫ (pivotal Y).hom =
    (pivotal X).hom ≫ chosenMate (chosenMate f)
  unit : (pivotal (𝟙_ obj)).hom = (dualUnit (C := obj)).inv ≫ chosenMate (dualUnit (C := obj)).hom
  tensor : ∀ X Y : obj, (pivotal (X ⊗ Y)).hom =
    ((pivotal X).hom ⊗ₘ (pivotal Y).hom) ≫
      (rightDualTensorIso (chosenDual Y) (chosenDual X)).inv ≫
      chosenMate (rightDualTensorIso X Y).hom

instance (C : Pivotal) : Category C.obj := C.category
instance (C : Pivotal) : MonoidalCategory C.obj := C.monoidal
instance (C : Pivotal) : RightRigidCategory C.obj := C.rigid

def Pivotal.graph (C : Pivotal) : Quiv := Quiv.of C.obj

/-- Strict monoidal functors that preserve the chosen pivotal data. -/
structure PivotalMap (A B : Pivotal) where
  F : A.obj ⥤ B.obj
  unitObj : F.obj (𝟙_ A.obj) = 𝟙_ B.obj
  tensorObj : ∀ X Y : A.obj, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y
  tensorMap : ∀ {X Y X' Y' : A.obj} (f : X ⟶ Y) (g : X' ⟶ Y'),
    HEq (F.map (f ⊗ₘ g)) (F.map f ⊗ₘ F.map g)
  associatorMap : ∀ X Y Z : A.obj,
    HEq (F.map (α_ X Y Z).hom) (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom
  leftUnitorMap : ∀ X : A.obj, HEq (F.map (λ_ X).hom) (λ_ (F.obj X)).hom
  rightUnitorMap : ∀ X : A.obj, HEq (F.map (ρ_ X).hom) (ρ_ (F.obj X)).hom
  dualObj : ∀ X : A.obj, F.obj (rightDual X) = rightDual (F.obj X)
  cupMap : ∀ X : A.obj, HEq (F.map (η_ X (rightDual X))) (η_ (F.obj X) (rightDual (F.obj X)))
  capMap : ∀ X : A.obj, HEq (F.map (ε_ X (rightDual X))) (ε_ (F.obj X) (rightDual (F.obj X)))
  pivotalMap : ∀ X : A.obj, HEq (F.map (A.pivotal X).hom) (B.pivotal (F.obj X)).hom

def PivotalMap.graphMap {A B : Pivotal} (f : PivotalMap A B) : A.graph ⟶ B.graph :=
  f.F.toPrefunctor

/-- This is the universal property supplied at a graph by any left adjoint
to the forgetful functor. -/
structure FreeOn (G : Quiv.{0,0}) where
  value : Pivotal
  gen : G ⟶ value.graph
  lift_unique : ∀ (A : Pivotal) (a : G ⟶ A.graph),
    ∃! f : PivotalMap value A, gen ≫ f.graphMap = a

abbrev loops (E : Type) : Quiv.{0,0} := Quiv.of (Quiver.SingleObj E)

def loopMap {E : Type} {G : Quiv.{0,0}} (X : G) (f : E → (X ⟶ X)) : loops E ⟶ G where
  obj := fun _ => X
  map := fun e => f e

def labelMap {E F : Type} (f : E → F) : loops E ⟶ loops F :=
  Quiver.SingleObj.toPrefunctor f

def first : loops (Bool × Bool) ⟶ loops Bool := labelMap Prod.fst
def second : loops (Bool × Bool) ⟶ loops Bool := labelMap Prod.snd
def terminal : loops Bool ⟶ loops Unit := labelMap fun _ => ()

def sourceCone : PullbackCone terminal terminal :=
  PullbackCone.mk first second (by rfl)

theorem main : Nonempty (IsLimit sourceCone) ∧
    ∀ (P : FreeOn (loops (Bool × Bool))) (X Y : FreeOn (loops Bool)),
      ∃ (L : PivotalMap P.value X.value) (R : PivotalMap P.value Y.value),
        P.gen ≫ L.graphMap = first ≫ X.gen ∧ P.gen ≫ R.graphMap = second ≫ Y.gen ∧
        ∃ a b : loops Unit ⟶ P.value.graph,
          a ≠ b ∧ a ≫ L.graphMap = b ≫ L.graphMap ∧ a ≫ R.graphMap = b ≫ R.graphMap := by
  sorry

end OMA.S_mo_101499

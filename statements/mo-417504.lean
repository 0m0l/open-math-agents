import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Products

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_417504

/-- A small abelian category. -/
structure AbelianCat where
  obj : Type
  cat : Category.{0} obj
  ab : @Abelian obj cat

instance (A : AbelianCat) : Category.{0} A.obj := A.cat
instance (A : AbelianCat) : Abelian A.obj := A.ab

/-- An exact functor between small abelian categories (preserving finite limits and finite colimits). -/
structure ExactFunctor (A B : AbelianCat) where
  functor : A.obj ⥤ B.obj
  presFinLim : PreservesFiniteLimits functor
  presFinColim : PreservesFiniteColimits functor

/-- A small abelian category satisfying Grothendieck's axiom AB3 (all small coproducts exist). -/
structure AB3Cat where
  toAbelian : AbelianCat
  hasCoprod : HasCoproducts.{0} toAbelian.obj

instance (A : AB3Cat) : HasCoproducts.{0} A.toAbelian.obj := A.hasCoprod

/-- An exact functor between AB3 abelian categories that also preserves all small coproducts. -/
structure AB3Functor (A B : AB3Cat) extends ExactFunctor A.toAbelian B.toAbelian where
  presCoprod : ∀ J : Type, PreservesColimitsOfShape (Discrete J) functor

/-- A small abelian category satisfying Grothendieck's axiom AB4 (AB3 + exactness of coproducts). -/
structure AB4Cat where
  toAB3 : AB3Cat
  isAB4 : AB4.{0} toAB3.toAbelian.obj

/-- A strict diagram of small abelian categories and exact functors indexed by a small category `I`. -/
structure AbelianDiagram (I : Type) [Category.{0} I] where
  obj : I → AbelianCat
  map : ∀ {i j : I}, (i ⟶ j) → ExactFunctor (obj i) (obj j)
  map_id : ∀ i : I, (map (𝟙 i)).functor = 𝟭 (obj i).obj
  map_comp : ∀ {i j k : I} (u : i ⟶ j) (v : j ⟶ k),
    (map (u ≫ v)).functor = (map u).functor ⋙ (map v).functor

/-- Objects of the pseudo-2-limit of a diagram `D` of abelian categories and exact functors. -/
structure PsLimObj {I : Type} [Category.{0} I] (D : AbelianDiagram I) where
  obj : ∀ i : I, (D.obj i).obj
  iso : ∀ {i j : I} (u : i ⟶ j), (D.map u).functor.obj (obj i) ≅ obj j
  iso_id : ∀ i : I,
    (iso (𝟙 i)).hom = eqToHom (congrArg (fun F => F.obj (obj i)) (D.map_id i))
  iso_comp : ∀ {i j k : I} (u : i ⟶ j) (v : j ⟶ k),
    (iso (u ≫ v)).hom =
      eqToHom (congrArg (fun F => F.obj (obj i)) (D.map_comp u v)) ≫
        (D.map v).functor.map (iso u).hom ≫ (iso v).hom

/-- Morphisms in the pseudo-2-limit of `D`. -/
structure PsLimHom {I : Type} [Category.{0} I] {D : AbelianDiagram I}
    (X Y : PsLimObj D) where
  app : ∀ i : I, X.obj i ⟶ Y.obj i
  comm : ∀ {i j : I} (u : i ⟶ j),
    (D.map u).functor.map (app i) ≫ (Y.iso u).hom = (X.iso u).hom ≫ app j

theorem main :
    (∃ (B : Bicategory.{0, 0} AbelianCat),
      (∀ A B' : AbelianCat, B.Hom A B' = ExactFunctor A B') ∧
      @Bicategory.Strict AbelianCat B) ∧
    (∃ (B3 : Bicategory.{0, 0} AB3Cat),
      (∀ A B' : AB3Cat, B3.Hom A B' = AB3Functor A B') ∧
      @Bicategory.Strict AB3Cat B3) ∧
    (∃ (B4 : Bicategory.{0, 0} AB4Cat),
      (∀ A B' : AB4Cat, B4.Hom A B' = AB3Functor A.toAB3 B'.toAB3) ∧
      @Bicategory.Strict AB4Cat B4) ∧
    (∀ (I : Type) [Category.{0} I] (D : AbelianDiagram I),
      ∃ (instCat : Category.{0} (PsLimObj D)),
        (∀ X Y : PsLimObj D, instCat.Hom X Y = PsLimHom X Y) ∧
        Nonempty (@Abelian (PsLimObj D) instCat) ∧
        (∀ i : I, ∃ (π : @Functor (PsLimObj D) instCat (D.obj i).obj (D.obj i).cat),
          (∀ X : PsLimObj D, π.obj X = X.obj i) ∧
          @PreservesFiniteLimits (PsLimObj D) instCat (D.obj i).obj (D.obj i).cat π ∧
          @PreservesFiniteColimits (PsLimObj D) instCat (D.obj i).obj (D.obj i).cat π)) := by
  sorry

end OMA.S_mo_417504

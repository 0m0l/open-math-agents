import Mathlib

/-!
# Frobenius monads and groupoids

Ben Sprott, MathOverflow question https://mathoverflow.net/questions/307040

Does the 2-category of groupoids admit a nontrivial Frobenius monad?

The question specifies the 2-category of groupoids. We use all small groupoids in
an arbitrary fixed universe, with functors as 1-morphisms and natural transformations
as 2-morphisms. We use the weak 2-categorical reading indicated by Simon Henry's
comment. Thus a monad is a pseudomonad on this 2-category. The Frobenius condition
uses the self-pseudoadjunction formulation in Lauda, Definition 31, with the
composite of multiplication and the Frobenius functional as counit.
https://mathoverflow.net/questions/307040#comment1010583_307040
https://arxiv.org/abs/math/0502550

The opening sentence says the search on Set failed and cites Todd Trimble's
answer, which leaves the identity as the trivial case. Accordingly, nontrivial
means that the monad unit fails to be an equivalence at some groupoid. A unit
that is an equivalence at every groupoid gives an equivalence from the identity
pseudomonad to the given pseudomonad.
https://mathoverflow.net/a/279989

Not stated here: the polynomial-form question is a separate second part.

As a finite check of the self-pseudoadjunction obstruction at the terminal
groupoid 1, we counted objects, arrows, connected components, and automorphisms
of component representatives in the functor groupoids from 1 to G and from G
to 1. We used the empty groupoid, the terminal groupoid, the discrete two-object
groupoid, the one-object groupoid of the cyclic group of order two, and the
groupoid on two objects with a unique arrow between each ordered pair. The
component and automorphism counts agreed exactly for the terminal groupoid
and the last example, both equivalent to 1.
-/

namespace OMA.S_mo_307040

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

universe u

/-- Small groupoids, functors, and natural transformations. -/
abbrev Groupoids :=
  InducedBicategory Cat.{u, u} (Grpd.forgetToCat.obj : Grpd.{u, u} → Cat.{u, u})

abbrev Endofunctor := Pseudofunctor Groupoids.{u} Groupoids.{u}
abbrev EndofunctorMaps := PrelaxFunctor Groupoids.{u} Groupoids.{u}
abbrev identity := Pseudofunctor.id Groupoids.{u}

/-- The components of a pseudonatural transformation and their naturality isomorphisms.
Whiskering and composition below only use these fields of the transformations. -/
structure TransformationComponents (F G : EndofunctorMaps.{u}) where
  app (X : Groupoids.{u}) : F.obj X ⟶ G.obj X
  naturality {X Y : Groupoids.{u}} (f : X ⟶ Y) :
    F.map f ≫ app Y ≅ app X ≫ G.map f

namespace TransformationComponents

variable {F G H : Endofunctor.{u}}

abbrev of (a : F ⟶ G) : TransformationComponents F.toPrelaxFunctor G.toPrelaxFunctor :=
  ⟨a.app, a.naturality⟩

variable {F' G' H' : EndofunctorMaps.{u}}

abbrev comp (a : TransformationComponents F' G') (b : TransformationComponents G' H') :
    TransformationComponents F' H' where
  app X := a.app X ≫ b.app X
  naturality {X Y} f :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (a.naturality f) (b.app Y) ≪≫
      (α_ _ _ _) ≪≫ whiskerLeftIso (a.app X) (b.naturality f) ≪≫ (α_ _ _ _).symm

abbrev before (K : EndofunctorMaps.{u}) (a : TransformationComponents F' G') :
    TransformationComponents (K.comp F') (K.comp G') where
  app X := a.app (K.obj X)
  naturality f := a.naturality (K.map f)

abbrev after (K : Endofunctor.{u}) (a : TransformationComponents F' G') :
    TransformationComponents (F'.comp K.toPrelaxFunctor) (G'.comp K.toPrelaxFunctor) where
  app X := K.map (a.app X)
  naturality f :=
    (K.mapComp _ _).symm ≪≫ K.map₂Iso (a.naturality f) ≪≫ K.mapComp _ _

end TransformationComponents

/-- An invertible modification between the indicated composites of pseudonatural
transformations. -/
structure ModificationIso {F G : EndofunctorMaps.{u}}
    (a b : TransformationComponents F G) where
  app (X : Groupoids.{u}) : a.app X ≅ b.app X
  naturality {X Y : Groupoids.{u}} (f : X ⟶ Y) :
    F.map f ◁ (app Y).hom ≫ (b.naturality f).hom =
      (a.naturality f).hom ≫ (app X).hom ▷ G.map f

/-- Apply a pseudofunctor to a 2-cell between two composites. -/
abbrev mapBetweenComposites (T : Endofunctor.{u}) {A B C D : Groupoids.{u}}
    {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ C} {k : C ⟶ D} (a : f ≫ g ⟶ h ≫ k) :
    T.map f ≫ T.map g ⟶ T.map h ≫ T.map k :=
  (T.mapComp f g).inv ≫ T.map₂ a ≫ (T.mapComp h k).hom

/-- Apply a pseudofunctor to a 2-cell from a composite to an identity. -/
abbrev mapFromCompositeToId (T : Endofunctor.{u}) {A B : Groupoids.{u}}
    {f : A ⟶ B} {g : B ⟶ A} (a : f ≫ g ⟶ 𝟙 A) :
    T.map f ≫ T.map g ⟶ 𝟙 (T.obj A) :=
  (T.mapComp f g).inv ≫ T.map₂ a ≫ (T.mapId A).hom

open TransformationComponents in
/-- A pseudomonad, with its pentagon and unit triangle. -/
structure PseudomonadData (T : Endofunctor.{u}) where
  unit : identity ⟶ T
  multiplication : T.comp T ⟶ T
  leftUnit : ModificationIso
    ((before T.toPrelaxFunctor (of unit)).comp (of multiplication)) (of (𝟙 T))
  rightUnit : ModificationIso
    ((after T (of unit)).comp (of multiplication)) (of (𝟙 T))
  associativity : ModificationIso
    ((after T (of multiplication)).comp (of multiplication))
    ((before T.toPrelaxFunctor (of multiplication)).comp (of multiplication))
  pentagon (X : Groupoids.{u}) :
    mapBetweenComposites T (associativity.app X).hom ▷ multiplication.app X ≫
      T.map (multiplication.app (T.obj X)) ◁ (associativity.app X).hom ≫
      (associativity.app (T.obj X)).hom ▷ multiplication.app X =
    T.map (T.map (multiplication.app X)) ◁ (associativity.app X).hom ≫
      (multiplication.naturality (multiplication.app X)).hom ▷ multiplication.app X ≫
      multiplication.app (T.obj (T.obj X)) ◁ (associativity.app X).hom
  triangle (X : Groupoids.{u}) :
    T.map (unit.app (T.obj X)) ◁ (associativity.app X).hom ≫
      (rightUnit.app (T.obj X)).hom ▷ multiplication.app X =
    mapFromCompositeToId T (leftUnit.app X).hom ▷ multiplication.app X

open TransformationComponents in
/-- The Frobenius functional makes the composite of multiplication and the functional
the counit of a self-pseudoadjunction. The two equations are its swallowtail identities. -/
structure FrobeniusPseudomonad (T : Endofunctor.{u}) extends PseudomonadData T where
  functional : T ⟶ identity
  coevaluation : identity ⟶ T.comp T
  leftTriangle : ModificationIso
    ((after T (of coevaluation)).comp
      (before T.toPrelaxFunctor (of (multiplication ≫ functional)))) (of (𝟙 T))
  rightTriangle : ModificationIso
    ((before T.toPrelaxFunctor (of coevaluation)).comp
      (after T (of (multiplication ≫ functional)))) (of (𝟙 T))
  unitCoherence (X : Groupoids.{u}) :
    coevaluation.app X ◁ (rightTriangle.app (T.obj X)).hom =
      (coevaluation.naturality (coevaluation.app X)).hom ▷
        T.map ((multiplication ≫ functional).app (T.obj X)) ≫
      coevaluation.app X ◁ mapFromCompositeToId T (leftTriangle.app X).hom
  counitCoherence (X : Groupoids.{u}) :
    mapFromCompositeToId T (rightTriangle.app X).hom ▷ (multiplication ≫ functional).app X =
      T.map (coevaluation.app (T.obj X)) ◁
        ((multiplication ≫ functional).naturality ((multiplication ≫ functional).app X)).hom ≫
      (leftTriangle.app (T.obj X)).hom ▷ (multiplication ≫ functional).app X

theorem main : ∃ (T : Endofunctor.{u}) (M : FrobeniusPseudomonad T),
    ∃ X : Groupoids.{u}, ¬ (M.unit.app X).hom.toFunctor.IsEquivalence := by
  sorry

end OMA.S_mo_307040

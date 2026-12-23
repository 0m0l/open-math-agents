import Mathlib

/-!
# Derived category of a fiber product

Federico Barbacovi, https://mathoverflow.net/questions/350850

For a fiber product of Noetherian schemes, is the square of ordinary unbounded
quasi-coherent derived categories and derived pullback functors a pushout?

The opening sentence supplies the ordinary scheme pullback and Noetherianity
of all four schemes. From the two choices for D in the sentence following the
diagram, we take the unbounded quasi-coherent choice. We model it by the full
subcategory of the derived category of modules with quasi-coherent cohomology,
using the equivalence for Noetherian schemes in
https://stacks.math.columbia.edu/tag/09T4. In that same sentence, pullback of
modules on derived categories is interpreted as total left derived pullback.
The comparison around the square is induced by the usual comparison of
composites of module pullback.

We take the pushout question in ordinary categories up to natural isomorphism,
the ordinary version considered in the paragraph after the diagram. For each
target, restriction must give an equivalence with the category of pairs of
functors out of the two sides equipped with a compatible natural isomorphism
over the base. Schemes and module carriers are in universe u. Target objects
and morphisms are both in universe u + 1, the universe of the derived
categories in this model. In particular a derived category can itself serve
as a target for the stated universal property.

Not stated here: the bounded coherent choice and the derived fiber product
with infinity or DG category enhancements, since this states the ordinary
unbounded quasi-coherent part.

For the fold maps from two copies of the spectrum of the field with two
elements to one copy, the fiber product has four points. We checked over
that field that the row and column projectors commute on the four components.
On the direct sum of two one-dimensional spaces, the products of the
first-summand projector and its shear conjugate in the two orders have
upper-right entries 1 and 0. Lean checked that the header has only the
universe parameter u and that this square refutes the header at every u,
with the derived category of modules on the base as target.
-/

namespace OMA.S_mo_350850

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe u

noncomputable section

instance (X : Scheme.{u}) : HasDerivedCategory.{u + 1} X.Modules :=
  HasDerivedCategory.standard _

abbrev hasQuasicoherentCohomology (X : Scheme.{u}) :
    ObjectProperty (DerivedCategory X.Modules) :=
  fun K => ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj K).IsQuasicoherent

abbrev D (X : Scheme.{u}) :=
  (hasQuasicoherentCohomology X).FullSubcategory

abbrev pullbackOnComplexes {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)

def pullbackSquareOnComplexes {X Y W Z : Scheme.{u}}
    {p : X ⟶ Y} {q : X ⟶ W} {f : Y ⟶ Z} {g : W ⟶ Z} (h : p ≫ f = q ≫ g) :
    pullbackOnComplexes f ⋙ pullbackOnComplexes p ≅
      pullbackOnComplexes g ⋙ pullbackOnComplexes q :=
  NatIso.mapHomologicalComplex
    (Scheme.Modules.pullbackComp p f ≪≫ Scheme.Modules.pullbackCongr h ≪≫
      (Scheme.Modules.pullbackComp q g).symm) (ComplexShape.up ℤ)

structure DerivedPullback {X Y : Scheme.{u}} (f : X ⟶ Y) where
  functor : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules
  comparison : DerivedCategory.Q ⋙ functor ⟶ pullbackOnComplexes f ⋙ DerivedCategory.Q
  isDerived : functor.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))
  preservesQuasicoherence (K : D Y) : hasQuasicoherentCohomology X (functor.obj K.obj)

def DerivedPullback.restrict {X Y : Scheme.{u}} {f : X ⟶ Y} (F : DerivedPullback f) :
    D Y ⥤ D X :=
  (hasQuasicoherentCohomology X).lift
    ((hasQuasicoherentCohomology Y).ι ⋙ F.functor) F.preservesQuasicoherence

def DerivedPullback.compComparison {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (F : DerivedPullback f) (G : DerivedPullback g) :
    DerivedCategory.Q ⋙ G.functor ⋙ F.functor ⟶
      (pullbackOnComplexes g ⋙ pullbackOnComplexes f) ⋙ DerivedCategory.Q :=
  whiskerRight G.comparison F.functor ≫ whiskerLeft (pullbackOnComplexes g) F.comparison

def restrictSquare {X Y W Z : Scheme.{u}}
    {p : X ⟶ Y} {q : X ⟶ W} {f : Y ⟶ Z} {g : W ⟶ Z}
    (P : DerivedPullback p) (Q : DerivedPullback q)
    (F : DerivedPullback f) (G : DerivedPullback g)
    (e : F.functor ⋙ P.functor ≅ G.functor ⋙ Q.functor) :
    F.restrict ⋙ P.restrict ≅ G.restrict ⋙ Q.restrict :=
  NatIso.ofComponents (fun K => (hasQuasicoherentCohomology X).isoMk (e.app K.obj))
    (fun a => (hasQuasicoherentCohomology X).ι.map_injective (e.hom.naturality a.hom))

section Cocones

variable {A B C E : Type (u + 1)}
  [Category.{u + 1} A] [Category.{u + 1} B] [Category.{u + 1} C] [Category.{u + 1} E]

abbrev coconeProperty (f : A ⥤ B) (g : A ⥤ C) (T : Type (u + 1)) [Category.{u + 1} T] :
    ObjectProperty (Comma ((whiskeringLeft A B T).obj f) ((whiskeringLeft A C T).obj g)) :=
  fun K => IsIso K.hom

def restrictCocone {f : A ⥤ B} {g : A ⥤ C} {p : B ⥤ E} {q : C ⥤ E}
    (e : f ⋙ p ≅ g ⋙ q) (T : Type (u + 1)) [Category.{u + 1} T] :
    (E ⥤ T) ⥤ (coconeProperty f g T).FullSubcategory :=
  (coconeProperty f g T).lift
    { obj H := ⟨p ⋙ H, q ⋙ H, (isoWhiskerRight e H).hom⟩
      map a :=
        { left := whiskerLeft p a
          right := whiskerLeft q a
          w := by
            ext K
            exact (a.naturality (e.hom.app K)).symm }
      map_id H := by
        apply Comma.hom_ext <;> rfl
      map_comp a b := by
        apply Comma.hom_ext <;> rfl }
    (fun H => (isoWhiskerRight e H).isIso_hom)

end Cocones

theorem main :
    ∀ (X Y W Z : Scheme.{u}) [IsNoetherian X] [IsNoetherian Y]
      [IsNoetherian W] [IsNoetherian Z] (p : X ⟶ Y) (q : X ⟶ W) (f : Y ⟶ Z) (g : W ⟶ Z)
      (h : IsPullback p q f g),
    ∃ (P : DerivedPullback p) (Q : DerivedPullback q)
      (F : DerivedPullback f) (G : DerivedPullback g)
      (e : F.functor ⋙ P.functor ≅ G.functor ⋙ Q.functor),
      whiskerLeft DerivedCategory.Q e.hom ≫ Q.compComparison G =
        P.compComparison F ≫ whiskerRight (pullbackSquareOnComplexes h.w).hom DerivedCategory.Q ∧
      ∀ (T : Type (u + 1)) [Category.{u + 1} T],
        (restrictCocone (restrictSquare P Q F G e) T).IsEquivalence := by
  sorry

end

end OMA.S_mo_350850

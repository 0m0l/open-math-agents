import Mathlib

/-!
# Homotopy limits commute with right Quillen functors

Source: https://mathoverflow.net/questions/291905
Asker: iron feliks
Credit: @evnsnclr

For every small diagram of bisimplicial sets, taking the diagonal of its homotopy
limit gives the same weak homotopy type as taking the homotopy limit of its
objectwise diagonals.

The phrase «bisimplicial sets with diagonal model structure» uses presheaves on
the product of two copies of the simplex category. The sentence specifying
diagonal weak equivalences and monomorphisms determines the two classes used
for the bisimplicial diagram structure. The «usual model structure» on
simplicial sets is Kan–Quillen. Its weak equivalences are expressed by the
equivalent factorization criterion of an anodyne extension followed by a map
with the right lifting property against every monomorphism.

The sentence «Let X′ be fibrant replacement of X in the injective model
structure» specifies the limit of a fibrant replacement as the representative
of each homotopy limit. Mathlib chooses the replacement along a trivial
cofibration. The two diagram model structures are supplied with their defining
objectwise cofibrations and weak equivalences. The question also grants that
the induced diagonal functor is right Quillen. The displayed comparison uses
isomorphism after localization at simplicial weak equivalences for the symbol
≃. The indexing category I is arbitrary and small relative to the universe
of simplex sets, so the indicated limits exist.

Not stated here: the title alone suggests arbitrary right Quillen functors.
The displayed claim and the proof under review concern the diagonal functor.

A related MathOverflow answer gives the general injective-replacement argument
for right Quillen functors (https://mathoverflow.net/a/402539).

Controls: the ordinary-limit step was checked by enumerating compatible tuples
on both sides in simplex degrees 0 through 3. The empty diagram gave counts
(1, 1, 1, 1). A one-object diagram and a cospan with values given by finite
disjoint unions of the external square of the standard 1-simplex gave
(8, 18, 32, 50) and (12, 27, 48, 75), respectively.
-/

namespace OMA.S_mo_291905

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u v w

abbrev BisimplicialSet : Type (u + 1) :=
  (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⥤ Type u

def diagonal : BisimplicialSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ)

def simplicialWeakEquivalences : MorphismProperty SSet.{u} :=
  SSet.anodyneExtensions.comp (MorphismProperty.monomorphisms SSet.{u}).rlp

def IsInjectiveModelStructure {C : Type*} [Category* C]
    (I : Type*) [Category* I] (W : MorphismProperty C) [ModelCategory (I ⥤ C)] : Prop :=
  cofibrations (I ⥤ C) = (MorphismProperty.monomorphisms C).functorCategory I ∧
    weakEquivalences (I ⥤ C) = W.functorCategory I

def IsRightQuillen {C D : Type*} [Category* C] [Category* D]
    [ModelCategory C] [ModelCategory D] (F : C ⥤ D) : Prop :=
  F.IsRightAdjoint ∧
    fibrations C ≤ (fibrations D).inverseImage F ∧
    trivialFibrations C ≤ (trivialFibrations D).inverseImage F

noncomputable def homotopyLimit {I C : Type*} [Category* I] [Category* C]
    [HasLimitsOfShape I C] [ModelCategory (I ⥤ C)] (X : I ⥤ C) : C :=
  limit (FibrantObject.HoCat.resolutionObj X)

theorem main :
    ∀ (I : Type v) [Category.{w} I]
      [ModelCategory (I ⥤ BisimplicialSet.{max u v w})]
      [ModelCategory (I ⥤ SSet.{max u v w})],
      IsInjectiveModelStructure I
        (simplicialWeakEquivalences.{max u v w}.inverseImage diagonal) →
      IsInjectiveModelStructure I simplicialWeakEquivalences.{max u v w} →
      IsRightQuillen ((Functor.whiskeringRight I _ _).obj diagonal) →
      ∀ (X : I ⥤ BisimplicialSet.{max u v w}),
        Nonempty
          (simplicialWeakEquivalences.Q.obj (diagonal.obj (homotopyLimit X)) ≅
            simplicialWeakEquivalences.Q.obj (homotopyLimit (X ⋙ diagonal))) := by
  sorry

end OMA.S_mo_291905

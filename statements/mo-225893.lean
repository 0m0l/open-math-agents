import Mathlib

/-!
MathOverflow 225893
Source: https://mathoverflow.net/questions/225893/test-categories-applied-to-dold-kan-correspondence
Credit: @asieke
-/

namespace OMA.S_mo_225893

open CategoryTheory HomotopicalAlgebra

universe v u w z

/-- A model structure with the specified weak equivalences. -/
def HasModel {D : Type*} [Category* D] (W : MorphismProperty D) : Prop :=
  ∃ M : ModelCategory D, M.categoryWithWeakEquivalences.weakEquivalences = W

/-- Exact transport of the three model classes along a functor. -/
def Transports {B D : Type*} [Category* B] [Category* D] (F : B ⥤ D)
    (N : ModelCategory B) (M : ModelCategory D) : Prop :=
  N.categoryWithCofibrations.cofibrations =
    M.categoryWithCofibrations.cofibrations.inverseImage F ∧
  N.categoryWithFibrations.fibrations =
    M.categoryWithFibrations.fibrations.inverseImage F ∧
  N.categoryWithWeakEquivalences.weakEquivalences =
    M.categoryWithWeakEquivalences.weakEquivalences.inverseImage F

/-- Keep exactly the odd dimensions, with all monotone maps between them. -/
abbrev OddIndex := InducedCategory SimplexCategory (fun n : ℕ => SimplexCategory.mk (2*n+1))

def oddIn : OddIndex ⥤ SimplexCategory :=
  inducedFunctor (fun n : ℕ => SimplexCategory.mk (2*n+1))

/-- Restrict a simplicial object to the odd dimensions. -/
def oddRes (B : Type*) [Category* B] : SimplicialObject B ⥤ (OddIndexᵒᵖ ⥤ B) :=
  (Functor.whiskeringLeft _ _ B).obj oddIn.op

/-- A replacement for the simplex category at the level of model structures.
The inverse is the actual restriction functor, and the statement applies
to every choice of the original model structure. -/
def oddModels (B : Type*) [Category* B] : Prop :=
  ∃ E : (OddIndexᵒᵖ ⥤ B) ≌ SimplicialObject B, E.inverse = oddRes B ∧
    ∀ M : ModelCategory (SimplicialObject B), ∃ N : ModelCategory (OddIndexᵒᵖ ⥤ B),
      Transports E.functor N M ∧
      Nonempty (N.categoryWithWeakEquivalences.weakEquivalences.Localization ≌
        M.categoryWithWeakEquivalences.weakEquivalences.Localization)

/-- Two groups and one homomorphism between them for each small type. -/
abbrev Families := Limits.WalkingParallelFamily (Type w) ⥤ AddCommGrpCat.{w}

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- The derived category in the nonnegative chain grading of the question is the
localization at these maps. -/
def chainW : MorphismProperty (ChainComplex A ℕ) :=
  HomologicalComplex.quasiIso A (ComplexShape.down ℕ)

/-- Weak equivalences tested by the normalized Moore complex. -/
noncomputable def simplicialW : MorphismProperty (SimplicialObject A) :=
  (chainW A).inverseImage (Abelian.DoldKan.equivalence (A := A)).functor

/-- Restrict a diagram along the opposite of the given inclusion to test it. -/
noncomputable def diagramW {C : Type w} [Category.{z} C] (j : SimplexCategory ⥤ C) :
    MorphismProperty (Cᵒᵖ ⥤ A) :=
  (simplicialW A).inverseImage ((Functor.whiskeringLeft _ _ A).obj j.op)

/-- The canonical comparison with the unbounded convention puts chain
degree n in cochain degree −n and extends by zero. -/
noncomputable def intoUnbounded :=
  ComplexShape.embeddingDownNat.extendFunctor A ⋙
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).Q

/-- Use just the odd dimensions. This works for sets and every abelian
category. In particular enough projectives gives all three models in the
question, with the nonnegative chain convention for D(A). For each fixed
universe w, the last clauses exhibit a locally w-small abelian category
for which no w-small index can work. -/
theorem main :
    (∀ F : SimplexCategory ⥤ OddIndex, ¬ F.Full) ∧
    oddModels (Type w) ∧ oddModels A ∧
    (∃ E : (OddIndexᵒᵖ ⥤ A) ≌ SimplicialObject A, E.inverse = oddRes A ∧
      (EnoughProjectives A → HasModel ((simplicialW A).inverseImage E.functor) ∧
        HasModel (simplicialW A) ∧ HasModel (chainW A)) ∧
      Nonempty (((simplicialW A).inverseImage E.functor).Localization ≌
        (simplicialW A).Localization)) ∧
    (∀ (C : Type w) [Category.{z} C] (j : C ⥤ SimplexCategory) [j.Full] [j.Faithful],
      (∀ Y : SimplexCategory,
        ∃ (X : C) (i : Y ⟶ j.obj X) (r : j.obj X ⟶ Y), i ≫ r = 𝟙 Y) →
      ((Functor.whiskeringLeft _ _ A).obj j.op).IsEquivalence ∧
        ((Functor.whiskeringLeft _ _ (Type w)).obj j.op).IsEquivalence) ∧
    (∀ M : ModelCategory (ChainComplex A ℕ), ∃ N : ModelCategory (SimplicialObject A),
      Transports (Abelian.DoldKan.equivalence (A := A)).functor N M) ∧
    (HasModel (chainW A) ↔ HasModel (simplicialW A)) ∧
    Nonempty ((simplicialW A).Localization ≌ (chainW A).Localization) ∧
    (∀ (C : Type w) [Category.{z} C] (j : SimplexCategory ⥤ C)
      [j.Full] [j.Faithful] [j.IsRightAdjoint],
      (HasModel (simplicialW A) → HasModel (diagramW A j)) ∧
      Nonempty ((diagramW A j).Localization ≌ (simplicialW A).Localization)) ∧
    (∀ X : A, ¬ Limits.IsZero X → ¬ (intoUnbounded A).EssSurj) ∧
    LocallySmall.{w} Families.{w} ∧
    ¬ LocallySmall.{w} (chainW Families.{w}).Localization ∧
    ¬ HasModel (chainW Families.{w}) ∧
    ∀ (C : Type w) [Category.{z} C] (M : ModelCategory (Cᵒᵖ ⥤ Families.{w})),
      ¬ Nonempty (M.categoryWithWeakEquivalences.weakEquivalences.Localization ≌
        (chainW Families.{w}).Localization) := by
  sorry

end OMA.S_mo_225893

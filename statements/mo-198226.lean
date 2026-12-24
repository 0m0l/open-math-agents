import Mathlib
namespace OMA.S_mo_198226

open CategoryTheory CategoryTheory.Limits

namespace MO198226

variable (C : Type 1) [Category.{0} C] [Abelian C]

/-- No nonzero maps from injectives. In Ab these are the reduced groups. -/
def reduced : ObjectProperty C := fun R =>
  ∀ (J : C), Injective J → ∀ (u : J ⟶ R), u = 0

abbrev Red := (reduced C).FullSubcategory

variable {C}

/-- Extra hypothesis on the exact category (here abelian): each object
splits as a reduced part and an injective part. -/
structure Splitting (X : C) where
  R : Red C
  J : C
  inj : Injective J
  p : X ⟶ R.obj
  s : R.obj ⟶ X
  a : X ⟶ J
  b : J ⟶ X
  sp : s ≫ p = 𝟙 _
  ab : 𝟙 X - p ≫ s = a ≫ b

def ThroughInj {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ J : C, Injective J ∧ ∃ (a : X ⟶ J) (b : J ⟶ Y), f = a ≫ b

/-- Presentation up to equivalence of the quotient by the injective ideal. -/
def StableQuotient (Q : C ⥤ Red C) : Prop :=
  Q.Full ∧ Q.EssSurj ∧ Q.Additive ∧
  ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), Q.map f = Q.map g ↔ ThroughInj (f - g)

/-- The represented derivator has values [A,D] with restriction by
precomposition. Both Kan extensions exist pointwise for every small shape. -/
def RepresentsPointed (D : Type 1) [Category.{0} D] : Prop :=
  HasZeroObject D ∧ HasLimits D ∧ HasColimits D ∧
  ∀ (A B : Type) [SmallCategory A] [SmallCategory B] (u : A ⥤ B) (F : A ⥤ D),
    u.HasPointwiseLeftKanExtension F ∧ u.HasPointwiseRightKanExtension F

/-- In a represented derivator cocartesian squares are ordinary pushouts.
This includes the pushouts along injective presentations used for stable cones. -/
def PreservesSquares (Q : C ⥤ Red C) : Prop :=
  ∀ ⦃W X Y Z : C⦄ (f : W ⟶ X) (g : W ⟶ Y) (h : X ⟶ Z) (i : Y ⟶ Z),
    IsPushout f g h i → IsPushout (Q.map f) (Q.map g) (Q.map h) (Q.map i)

/-- A length-one injective resolution, with dimension not zero. -/
def DimensionOne (X : C) : Prop :=
  ¬ Injective X ∧ ∃ (J : C) (_ : Injective J) (j : X ⟶ J), Mono j ∧ Injective (cokernel j)

/-- The lower left and lower right vertices are both the zero object Q(I).
The cocartesian square computes the cone of the top edge. -/
def ExampleCone (Q : C ⥤ Red C) : Prop :=
  ∀ ⦃X I : C⦄ (f : X ⟶ I), DimensionOne X → Injective I → Mono f →
    ¬ IsIso (Q.map f) ∧ IsZero (Q.obj I) ∧
    IsPushout (Q.map f) (0 : Q.obj X ⟶ Q.obj I) (𝟙 (Q.obj I)) (𝟙 (Q.obj I))

end MO198226

open MO198226

def GeneralCase : Prop := ∀ (C : Type 1) [Category.{0} C] [Abelian C] [EnoughInjectives C]
    [HasLimits C] [HasColimits C], (∀ X : C, Nonempty (Splitting X)) →
    RepresentsPointed (Red C) ∧ ∃ Q : C ⥤ Red C,
      StableQuotient Q ∧ PreservesSquares Q ∧ ExampleCone Q

def integersInRationals : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℚ :=
  AddCommGrpCat.ofHom (Int.castAddHom ℚ)

theorem main : GeneralCase ∧
    (∀ X : AddCommGrpCat.{0}, Nonempty (Splitting X)) ∧
    DimensionOne (AddCommGrpCat.of ℤ) ∧ Injective (AddCommGrpCat.of ℚ) ∧
    Mono integersInRationals ∧
    RepresentsPointed (Red AddCommGrpCat.{0}) ∧
    ∃ F : AddCommGrpCat.{0} ⥤ Red AddCommGrpCat.{0},
      StableQuotient F ∧ PreservesSquares F ∧
      ¬ IsIso (F.map integersInRationals) ∧ IsZero (F.obj (AddCommGrpCat.of ℚ)) ∧
      IsPushout (F.map integersInRationals)
        (0 : F.obj (AddCommGrpCat.of ℤ) ⟶ F.obj (AddCommGrpCat.of ℚ))
        (𝟙 (F.obj (AddCommGrpCat.of ℚ))) (𝟙 (F.obj (AddCommGrpCat.of ℚ))) := by sorry
end OMA.S_mo_198226

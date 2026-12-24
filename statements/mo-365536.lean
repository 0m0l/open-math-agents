import Mathlib

/-!
MathOverflow 365536
Source: https://mathoverflow.net/questions/365536/proper-model-category-for-categories-with-finite-limits
Credit: @asieke
-/

namespace OMA.S_mo_365536

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory HomotopicalAlgebra

universe u

variable (M : Type (u+1)) [Bicategory.{u,u} M] [Bicategory.Strict M]

/-- The two universal properties are isomorphisms of categories. -/
def CatPowers : Prop :=
  ∀ (K : Cat.{u,u}) (X : M),
    (∃ (T : M) (t : K ⥤ (X ⟶ T)), ∀ Y : M,
      let F := postcomposing X T Y ⋙ (Functor.whiskeringLeft K (X ⟶ T) (X ⟶ Y)).obj t
      Function.Bijective F.obj ∧ F.Full ∧ F.Faithful) ∧
    (∃ (P : M) (p : K ⥤ (P ⟶ X)), ∀ Y : M,
      let F := precomposing Y P X ⋙ (Functor.whiskeringLeft K (P ⟶ X) (Y ⟶ X)).obj p
      Function.Bijective F.obj ∧ F.Full ∧ F.Faithful)

/-- Isomorphism lifting for the comparison into the strict pullback of hom categories.
The endpoints of each heterogeneous equality agree by the square and strict associativity. -/
def LiftsIsos {A B X Y : M} (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ (f : B ⟶ X) (g : A ⟶ X) (h : B ⟶ Y), g ≫ p = i ≫ h →
    ∀ (a : i ≫ f ≅ g) (b : f ≫ p ≅ h), HEq (a.hom ▷ p) (i ◁ b.hom) →
    ∃ (k : B ⟶ X) (e : f ≅ k), i ≫ k = g ∧ k ≫ p = h ∧
      HEq (i ◁ e.hom) a.hom ∧ HEq (e.hom ▷ p) b.hom

/-- Full faithfulness and surjectivity on objects of the same comparison. -/
def TrivialComparison {A B X Y : M} (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  HasLiftingProperty i p ∧
    ∀ (f k : B ⟶ X) (a : i ≫ f ⟶ i ≫ k) (b : f ≫ p ⟶ k ≫ p),
      HEq (a ▷ p) (i ◁ b) →
        ∃! e : f ⟶ k, i ◁ e = a ∧ e ▷ p = b

variable [ModelCategory M]

/-- Compatibility with the folk model structure on small categories. -/
def FolkCompatibility : Prop :=
  ∀ ⦃A B X Y : M⦄ (i : A ⟶ B) (p : X ⟶ Y), Cofibration i → Fibration p →
    LiftsIsos M i p ∧
      ((WeakEquivalence i ∨ WeakEquivalence p) → TrivialComparison M i p)

def BothProper : Prop :=
  (∀ ⦃A B C D : M⦄ (i : A ⟶ B) (w : A ⟶ C) (v : B ⟶ D) (j : C ⟶ D),
    IsPushout i w v j → Cofibration i → WeakEquivalence w → WeakEquivalence v) ∧
  (∀ ⦃A B C D : M⦄ (v : A ⟶ B) (q : A ⟶ C) (p : B ⟶ D) (w : C ⟶ D),
    IsPullback v q p w → Fibration p → WeakEquivalence w → WeakEquivalence v)

/-- The full 2-category on cofibrant and fibrant objects. -/
abbrev Derived := InducedBicategory M (fun X : BifibrantObject M => X.obj)

/-- A biequivalence to the locally full sub-2-category of Cat on the small
finitely complete categories and the functors preserving finite limits. -/
def ModelsLex : Prop :=
  ∃ F : Pseudofunctor (Derived M) Cat.{u,u},
    (∀ X, HasFiniteLimits (F.obj X)) ∧
    (∀ (C : Cat.{u,u}), HasFiniteLimits C → ∃ X, Nonempty (CategoryTheory.Equivalence (F.obj X) C)) ∧
    ∀ (X Y : Derived M),
      (F.mapFunctor X Y).Full ∧ (F.mapFunctor X Y).Faithful ∧
      (∀ f : X ⟶ Y, PreservesFiniteLimits (F.map f).toFunctor) ∧
      (∀ G : F.obj X ⥤ F.obj Y, PreservesFiniteLimits G →
        ∃ f : X ⟶ Y, Nonempty ((F.map f).toFunctor ≅ G))

theorem main :
    ∃ (M : Type (u+1)) (_ : Bicategory.{u,u} M) (_ : Bicategory.Strict M)
      (_ : ModelCategory M), HasLimitsOfSize.{u,u} M ∧ HasColimitsOfSize.{u,u} M ∧
        BothProper M ∧ CatPowers M ∧ FolkCompatibility M ∧ ModelsLex M := by
  sorry

end OMA.S_mo_365536

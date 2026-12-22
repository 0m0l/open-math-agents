import Mathlib

/-!
# Product-preserving fibrant replacement functor for the Joyal model structure

Source: https://mathoverflow.net/questions/308404
Credit: @qadmium
Conventions: Dugger–Spivak, arXiv:0911.0469, Definition 2.9 and Theorem 2.13.
A fibrant replacement uses a natural acyclic cofibration. The interval E¹ is the nerve
of the groupoid with two objects and exactly one arrow between any ordered pair.
-/

namespace OMA.S_mo_308404

open CategoryTheory CategoryTheory.Limits

noncomputable def endpoint {X : SSet.{0}} (i : WalkingIso.{0}) : X ⟶ nerve WalkingIso.{0} :=
  SSet.const (nerveEquiv.symm i)

def EHomotopic {X Z : SSet.{0}} (f g : X ⟶ Z) : Prop :=
  ∃ H : X ⨯ nerve WalkingIso.{0} ⟶ Z,
    prod.lift (𝟙 X) (endpoint WalkingIso.zero) ≫ H = f ∧
    prod.lift (𝟙 X) (endpoint WalkingIso.one) ≫ H = g

def JoyalEquivalence {X Y : SSet.{0}} (u : X ⟶ Y) : Prop :=
  ∀ Z : SSet.{0}, SSet.Quasicategory Z →
    (∀ f : X ⟶ Z, ∃ g : Y ⟶ Z, EHomotopic (u ≫ g) f) ∧
    (∀ g h : Y ⟶ Z, EHomotopic (u ≫ g) (u ≫ h) → EHomotopic g h)

theorem main :
    ∃ (R : SSet.{0} ⥤ SSet.{0}) (η : 𝟭 SSet ⟶ R),
      PreservesFiniteProducts R ∧
      ∀ X : SSet.{0}, SSet.Quasicategory (R.obj X) ∧
        Mono (η.app X) ∧ JoyalEquivalence (η.app X) := by
  sorry

end OMA.S_mo_308404

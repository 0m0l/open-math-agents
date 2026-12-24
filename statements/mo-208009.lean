import Mathlib

/-!
# Pseudonatural comparison isomorphisms need not give a strict tensor functor

Source: https://mathoverflow.net/questions/208009

This theorem settles the question about strict functoriality of the second
tensor notion. The weight is the discrete two-object category. A small strict
2-category has representatives for this weight, with category isomorphisms as
the pseudonatural comparison components. No strict 2-functor can choose
representatives over all source objects.

The witness has a unique 2-cell between parallel 1-cells. Thus the specified
actions of the covariant hom and weighted hom on objects and on target
arrows fix their remaining 2-cell data.
-/

open CategoryTheory

noncomputable section

namespace OMA.S_mo_208009

/-- The postcomposition functor between the indicated hom categories. -/
def postCompose {C : Type} [Bicategory.{0,0} C] (a : C) {x y : C}
    (g : x ⟶ y) : (a ⟶ x) ⥤ (a ⟶ y) where
  obj f := f ≫ g
  map η := Bicategory.whiskerRight η g
  map_id f := Bicategory.id_whiskerRight f g
  map_comp η θ := Bicategory.comp_whiskerRight η θ g

abbrev Weight := Discrete Bool

def weightedPost {C : Type} [Bicategory.{0,0} C] (a : C) {x y : C} (g : x ⟶ y) :
    (Weight ⥤ (a ⟶ x)) ⥤ (Weight ⥤ (a ⟶ y)) :=
  (CategoryTheory.Functor.whiskeringRight Weight (a ⟶ x) (a ⟶ y)).obj (postCompose a g)

/-- Identification with the covariant hom, including its action on the target. -/
def ModelsHom {C : Type} [Bicategory.{0,0} C] (a : C)
    (H : Pseudofunctor C Cat.{0,0}) : Prop :=
  (∀ x, H.obj x = Cat.of (a ⟶ x)) ∧
  (∀ {x y : C} (g : x ⟶ y), HEq (H.map g).toFunctor (postCompose a g))

/-- Identification with the functor category for the fixed discrete weight. -/
def ModelsWeightedHom {C : Type} [Bicategory.{0,0} C] (a : C)
    (K : Pseudofunctor C Cat.{0,0}) : Prop :=
  (∀ x, K.obj x = Cat.of (Weight ⥤ (a ⟶ x))) ∧
  (∀ {x y : C} (g : x ⟶ y), HEq (K.map g).toFunctor (weightedPost a g))

def Comparison {C : Type} [Bicategory.{0,0} C] (H K : Pseudofunctor C Cat.{0,0}) : Prop :=
  ∃ α : Pseudofunctor.StrongTrans H K, ∀ x, IsIso (α.app x)

theorem main :
    ∃ C : Type, ∃ B : Bicategory.{0,0} C,
      letI : Bicategory.{0,0} C := B
      ∃ _ : Bicategory.Strict C,
        (∀ (x y : C) (f g : x ⟶ y), Nonempty (Unique (f ⟶ g))) ∧
        ∃ H K : C → Pseudofunctor C Cat.{0,0},
          (∀ a, ModelsHom a (H a) ∧ ModelsWeightedHom a (K a)) ∧
          (∀ a, ∃ b, Comparison (H b) (K a)) ∧
          ¬ ∃ F : StrictPseudofunctor C C, ∀ a, Comparison (H (F.obj a)) (K a) := by
  sorry

end OMA.S_mo_208009

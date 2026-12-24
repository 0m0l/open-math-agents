import Mathlib

/-!
# Does ho(Sp_ω) admit any nontrivial wide triangulated subcategories?

Source: https://mathoverflow.net/questions/500852 (final comment on the question).
Credit: @yhay81

The question asks whether the homotopy category of finite spectra admits any nontrivial
wide triangulated subcategory. The final comment on the question observes that if wideness
is strengthened to require that the subcategory `T` contains every isomorphism, then the
answer is negative: for every morphism `f : A ⟶ B`, `T` contains the shear automorphism
`[[1, 0], [f, 1]] : A ⊕ B ⟶ A ⊕ B`, and composing it with an inclusion and a projection
recovers `f`.

This file states that general claim from the comment for any preadditive category `C`
(in particular, any triangulated category). A wide subcategory `T` is represented as a
`CategoryTheory.MorphismProperty C` satisfying `T.IsMultiplicative` (contains all
identities and is closed under composition), containing every isomorphism of `C`, and
containing the inclusions and projections of some binary biproduct `BinaryBicone X Y` for
every pair of objects `X, Y : C` (capturing that the inclusion preserves binary direct
sums). The conclusion is that `T` contains every morphism of `C`, so `T` is full.

Not stated here: the question without the assumption that `T` contains all isomorphisms,
nor the specialization to the homotopy category of finite spectra (which is not in Mathlib).
-/

namespace OMA.S_mo_500852

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ {C : Type*} [Category C] [Preadditive C]
      (T : MorphismProperty C) [T.IsMultiplicative],
      (∀ {X Y : C} (e : X ≅ Y), T e.hom) →
      (∀ X Y : C, ∃ b : BinaryBicone X Y,
        Nonempty b.IsBilimit ∧ T b.inl ∧ T b.inr ∧ T b.fst ∧ T b.snd) →
      ∀ {A B : C} (f : A ⟶ B), T f := by
  sorry

end OMA.S_mo_500852

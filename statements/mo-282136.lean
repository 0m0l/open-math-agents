import Mathlib

/-!
# A criterion for the existence of a conservative enriched homotopy functor

Source: https://mathoverflow.net/questions/282136/conservative-textho-mathcalv-functor

The question asks for sufficient hypotheses on `M`. The criterion is that its
homotopy category have zero morphisms and a small family of objects whose
ordinary hom functors jointly detect isomorphisms. A coproduct of the family
represents the desired enriched functor. The statement uses localization functors
at the model categories' actual weak equivalences. It is uniform in the choice
of localization and in its enrichment compatible with the ordinary hom sets,
so it applies to the derived enrichment in Shulman, Proposition 16.2.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped MonoidalClosed

namespace OMA.S_mo_282136

universe u₀ v₀ w₀ t₀ u v w t i

def DetectsIsomorphisms {C : Type u} [Category.{v} C] {ι : Type i} (G : ι → C) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    (∀ j, Function.Bijective (fun g : G j ⟶ X ↦ g ≫ f)) → IsIso f

theorem main :
    ∀ {V₀ : Type w₀} [Category.{t₀} V₀] [ModelCategory V₀] [MonoidalCategory V₀]
    {M₀ : Type u₀} [Category.{v₀} M₀] [ModelCategory M₀] [EnrichedOrdinaryCategory V₀ M₀]
    {V : Type w} [Category.{t} V] [MonoidalCategory V] [MonoidalClosed V]
    {M : Type u} [Category.{v} M] [EnrichedOrdinaryCategory V M] [HasZeroMorphisms M]
    (LV : V₀ ⥤ V) [LV.IsLocalization (weakEquivalences V₀)]
    (LM : M₀ ⥤ M) [LM.IsLocalization (weakEquivalences M₀)]
    {ι : Type i} (G : ι → M) [HasCoproduct G] (_ : DetectsIsomorphisms G),
    ∃ F : EnrichedFunctor V M V, F.forget.ReflectsIsomorphisms := by
  sorry

end OMA.S_mo_282136

import Mathlib

/-!
# Adjoining adjoints in a 2-category

Source: https://mathoverflow.net/questions/160061 (Dimitri Chikhladze, 11 March 2014)
Credit: @sobrien032

Question. For a given 2-category $C$, does there exist a faithful and locally faithful 2-functor
$C \to C^*$, such that the image of every 1-morphism of $C$ has a right adjoint in $C^*$?

The question is whether $C \to C^*$ is faithful and locally faithful.

`main` states the affirmative existential claim.

Conventions:
* A 2-category is a strict bicategory. A 2-functor is Mathlib's `StrictPseudofunctor`,
  whose identity and composition comparisons are induced by equalities. This is the strict
  reading discussed by the asker.
* Faithfulness is injectivity on each set of parallel 1-morphisms. Local faithfulness is
  injectivity on each set of 2-morphisms between parallel 1-morphisms.
* For every 1-morphism, including identities, its image has a right adjoint in the target
  via Mathlib's `Bicategory.Adjunction`, which includes the unit, counit and both triangle laws.
* The source has arbitrary object, 1-morphism and 2-morphism universes. With their maximum
  denoted by `L`, the target may have objects in `Type (L + 2)` and both morphism levels in
  `Type (L + 1)`, room for the needed categories of diagrams. There are no finiteness assumptions.
* The computad and pushout are proposed constructions. For a universal adjoining map,
  the existential statement also implies its two faithfulness properties: choose right
  adjunctions in the witness target, then factor the faithful and locally faithful functor
  through the universal map. The same argument works when only a chosen class of 1-morphisms
  is assigned adjoints, since the existential witness supplies them for every 1-morphism.
  The informal comparison of the two constructions does not add a condition on the witness.
-/

open CategoryTheory

namespace OMA.S_mo_160061

universe u v w

theorem main : ∀ (C : Type u) [Bicategory.{w, v} C] [Bicategory.Strict C],
    ∃ (D : Type ((max u v w) + 2))
      (_ : Bicategory.{(max u v w) + 1, (max u v w) + 1} D) (_ : Bicategory.Strict D)
      (F : StrictPseudofunctor C D),
      (∀ a b : C, Function.Injective (fun f : a ⟶ b => F.map f)) ∧
      (∀ (a b : C) (f g : a ⟶ b), Function.Injective (fun η : f ⟶ g => F.map₂ η)) ∧
      ∀ (a b : C) (f : a ⟶ b), ∃ r : F.obj b ⟶ F.obj a,
        Nonempty (Bicategory.Adjunction (F.map f) r) := by
  sorry

end OMA.S_mo_160061

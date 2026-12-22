import Mathlib

open CategoryTheory CategoryTheory.Limits
namespace OMA.S_mo_136347
universe u v

/--
Title: Product in the free CCC over a CCC
Source: https://mathoverflow.net/questions/136347

The old product vertex is not even isomorphic to the new product. We state
this for an arbitrary category with finite products and any graph inclusion
having the following fragment of the free-CCC universal property: every graph
interpretation into Type extends to a finite-product-preserving functor (up to
isomorphism on the generating objects). Thus the result applies in particular
to the underlying graph of any CCC and its free CCC. No uniqueness, or
preservation of exponentials, is needed for this obstruction.
-/
theorem main :
    ∀ (C : Type u) [Category C] [HasFiniteProducts C]
      (D : Type v) [Category D] [HasFiniteProducts D]
      (i : C ⥤q D),
      (∀ G : C ⥤q Type, ∃ F : D ⥤ Type,
        PreservesFiniteProducts F ∧
        ∀ X, Nonempty (F.obj (i.obj X) ≃ G.obj X)) →
      ∀ A B : C, ¬ Nonempty (i.obj (A ⨯ B) ≅ (i.obj A ⨯ i.obj B)) := by
  sorry

end OMA.S_mo_136347

import Mathlib

/-!
Source: https://mathoverflow.net/questions/252388
Credit: @Kay0k1

Formal categorical implication for the proposed three-stage inverse: an isomorphism on just one composite with the proposed inverse suffices for an equivalence. No arithmetic comparison at p = 2.
-/

namespace OMA.S_mo_252388

theorem main :
  ∀ (A B C D : Type) [CategoryTheory.Category.{0} A] [CategoryTheory.Category.{0} B]
    [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D]
    (F : CategoryTheory.Functor A D) (G : CategoryTheory.Functor D C)
    (H : CategoryTheory.Functor C B) (I : CategoryTheory.Functor B A)
    [G.IsEquivalence] [H.IsEquivalence] [I.IsEquivalence],
    Nonempty (CategoryTheory.Iso (F.comp (G.comp (H.comp I))) (CategoryTheory.Functor.id A)) → F.IsEquivalence := by
  sorry

end OMA.S_mo_252388

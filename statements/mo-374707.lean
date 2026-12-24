import Mathlib

/-
Source: https://mathoverflow.net/questions/374707
Credit: @Kay0k1
General categorical construction applicable to geometric realization F. On the product of source and target, the graph replacement endofunctor forgets the second coordinate and inserts F of the first. It is idempotent and recovers F after any constant-coordinate inclusion and projection. Not an endofunctor on simplicial spaces alone.
-/

namespace OMA.S_mo_374707

theorem main :
  ∀ (C D : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D]
    (F : CategoryTheory.Functor C D),
    ∃ T : CategoryTheory.Functor (C × D) (C × D), T.comp T = T ∧
      (∀ p, T.obj p = (p.1, F.obj p.1)) ∧
      (∀ (p q : C × D) (f : Quiver.Hom p q),
        HEq (T.map f).2 (F.map f.1)) := by
  sorry

end OMA.S_mo_374707

import Mathlib

/-!
# Extending monads along dense functors
Source: https://mathoverflow.net/questions/321909

The opening question asks whether, for a fully faithful dense functor `j` from a
small category into a cocomplete category, the left Kan extension along `j` of the
composite of a monad `T` with `j` can always be given a monad structure. In
general it cannot. A counterexample takes the target to be the category of subsets
of a four-element set ordered by inclusion.

The proposition gives a small source category, a dense fully faithful functor `j`,
a monad `T`, and a left Kan extension `L` of `T.toFunctor ⋙ j` along `j`.
There is no monad on the target whose underlying endofunctor is naturally
isomorphic to `L`. The later questions about the sufficient hypothesis in
Proposition 1 are outside this statement. The supplied answer gives conditions
that ensure a monad structure, and does not address this counterexample.
-/

namespace OMA.S_mo_321909

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∃ (A : Type) (catA : SmallCategory A),
      letI := catA
      HasColimits (Set (Fin 4)) ∧
        ∃ (j : A ⥤ Set (Fin 4)) (T : Monad A)
          (L : Set (Fin 4) ⥤ Set (Fin 4)) (α : T.toFunctor ⋙ j ⟶ j ⋙ L),
          Nonempty j.FullyFaithful ∧ j.IsDense ∧ L.IsLeftKanExtension α ∧
            ¬ ∃ S : Monad (Set (Fin 4)), Nonempty (S.toFunctor ≅ L) := by
  sorry

end OMA.S_mo_321909

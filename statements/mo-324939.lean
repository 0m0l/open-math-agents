import Mathlib

namespace OMA.S_mo_324939

universe u v

/--
Jiang asks on MathOverflow whether the free group ring on two generators has a faithful,
simple, finitely presented left module. The answer is negative for every field and for
integer coefficients, the coefficient case raised in the follow-up.

The ring is `MonoidAlgebra k (FreeGroup (Fin 2))`. The quantifier over `ModuleCat`
ranges over left modules, and the three predicates are Mathlib's faithfulness, simplicity,
and finite presentation. The question about other groups is outside the scope of this theorem.

Source: https://mathoverflow.net/questions/324939

The field answer follows from Theorem 4.3 of Amnon Rosenmann and Shmuel Rosset,
*Ideals of finite codimension in free algebras and the fc-localization*, Pacific J. Math.
162 (1994), 351–375, https://doi.org/10.2140/pjm.1994.162.351.
Jiang points to that theorem in the discussion. Group inversion translates the cited
right-ideal theorem to left ideals.
-/
theorem main :
    (∀ (k : Type u) [Field k],
      ¬ ∃ M : ModuleCat.{v} (MonoidAlgebra k (FreeGroup (Fin 2))),
        FaithfulSMul (MonoidAlgebra k (FreeGroup (Fin 2))) M ∧
        IsSimpleModule (MonoidAlgebra k (FreeGroup (Fin 2))) M ∧
        Module.FinitePresentation (MonoidAlgebra k (FreeGroup (Fin 2))) M) ∧
    (¬ ∃ M : ModuleCat.{v} (MonoidAlgebra ℤ (FreeGroup (Fin 2))),
      FaithfulSMul (MonoidAlgebra ℤ (FreeGroup (Fin 2))) M ∧
      IsSimpleModule (MonoidAlgebra ℤ (FreeGroup (Fin 2))) M ∧
      Module.FinitePresentation (MonoidAlgebra ℤ (FreeGroup (Fin 2))) M) := by
  sorry

end OMA.S_mo_324939

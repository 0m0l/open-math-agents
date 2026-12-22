import Mathlib

/-!
# Birational morphisms from smooth variety to normal are iso in codim 2

Source: https://mathoverflow.net/questions/280709 (Din, 9 September 2017)
Credit: @sobrien032

Let $\pi: X \rightarrow Y$ be a birational surjective morphism. Let us also suppose that $Y$ is normal and $X$ is smooth. Is it true that $\pi$ becomes the isomorphism after restricting on $\pi^{-1}(U)$ for some $U \subset Y$ such that $\operatorname{codim}(Y \backslash U) \geq 2$?

`main` states the affirmative answer.

Conventions:
* The varieties are integral separated schemes of finite type over a common field `k`.
  Their structure morphisms are `pX` and `pY`, and `f ≫ pY = pX` says that `f` is a
  morphism over `k`. Finite type means locally of finite type and quasi-compact.
  For `pX`, local finite type follows from `Smooth pX`, which is smoothness over `k`.
* `Surjective f` is surjectivity on scheme points. A surjective morphism of integral schemes
  sends the generic point to the generic point. Birationality of `f` is the isomorphism on
  the local rings at those points, which are the function fields.
* Normality of the integral target means that every local ring of `Y` is integrally closed.
* `U` is Zariski open, as in a restriction of varieties to the complement of a closed locus.
  `f ∣_ U` is the morphism from the full inverse image of `U` to `U`. `coheight y` in
  the specialization order is the codimension of the closure of `y` in `Y`.
  The inequality holds at every point of the complement and is vacuous if it is empty.
* All hypotheses and the full conclusion of the question are retained.
-/

open AlgebraicGeometry CategoryTheory Order

universe u

namespace OMA.S_mo_280709

theorem main : ∀ (k : Type u) [Field k]
    (X Y : Scheme.{u}) [IsIntegral X] [IsIntegral Y]
    (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of k))
    [Smooth pX] [QuasiCompact pX] [IsSeparated pX]
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]
    (f : X ⟶ Y) [Surjective f],
    f ≫ pY = pX →
    IsIso (f.stalkMap (genericPoint X)) →
    (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
    ∃ U : Y.Opens, IsIso (f ∣_ U) ∧ ∀ y : Y, y ∉ U → 2 ≤ coheight y := by
  sorry

end OMA.S_mo_280709

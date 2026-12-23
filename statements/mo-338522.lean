import Mathlib

/-!
# Algebras for the Hom(A,-) o (A tensor -) monad of a finitely generated projective module
Source: https://mathoverflow.net/questions/338522

For a module `A` over a commutative ring `R`, the adjunction `A ⊗ - ⊣ Hom(A, -)` of `R`-modules
induces a monad `T = Hom(A, A ⊗ -)`.  The asker believes that, when `A` is finitely generated
projective, the category of `T`-algebras is equivalent to the category of `End(A)`-modules.
Precise claim: the Eilenberg-Moore category of this monad (Mathlib's `Monad.Algebra` for the
monad of the closed-monoidal adjunction `ihom.adjunction`) is equivalent to the category of modules
over the opposite ring `(End_R A)ᵐᵒᵖ` (equivalently right `End_R A`-modules; the multiplication of the
monad is contraction in the middle, which composes endomorphisms in the reverse order).
-/

namespace OMA.S_mo_338522

open CategoryTheory MonoidalCategory MonoidalClosed

universe u

theorem main : ∀ (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] [Module R A]
    [Module.Finite R A] [Module.Projective R A],
    Nonempty (((ihom.adjunction (ModuleCat.of R A)).toMonad).Algebra ≌
      ModuleCat.{u} (Module.End R A)ᵐᵒᵖ) := by
  sorry

end OMA.S_mo_338522

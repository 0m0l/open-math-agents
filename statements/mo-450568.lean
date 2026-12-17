import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.Algebra.Rat

/-!
# Finite generation by unipotents in arithmetic subgroups

[MathOverflow question 450568](https://mathoverflow.net/questions/450568) by Geoffrey Janssens.
Credit @deepqntm.

This is Question 1 in the product-of-general-linear-groups setting the asker
explicitly gives at the end. An order is a unital subring that is finitely generated
over the integers and spans the division algebra over the rationals. A tuple is
unipotent if its difference from the identity is nilpotent in every matrix factor.
Nilpotence can be tested over the orders because their inclusions in the division
algebras are injective.
-/

namespace OMA.S_mo_450568

theorem main :
    ∀ (q : ℕ) (n : Fin q → ℕ) (D : Fin q → Type*)
      [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)] [∀ i, Module.Finite ℚ (D i)],
      0 < q → (∀ i, 0 < n i) →
      ∀ (O : (i : Fin q) → Subring (D i)),
        (∀ i, Module.Finite ℤ (O i)) →
        (∀ i, Submodule.span ℚ (O i : Set (D i)) = ⊤) →
        ∀ Γ : Subgroup ((i : Fin q) → Matrix.GeneralLinearGroup (Fin (n i)) (O i)),
          Γ.FiniteIndex →
          (Subgroup.closure {g : Γ | ∀ i : Fin q,
            IsNilpotent ((g.val i : Matrix (Fin (n i)) (Fin (n i)) (O i)) - 1)}).FG := by
  sorry

end OMA.S_mo_450568

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
Source: https://mathoverflow.net/questions/349305
Credit: @Kay0k1

An integral formula for the cokernel order in each degree. Use the
primitive lattice P after killing torsion, and write s for the map
from indecomposables A induced by cohomology suspension. The rational
isomorphism enters as the full-rank condition: the image lattice has
a basis of the same size as P. No freeness of A is needed.

The order of the cokernel is the gcd of absolute determinants of all
tuples of suspended classes in any primitive basis. The gcd is itself
attained: lift a basis of the image. In particular surjectivity is
equivalent to a unimodular tuple. This answers the order question given
integral suspension data, not the computation of that data for specific
Lie groups or a universal assertion of surjectivity.
-/

namespace OMA.S_mo_349305


open Module

theorem main :
    ∀ (A P : Type) [AddCommGroup A] [AddCommGroup P] (s : A →ₗ[ℤ] P)
      (ι : Type) [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ P)
      (_ : Basis ι ℤ (LinearMap.range s)),
      (∃ v : ι → A, (b.det (s ∘ v)).natAbs = Nat.card (P ⧸ LinearMap.range s)) ∧
      (∀ d : ℕ, d ∣ Nat.card (P ⧸ LinearMap.range s) ↔
        ∀ v : ι → A, d ∣ (b.det (s ∘ v)).natAbs) ∧
      (Function.Surjective s ↔ ∃ v : ι → A, (b.det (s ∘ v)).natAbs = 1) := by
  sorry

end OMA.S_mo_349305

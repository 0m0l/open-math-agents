import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The fibre `X⁴ + X³ + X² + X + 1` has cyclic Galois group of order 4

Source: https://mathoverflow.net/questions/285156, comment on the question: "The cover of `ℙ¹`
defined by `X⁴ + X³ + X² + X + t` has Galois group `S₄`, so by Hilbert irreducibility, we know
that most points will have an `S₄` cover. But the specialization at `t = 1` has Galois group
`C₄`, cyclic of degree 4."

Conventions: the specialization at `t = 1` is the polynomial `X⁴ + X³ + X² + X + 1` over `ℚ`, and
its Galois group is Mathlib's `Polynomial.Gal`.

Stated here: the Galois group of `X⁴ + X³ + X² + X + 1` over `ℚ` is cyclic of order 4.

Credit: @yhay81

Not stated here: the generic Galois group `S₄` over `ℚ(t)`, Hilbert irreducibility, and the
question's main ask (whether the Galois groups of the fibres of an étale cover are isomorphic).
-/

namespace OMA.S_mo_285156

open Polynomial

theorem main : IsCyclic (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℚ[X]).Gal ∧
    Nat.card (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℚ[X]).Gal = 4 := by
  sorry

end OMA.S_mo_285156

import Mathlib

/-!
# Projective space over a general ring is not the quotient of unimodular vectors by units
Source: https://mathoverflow.net/questions/373039

The asker wonders whether `P^n(R) = W_n(R) / G_m(R)`, where `W_n(R)` is the set of unimodular vectors
`(a_0,...,a_n) in R^(n+1)` (those with `a_0 R + ... + a_n R = R`).

By Grothendieck's description of the functor of points of projective space, a point of `P^n(R)` is a
quotient `R^(n+1) -> L` onto an invertible (locally free of rank one, equivalently finitely generated
projective of constant rank one) `R`-module `L`, i.e. a submodule `K` of `R^(n+1)` with
`R^(n+1) / K` invertible (`Module.Invertible`). A unimodular vector `a` gives the point
`K_a = ker (x ↦ sum a_i x_i)` (quotient `≅ R`), and the points in the image of `W_n(R)` are exactly
those whose quotient is free.

Claim: for `R = Z[sqrt(-5)]` and every `n ≥ 1` (written `n = m + 1`) there is a point `K` of `P^n(R)`
(a submodule of `R^(n+1)` with invertible quotient) which is not `K_a` for any unimodular `a`.
So `W_n(R) / R^× → P^n(R)` is not surjective, and the hoped-for identification fails for general rings
(the obstruction is the Picard group of `R`).
-/

namespace OMA.S_mo_373039

theorem main : ∀ m : ℕ, ∃ K : Submodule (ℤ√(-5)) (Fin (m + 2) → ℤ√(-5)),
    Module.Invertible (ℤ√(-5)) ((Fin (m + 2) → ℤ√(-5)) ⧸ K) ∧
    ∀ a : Fin (m + 2) → ℤ√(-5), Ideal.span (Set.range a) = ⊤ →
      K ≠ LinearMap.ker (Fintype.linearCombination (ℤ√(-5)) a) := by
  sorry

end OMA.S_mo_373039

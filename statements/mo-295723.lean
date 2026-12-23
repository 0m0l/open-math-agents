import Mathlib

/-!
# Forcing the images of a vector into a proper subspace

This answers Seva's displayed existence question on MathOverflow affirmatively at
`K = m + n - 2`. For every decomposition of the all-ones matrix into that many
zero-one matrices with at most one 1 per row and column, there is a nonzero vector
whose images lie in a proper subspace. The statement uses the equivalent condition
from the question that a nonzero vector annihilates all the images under the
bilinear transpose pairing. It leaves the threshold discussion for other values
of `K`, including the construction of failing decompositions at `m + n - 1`,
outside its scope. [MathOverflow question](https://mathoverflow.net/questions/295723)

Fedja suggested the reduction to intersecting the common kernel of linear forms
with the cone of rank-one matrices. The resulting bound follows from Theorem 1.5
of K. R. Parthasarathy for two tensor factors.
[Fedja's comment](https://mathoverflow.net/questions/295723#comment736246_295723)
[Parthasarathy, Theorem 1.5](https://arxiv.org/abs/quant-ph/0405077)
-/

namespace OMA.S_mo_295723

open scoped BigOperators

theorem main :
    ∀ (m n K : ℕ), 0 < m → 0 < n → K + 2 = m + n →
      ∀ A : Fin K → Matrix (Fin m) (Fin n) ℂ,
        (∀ k i j, A k i j = 0 ∨ A k i j = 1) →
        (∀ k i j j', A k i j = 1 → A k i j' = 1 → j = j') →
        (∀ k i i' j, A k i j = 1 → A k i' j = 1 → i = i') →
        (∀ i j, (∑ k, A k i j) = 1) →
        ∃ (x : Fin n → ℂ) (y : Fin m → ℂ),
          x ≠ 0 ∧ y ≠ 0 ∧ ∀ k, dotProduct y ((A k).mulVec x) = 0 := by
  sorry

end OMA.S_mo_295723

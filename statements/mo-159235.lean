import Mathlib

/-!
# A same-variable obstruction to the proposed Ihara–curve zeta identity

Source: https://mathoverflow.net/questions/159235
Credit: @kent234535

This answers the post's explicit second step, the proposed equality of the
Ihara zeta function of the (p+1)-regular Cayley graph and the zeta function
of a curve over F_q, in the same variable. The primes p and q are distinct.

We use the reciprocal Ihara zeta function in its Bass determinant form.
For a regular graph, the adjacency matrix has row sums p+1 and the
exponent of 1-X² is the number of edges minus the number of vertices.
The result allows any nonnegative value of that exponent.

A smooth projective geometrically connected curve over F_q has zeta
denominator (1-X)(1-qX). If the geometric connected components are
permuted by Frobenius in cycles of lengths d, the factors from such a
cycle are 1-X^d and 1-(qX)^d. The numerator is arbitrary here, so
possible cancellations and point removals do not affect the obstruction.
Equality of these rational functions implies the displayed identity by
cross multiplication. No variable substitution or comparison of selected
cohomological factors is asserted.
-/

namespace OMA.S_mo_159235

open Polynomial

noncomputable def bassDenominator {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℚ) (p : ℚ) (e : ℕ) : ℚ[X] :=
  (1 - X ^ 2) ^ e *
    ((1 + C p * X ^ 2) • (1 : Matrix V V ℚ[X]) - (X : ℚ[X]) • A.map C).det

noncomputable def curveDenominator (q : ℚ) {k : ℕ} (d : Fin k → ℕ) : ℚ[X] :=
  ∏ j, (1 - X ^ (d j)) * (1 - (C q * X) ^ (d j))

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (A : Matrix V V ℚ) (p q : ℚ) (e k : ℕ) (d : Fin k → ℕ),
      1 < p → 0 < q → p ≠ q →
      (∀ i, ∑ j, A i j = p + 1) →
      (∀ j, 0 < d j) →
      ∀ P : ℚ[X], curveDenominator q d ≠ P * bassDenominator A p e := by
  sorry

end OMA.S_mo_159235

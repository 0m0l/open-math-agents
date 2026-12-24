import Mathlib

/-!
# One-dimensional connected algebraic groups: G_a and G_m are not the only ones over a perfect field
Source: https://mathoverflow.net/questions/230972

The asker says that over an algebraically closed field, "or even a perfect one", every connected
one-dimensional affine algebraic group is isomorphic to G_a or G_m, and asks for which fields K
this still holds.

For a field K and d in K, let `NormOne K d` be the coordinate ring K[x,y]/(x^2 - d*y^2 - 1) of the
norm-one torus T_d : x^2 - d y^2 = 1 (a connected one-dimensional affine algebraic group, with
group law (x,y)(x',y') = (xx' + d yy', xy' + x'y); when 2 ≠ 0 this is the standard form of
G_m, split exactly when d is a square).  The theorem shows that the answer to the asker's belief is
negative for perfect fields:

* if d is a nonzero square then T_d is isomorphic to G_m (its coordinate ring is the Laurent
  polynomial ring K[t, t^-1]);
* if d is not a square (such d exists in every field of characteristic ≠ 2 that is not
  quadratically closed, e.g. Q, R, every finite field of odd order), then the coordinate ring of T_d
  is isomorphic as a K-algebra neither to K[t, t^-1] (the coordinate ring of G_m) nor to K[s]
  (the coordinate ring of G_a); in particular T_d is not isomorphic to G_m or G_a as an algebraic
  group.  So the asker's statement fails over every non quadratically closed perfect field of
  characteristic ≠ 2 (e.g. the circle group over the reals).
-/

namespace OMA.S_mo_230972

open MvPolynomial

/-- The coordinate ring `K[x,y]/(x^2 - d*y^2 - 1)` of the norm-one torus. -/
abbrev NormOne (K : Type*) [Field K] (d : K) : Type _ :=
  MvPolynomial (Fin 2) K ⧸ Ideal.span {(X 0 ^ 2 - C d * X 1 ^ 2 - 1 : MvPolynomial (Fin 2) K)}

theorem main : ∀ (K : Type) [Field K] [NeZero (2 : K)],
    (∀ d : K, d ≠ 0 → IsSquare d →
      Nonempty (LaurentPolynomial K ≃ₐ[K] NormOne K d)) ∧
    (∀ d : K, ¬ IsSquare d →
      ¬ Nonempty (LaurentPolynomial K ≃ₐ[K] NormOne K d) ∧
      ¬ Nonempty (Polynomial K ≃ₐ[K] NormOne K d)) := by
  sorry

end OMA.S_mo_230972

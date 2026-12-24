import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.CharP.Defs

/-!
# The singular points of the quintic `x^5 + y^5 + xy + (xy)^2` in characteristic 2

Source: https://mathoverflow.net/questions/43925. In the question body, for `ℓ = 5` the asker
says the curve to desingularize is `x^5 + y^5 + xy + (xy)^2 = 0` (over a field of
characteristic `2`) and that its genus is `0`. When a commenter doubts the genus, the asker
replies in a comment that it is a plane quintic with nodes at `(0,0)` and at the five points
`(r, r^4)` with `r^5 = 1` (the characteristic is `2`), so it is rational.
Credit: @yhay81

Conventions. `x, y` are `X 0, X 1` in `MvPolynomial (Fin 2) K` for a field `K` of
characteristic `2` (any such field, e.g. an algebraic closure of `ℤ/2`), and a point of the
affine plane is `p : Fin 2 → K`. A point of the affine curve `f = 0` is singular when both
partial derivatives of `f` vanish there.

Stated here: the singular points of the affine curve `f = 0` over `K` are exactly `(0,0)` and
the points `(r, r^4)` with `r^5 = 1`.

Not stated: that these singular points are ordinary nodes, the behaviour at infinity, the
genus `0` that the asker derives from them, and the question's actual asks (the genus of the
curve for general `ℓ`).
-/

namespace OMA.S_mo_43925

open MvPolynomial

/-- `f = x^5 + y^5 + xy + (xy)^2` with `(x, y) = (X 0, X 1)`. -/
noncomputable def f (K : Type*) [Field K] : MvPolynomial (Fin 2) K :=
  X 0 ^ 5 + X 1 ^ 5 + X 0 * X 1 + (X 0 * X 1) ^ 2

/-- In characteristic `2`, the points of `f = 0` where both partial derivatives vanish are
`(0,0)` and the points `(r, r^4)` with `r^5 = 1`. -/
theorem main : ∀ (K : Type*) [Field K] [CharP K 2] (p : Fin 2 → K),
    (eval p (f K) = 0 ∧ eval p (pderiv 0 (f K)) = 0 ∧ eval p (pderiv 1 (f K)) = 0) ↔
      ((p 0 = 0 ∧ p 1 = 0) ∨ (p 0 ^ 5 = 1 ∧ p 1 = p 0 ^ 4)) := by
  sorry

end OMA.S_mo_43925

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic

/-!
# Singular locus of the quintic threefold in MathOverflow 244810

Source: https://mathoverflow.net/questions/244810, question body. The asker takes the quintic
threefold `X = Proj ℂ[x,y,z,w,u]/(f)` with `f = x^5 + y^5 + z^2 w u^2 + x^3 y^2`, writes its
Jacobian as `[5x^4 + 3x^2y^2, 5y^4 + 2x^3y, 2zwu^2, z^2u^2, 2z^2wu]`, and concludes that the
singular locus is along the rational curves `x = y = z = 0` and `x = y = u = 0`.
Credit: @yhay81

Conventions. The variables `x, y, z, w, u` are `X 0, …, X 4` in `MvPolynomial (Fin 5) ℂ`, and
a point of `ℂ^5` is a function `p : Fin 5 → ℂ`. The singular locus is stated on the affine
cone: a point `p` lies on the cone over `X` and is singular there exactly when `f` and all
five partial derivatives vanish at `p`. A point of `P^4` is singular on `X` exactly when its
nonzero representatives are, so the claim is that this common zero set is
`{x = y = 0, z = 0} ∪ {x = y = 0, u = 0}`.

Stated here: (1) the five listed polynomials are the partial derivatives of `f` (in the order
`x, y, z, w, u`), and (2) the common zero set of `f` and these five polynomials in `ℂ^5` is
exactly `{x = y = 0 ∧ (z = 0 ∨ u = 0)}`.

Not stated: the question's request, the intersection cohomology of `X`, and the claims of the
comments on it.
-/

namespace OMA.S_mo_244810

open MvPolynomial

/-- `f = x^5 + y^5 + z^2 w u^2 + x^3 y^2` with `(x, y, z, w, u) = (X 0, …, X 4)`. -/
noncomputable def f : MvPolynomial (Fin 5) ℂ :=
  X 0 ^ 5 + X 1 ^ 5 + X 2 ^ 2 * X 3 * X 4 ^ 2 + X 0 ^ 3 * X 1 ^ 2

/-- The Jacobian as written in the question. -/
noncomputable def jac : Fin 5 → MvPolynomial (Fin 5) ℂ :=
  ![5 * X 0 ^ 4 + 3 * X 0 ^ 2 * X 1 ^ 2, 5 * X 1 ^ 4 + 2 * X 0 ^ 3 * X 1,
    2 * X 2 * X 3 * X 4 ^ 2, X 2 ^ 2 * X 4 ^ 2, 2 * X 2 ^ 2 * X 3 * X 4]

/-- The listed polynomials are the partial derivatives of `f`, and `f` and all of them vanish
at `p ∈ ℂ^5` exactly when `x = y = 0` and `z = 0` or `u = 0`. -/
theorem main :
    (∀ i, pderiv i f = jac i) ∧
    ∀ p : Fin 5 → ℂ, (eval p f = 0 ∧ ∀ i, eval p (jac i) = 0) ↔
      (p 0 = 0 ∧ p 1 = 0 ∧ (p 2 = 0 ∨ p 4 = 0)) := by
  sorry

end OMA.S_mo_244810

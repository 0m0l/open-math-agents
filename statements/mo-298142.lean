import Mathlib

/-!
# The remainder of f modulo ∏ (x - x_i) by a formula with ∂_i g

Source: https://mathoverflow.net/questions/298142 (Computing remainders modulo ∏ (x - x_i)
fast using FFT; unanswered). A formula stated in the comments on the question.

The comment: if g(x) = ∏_i (x - x_i) with the x_i distinct and f is any polynomial, then the
remainder of f upon division by g is Σ_i f(x_i) (∂_i g)(x) / g'(x_i). In the later comments the
commenter fixes the notation: g(x) = ∏_j (x - x_j) is viewed as a function of the n + 1
variables x, x_1, ..., x_n, ∂_i g is its derivative with respect to the variable x_i, evaluated
at x (and at the given points x_j), and g' is the derivative in x.

Formalization over ℚ with n points `x : Fin n → ℚ`. The product ∏_j (X₀ - X_j) is the
multivariate polynomial `G n` in the variables `none` (for x) and `some j` (for x_j);
`partialG x i` is its partial derivative in `some i`, evaluated at none ↦ X and
some j ↦ x_j, a polynomial in X. The remainder is `f %ₘ g x`, where `g x` is the monic
polynomial ∏_j (X - x_j), and g' is `derivative (g x)`.

The question itself (fast remainders and multipoint evaluation via FFT) is not stated here;
only the formula from the comment.

Credit: @yhay81
-/

namespace OMA.S_mo_298142

open Polynomial

/-- g(x) = ∏_j (x - x_j) as a polynomial in the n + 1 variables x (`none`) and x_j (`some j`). -/
noncomputable def G (n : ℕ) : MvPolynomial (Option (Fin n)) ℚ :=
  ∏ j : Fin n, (MvPolynomial.X none - MvPolynomial.X (some j))

/-- The polynomial g(X) = ∏_j (X - x_j). -/
noncomputable def g {n : ℕ} (x : Fin n → ℚ) : ℚ[X] :=
  ∏ j : Fin n, (X - C (x j))

/-- (∂_i g)(X): the partial derivative of `G n` in the variable x_i, evaluated at
x ↦ X and x_j ↦ x j. -/
noncomputable def partialG {n : ℕ} (x : Fin n → ℚ) (i : Fin n) : ℚ[X] :=
  MvPolynomial.aeval (fun v : Option (Fin n) => Option.elim v X (fun j => C (x j)))
    (MvPolynomial.pderiv (some i) (G n))

/-- The comment's formula Σ_i f(x_i) (∂_i g)(X) / g'(x_i). -/
noncomputable def formula {n : ℕ} (x : Fin n → ℚ) (f : ℚ[X]) : ℚ[X] :=
  ∑ i : Fin n, C (f.eval (x i) / (derivative (g x)).eval (x i)) * partialG x i

/-- The comment's claim: for distinct x_1, ..., x_n, f mod g equals the formula. -/
theorem main : ∀ (n : ℕ) (x : Fin n → ℚ), 0 < n → Function.Injective x →
    ∀ f : ℚ[X], f %ₘ g x = formula x f := by sorry

end OMA.S_mo_298142

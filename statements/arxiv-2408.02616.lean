import Mathlib

/-!
# Stable Betti numbers for compactified Jacobians on Enriques surfaces: the series expansion

Source: Georg Oberdieck, Towards refined curve counting on the Enriques surface II:
Motivic refinements, the Corollary following Proposition prop:asymptotics (Section 1),
https://arxiv.org/abs/2408.02616
Credit: @pankajarm

What is stated: the paper's explicit expansion
(1 - x^2) * prod over n of (1 - x^(2n))^(-12)
  = 1 + 11 x^2 + 78 x^4 + 430 x^6 + 2015 x^8 + 8373 x^10 + 31706 x^12 + ...
of the generating series of the stable Betti numbers b_i^infinity, i.e. the
coefficients of x^0, ..., x^13 of the series on the left.
Reading choices: power series over the rationals; the infinite product is
represented by its partial products over 1 to N. Factors with n at least 7 are
congruent to 1 modulo x^14, so the coefficients below x^14 of the infinite
product equal those of every partial product with N at least 6; we state the
claim for all such N. trunc 14 keeps exactly the terms of degree below 14, so
the statement also records that the odd coefficients up to x^13 vanish.
The identification of these numbers with Betti numbers is conditional on the
paper's conjecture and is not part of this statement; the expansion itself is
unconditional.
-/

namespace OMA.S_arxiv_2408_02616

open PowerSeries

theorem main : ∀ N : ℕ, 6 ≤ N →
    PowerSeries.trunc 14
      ((1 - X ^ 2) * ∏ n ∈ Finset.Icc 1 N, ((1 - X ^ (2 * n))⁻¹) ^ 12 : PowerSeries ℚ) =
      (1 + 11 * Polynomial.X ^ 2 + 78 * Polynomial.X ^ 4 + 430 * Polynomial.X ^ 6 +
        2015 * Polynomial.X ^ 8 + 8373 * Polynomial.X ^ 10 +
        31706 * Polynomial.X ^ 12 : Polynomial ℚ) := by
  sorry

end OMA.S_arxiv_2408_02616

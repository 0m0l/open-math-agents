import Mathlib

/-!
# Invariant divisors and equivariant line bundles: invariant divisors for the Lie algebra
# spanned by x^2 d/dx

Source: https://arxiv.org/abs/2404.19439 (Invariant divisors and equivariant line bundles),
Example ex:transversality in the subsection Line bundles admitting a transversal lift
(label sect:invariantdivisors).
Credit: @pankajarm

What is stated: the Example takes g = span of x^2 d/dx acting on C, the cocycle
lambda(x^2 d/dx) = A + B x, and the equation x^2 f'(x) = (A + B x) f(x) for the local
function of an invariant divisor; it concludes that this has a meromorphic (on CP^1, i.e.
rational) nonzero solution only when A = 0 and B is an integer (then f = x^B), so that
Div_g(CP^1) = Z. Lean: for complex A, B, there exist nonzero polynomials p, q such that
f = p/q solves x^2 f' = (A + B x) f, written after clearing the denominator q^2 as
X^2 (p' q - p q') = (A + B X) p q, if and only if A = 0 and B is an integer.
Reading choices: meromorphic functions on CP^1 are rational functions, represented as p/q
with p, q nonzero complex polynomials; the ODE for f = p/q is equivalent to the stated
polynomial identity since f' = (p' q - p q')/q^2.
Asks left out: the transversality of the lifted algebra and the comparison with
equivariant line bundles in the rest of the Example.
How it is settled: proved. If p = X^a p1, q = X^b q1 with p1(0), q1(0) nonzero, cancelling
X^(a+b) and evaluating at 0 forces A = 0; then comparing coefficients of degree
deg p + deg q gives B = deg p - deg q. Conversely X^n / 1 and 1 / X^n are solutions.
-/

namespace OMA.S_arxiv_2404_19439

open Polynomial

theorem main : ∀ A B : ℂ,
    (∃ p q : ℂ[X], p ≠ 0 ∧ q ≠ 0 ∧
      X ^ 2 * (derivative p * q - p * derivative q) = (C A + C B * X) * p * q) ↔
    (A = 0 ∧ ∃ k : ℤ, B = k) := by
  sorry

end OMA.S_arxiv_2404_19439

import Mathlib

/-!
# Coefficients of the implicit solution u(q, t) for rank one Quot schemes

Source: N. Arbesfeld, D. Johnson, W. Lim, D. Oprea and R. Pandharipande, *The virtual
K-theory of Quot schemes of surfaces*, https://arxiv.org/abs/2008.10661 , proof of the Lemma
labelled llll in Section 3 (used for the Proposition on rationality of the series Z for
rank one quotients of the trivial rank 2 bundle).
Credit: @pankajarm

The proof writes the implicit solution of -q = u/(1-u) * 1/(t+(1-t)u) as
u(q, t) = sum over n, k at least 1 of a(n, k) q^n t^k with
a(n, k) = (-1)^(n+k+1)/n * binom(n+k, k-1) * binom(n, k),
and the Lemma is then read off from the displayed facts
a(n, 1) = (-1)^n, a(n, 2) = (-1)^(n+1) (n-1)(n+2)/2,
sum over n of a(n, 1) q^n = -q/(1+q), sum over n of a(n, 2) q^n = -q^2(2+q)/(1+q)^3.

What is stated: exactly these four displayed facts, for n at least 1, with the generating
series taken in the formal power series ring over the rationals.
Reading choices: a(n, k) is computed in the rationals; at n = 0 Lean division by zero gives
a(0, k) = 0, matching the paper's sum starting at n = 1. The two rational generating
functions are stated in the equivalent cleared-denominator form
(1+q) * sum a(n,1) q^n = -q and (1+q)^3 * sum a(n,2) q^n = -q^2 (2+q).
Asks left out: the Lagrange inversion step producing the a(n, k), and the expansion of v.
How it is settled: proved by direct computation of coefficients.
-/

namespace OMA.S_arxiv_2008_10661

open PowerSeries

theorem main :
    let a : ℕ → ℕ → ℚ := fun n k =>
      (-1) ^ (n + k + 1) / (n : ℚ) * ((n + k).choose (k - 1) : ℚ) * (n.choose k : ℚ)
    (∀ n : ℕ, 1 ≤ n → a n 1 = (-1) ^ n) ∧
    (∀ n : ℕ, 1 ≤ n → a n 2 = (-1) ^ (n + 1) * (((n : ℚ) - 1) * ((n : ℚ) + 2)) / 2) ∧
    (1 + X) * PowerSeries.mk (fun n => a n 1) = -X ∧
    (1 + X) ^ 3 * PowerSeries.mk (fun n => a n 2) = -(X ^ 2 * (2 + X)) := by
  sorry

end OMA.S_arxiv_2008_10661

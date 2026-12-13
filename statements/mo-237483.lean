import Mathlib

/-!
# Hausdorff dimension = entropy/Lyapunov exponent for the baker's map?

Source: https://mathoverflow.net/questions/237483
Credit: @xor2k

The question (MathOverflow 237483) reads:
  Let Sigma = {0,1}^Z and let sigma : Sigma -> Sigma be the left shift. Then it is well known
  that (Sigma, sigma) is conjugate to the baker's map B of the unit square [...] via the
  conjugating map pi : Sigma -> [0,1]^2 defined as follows:
    pi((x_n)_{n in Z}) = ( sum_{n=1}^infty x_n 2^{-n} , sum_{n=0}^infty x_{-n} 2^{-n-1} ).
  Now assume X to be a subshift of Sigma and let h stand for topological entropy.
  'Question. Is it true that dim_H(pi(X)) = 2h(X)/log 2 ?
  A weaker version (which is still sufficient for my needs) is whether h(X)=0 is equivalent to
  dim_H(pi(X))=0. This looks like a standard result; however, the usual settings are
  one-dimensional or maps on manifolds.'

The copy of the page used here (a dump that ends in April 2024) contains no answers, so no
answer was accepted and none is known to settle the question; later answers were not available.

What is stated: the main question, as the positive claim dim_H(pi(X)) = 2h(X)/log 2 for every
subshift X. The weaker version (h(X) = 0 iff dim_H(pi(X)) = 0) is an immediate consequence and
is not stated separately.

Reading choices:
* Sigma is `ℤ → Fin 2` with the product topology. A subshift is a nonempty closed subset X
  that is invariant under the shift in both directions (x ∈ X iff sigma x ∈ X, that is
  sigma(X) = X), the usual meaning for a two-sided shift.
* pi is `bakerPi`: the first sum is reindexed by n -> n + 1 (so its n-th term is
  x_{n+1} / 2^{n+1}, n = 0, 1, ...), the second is x_{-n} / 2^{n+1}, n = 0, 1, ...
* Topological entropy of a subshift: h(X) = lim (1/n) log N_n(X), natural logarithm, where
  N_n(X) (`wordCount`) is the number of words of length n that occur in points of X; by shift
  invariance these are the restrictions of the points of X to the coordinates 0, ..., n-1.
  The limit always exists (Fekete); the statement takes h as any real number that is this
  limit, so the hypothesis only names the entropy.
* The square is a subset of `ℝ × ℝ`, which carries the sup metric in Mathlib. This metric is
  bi-Lipschitz equivalent to the Euclidean one, so the Hausdorff dimension `dimH` is the same.
  `dimH` takes values in `ℝ≥0∞`; the claimed value is `ENNReal.ofReal (2 * h / Real.log 2)`
  (h is nonnegative, so nothing is truncated).
-/

namespace OMA.S_mo_237483

open Filter Topology

/-- The conjugating map `pi` of the question:
`pi(x) = (sum_{n ≥ 1} x_n 2^{-n}, sum_{n ≥ 0} x_{-n} 2^{-n-1})`. -/
noncomputable def bakerPi (x : ℤ → Fin 2) : ℝ × ℝ :=
  (∑' n : ℕ, ((x ((n : ℤ) + 1) : ℕ) : ℝ) / 2 ^ (n + 1),
   ∑' n : ℕ, ((x (-(n : ℤ)) : ℕ) : ℝ) / 2 ^ (n + 1))

/-- The number of words of length `n` of `X`: the number of different restrictions of points
of `X` to the coordinates `0, ..., n-1`. -/
noncomputable def wordCount (X : Set (ℤ → Fin 2)) (n : ℕ) : ℕ :=
  Set.ncard ((fun (x : ℤ → Fin 2) (i : Fin n) => x (i : ℤ)) '' X)

/-- For every subshift `X` of the full two-sided shift on two symbols, with topological
entropy `h`, the Hausdorff dimension of `pi(X)` equals `2h / log 2`. -/
theorem main : ∀ X : Set (ℤ → Fin 2), X.Nonempty → IsClosed X →
    (∀ x : ℤ → Fin 2, x ∈ X ↔ (fun n : ℤ => x (n + 1)) ∈ X) →
    ∀ h : ℝ, Tendsto (fun n : ℕ => Real.log (wordCount X n) / n) atTop (𝓝 h) →
      dimH (bakerPi '' X) = ENNReal.ofReal (2 * h / Real.log 2) := by
  sorry

end OMA.S_mo_237483

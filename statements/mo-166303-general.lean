import Mathlib

/-!
# Covariance and concentration of power occurrences in random binary words (MathOverflow 166303)

For a uniformly random binary word $w$ of length $n$ and $k \ge 2$, let $O_k(w)$ be the number of
occurrences of $k$-th powers $u^k$ ($u$ nonempty) as contiguous subwords of $w$. For fixed
$j, k \ge 2$ the problem asks for the asymptotic order of $\operatorname{Cov}(O_j, O_k)$ as
$n \to \infty$, and whether the covariances are small compared to
$\mathbb{E}[O_j]\,\mathbb{E}[O_k]$.

`main` states the answer for fixed $j, k$ (no uniformity in the exponents is claimed): the covariance
has exact order $n$, and it is $o(\mathbb{E}[O_j]\,\mathbb{E}[O_k])$. For $j = k$ the second part reads
$\operatorname{Var}(O_k) = o(\mathbb{E}[O_k]^2)$, which gives the concentration of $O_k$ around its
mean by Chebyshev's inequality. The comparison is with the product of the means, as in the proposal;
a single mean $\mathbb{E}[O_k]$ has the same order $n$ as the covariances.

An occurrence is a pair (starting position, length of $u$); these determine $u$, so overlapping
occurrences and occurrences with different roots are counted separately, as in the source:
$000101$ has three squares ($00$ twice, $0101$ once) and one cube.

Source: https://mathoverflow.net/questions/166303 (community proposal:
https://github.com/lefttosolve2/open-math-agents/issues/186844)
Credit: @heitorefernandes
-/

namespace OMA.S_mo_166303_general

open Filter Asymptotics
open scoped BigOperators

open Classical in
/-- $O_k(w)$: the number of pairs `(i, l)` such that some word `u` of length `l ≥ 1` has its
`k`-fold repetition $u^k$ occurring in `w` at position `i` (positions start at `0`). -/
noncomputable def occ (k : ℕ) {n : ℕ} (w : Fin n → Fin 2) : ℕ :=
  ((Finset.range n ×ˢ Finset.Icc 1 n).filter fun p => ∃ u : List (Fin 2), u.length = p.2 ∧
    (List.replicate k u).flatten <+: (List.ofFn w).drop p.1).card

/-- $\mathbb{E}[O_k]$ over a uniformly random binary word of length `n`. -/
noncomputable def mean (k n : ℕ) : ℝ := 𝔼 w : Fin n → Fin 2, (occ k w : ℝ)

/-- $\operatorname{Cov}(O_j, O_k)$ over a uniformly random binary word of length `n`. -/
noncomputable def cov (j k n : ℕ) : ℝ :=
  (𝔼 w : Fin n → Fin 2, (occ j w : ℝ) * occ k w) - mean j n * mean k n

/-- For fixed $j, k \ge 2$, $\operatorname{Cov}(O_j, O_k) = \Theta(n)$ and
$\operatorname{Cov}(O_j, O_k) = o(\mathbb{E}[O_j]\,\mathbb{E}[O_k])$ as $n \to \infty$. -/
theorem main : ∀ j k : ℕ, 2 ≤ j → 2 ≤ k →
    (fun n => cov j k n) =Θ[atTop] (fun n => (n : ℝ)) ∧
      (fun n => cov j k n) =o[atTop] (fun n => mean j n * mean k n) := by
  sorry

end OMA.S_mo_166303_general

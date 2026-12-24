import Mathlib

/-!
# Prime gaps are $O(\sqrt{p_n})$ under the Riemann hypothesis

Source: https://lefttosolve.com/p/prime-gaps-are-o-sqrt-p-n-under-the-riemann-hypothesis-p-0115
(the question as stated by the Left to Solve community proposal, proposed by GuillaumeBAUD-coder,
text CC BY-SA 4.0), which cites https://arxiv.org/abs/1708.04122 (Carneiro, Milinovich and
Soundararajan, Fourier optimization and prime gaps, Section 1.2) for the background.

Let $p_n$ be the $n$-th prime ($p_1 = 2$). Assume the Riemann hypothesis. Is there a constant
$C > 0$ such that
$$p_{n+1} - p_n \le C\sqrt{p_n} \quad \text{for all } n \ge 1?$$
Since $C$ is free, this is equivalent to asking for the bound for all sufficiently large $n$.

Background from the source: Cramér (1920) proved that the Riemann hypothesis implies
$p_{n+1} - p_n = O(\sqrt{p_n}\,\log p_n)$, and every later result under the Riemann hypothesis
keeps the factor $\log p_n$; Carneiro, Milinovich and Soundararajan (Theorem 5 of the cited paper)
showed under the Riemann hypothesis that $[x, x + \tfrac{22}{25}\sqrt{x}\log x]$ contains a prime
for every $x \ge 4$. The question asks whether the factor $\log p_n$ can be removed.

Conventions:
- The yes/no question is stated as its affirmative answer, the claim of the title: the Riemann
  hypothesis implies that such a constant $C$ exists. The hypothesis is the premise of an
  implication, so the statement is also true if the Riemann hypothesis is false.
- The Riemann hypothesis is Mathlib's `RiemannHypothesis`: every zero `s` of `riemannZeta` with
  `s ≠ 1` that is not a trivial zero `-2 * (k + 1)` (`k : ℕ`) has `s.re = 1 / 2`.
- Primes are indexed from 0 in Mathlib: `Nat.nth Nat.Prime 0 = 2`, `Nat.nth Nat.Prime 1 = 3`, so
  the source's $p_n$ is `Nat.nth Nat.Prime (n - 1)`. With $m = n - 1$, the source's range
  $n \ge 1$ becomes every `m : ℕ` (this shifted index is the one written `n` in `main`), and
  $p_{n+1} - p_n \le C\sqrt{p_n}$ becomes
  `Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ C * Real.sqrt (Nat.nth Nat.Prime m)`.
- The difference of consecutive primes is taken in `ℝ` (no truncated subtraction of naturals); it
  is positive anyway. `Real.sqrt` is applied to a prime, which is at least 2, so no junk value of
  the square root occurs.
- `C` is real with `0 < C`, and the inequality is non-strict, as in the source.
- The bound is required for every index, as the source states it, not only for large indices
  (the source remarks that the two forms are equivalent since $C$ is free).

Credit: @cenyejinxi
-/

namespace OMA.S_prime_gaps_are_o_sqrt_p_n_under_the_riemann_hypothesis_p_0115

theorem main :
    RiemannHypothesis →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) ≤
          C * Real.sqrt (Nat.nth Nat.Prime n : ℝ) := by
  sorry

end OMA.S_prime_gaps_are_o_sqrt_p_n_under_the_riemann_hypothesis_p_0115

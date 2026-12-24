import Mathlib

/-!
# Primes in almost all intervals of length $x^{\varepsilon}$

Source: https://lefttosolve.com/p/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117
(the question as stated by this Left to Solve community proposal, proposed by GuillaumeBAUD-coder,
text CC BY-SA 4.0; the site attributes the problem to Atle Selberg), which cites
https://arxiv.org/abs/2405.20552 (Guth and Maynard, New large value estimates for Dirichlet
polynomials, v2, Corollary 1.4) for the background.

Is it true that for every $\varepsilon > 0$
$$\lim_{X\to\infty} \frac{1}{X}\,\#\{\, 1 \le x \le X : \text{the interval } (x,\, x + x^{\varepsilon}]
\text{ contains no prime} \,\} = 0\,?$$
(Here $x$ runs over integers.)

Background from the source: Selberg (1943) showed unconditionally that
$\pi(x + \Phi(x)) - \pi(x) \sim \Phi(x)/\log x$ for almost all $x$ when
$\Phi(x) \ge x^{19/77+\delta}$. Huxley lowered this exponent to $1/6$, and Guth and Maynard to
$2/15$ (Corollary 1.4 of the cited paper). For the existence of a prime
alone, sieve methods reach the exponents $1/20$ (Jia, 1996) and $1/21.5$ (Li, arXiv:2407.05651),
but no method reaches every $\varepsilon > 0$. The density hypothesis would imply the statement
for every $\varepsilon > 0$, and Cramér's model predicts that intervals of length
$(\log x)^{2+\delta}$ suffice.

Conventions:
- The yes/no question is stated as its affirmative answer, which the proposer expects (it would
  follow from the density hypothesis). A disproof exhibits one real $\varepsilon > 0$ for which
  the ratio does not tend to $0$.
- `ε` and `X` are real numbers. $X \to \infty$ is `Filter.atTop` on `ℝ` and the limit $0$ is
  `nhds 0`. Letting `X` run through the natural numbers instead gives an equivalent statement:
  the count is constant on each `[N, N + 1)`, so for `X` there the ratio lies between the
  count at `N` divided by `N + 1` and divided by `N`.
- The source's $x$ runs over the integers with $1 \le x \le X$. These are the natural numbers
  `x` with `1 ≤ x` (so the `0` of `ℕ` is excluded) and `(x : ℝ) ≤ X`.
- The number of such $x$ whose interval contains no prime is `Set.ncard` of the set of them. The
  set is finite (its elements are at most `X`), so `Set.ncard` is its number of elements. The
  factor $1/X$ is written as division by `X`; its junk value for `X ≤ 0` does not matter for the
  limit as `X → ∞`.
- The interval $(x, x + x^{\varepsilon}]$ is the real interval
  `Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)`, that is `{t | x < t ∧ t ≤ x + x ^ ε}`: open at
  $x$ and closed at $x + x^{\varepsilon}$, as in the source. It contains a prime when
  `(p : ℝ)` lies in it for some natural number `p` with `Nat.Prime p`.
- `(x : ℝ) ^ ε` is the real power `Real.rpow` with real exponent `ε`. Its base is at least `1`,
  so it is the usual $x^{\varepsilon} = e^{\varepsilon \log x}$ and no junk value occurs.
- `ε > 0` is strict, as in the source, and every real `ε > 0` is allowed (for `ε ≥ 1` the claim
  follows from Bertrand's postulate; the content lies in small `ε`).

Not stated here: the background results quoted by the proposer (Selberg, Huxley, Guth and Maynard,
Jia, Li) and the predictions from the density hypothesis and from Cramér's model.

Credit: @cenyejinxi
-/

namespace OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117

theorem main :
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun X : ℝ =>
          (Set.ncard {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
              ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)} : ℝ) / X)
        Filter.atTop (nhds 0) := by
  sorry

end OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117

import Mathlib

/-!
# Inequalities between M_k = sup_R |f^(k)(x)|

Source: https://mathoverflow.net/questions/388694
Credit: @xor2k

The question (MathOverflow 388694) lists three textbook problems. Problem 3 and the request read:
  3. Let $f$ is differentiable $p$ times on $\mathbb{R}$ and the quantities $M_0$ and
  $M_p=\sup \limits_{x\in \mathbb{R}}|f^{(p)}(x)|$ are finite, then the quantities
  $M_k=\sup \limits_{x\in \mathbb{R}}|f^{(k)}(x)|$, $1\leq k\leq p$, are also finite and
  $$M_k\leq 2^{k(p-k)/2}M_0^{1-k/p}M_p^{k/p}$$
  Question: I was able to solve problems 1 and 2 but I have issues with problem 3. The hint to this
  problem says that we need to use problem 1b), 2) and induction. [...]
  I would be very grateful if someone can show the solution.
Here $M_0$ is $\sup_{x\in\mathbb{R}}|f(x)|$, as in problem 2 of the post (Let $M_k=\sup
\limits_{x\in \mathbb{R}}|f^{(k)}(x)|$ for $k=0,1,2$).

What is stated: exactly problem 3, for every p, every real function f on the whole real line and
every k with 1 <= k <= p: M_k is finite, and the displayed inequality holds. Problems 1 and 2 of
the post (an inequality on the interval ]-1,1[ and the inequality M_1 <= sqrt(2 M_0 M_2)) are not
stated, because the asker says they are solved; they are only premises and hints.

Conventions:
* f is a function from the reals to the reals and the domain is the whole real line, as in the
  post.
* `iteratedDeriv k f` is the k-th derivative of f (it equals f for k = 0 and
  `iteratedDeriv (k + 1) f = deriv (iteratedDeriv k f)`). The hypothesis that f is differentiable
  p times on the real line says that for every j < p the j-th derivative is differentiable
  everywhere; no continuity of the p-th derivative is assumed.
* A quantity M_k is finite when the set of values |f^(k)(x)| is bounded above (`BddAbove`); then
  `M f k`, the supremum in the reals (`iSup`), is the true supremum. The finiteness of M_k for
  1 <= k <= p is part of the conclusion, as in the post, and the inequality is between these
  suprema.
* The powers with the real exponents k(p-k)/2, 1 - k/p and k/p are real powers (`Real.rpow`) of
  the nonnegative reals 2, M_0 and M_p; the exponents are computed in the reals. For k = p the
  exponent of M_0 is 0 and that power is 1 (also when M_0 = 0, in which case f = 0 and both sides
  are 0).
* For p = 0 there is no k and the statement is empty.

The page had no answers in the public data dump of April 2024 (later edits and answers were not
seen).
-/

namespace OMA.S_mo_388694

/-- `M f k` is `M_k = sup_{x in R} |f^(k)(x)|` (the true supremum whenever the values are bounded
above). -/
noncomputable def M (f : ℝ → ℝ) (k : ℕ) : ℝ := ⨆ x : ℝ, |iteratedDeriv k f x|

/-- Problem 3 of the question: if `f` is `p` times differentiable on the real line and `M_0` and
`M_p` are finite, then every `M_k` with `1 ≤ k ≤ p` is finite and
`M_k ≤ 2^(k(p-k)/2) * M_0^(1-k/p) * M_p^(k/p)`. -/
theorem main :
    ∀ (p : ℕ) (f : ℝ → ℝ),
      (∀ j : ℕ, j < p → Differentiable ℝ (iteratedDeriv j f)) →
      BddAbove (Set.range fun x : ℝ => |f x|) →
      BddAbove (Set.range fun x : ℝ => |iteratedDeriv p f x|) →
      ∀ k : ℕ, 1 ≤ k → k ≤ p →
        BddAbove (Set.range fun x : ℝ => |iteratedDeriv k f x|) ∧
        M f k ≤ (2 : ℝ) ^ ((k : ℝ) * ((p : ℝ) - (k : ℝ)) / 2) *
          M f 0 ^ (1 - (k : ℝ) / (p : ℝ)) * M f p ^ ((k : ℝ) / (p : ℝ)) := by
  sorry

end OMA.S_mo_388694

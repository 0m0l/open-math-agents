import Mathlib

/-!
# Is the natural logarithm of 2 normal in base two?

Source: https://arxiv.org/abs/math/0101055 (J. C. Lagarias, On the normality of arithmetical
constants, v2: the conjectured normality of log 2 to base 2 from the introduction, with normality
to base b as in Definition 2.2), in the precise form of the Left to Solve community proposal
https://lefttosolve.com/p/is-the-natural-logarithm-of-2-normal-in-base-two-p-0060 (the question)

Let x = ln 2 = ∑_{k ≥ 1} 1 / (k 2^k) and write x = 0.d_1 d_2 d_3 … in base two, choosing the
expansion that is not eventually all ones. Prove or disprove: for every integer r ≥ 1 and every
word w ∈ {0,1}^r,

  lim_{N → ∞} (1 / N) · card {0 ≤ n < N : (d_{n+1}, …, d_{n+r}) = w} = 2^(-r).

Here n ranges over integers, N tends to infinity through positive integers, and all starting
positions count, including overlaps. In the paper (Definition 2.2) a real number in [0,1) is
normal to base b if for every m ≥ 1 every block of m digits occurs with limiting frequency
b^(-m); the paper describes the normality of log 2 to base 2 as conjectured (it would follow from
Hypothesis A of Bailey and Crandall, which is unproved).

Conventions:
- Polarity: main states the claim itself, that ln 2 is normal in base 2, the direction the source
  conjectures. A disproof of main answers the question in the negative.
- x is `Real.log 2`, the natural logarithm (the series above is the classical identity for it).
  Since 0 < ln 2 < 1, the integer part is 0 and every digit d_k is after the binary point.
- The digits are Mathlib's `Real.digits (Real.log 2) 2 : ℕ → Fin 2`, which is 0-indexed:
  `Real.digits x 2 k = ⌊x * 2 ^ (k + 1)⌋₊ mod 2` is the source's d_{k+1}. For x in [0,1) this is
  the greedy expansion, the one that is not eventually all ones (ln 2 is irrational, so its
  binary expansion is unique anyway).
- A word w ∈ {0,1}^r is a function `w : Fin r → Fin 2`, and (d_{n+1}, …, d_{n+r}) = w means
  `Real.digits (Real.log 2) 2 (n + i) = w i` for every `i : Fin r`, that is i = 0, …, r - 1.
- The starting positions are `n ∈ Finset.range N`, that is 0 ≤ n ≤ N - 1, each counted once,
  overlapping occurrences included. The frequency is the count divided by N in ℝ; at N = 0 Lean
  gives 0 / 0 = 0, which does not affect the limit.
- The limit is `Filter.Tendsto` along `Filter.atTop` on N : ℕ, with limit 1 / 2 ^ r = 2^(-r);
  r ranges over r : ℕ with 1 ≤ r, as in the source.

Not stated here: the source's equivalent reformulation (for all reals 0 ≤ a ≤ b ≤ 1 the
proportion of 0 ≤ n < N with a ≤ {2^n x} < b tends to b - a), which is equivalent to main by the
classical characterization of normality through uniform distribution of 2^n x modulo 1; and the
proposer's remarks on Hypothesis A and on adjacent digit changes, which are commentary.

Credit: @cenyejinxi
-/

namespace OMA.S_is_the_natural_logarithm_of_2_normal_in_base_two_p_0060

theorem main :
    ∀ r : ℕ, 1 ≤ r → ∀ w : Fin r → Fin 2,
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter
              (fun n => ∀ i : Fin r, Real.digits (Real.log 2) 2 (n + (i : ℕ)) = w i)).card : ℝ) /
            (N : ℝ))
        Filter.atTop (nhds ((1 : ℝ) / 2 ^ r)) := by
  sorry

end OMA.S_is_the_natural_logarithm_of_2_normal_in_base_two_p_0060

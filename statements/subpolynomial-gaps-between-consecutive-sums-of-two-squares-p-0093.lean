import Mathlib

/-!
# Subpolynomial gaps between consecutive sums of two squares

Source: https://arxiv.org/abs/1606.05880 (v2, final Section 6, Gaps between sums of two squares:
the old conjecture recalled in its first paragraph)

Bourgain, Rudnick and Sarnak write: denote by 𝒮₂ = {n₁ < n₂ < ⋯} the sequence of integers which
are sums of two squares. An old conjecture asserts that the gaps between consecutive elements of
𝒮₂ satisfy n_{i+1} − n_i ≪ n_i^ε, for all ε > 0.

The problem page states this explicitly: let S = {a² + b² : a, b ∈ ℤ} ∩ ℤ_{>0}, allowing either
summand to be zero. Is it true that for every real ε > 0 there is a constant C_ε > 0 such that
m − n ≤ C_ε · n^ε whenever n, m ∈ S, n < m, and there is no k ∈ S with n < k < m? The bound is
uniform over all consecutive pairs.

Conventions:
- The yes/no question is stated as the affirmative proposition, which is what the source
  conjectures.
- `S : Set ℤ` is the set of integers `n` with `0 < n` and `n = a ^ 2 + b ^ 2` for some `a b : ℤ`,
  either of which may be zero (so `S = {1, 2, 4, 5, 8, 9, 10, …}`). Zero is excluded, as on the
  problem page: with `0` in `S` the consecutive pair `(0, 1)` would violate the bound, since
  `0 ^ ε = 0`.
- `n < m` are consecutive in `S`: both lie in `S` and there is no `k ∈ S` with `n < k < m`.
- `ε` and `C` are real, `0 < ε` and `0 < C`; `C` is chosen after `ε` (it may depend on `ε` only)
  and the bound holds for every consecutive pair. This is the meaning of the source's
  `n_{i+1} − n_i ≪ n_i^ε`; since every `n ∈ S` is at least `1`, finitely many exceptional pairs
  could be absorbed into `C`, so it is equivalent to a bound for all large `n`.
- `(n : ℝ) ^ ε` is `Real.rpow` at a base `n ≥ 1`, so no junk value occurs; `m − n` is taken
  in `ℝ`.

Not stated here: the stronger conjecture for primes `p ≡ 1 (mod 4)` mentioned in the same
section, the known bound `n_{i+1} − n_i ≪ n_i^{1/4}`, and the paper's argument that its covering
radius conjecture implies this one.

Credit: @cenyejinxi
-/

namespace OMA.S_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093

/-- The positive integers that are sums of two squares of integers:
`S = {a ^ 2 + b ^ 2 : a, b ∈ ℤ} ∩ ℤ_{>0}`, either summand allowed to be zero. -/
def S : Set ℤ := {n | 0 < n ∧ ∃ a b : ℤ, n = a ^ 2 + b ^ 2}

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n m : ℤ, n ∈ S → m ∈ S → n < m → (¬ ∃ k ∈ S, n < k ∧ k < m) →
        (m : ℝ) - n ≤ C * (n : ℝ) ^ ε := by
  sorry

end OMA.S_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093

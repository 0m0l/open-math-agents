import Mathlib

/-!
# Positive-density sets of powers avoiding nontrivial arithmetic means

Source: https://arxiv.org/abs/2612.29376 (Conjecture 1.2, v1, for the exponents k ≥ 3 that the
paper leaves open; A. Hisatsuga, R. Miyazaki, C. Pohoata and C. Yang, Distinct sums and arithmetic
means of powers)

The paper writes [n] = {1, …, n} and P_k(n) = {1^k, 2^k, …, n^k}, and considers the equation (1.2)
x_1 + ⋯ + x_k = k y. Conjecture 1.2: for every k ≥ 2 there exists a_k > 0 such that, for every n,
there is a set A ⊆ P_k(n) with |A| ≥ a_k n in which every solution of (1.2) satisfies
x_1 = ⋯ = x_k = y. A solution in A means x_1, …, x_k, y ∈ A, with repetitions allowed. The paper
proves the case k = 2 (Corollary 1.4: squares with no nonconstant three-term progression) and says
that the conjecture remains open for every fixed k ≥ 3. The site's question asks, for every integer
k ≥ 3, for a real constant δ_k > 0 such that for arbitrarily large positive integers n there is
such a set A with |A| ≥ δ_k n.

Conventions:
- k is a natural number with 3 ≤ k: the exponents the site's question asks about, which are the
  ones the paper leaves open. As in the paper, k is both the exponent and the number of summands.
- The quantifier on n is the one of Conjecture 1.2: every positive integer n (n = 0 would be
  trivial anyway, with A empty). The site's wording, for arbitrarily large n, is the abstract's
  informal form (no o(n) bound holds); it is formally weaker, and main implies it (take
  δ_k = a_k). The form for all sufficiently large n is equivalent to main, since the singleton
  {1^k} handles finitely many small n after shrinking a, as in the paper's proof of Corollary 1.4.
- P_k(n) is the image of Finset.Icc 1 n under m ↦ m ^ k (roots 1, …, n; the root 0 is excluded).
  A is a Finset ℕ contained in it, |A| is A.card, and the size bound a * n ≤ A.card is in ℝ with
  a real.
- The k-tuple (x_1, …, x_k) is a function x : Fin k → ℕ with no distinctness condition, so
  repetitions are allowed. The conclusion x_1 = ⋯ = x_k = y is x i = y for every i.
- Only addition, multiplication and powers of natural numbers occur: no truncated subtraction,
  no division.

Not stated here: the case k = 2 of Conjecture 1.2 (proved in the paper as Corollary 1.4), the
paper's theorems, and its Conjecture 7.1 on B_k-sets.

Credit: @cenyejinxi
-/

namespace OMA.S_positive_density_mean_free_powers

theorem main :
    ∀ k : ℕ, 3 ≤ k → ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 0 < n →
      ∃ A : Finset ℕ, A ⊆ (Finset.Icc 1 n).image (fun m => m ^ k) ∧
        a * (n : ℝ) ≤ (A.card : ℝ) ∧
        ∀ x : Fin k → ℕ, ∀ y ∈ A, (∀ i, x i ∈ A) → ∑ i, x i = k * y → ∀ i, x i = y := by
  sorry

end OMA.S_positive_density_mean_free_powers

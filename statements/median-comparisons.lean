import Mathlib

/-!
# How many comparisons does the median really cost?

Source: D. Dor and U. Zwick, Selecting the median, SIAM J. Comput. 28 (1999),
https://doi.org/10.1137/s0097539795288611 (upper bound 2.942 n + o(n)); D. Dor and U. Zwick,
Median selection requires (2 + ε) n comparisons, SIAM J. Discrete Math. 14 (2001),
https://doi.org/10.1137/S0895480199353895 (lower bound (2 + 2⁻⁸⁰) n);
https://arxiv.org/abs/2612.27009.
Problem: https://lefttosolve.com/cs/p/median-comparisons
Credit: @nlhoahiep

Finding the median of `n` distinct numbers by pairwise comparisons takes at most
`2.942 n + o(n)` comparisons in the worst case and at least `(2 + 2⁻⁸⁰) n`. The problem asks to
prove that `2.94 n` comparisons are enough for all large `n`, or that `2.01 n` are needed for
all large `n` (either one is an answer).

Conventions:
* An algorithm for `n` keys is a comparison tree (a deterministic adaptive comparison
  algorithm): an inner node `cmp i j yes no` compares key `i` with key `j` and continues in
  `yes` if key `i` is smaller, in `no` otherwise; a leaf names a key, the answer. Its
  worst-case number of comparisons is the depth of the tree.
* The keys are distinct natural numbers `v : Fin n → ℕ` (`v` injective); only their order
  matters, so this loses nothing.
* The median of `n` keys is the `⌈n/2⌉`-th smallest, i.e. the key with exactly
  `(n + 1) / 2 - 1` smaller keys (the lower median when `n` is even).
* `main` is the disjunction of the two targets; a proof of either disjunct answers the problem.
-/

namespace OMA.S_median_comparisons

/-- Comparison trees on `n` keys whose leaves name a key. -/
inductive CompTree (n : ℕ)
  | leaf (answer : Fin n)
  | cmp (i j : Fin n) (yes no : CompTree n)

/-- The worst-case number of comparisons: the depth of the tree. -/
def CompTree.depth {n : ℕ} : CompTree n → ℕ
  | .leaf _ => 0
  | .cmp _ _ yes no => max yes.depth no.depth + 1

/-- The answer of the tree on the keys `v`. -/
def CompTree.run {n : ℕ} (v : Fin n → ℕ) : CompTree n → Fin n
  | .leaf a => a
  | .cmp i j yes no => if v i < v j then yes.run v else no.run v

/-- The tree finds the median: on any distinct keys, the key it names has exactly
`(n + 1) / 2 - 1` smaller keys. -/
def FindsMedian {n : ℕ} (t : CompTree n) : Prop :=
  ∀ v : Fin n → ℕ, Function.Injective v →
    (Finset.univ.filter fun j => v j < v (t.run v)).card = (n + 1) / 2 - 1

/-- Either `2.94 n` comparisons suffice to find the median of `n` keys for all large `n`, or
`2.01 n` comparisons are needed for all large `n`. -/
theorem main :
    (∃ N : ℕ, ∀ n ≥ N, ∃ t : CompTree n, FindsMedian t ∧ (t.depth : ℝ) ≤ 2.94 * n) ∨
    (∃ N : ℕ, ∀ n ≥ N, ∀ t : CompTree n, FindsMedian t → 2.01 * (n : ℝ) ≤ t.depth) := by
  sorry

end OMA.S_median_comparisons

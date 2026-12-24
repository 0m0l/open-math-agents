import Mathlib

/-!
# Near-linear sets avoiding the Füredi–Ruszinkó six-point pattern

Source: https://arxiv.org/pdf/1103.1691#page=12 (Z. Füredi and M. Ruszinkó, Uniform hypergraphs
containing no grids, Section 2.1: the sentence following Conjecture 2.4), as posed in the
Left to Solve community proposal
https://lefttosolve.com/p/furedi-ruszinko-near-linear-six-point-avoidance

For each positive integer N, let r(N) be the largest size of a subset of {1, …, N} containing
no six pairwise distinct integers of the form c + u, c - u, c + v, c - v, c + (u + v),
c - (u + v), where c, u, v are integers. Is it true that for every ε > 0 there is an N₀ such
that r(N) ≥ N^(1-ε) for every N ≥ N₀?

In the paper a set of numbers is A₆-free if it contains no subset of the form
{x - a - b, x - b, x - a, x + a, x + b, x + a + b} with a, b > 0, a ≠ b, and r(n, A₆) is the
maximum number of integers that can be selected from {1, …, n} avoiding this pattern.
Conjecture 2.4 there reads: there is an ε > 0 such that n^(3/5+ε) < r(n, A₆) for large
enough n; it continues: Possibly the order of magnitude of this function is n^(1-o(1)).
The question above is that last sentence (the bound r(N) ≤ N is trivial).

Conventions:
- `main` states the affirmative answer, the order n^(1-o(1)) the authors suggest as possible.
- {1, …, N} is `Finset.Icc 1 (N : ℤ)`; c, u, v range over ℤ; the six integers being pairwise
  distinct is `List.Nodup` of the list `sixPoints c u v`, and containing them is membership
  of each of them in the subset.
- This is the paper's A₆ pattern: c = x, u = a, v = b gives it; conversely, if the six
  integers are distinct then |u|, |v|, |u + v| are distinct and positive, the largest is the
  sum of the other two, and those two serve as a, b. In a set of integers x, a, b are
  automatically integers.
- `r N` is the `sSup` of the sizes of admissible subsets; this set of naturals contains 0
  (the empty set) and is bounded by N, so `sSup` is its maximum, as in the source.
- ε ranges over positive reals and N₀, N over ℕ; N^(1-ε) is `Real.rpow` with base `(N : ℝ)`;
  r(N) ≥ N^(1-ε) is non-strict, as in the source. The range N ≥ N₀ may contain N = 0
  (where `r 0 = 0`), but N₀ is chosen existentially, so this changes nothing (take N₀ ≥ 1).

Not stated here: Conjecture 2.4 itself (a fixed power n^(3/5+ε)), which the proposer reports
settled by a construction with r(N) ≥ N^(3/4) exp(-2 √(log N)) / (4 · 8^6) for N ≥ 24^8.

Credit: @cenyejinxi
-/

namespace OMA.S_furedi_ruszinko_near_linear_six_point_avoidance

/-- The six integers `c + u, c - u, c + v, c - v, c + (u + v), c - (u + v)`, as a list. -/
def sixPoints (c u v : ℤ) : List ℤ :=
  [c + u, c - u, c + v, c - v, c + (u + v), c - (u + v)]

/-- `A` contains six pairwise distinct integers of the form
`c + u, c - u, c + v, c - v, c + (u + v), c - (u + v)` for some integers `c, u, v`. -/
def ContainsSixPoints (A : Finset ℤ) : Prop :=
  ∃ c u v : ℤ, (sixPoints c u v).Nodup ∧ ∀ x ∈ sixPoints c u v, x ∈ A

/-- `r N`: the largest size of a subset of `{1, …, N}` containing no six pairwise distinct
integers of that form. -/
noncomputable def r (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) ∧ ¬ ContainsSixPoints A ∧ A.card = k}

theorem main : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) ^ (1 - ε) ≤ (r N : ℝ) := by
  sorry

end OMA.S_furedi_ruszinko_near_linear_six_point_avoidance

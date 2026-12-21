import OMAStatements.S_oeis_a144140

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a144140.R1: the no-prime interval list split into exhaustiveness and the fifteen witnesses

A144140 lists the positive integers `n` for which no prime lies strictly between `n^(3/2)` and
`(n+1)^(3/2)`, with data `10, 20, 24, 27, 32, 65, 121, 139, 141, 187, 306, 321, 348, 1006, 1051`;
the entry conjectures that the list is finite and complete. The target is the equality of the set of
such `n` with the finite set of those fifteen numbers.

The equality of sets is two independent claims:

* `H1` (no others): every positive `n` with no prime in that interval is one of the fifteen. This
  quantifies over all `n` and is the exhaustive half. The interval has length about
  `(3/2) * sqrt(n)`, which grows without bound, so this is where any argument about gaps between
  primes has to live.
* `H2` (the fifteen witnesses): for each of the fifteen numbers there is no prime `p` with
  `n^(3/2) < p < (n+1)^(3/2)`. This is a finite computation in real powers; it also pins down the
  strict reading of "between" (for a square `n` such as 121 the left endpoint is the integer 1331).

`main` is `Set.Subset.antisymm`, since the target is an equality of sets.
-/

namespace OMA.R_oeis_a144140_R1

open OMA.S_oeis_a144140

/-- No number outside the list has an empty interval: the exhaustive half. -/
def H1 : Prop :=
  {n : ℕ | 0 < n ∧ ¬ ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ (3 / 2 : ℝ) < p ∧ (p : ℝ) < ((n : ℝ) + 1) ^ (3 / 2 : ℝ)} ⊆ ({10, 20, 24, 27, 32, 65, 121, 139, 141, 187, 306, 321, 348, 1006, 1051} : Set ℕ)

/-- Each of the fifteen listed numbers really has no prime in its interval: the finite check. -/
def H2 : Prop :=
  ({10, 20, 24, 27, 32, 65, 121, 139, 141, 187, 306, 321, 348, 1006, 1051} : Set ℕ) ⊆ {n : ℕ | 0 < n ∧ ¬ ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ (3 / 2 : ℝ) < p ∧ (p : ℝ) < ((n : ℝ) + 1) ^ (3 / 2 : ℝ)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144140.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a144140_R1

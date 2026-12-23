import OMAStatements.S_oeis_a374140
import Mathlib

/-!
Reduction for OEIS A374140 (Spezia's conjecture, Jul 2024): among the symmetric
Toeplitz matrices with `1` on the diagonal whose off-diagonal entries are exactly
the integers `1, ..., n-1`, the one with `t = id` (entries `|i - j|`) has minimal
permanent.

The full target splits into two independent pieces:

* `H1` is the bounded range `n <= 5`, where there are only `(n-1)^(n-1)` possible
  off-diagonal tuples and `(n-1)!` orderings of them, so it is checkable by
  exhaustive finite computation;
* `H2` is the general range `5 < n`, where the open combinatorial difficulty lives.

Neither piece is proved here; `main` only shows that they imply the exact target.
-/

open OMA.S_oeis_a374140

namespace OMA.R_oeis_a374140_R1

/-- The conjecture on the bounded range `n <= 5`: finitely many off-diagonal
tuples `(t 1, ..., t (n-1))` and finitely many permutations of them, so this is
verifiable by exhaustive computation. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 5 → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) → a n ≤ (toep n t).permanent

/-- The conjecture on the general range `5 < n` (the open part): comparing the
permanents for all bijective relabellings `t` of the off-diagonals. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) → a n ≤ (toep n t).permanent

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374140.main := by
  intro h1 h2 n t ht
  by_cases h : n ≤ 5
  · exact h1 n h t ht
  · exact h2 n (by omega) t ht

end OMA.R_oeis_a374140_R1

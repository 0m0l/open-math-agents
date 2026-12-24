import Mathlib

/-!
# The most frequent value of the divisor function up to x tends to infinity

Source: https://mathoverflow.net/questions/342473
Credit: @pankajarm

The question (MathOverflow 342473, What is known about the mode of the number of divisors ≤ x?)
lets d(y) be the number of divisors of y and M(x), for a positive integer x, the most frequent
value among d(1), d(2), ..., d(x). It asks whether an asymptotic for M(x) is known and, failing
that, whether M(x) can at least be shown to diverge; the asker expects M(x) to increase without
bound.

Formalized here: the divergence of M(x). The request for an asymptotic does not name a formula
and so has no definite statement to formalize; it is left out.

Reading choices:
* d(y) is the number of positive divisors of y, `y.divisors.card`.
* `tally x k` counts the y with 1 ≤ y ≤ x and d(y) = k.
* `IsMostFrequent x k` says that k occurs among d(1), ..., d(x) and that no value occurs strictly
  more often than k. Ties are possible and the question fixes no tie-break, so the conclusion is
  asserted for every most frequent value; this is at least as strong as the statement for any
  particular choice of M(x).
* Diverges is read as tends to infinity: for every bound N, once x is large enough, every most
  frequent value of d on 1, ..., x is at least N.
-/

namespace OMA.S_mo_342473

/-- The number of positive divisors of `y`. -/
def numDivisors (y : ℕ) : ℕ := y.divisors.card

/-- How many integers `y` with `1 ≤ y ≤ x` have exactly `k` positive divisors. -/
def tally (x k : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun y => numDivisors y = k).card

/-- `k` is a most frequent value of `numDivisors` on `1, ..., x`: it occurs, and no value occurs
strictly more often. -/
def IsMostFrequent (x k : ℕ) : Prop :=
  (∃ y ∈ Finset.Icc 1 x, numDivisors y = k) ∧ ∀ j : ℕ, ¬ tally x k < tally x j

/-- Every most frequent value of the divisor function on `1, ..., x` tends to infinity with `x`. -/
theorem main :
    ∀ N : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x → ∀ k : ℕ, IsMostFrequent x k → N ≤ k := by
  sorry

end OMA.S_mo_342473

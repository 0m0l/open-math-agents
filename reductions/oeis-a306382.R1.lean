import OMAStatements.S_oeis_a306382

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a306382.R1: the forty-nine exceptional numbers split into exhaustiveness and the finite check

A306382 lists the positive integers not representable as `Pen(x) + Pen(y) + 2*Pen(z)` with `x, y, z`
nonnegative, where `Pen(k) = k(3k-1)/2` is the `k`-th pentagonal number; the data begin
`9, 18, 21, 28, 31, 39, 43, 55, 69, 74, ...` and end at 3793. Sun's Conjecture 1 in the entry says
that the sequence has only the 49 listed terms, and the target is the equality of the set of positive
integers with no such representation and the finite set of those 49 numbers.

The two inclusions:

* `H1` (no others): every positive `n` that is not a sum `Pen(x) + Pen(y) + 2*Pen(z)` is one of the
  49. This quantifies over all `n` and is the exhaustive half; the entry's Conjecture 2 (that every
  `n > 6471` is representable with a `3*Pen(z)` term) is a different statement and is not assumed.
* `H2` (the 49 witnesses): none of the 49 listed numbers has a representation. This is a finite
  verification of the pentagonal identity over `x, y, z`, and it is the half that the data directly
  support.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a306382_R1

open OMA.S_oeis_a306382

/-- No missing term: every non-representable positive integer is among the 49. -/
def H1 : Prop :=
  {n : ℕ | 0 < n ∧ ¬ ∃ x y z : ℕ, n = Pen x + Pen y + 2 * Pen z} ⊆ ({9, 18, 21, 28, 31, 39, 43, 55, 69, 74, 89, 90, 98, 109, 111, 113, 134, 135, 144, 193, 202, 214, 230, 243, 260, 265, 273, 275, 310, 510, 553, 698, 699, 749, 773, 780, 865, 878, 945, 965, 1219, 1398, 1413, 2153, 2168, 2335, 2828, 3178, 3793} : Set ℕ)

/-- Each of the 49 listed numbers is not representable: the finite check. -/
def H2 : Prop :=
  ({9, 18, 21, 28, 31, 39, 43, 55, 69, 74, 89, 90, 98, 109, 111, 113, 134, 135, 144, 193, 202, 214, 230, 243, 260, 265, 273, 275, 310, 510, 553, 698, 699, 749, 773, 780, 865, 878, 945, 965, 1219, 1398, 1413, 2153, 2168, 2335, 2828, 3178, 3793} : Set ℕ) ⊆ {n : ℕ | 0 < n ∧ ¬ ∃ x y z : ℕ, n = Pen x + Pen y + 2 * Pen z}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306382.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a306382_R1

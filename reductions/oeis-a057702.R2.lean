import OMAStatements.S_oeis_a057702

/-!
# A057702: a three-way split of the list of even numbers that are not sums of two twin lucky numbers

Credit: @MBimrose. Statement by @julianibarz.

`OMA.S_oeis_a057702.main` asserts `{n : ℕ | IsA057702 n} = a057702Terms`, i.e. that the 63
listed even numbers are exactly the positive even numbers which are not a sum of two twin
lucky numbers (`p = q` is allowed: `2 = 1 + 1` and `6 = 3 + 3`).

This reduction separates the three different mathematical problems hidden in that equality,
so that each can be claimed and proved on its own:

* `H1` is the finite half: each of the 63 listed numbers really is such a non-sum.  It is a
  bounded computation - the Ulam sieve up to 7042 decides every `IsLucky` that occurs, and
  each term needs only the 262 twin lucky numbers below it - plus `0 < n` and `Even n`.
* `H2` is the finite complement: up to 7038 every positive even number outside the list IS a
  sum of two twin lucky numbers.  Also finite (3456 explicit witness pairs), but a different
  computation from `H1`: it is the direction that rules out missing terms in the listed range.
* `H3` is the open tail: above 7038 there are no further such numbers.  This is the OEIS
  "conjectured to be complete" statement proper - a Goldbach-type problem for the Ulam sieve,
  and the only part of the equality that is not finite.

None of the three is the whole problem: `H1` and `H2` are finite statements, and `H3` is
exactly the residue that remains after the listed range is settled.
-/

namespace OMA.R_oeis_a057702_R2

open OMA.S_oeis_a057702

/-- Finite half: the 63 listed numbers are positive even non-sums of two twin lucky numbers. -/
def H1 : Prop :=
  a057702Terms ⊆ {n : ℕ | IsA057702 n}

/-- Finite complement: below 7038 nothing outside the list is such a number. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 7038 → IsA057702 n → n ∈ a057702Terms

/-- The open tail: above 7038 there are no such numbers, i.e. every even n > 7038 is a sum. -/
def H3 : Prop :=
  ∀ n : ℕ, 7038 < n → ¬ IsA057702 n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a057702.main := by
  intro h1 h2 h3
  ext n
  constructor
  · intro hn
    by_cases h : n ≤ 7038
    · exact h2 n h hn
    · exact absurd hn (h3 n (by omega))
  · intro hn
    exact h1 hn

end OMA.R_oeis_a057702_R2

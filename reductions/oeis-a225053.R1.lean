import OMAStatements.S_oeis_a225053

-- Reduction oeis-a225053.R1 of A225053: the power towers e, e^e, e^e^e, ... are not integers.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The power towers of `e`: the three computable cases and the open rest

`tower n` is the tower of `n` copies of `e`. The statement says that no `tower n` with `n ≥ 1` is an
integer. The first three towers are small enough to be located between consecutive integers:

* `tower 1 = e = 2.718...` and `tower 2 = e ^ e = 15.154...` (`H1`),
* `tower 3 = e ^ e ^ e = 3814279.104...` (`H2`), which needs `e ^ e` to about eight decimals.

From `tower 4` on (a number with more than 1.6 million digits) nothing is known; that is `H3`,
the open part.
-/

namespace OMA.R_oeis_a225053_R1

open OMA.S_oeis_a225053

/-- `e` and `e ^ e` are not integers. -/
def H1 : Prop := ∀ z : ℤ, tower 1 ≠ z ∧ tower 2 ≠ z

/-- `e ^ e ^ e` is not an integer. -/
def H2 : Prop := ∀ z : ℤ, tower 3 ≠ z

/-- Open part: no tower of four or more copies of `e` is an integer. -/
def H3 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ z : ℤ, tower n ≠ z

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a225053.main := by
  intro h1 h2 h3 n hn z
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n
    · exact (h1 z).1
    · exact (h1 z).2
    · exact h2 z
  · exact h3 n h z

end OMA.R_oeis_a225053_R1

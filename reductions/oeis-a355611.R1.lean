import OMAStatements.S_oeis_a355611

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a355611.R1: the binary-difference word-avoiding sequence split into its bijection parts

A355611 starts at 0 and takes the least unused positive `m` such that the binary string of
`|a(n-1) - m|` is not a block of the concatenation of the binary strings of the earlier terms.
The conjecture is that the terms from index 1 on are a permutation of the positive integers.

* `H1` (codomain): every term from index 1 on is a positive integer.
* `H2` (distinctness): no value repeats.
* `H3` (range): every positive integer appears. The entry's computational remark about the
  fixed points 1199 and 14767 is a separate observation and is not part of the statement.

This is the same shape as A360521 (batch 5) but a different avoidance rule: here the difference
itself must be absent, not the sum or its reverse.
-/

namespace OMA.R_oeis_a355611_R1

open OMA.S_oeis_a355611

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a355611.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a355611_R1

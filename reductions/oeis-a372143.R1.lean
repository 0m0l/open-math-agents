import OMAStatements.S_oeis_a372143

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a372143.R1: the bit-sharing binary tree sequence split into range and injectivity

A372143 is the lexicographically earliest sequence of distinct nonnegative integers such that a
parent and its two children share a 1 bit: `a(n) &&& a(2n) &&& a(2n+1) ≠ 0`. Sigrist's comment
conjectures a permutation of the nonnegative integers.

* `H1` (range): every natural number occurs in the sequence.
* `H2` (distinctness): no value occurs twice.

The two parts are genuinely different: `H2` is immediate from the greedy "not among the earlier
terms" condition, while `H1` needs an argument that the bit condition never strands a value.
`main` repacks the conjunction in the order the statement uses.
-/

namespace OMA.R_oeis_a372143_R1

open OMA.S_oeis_a372143

/-- Every natural number occurs. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ n, a n = m

/-- No value occurs twice. -/
def H2 : Prop :=
  Function.Injective a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372143.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a372143_R1

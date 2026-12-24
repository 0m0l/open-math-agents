import Mathlib

/-!
# A291620: branch terms of the inverse prime tree of records of Rowland-like recurrences

Source: https://oeis.org/A291620 (leaves and classes: https://oeis.org/A291528)

OEIS wording (A291620, comment):
  If the conjecture of an inverse tree of primes with the leaves in A291528 using the same
  index n holds, except a(1)=0 all terms a(n) == 0 indicates that the branch point is not yet
  found.
OEIS wording (A291528, comment), the tree conjecture referred to:
  Thus it seems that all terms are leaves of a kind of an inverse prime-tree with branches in
  A291620 and the root at infinity.

Reading. The first quoted sentence is conditional: assuming the tree, a zero a(n) with n > 1
only means that the search stopped too early. So what is conjectured is that every class after
the first really has a branch point: some record of the class, later than its leaf, already
belongs to an earlier class. This takes the word tree to mean connected. This reading is an
interpretation of a hedged remark, and the source proves nothing about it.

Classes follow the Mathematica program of both entries, with its cutoffs (i < 350 and 10^5
terms) removed. For i = 2, 3, ... take the sequence with first term 2 i and
s(n) = s(n-1) + gcd(n, s(n-1)), and the records of its first differences. The leaf of i is the
least record that is at least i and belongs to no earlier class. If there is one, the class of i
consists of all records from the leaf on. The class indices i with a leaf, in increasing order,
are the indices n of A291528 and A291620, and i = 2 gives n = 1.

Credit: @drdedge
-/

namespace OMA.S_oeis_a291620

/-- The Rowland-like sequence with first term `e`, indexed from 1 (the value at 0 is unused). -/
def rowland (e : ℕ) : ℕ → ℕ
  | 0 => e
  | 1 => e
  | n + 2 => rowland e (n + 1) + Nat.gcd (n + 2) (rowland e (n + 1))

/-- The first difference `s(n+1) - s(n)`. -/
def diff (e n : ℕ) : ℕ := rowland e (n + 1) - rowland e n

/-- The values that are strict new maxima of the first differences. -/
def records (e : ℕ) : Set ℕ :=
  {v | ∃ n, 1 ≤ n ∧ diff e n = v ∧ ∀ m, 1 ≤ m → m < n → diff e m < v}

/-- The primes already used by the classes of the start values `2 j` with `2 ≤ j < i`.
A record `v` of `2 j` is added when some record `p ≤ v` of `2 j` is at least `j` and unused. -/
def used : ℕ → Set ℕ
  | 0 => ∅
  | j + 1 => used j ∪
      {v | 2 ≤ j ∧ v ∈ records (2 * j) ∧
        ∃ p ∈ records (2 * j), j ≤ p ∧ p ∉ used j ∧ p ≤ v}

/-- `p` is the leaf (first term) of the class of the start value `2 i`. -/
def IsLeaf (i p : ℕ) : Prop :=
  IsLeast {v | v ∈ records (2 * i) ∧ i ≤ v ∧ v ∉ used i} p

/-- Every class other than the first one (`i = 2`) has a branch point. -/
theorem main : ∀ i p : ℕ, 2 < i → IsLeaf i p →
    ∃ b ∈ records (2 * i), p < b ∧ b ∈ used i := by
  sorry

end OMA.S_oeis_a291620

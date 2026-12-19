import Mathlib

/-!
# No term of A227761 exceeds two
Source: https://oeis.org/A227761

The final question asks whether any minimum-code partition has a gap
larger than two. Every gap is at most two. This settles the bound question.
The separate conjecture locating the terms equal to two is outside the
scope of this theorem.

A nonempty partition is represented by its largest part and the remaining
parts' nondecreasing deficits from it. The initial deficit zero accounts
for the largest part, and each deficit is smaller than the largest part.
A binary code has width equal to the largest part plus the number of
remaining parts. From the most significant end, its run lengths are the
successive deficit increments plus one, followed by the smallest part.
At a fixed width, binary numeric order compares shorter runs of ones and
longer runs of zeros first. Thus lexicographic order on the signed run
lengths, with alternating signs starting positive, gives the exact
tie-break. The empty partition at index zero has gap zero by convention.
-/

namespace OMA.S_oeis_a227761

def PartitionCode (n M : ℕ) (deficits : List ℕ) : Prop :=
  0 < M ∧ deficits.Pairwise (· ≤ ·) ∧ (∀ d ∈ deficits, d < M) ∧
    n + deficits.sum = M * (deficits.length + 1)

def signedRuns (M : ℕ) : ℕ → ℕ → List ℕ → List ℤ
  | j, previous, [] => [(-1)^j * ((M - previous : ℕ) : ℤ)]
  | j, previous, d :: ds =>
    ((-1)^j * ((d - previous + 1 : ℕ) : ℤ)) :: signedRuns M (j+1) d ds

def codeBefore (M : ℕ) (ds : List ℕ) (N : ℕ) (es : List ℕ) : Prop :=
  M + ds.length < N + es.length ∨
    (M + ds.length = N + es.length ∧
      List.Lex (· < ·) (signedRuns M 0 0 ds) (signedRuns N 0 0 es))

theorem main : ∀ n M ds, PartitionCode n M ds →
    (∀ N es, PartitionCode n N es → ¬ codeBefore N es M ds) →
    List.IsChain (fun a b : ℕ => b ≤ a + 2) (0 :: ds) := by
  sorry

end OMA.S_oeis_a227761

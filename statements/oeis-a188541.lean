import Mathlib

/-!
# A188541: compositions with first part 2f and other parts at most f

Source: https://oeis.org/A188541 (OEIS A188541, a(n) = 2 * A079500(n) - A079500(n+1); comment of
Joerg Arndt, Jan 04 2024)

> a(n) = 2 * A079500(n) - A079500(n+1).
> Arises in studying a conjecture related to lunar divisors in base 2.
> a(n) is the number of compositions of n where the first part is even, say, 2*f and the other parts
> are <= f. - Joerg Arndt, Jan 04 2024

What is stated: Arndt's combinatorial interpretation of the sequence, recorded in the entry without
proof: for every n ≥ 0, the integer 2 * A079500(n) - A079500(n+1) equals the number of compositions
of n whose first part is even, say 2f, and whose other parts are all at most f. (In particular the
difference is never negative.)

Conventions:
* A079500(n) is, as in its OEIS name, the number of compositions of the integer n in which the first
  part is >= the other parts (offset 0, A079500(0) = 1).
* A composition of n is Mathlib's `Composition n`: a list `blocks` of positive integers with sum n.
  Its first part is `c.blocks.headI` and its other parts are the members of `c.blocks.tail`.
* a(n) = 2 * A079500(n) - A079500(n+1) is computed in ℤ, so no truncated subtraction is involved.
* "First part even, say 2f, other parts <= f" is written as: the first part is even and twice every
  other part is at most the first part.
* n = 0 (offset of A188541): the only composition of 0 is the empty one; `headI` reads its first part
  as 0 = 2 * 0 and it has no other parts, so it is counted. This matches a(0) = 1 and the f = 0 term
  of Arndt's g.f. Sum_{n>=0} x^(2n)/(1 - Sum_{k=1..n} x^k). For n ≥ 1 every composition has a
  genuine first part.
-/

namespace OMA.S_oeis_a188541

/-- OEIS A079500: the number of compositions of `n` in which the first part is at least every other
part. -/
def a079500 (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Composition n => ∀ x ∈ c.blocks.tail, x ≤ c.blocks.headI)).card

/-- OEIS A188541: `a(n) = 2 * A079500(n) - A079500(n+1)`, computed in `ℤ`. -/
def a188541 (n : ℕ) : ℤ := 2 * (a079500 n : ℤ) - a079500 (n + 1)

/-- The number of compositions of `n` whose first part is even, say `2f`, and whose other parts are
all at most `f`. -/
def evenHeadCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Composition n =>
    Even c.blocks.headI ∧ ∀ x ∈ c.blocks.tail, 2 * x ≤ c.blocks.headI)).card

/-- Arndt's interpretation of A188541. -/
theorem main : ∀ n : ℕ, a188541 n = evenHeadCount n := by
  sorry

end OMA.S_oeis_a188541

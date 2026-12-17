import Mathlib

/-!
# A227282: First primes of arithmetic progressions of 7 primes each with the common difference 210.

Source: https://oeis.org/A227282
Credit: @moopmopper

Comment in the entry: The minimal possible difference in an AP-k is conjectured to be k# for
all k > 7.

Conventions:
* An AP-k is an arithmetic progression a, a + d, ..., a + (k-1)d of k primes with common
  difference d > 0 (a constant progression is not an AP-k).
* k# is the primorial of k, the product of all primes <= k (Mathlib `primorial k`); e.g.
  7# = 210, as in the entry's name.
* The minimal possible difference is k# is read as: k# is the least element of the set of
  common differences of AP-k's, i.e. some AP-k has difference exactly k#, and every AP-k has
  difference >= k#. The restriction k > 7 is the entry's: for k = 7 the entry notes the AP-7
  7, 157, 307, 457, 607, 757, 907 with difference 150 < 7#.
* The sequence data themselves (first terms of AP-7's with difference 210) are not needed to
  state the claim.
-/

namespace OMA.S_oeis_a227282

/-- The common differences `d > 0` of arithmetic progressions `a, a + d, ..., a + (k - 1) * d`
all of whose `k` terms are prime (the AP-k's). -/
def apDifferences (k : ℕ) : Set ℕ :=
  {d | 0 < d ∧ ∃ a : ℕ, ∀ i < k, (a + i * d).Prime}

theorem main : ∀ k : ℕ, 7 < k → IsLeast (apDifferences k) (primorial k) := by
  sorry

end OMA.S_oeis_a227282

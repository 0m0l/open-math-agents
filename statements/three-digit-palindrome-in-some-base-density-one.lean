import Mathlib

/-!
# Almost every positive integer is a three-digit palindrome in some base

Source: https://mathoverflow.net/questions/519586 (the question)

For a positive integer k, let A_k be the set of positive integers n such that n is a k-digit
palindrome in base b for some b ≥ 2 (the intrinsic k-palindromes of Di Scala and Sombra, 2004).
Then A_1 is the set of all positive integers and A_2 = {n : n > 2} (since n = (11)_(n-1));
counting k-digit palindromes in each fixed base shows that the union of the A_k over k ≥ 4 meets
[1, x] in o(x) integers as x → ∞, but this approach fails for k = 3.

Question: does A_3 have natural density 1?

The numbers in A_3 are those of the form n = r(m^2 + 1) + s m with m > 1, 0 < r < m and
0 ≤ s < m (base-m digits r, s, r); they form OEIS A060873, where a comment claims that almost all
positive integers belong to A_3. The question reports |A_3 ∩ [1, 10^k]| / 10^k ≈ 0.7763, 0.8406,
0.8861, 0.9183, 0.9415 for k = 4, ..., 8.

Conventions:
- The question is a yes/no question; main states the affirmative answer, that A_3 has natural
  density 1 (the claim of the OEIS comment). A disproof of main answers the question negatively.
- Integers are natural numbers (ℕ contains 0); A k is a set of positive naturals, with 0 excluded
  explicitly, as in the source (for k ≥ 1 it would be excluded anyway, since Nat.digits b 0 is the
  empty list). A k is defined for every natural k, while the source takes k positive; main uses
  only A 3.
- n is a k-digit palindrome in base b when its base-b digit list Nat.digits b n (least significant
  digit first, no leading zeros, so the leading digit is nonzero) has length k and is a palindrome
  (List.Palindrome, equivalently the list equals its reverse). The base must satisfy b ≥ 2, as in
  the source; this matters, since Nat.digits 1 3 = [1, 1, 1].
- For k = 3 and b ≥ 2 this is exactly n = a(b^2 + 1) + c b with 1 ≤ a ≤ b - 1 and
  0 ≤ c ≤ b - 1, the form the source gives (m = b, r = a, s = c).
- Natural density 1 means |A_3 ∩ [1, N]| / N → 1 as N → ∞. The count is Set.ncard of the finite
  set A 3 ∩ Set.Icc 1 N, the quotient is taken in ℝ, and N runs through the naturals
  (Filter.atTop). This is equivalent to letting a real x → ∞, since the count up to x equals the
  count up to ⌊x⌋ and ⌊x⌋ / x → 1. At N = 0 the quotient is 0 / 0 = 0, which does not affect the
  limit.

Not stated here: the background facts quoted in the question (A_1, A_2, density zero of the union
of the A_k for k ≥ 4) and its lower bound |A_3 ∩ [1, x]| ≫ x / log x.

Credit: @cenyejinxi
-/

namespace OMA.S_three_digit_palindrome_in_some_base_density_one

/-- `A k`: the positive integers that are `k`-digit palindromes in base `b` for some `b ≥ 2`,
that is, whose base-`b` digit list `Nat.digits b n` (least significant digit first, leading digit
nonzero) has length `k` and reads the same in both directions. -/
def A (k : ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∃ b : ℕ, 2 ≤ b ∧ (Nat.digits b n).length = k ∧ (Nat.digits b n).Palindrome}

/-- `A 3` has natural density `1`: `|A 3 ∩ [1, N]| / N → 1` as `N → ∞`. -/
theorem main :
    Filter.Tendsto (fun N : ℕ => ((A 3 ∩ Set.Icc 1 N).ncard : ℝ) / N) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_three_digit_palindrome_in_some_base_density_one

import Mathlib

/-!
# A slowly growing sequence that should avoid all powers of two

Source: https://wiki.bbchallenge.org/wiki/1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB
Credit: @isturiz

Problem (as stated on the problem page). For a positive integer `x` let `2^p` be the largest
power of two dividing `x` and `m = x / 2^p`. Define `g(x) = x + p + (m + 3) / 2` and iterate
from `3`:

  3, 6, 10, 15, 24, 30, 40, 47, 72, 81, 123, ...

Does the sequence ever contain a power of two? The expected answer is "never"; a proof of the
negation of `main` (some term is a power of two) answers the question as well.

Conventions.
* `p = padicValNat 2 x` is the exponent of the largest power of two dividing `x`, and
  `m = x / 2 ^ p` is the odd part of `x`. For `x > 0`, `m` is odd, so `(m + 3) / 2` is an exact
  division in `ℕ`.
* The sequence is `g^[k] 3` for `k = 0, 1, 2, ...` (its first term is `3`). All its terms are
  positive, so the value of `g 0` plays no role.
-/

namespace OMA.S_needle_sum_of_odd_part

/-- The exponent `p` of the largest power of two dividing `x`. -/
def twoAdic (x : ℕ) : ℕ := padicValNat 2 x

/-- The odd part `m = x / 2 ^ p` of `x`. -/
def oddPart (x : ℕ) : ℕ := x / 2 ^ twoAdic x

/-- The map `g(x) = x + p + (m + 3) / 2`. -/
def g (x : ℕ) : ℕ := x + twoAdic x + (oddPart x + 3) / 2

/-- The sequence `3, g(3), g(g(3)), ...` never contains a power of two. -/
theorem main : ∀ k j : ℕ, g^[k] 3 ≠ 2 ^ j := by
  sorry

end OMA.S_needle_sum_of_odd_part

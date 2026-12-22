import Mathlib

/-!
# A303433: Wondrous representation [right to left] of positive integer n, n >= 2.

Source: https://oeis.org/A303433
Credit: @moopmopper

Comment in the entry: According to the Collatz conjecture, every positive integer is wondrous
(none is unwondrous). Thus, every positive integer n >= 2 is conjectured to have a wondrous
representation, which is then unique.

Conventions:
* Wondrous numbers (Hofstadter) are the positive integers whose Collatz trajectory eventually
  reaches 1, for the Collatz map n -> n/2 (n even), n -> 3n+1 (n odd).
* The wondrous representation [right to left] of n is the word in the digits 1 and 2 recording
  the Collatz trajectory of n down to 1 (2 = halving, 1 = the 3k+1 step); it is the reversal of
  the left-to-right representation of A303255. So n has a wondrous representation exactly when
  n is wondrous, and the conjecture is: for every n >= 2, some iterate of the Collatz map sends
  n to 1.
* The closing remark (the representation is then unique) concerns the canonical word, which is
  determined by the trajectory; it is not an extra conjecture and is not part of the statement.
-/

namespace OMA.S_oeis_a303433

/-- The Collatz map: `n ↦ n / 2` if `n` is even, `n ↦ 3 * n + 1` if `n` is odd. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, collatz^[k] n = 1 := by
  sorry

end OMA.S_oeis_a303433

import Mathlib

/-!
# Four-block escape for the shortcut Collatz map

Source: https://sci-layer.vercel.app/articles/collatz-parity-fractals-lean-15-block-minimum (sections 4 and 7)

I. Manoharan, From Collatz Parity Fractals to a Lean-Verified 15-Block Minimum (2026), leaves open
whether a positive start can stay in the four-block family W forever (section 7). The question as
proposed on Left to Solve (https://lefttosolve.com/p/collatz-four-block-escape):

For a positive integer n, define the shortcut Collatz map by T(n) = n/2 when n is even and
T(n) = (3n+1)/2 when n is odd. Set T^0(n) = n and T^(k+1)(n) = T(T^k(n)). Is it true that for
every positive integer n there is a nonnegative integer j such that T^(5j)(n) mod 32 is not in
{7, 9, 15, 27}? Equivalently, using 1 for odd and 0 for even, must some aligned block of five
parities, beginning at time 5j, lie outside W = {11110, 11101, 11011, 10111}?

The source's table: the blocks 11110, 11101, 11011, 10111 start exactly on the classes 15, 7, 27, 9
mod 32, and on each 32 T^5(x) = 81x + C with C = 65, 73, 85, 103, so a start that stays in W
forever has an unbounded orbit. The source proves in Lean that the least start whose first fifteen
aligned blocks all lie in W is 53,348,784,896,091, and leaves the all-depth question open.

Conventions:
- The yes/no question is stated as the proposition it asks about, the positive answer: every
  positive start escapes. The source conjectures neither answer; the Collatz conjecture would give
  the positive one (an orbit reaching the cycle 1, 2 has residues 1, 2 mod 32).
- Positive integers are n : ℕ with 0 < n. T is defined on all of ℕ (T 0 = 0); from a positive
  start every iterate is positive, so that value is never used.
- n / 2 and (3n+1) / 2 are division in ℕ, exact in both cases (n even, resp. 3n+1 even).
- T^k is the Mathlib iterate T^[k] (Nat.iterate): T^[0] n = n and T^[k+1] n = T (T^[k] n)
  (Function.iterate_succ_apply'), the source's recursion.
- The nonnegative integer j is j : ℕ; j = 0 is allowed (time 0, the start itself).
- x mod 32 is x % 32 in 0..31; the residue set is the Finset {7, 9, 15, 27}.
- Only the mod 32 form is stated. The parity block form says the same: the parities of
  x, T x, ..., T^4 x depend only on x mod 32, and the classes whose five-parity word lies in W are
  exactly 7, 9, 15, 27.

Credit: @cenyejinxi
-/

namespace OMA.S_collatz_four_block_escape

/-- The shortcut Collatz map: n / 2 for even n, (3n + 1) / 2 for odd n. -/
def T (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- Every positive start has an aligned time 5j whose iterate is not 7, 9, 15 or 27 mod 32,
that is, no positive start keeps all its aligned five-step parity blocks in W forever. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ j : ℕ, (T^[5 * j] n) % 32 ∉ ({7, 9, 15, 27} : Finset ℕ) := by
  sorry

end OMA.S_collatz_four_block_escape

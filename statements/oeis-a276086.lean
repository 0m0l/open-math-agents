import Mathlib

/-!
# A276086: primorial base exp-function, and iterating the arithmetic derivative

Source: https://oeis.org/A276086
Credit: @trnorga

`primorialExp n` is A276086: write `n` in primorial base and read the digit in position `i` (the
coefficient of the `i`-th primorial) as the exponent of the `i`-th prime.  In primorial base that
digit is `(n / p_i#) mod p_i`, where `p_i#` is the product of the primes before `p_i`, and that is
how the definition below is written; the PARI and Sage programs in the entry run the same loop,
dividing one prime out of `n` at a time.  `Nat.nth Nat.Prime i` is Mathlib's `i`-th prime counted
from `0`, i.e. `2, 3, 5, 7, 11, ...`.

`arithDeriv n` is A003415, the arithmetic derivative, in its integral form
`sum over the primes p dividing n of (n / p) * e_p`, where `e_p` is the exponent of `p` in `n`
(equivalently `n * sum over p dividing n of e_p / p`).

The entry (comment of Antti Karttunen, Feb 18 2022, pointing at the comments in A351088) asks
whether any `n` other than `6` has the property that iterating the arithmetic derivative starting
from `n` eventually reaches `A276086(n)`.  The case `n = 6` works: `A003415(6) = 5 = A276086(6)`.
Only `n = 6` is known, and the statement below is the conjecture that it is the only one: for every
`n >= 1` different from `6`, no positive iterate of the arithmetic derivative starting at `n`
equals `primorialExp n`.

Remark, not part of the statement: the companion question from the same comment, whether the two
operations together can transform every positive integer into zero (the original conjecture of
A327969), is left aside here; A327969 itself now records the opposite guess.
-/

namespace OMA.S_oeis_a276086

/-- The product of the first `k` primes (`1` for `k = 0`), i.e. the primorial belonging to the
`k`-th prime. -/
noncomputable def primorials : ℕ → ℕ
  | 0 => 1
  | k + 1 => primorials k * Nat.nth Nat.Prime k

/-- A003415, the arithmetic derivative: `n * sum over primes p | n of e_p / p`, written as the
integer `sum over primes p | n of (n / p) * e_p`.  Values for `n = 0, 1, 2, ...`:
`0, 0, 1, 1, 4, 1, 5, 1, 12, 6, 7, 1, 16, ...` -/
def arithDeriv (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, (n / p) * n.factorization p

/-- A276086, the primorial base exp-function: the primorial-base digit of `n` in position `i` is
the exponent of the `i`-th prime in `a(n)`. -/
noncomputable def primorialExp (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (n + 1), (Nat.nth Nat.Prime i) ^ ((n / primorials i) % Nat.nth Nat.Prime i)

/-- Only `n = 6` reaches its own A276086 value by iterating the arithmetic derivative. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 6 → ∀ k : ℕ, 1 ≤ k → (arithDeriv^[k]) n ≠ primorialExp n := by
  sorry

end OMA.S_oeis_a276086

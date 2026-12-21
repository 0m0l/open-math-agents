import Mathlib

/-!
# A331020: the maximal records of `A(n) = log n - n / pi(n)` and its last record

Source: https://oeis.org/A331020
Credit: @synrize

A331020 (Artur Jasinski, 2020) lists the positions `k` at which the function

  A(prime(k)) = log(prime(k)) - prime(k) / Pi(prime(k))

attains a new maximal record, where `Pi` is the prime counting function.  Its data line starts

  1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 18, 21, 27, 28, 29, 30, 46, 61, 91, 121, 180, 184,
  185, 186, 188, 189, 214, 216, 217, 257, 258, 775, 832, 1217, 1225, 1227, 1269, 1270, 1846,
  1847, 2682, 2683, 2684, 2685, 2686, 2688

and the entry states that this sequence is finite and complete, together with the bound

  A(n) <= -(24137/2688) + log(24137)   for all positive integers n,

where `A(prime(2688)) = A(24137) = -24137/2688 + log(24137) = 1.11196252139...`.  Since
`pi(24137) = 2688`, the bound says precisely that `24137` is a global maximum point of `A` and that
`k = 2688` is the last record, i.e. the sequence above ends there.

This is the claim formalised here: for every `n >= 2`,
`log n - n / pi(n) <= log 24137 - 24137 / 2688`.

Reading of the source (conventions made explicit):
* `pi(n)` is the number of primes `<= n`, which is Mathlib's `Nat.primeCounting n`; the entry writes
  `Pi(prime(k))` for the same count at a prime argument.
* `A(n)` is written `log n - n / pi(n)`; the entry defines `A` on the primes `prime(k)` and states
  the bound for all positive integers `n`.  At `n = 1` the quotient `n / pi(n)` is not defined
  because `pi(1) = 0`, so the statement is made for `n >= 2`.
* `-(24137/2688) + log(24137)` is a closed-form constant, not a printed decimal: it is the exact
  value `A(24137)`, and the printed decimal `1.11196252139...` is only its truncation.
* `pi(24137) = 2688`, i.e. `24137` is the `2688`-th prime; this is part of the data check below.

Data check: computing the record positions of `A(prime(k))` for all primes up to `30000` gives
exactly the 48-term data line of the entry,
`1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 18, 21, 27, 28, 29, 30, 46, 61, 91, 121, 180, 184, 185,
186, 188, 189, 214, 216, 217, 257, 258, 775, 832, 1217, 1225, 1227, 1269, 1270, 1846, 1847, 2682,
2683, 2684, 2685, 2686, 2688`, and the last record is `k = 2688`, `prime(2688) = 24137` with
`A(24137) = 1.11196252139041`, matching the value printed in the entry.  Also `pi(24137) = 2688`,
and the maximum of `A(n)` over all `n <= 10^7` is attained at `n = 24137`.
-/

namespace OMA.S_oeis_a331020

/-- The function `A(n) = log n - n / pi(n)` of A331020, where `pi n` is the number of primes
`<= n`. -/
noncomputable def A (n : ℕ) : ℝ :=
  Real.log (n : ℝ) - (n : ℝ) / (Nat.primeCounting n : ℝ)

/-- The claim recorded in A331020: `A(n)` is bounded above by its value at `24137`, i.e.
`A(n) <= log 24137 - 24137 / 2688` for all `n >= 2`.  Equivalently, `k = 2688` is the last
maximal record of `A(prime(k))`, so the sequence A331020 is finite and ends at `2688`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → A n ≤ Real.log 24137 - 24137 / 2688 := by
  sorry

end OMA.S_oeis_a331020

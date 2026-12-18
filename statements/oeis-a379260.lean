import Mathlib

/-!
# A379260: Index of first appearance of n in sequence A379049.

Source: https://oeis.org/A379260
Credit: @moopmopper

Conjecture in the entry: a(n) is defined for all integer n > 1.
(The same conjecture is stated in A379049: All positive integers greater than 1 appear in this
sequence at least once.)

Conventions:
* a(n) is the least index i >= 0 with A379049(i) = n, so a(n) is defined exactly when n occurs
  in A379049; the conjecture is: every integer m >= 2 equals A379049(i) for some i >= 0.
* A379049 (offset 0): write i in balanced ternary with digits 1, 0, T (T = -1), the j-th digit
  from the right (j = 1, 2, ...) belonging to prime(j). Then A379049(i) = P + N, where P is the
  product of prime(j) over the digits equal to 1 and N the product over the digits equal to T
  (empty products are 1). E.g. 14 = 1TTT gives 7 + 5*3*2 = 37, and 0 gives 1 + 1 = 2.
* Balanced ternary digits are produced by the recursion in `bt`: if i = 3q the lowest digit is 0
  and the rest is q; if i = 3q + 1 it is 1 and the rest is q; if i = 3q + 2 it is T and the rest
  is q + 1. `bt k i` multiplies in the primes starting from prime(k + 1) = `Nat.nth Nat.Prime k`.
-/

namespace OMA.S_oeis_a379260

/-- `bt k i = (P, N)`: with the balanced ternary digits of `i` taken from the right and the
`j`-th digit (`j = 0, 1, ...`) assigned to the prime `Nat.nth Nat.Prime (k + j)`, `P` is the
product of the primes at digits `1` and `N` the product of the primes at digits `T = -1`. -/
noncomputable def bt (k i : ℕ) : ℕ × ℕ :=
  if h0 : i = 0 then (1, 1)
  else if h1 : i % 3 = 0 then bt (k + 1) (i / 3)
  else if h2 : i % 3 = 1 then
    (Nat.nth Nat.Prime k * (bt (k + 1) (i / 3)).1, (bt (k + 1) (i / 3)).2)
  else
    ((bt (k + 1) (i / 3 + 1)).1, Nat.nth Nat.Prime k * (bt (k + 1) (i / 3 + 1)).2)
termination_by i
decreasing_by all_goals omega

/-- A379049 (offset 0): the product of the primes at the balanced ternary digits `1` of `i`
plus the product of the primes at the digits `T`. -/
noncomputable def A379049 (i : ℕ) : ℕ := (bt 0 i).1 + (bt 0 i).2

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ i : ℕ, A379049 i = m := by
  sorry

end OMA.S_oeis_a379260

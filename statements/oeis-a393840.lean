import Mathlib

/-!
# OEIS A393840: prime factors of a Fermat number with the least 2-adic valuation of `p - 1`

Source: https://oeis.org/A393840 (see also https://oeis.org/A228845, https://oeis.org/A046052)
Credit: @lightsmite

`a(n)` is the number of prime factors of the form `k·2^A228845(n) + 1` (with `k` odd) that divide
the Fermat number `F(n) = 2^(2^n) + 1`, where `A228845(n)` is the least `m` such that
`(2k+1)·2^m + 1` is a prime factor of `F(n)`. Arkadiusz Wesolowski (Apr 02 2026) conjectures:

* Conjecture 1: the sequence is not monotonic.
* Conjecture 2: if `A046052(n) = 2m` for some integer `m > 1`, then `a(n) + 1 < A046052(n)`,
  where `A046052(n)` is the number of prime factors of `F(n)`.

Formalization notes:
* A prime `p` has the form `k·2^m + 1` with `k` odd iff `m` is the 2-adic valuation of `p - 1`, so
  `A228845(n)` is the least `padicValNat 2 (p - 1)` over the prime factors `p` of `F(n)` (`F(n) > 1`
  has a prime factor, so the `sInf` is attained).
* `a(n)` counts distinct primes `p ∣ F(n)` (`Nat.primeFactors`); `A046052(n)` counts prime factors
  with multiplicity, as its entry says (`ArithmeticFunction.cardFactors`, i.e. `Ω`). The two
  conventions agree whenever `F(n)` is squarefree, which holds for every factored `F(n)`.
* "Not monotonic": since `a(0) = 1 < 2 = a(5)` the sequence is not nonincreasing, so the conjecture
  says it is not nondecreasing, `¬ Monotone a`.
* The definitions reproduce `a(0..11) = 1,1,1,1,1,2,2,2,2,2,2,4`, `A228845(0..11)` and
  `A046052(0..11)` (numeric check from the known complete factorizations of `F(0)`–`F(11)`).
-/

namespace OMA.S_oeis_a393840

/-- A228845(n): the least 2-adic valuation of `p - 1` over the prime factors `p` of `F(n)`. -/
noncomputable def A228845 (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ p ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (p - 1) = m}

/-- A393840(n): the number of prime factors `p` of `F(n)` with `p = k·2^A228845(n) + 1`, `k` odd. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Nat.fermatNumber n).primeFactors.filter (fun p => padicValNat 2 (p - 1) = A228845 n)).card

/-- A046052(n): the number of prime factors of `F(n)`, counted with multiplicity. -/
def A046052 (n : ℕ) : ℕ := ArithmeticFunction.cardFactors (Nat.fermatNumber n)

theorem main :
    ¬ Monotone a ∧
    (∀ n m : ℕ, 1 < m → A046052 n = 2 * m → a n + 1 < A046052 n) := by
  sorry

end OMA.S_oeis_a393840

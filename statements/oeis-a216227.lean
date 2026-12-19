import Mathlib

/-!
# A216227: Prime numbers that do not appear in the Euclid-Mullin sequence A000946.

Source: https://oeis.org/A216227
Credit: @moopmopper

Comment in the entry: The sequence is known to continue indefinitely, but it is not known
whether it is recursively enumerable. Cox and van der Poorten conjectured that it is and gave a
method of computing new terms using the known terms of A000946.

Conventions:
* A000946 (the second Euclid-Mullin sequence): a(1) = 2 and a(n+1) is the largest prime factor
  of 1 + a(1) * ... * a(n). Here `emProd n` is a(1) * ... * a(n) (with `emProd 0 = 1`) and
  `term n` = a(n+1) is the largest prime factor of `emProd n + 1`; for n = 0 this gives the
  largest prime factor of 2, i.e. a(1) = 2, so no separate initial case is needed.
* The largest prime factor of m is `m.primeFactors.sup id`; it is only applied to numbers >= 2.
* This sequence, as a set, is the set of primes p with p not equal to any term of A000946.
* Recursively enumerable is Mathlib's `REPred` (the set is the domain of a partial recursive
  function). The conjecture of Cox and van der Poorten quoted in the entry is that this set is
  recursively enumerable; that is what is stated.
-/

namespace OMA.S_oeis_a216227

/-- The largest prime factor of `m` (`0` if `m` has no prime factor). -/
def gpf (m : ℕ) : ℕ := m.primeFactors.sup id

/-- `emProd n` is the product of the first `n` terms of A000946 (`emProd 0 = 1`). -/
def emProd : ℕ → ℕ
  | 0 => 1
  | n + 1 => emProd n * gpf (emProd n + 1)

/-- `term n` is the `(n + 1)`-th term of A000946: the largest prime factor of
`1 + a(1) * ... * a(n)`. -/
def term (n : ℕ) : ℕ := gpf (emProd n + 1)

theorem main : REPred (fun p : ℕ => p.Prime ∧ ∀ n : ℕ, term n ≠ p) := by
  sorry

end OMA.S_oeis_a216227

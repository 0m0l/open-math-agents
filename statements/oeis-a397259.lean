import Mathlib

/-!
# A397259: late birds in Buss's sequence

Source: https://oeis.org/A397259
Credit: @trnorga

Buss's sequence `B` (OEIS A067836) starts `B 0 = 2`; writing `prod n` for the product
`B 0 * B 1 * ... * B (n - 1)` of the first `n` terms, the entry defines
`B n = nextprime (prod n + 1) - prod n` for `n >= 1`, where `nextprime x` is the least prime
greater than `x`.

A term `B m` is a late bird when `B m` is prime and every prime smaller than `B m` occurs among
`B 0, ..., B (m - 1)`, i.e. when `B m` shows up only after all smaller primes have appeared. The
entry conjectures that this is equivalent to listing the terms `B m` that are smaller than every
later term, that is `B k > B m` for all `k > m`. That equivalence is the claim formalised in
`main`, in pointwise form: the entry notes that the terms of `B` are easily seen to be distinct
(and verifies this up to `n = 3724`), so pointwise equivalence of the two predicates is the same as
equality of the two listed subsequences.

The recursion below was checked against the entry: it produces
`B 0, ..., B 11 = 2, 3, 5, 7, 13, 11, 17, 19, 23, 37, 73, 29`, in agreement with the examples
`B(5) = 13`, `B(6) = 11`, `B(10) = 37`, `B(11) = 73`, `B(12) = 29` given in A397259, and its late
birds start `2, 3, 5, 7, 11, 17, 19, 23, 29, 31, 41, 47, 59`, in agreement with the b-file of
A397259. The entry also records that the terms are distinct and prime up to `n = 3724`, but that
is not needed for the statement.
-/

namespace OMA.S_oeis_a397259

/-- `nextprime x`: the least prime greater than `x` (the set is nonempty, so `sInf` is that least
prime). -/
noncomputable def nextPrimeAbove (x : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ x < p}

/-- One step of the recursion of A067836: from the pair (product of the terms so far, last term),
the next product of the terms so far and the next term. -/
noncomputable def step (s : ℕ × ℕ) : ℕ × ℕ :=
  let q := s.1 * s.2
  (q, nextPrimeAbove (q + 1) - q)

/-- `st n = (prod n, B n)`, where `prod n = B 0 * ... * B (n - 1)`. -/
noncomputable def st : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | n + 1 => step (st n)

/-- Buss's sequence (OEIS A067836): `B n` is the last coordinate of `st n`. -/
noncomputable def B (n : ℕ) : ℕ := (st n).2

/-- OEIS A397259: `B m` is a late bird (it is prime and every smaller prime appeared before it)
if and only if `B m` is smaller than every later term of `B`. -/
theorem main : ∀ m : ℕ,
    ((B m).Prime ∧ ∀ p : ℕ, p < B m → p.Prime → ∃ k : ℕ, k < m ∧ B k = p) ↔
      (∀ k : ℕ, m < k → B m < B k) := by
  sorry

end OMA.S_oeis_a397259

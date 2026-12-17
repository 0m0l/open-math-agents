import Mathlib

/-!
# OEIS A321487: Non-semiprime terms of A121707

Source: https://oeis.org/A321487 (lefttosolve: https://lefttosolve.com/p/oeis-a321487)

OEIS A121707 consists of natural numbers `n` with `n^3 > 1` (equivalently `1 < n`) such that
`n^3` divides `∑_{k=1}^{n-1} k^n`. Most terms of A121707 are semiprimes, i.e., natural numbers
having exactly two prime factors counted with multiplicity (`n.primeFactorsList.length = 2`).
OEIS A321487 lists the exceptions: terms of A121707 that are not semiprimes.

`main` formalizes the existence of a term of A321487: an integer `n > 1` such that
`n^3 ∣ ∑ k ∈ Finset.Ico 1 n, k^n` and `n` is not a semiprime.
-/

namespace OMA.S_oeis_a321487

/-- A natural number `n` is a semiprime if it has exactly two prime factors counted with
multiplicity (`n.primeFactorsList.length = 2`). -/
def IsSemiprime (n : ℕ) : Prop :=
  n.primeFactorsList.length = 2

/-- There exists an integer `n > 1` in A121707 (`n^3 ∣ ∑ k ∈ Finset.Ico 1 n, k^n`) that is not a
semiprime. -/
theorem main :
    ∃ n : ℕ, 1 < n ∧ n ^ 3 ∣ ∑ k ∈ Finset.Ico 1 n, k ^ n ∧ ¬ IsSemiprime n := by
  sorry

end OMA.S_oeis_a321487

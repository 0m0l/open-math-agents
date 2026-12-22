import Mathlib

/-!
# A397258: Late birds in Buss’s sequence as suffix minima

Source: https://oeis.org/A397258

The entry says that if Buss’s sequence contains all and only primes, its late-bird
indices are precisely the indices whose terms are no greater than any later term.
Here a late bird is an index at which all smaller primes have already occurred.

Formalization notes
* `B` is the sequence A067836, with one-based indexing and first term 2. The next
  term is the least prime strictly greater than the product of earlier terms plus
  one, minus that product. This is the strict next-prime convention of A067836.
* `history j` stores the first `j + 1` terms, newest first. The list product is
  the product of the terms already present. `B 0` is outside the sequence’s offset.
* The premise that Buss’s sequence contains all and only primes is expressed by
  saying precisely which numbers occur at positive indices. Distinctness is a
  property of the recurrence, so it is not added as a hypothesis.
* The equivalence holds at each positive index. A disproof would exhibit failure
  of the equivalence under the stated premise.
-/

namespace OMA.S_oeis_a397258

/-- The next Buss term from the product of the preceding terms. -/
noncomputable def next (r : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ r + 1 < p} - r

/-- The first `j + 1` Buss terms, newest first. -/
noncomputable def history : ℕ → List ℕ
  | 0 => [2]
  | j + 1 => next (history j).prod :: history j

/-- Buss’s sequence, A067836, with offset 1. -/
noncomputable def B : ℕ → ℕ
  | 0 => 0
  | j + 1 => (history j).headD 0

theorem main :
    (∀ p : ℕ, p.Prime ↔ ∃ k : ℕ, 0 < k ∧ B k = p) →
    ∀ m : ℕ, 0 < m →
      ((∀ p : ℕ, p.Prime → p < B m → ∃ k : ℕ, 0 < k ∧ k < m ∧ B k = p) ↔
        ∀ k : ℕ, m < k → B m ≤ B k) := by
  sorry

end OMA.S_oeis_a397258

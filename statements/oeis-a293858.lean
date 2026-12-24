import Mathlib

/-!
# OEIS A293858: successive records of failed Goldbach trials

Source: https://oeis.org/A293858 (COMMENTS, EXAMPLE and PARI program).

For an even integer n with a Goldbach representation, search primes at
or below n/2 in decreasing order, until the complementary number is prime.
The number L of failed trials is the sequence's record statistic.

The COMMENTS have an indexing error: they include P(L-1) among the failed
trials and also say its complement is prime. The examples and PARI code
instead stop at the first successful prime, which is not counted in L.
We formalize that interpretation. The assumption is local Goldbach
existence for n, not a proof of the Goldbach conjecture.
We also verify the first four positive record positions.
-/

namespace OMA.S_oeis_a293858

def goodPrimes (n : ℕ) : Finset ℕ :=
  (Finset.range (n / 2 + 1)).filter (fun p => p.Prime ∧ (n - p).Prime)

def nearest (n : ℕ) : ℕ := (goodPrimes n).sup id

def failedPrimes (n : ℕ) : Finset ℕ :=
  (Finset.range (n / 2 + 1)).filter (fun p => p.Prime ∧ nearest n < p)

def failureCount (n : ℕ) : ℕ := (failedPrimes n).card

/-- Scan even integers from 4 through the given bound, retaining strict
positive records of the number of failed trials. -/
def recordPrefix (bound : ℕ) : List ℕ :=
  ((List.range ((bound - 2) / 2)).foldl
    (fun (state : ℕ × List ℕ) j =>
      let n := 2 * j + 4
      let L := failureCount n
      if state.1 < L then (L, n :: state.2) else state)
    (0, [])).2.reverse

theorem main :
    (∀ n : ℕ, Even n →
      (∃ q : ℕ, q ≤ n / 2 ∧ q.Prime ∧ (n - q).Prime) →
      ∃ (p : ℕ) (P : List ℕ),
        p = nearest n ∧ p ≤ n / 2 ∧ p.Prime ∧ (n - p).Prime ∧
        P.SortedGT ∧
        (∀ q : ℕ, q ∈ P ↔ q.Prime ∧ p < q ∧ q ≤ n / 2) ∧
        (∀ q ∈ P, ¬ (n - q).Prime) ∧
        (∀ q : ℕ, q ≤ n / 2 → q.Prime → (n - q).Prime →
          n - 2 * p ≤ n - 2 * q) ∧
        P.length = failureCount n ∧ (Nat.Prime (n / 2) → P = [])) ∧
    recordPrefix 148 = [16, 44, 92, 148] ∧
    failureCount 16 = 1 ∧ failureCount 44 = 2 := by
  sorry

end OMA.S_oeis_a293858

import Mathlib

/-!
# Minimum number of gaps in a prime-complete ruler (OEIS A096221)

Source: https://oeis.org/A096221
Credit: @hamzabenelfahim (Hamza Ben Elfahim)

For a positive integer n, let p_1 < p_2 < ... < p_n be the first n primes.
A prime-complete ruler for the first n primes is a finite sequence of
positive integer gaps such that each of p_1, ..., p_n appears exactly once
among the gaps, every remaining gap equals 1, and the prefix sums form a
complete ruler: every integer d with 1 <= d <= L, where L is the total
length, is a difference of two prefix sums. Let a(n) be the minimum
possible number of gaps. Determine a(n) for n >= 11.

Modelling choices:
* The i-th prime (0-indexed) is Nat.nth Nat.Prime i, so primeAt 0 = 2.
* A gap sequence is a List Nat; its length is the number of gaps m.
* Exactly once is List.count (primeAt i) g = 1 for every i < n, and every
  gap is either 1 or one of the first n primes, which also forces every
  gap to be positive.
* The prefix sums are g.scanl (fun a b => a + b) 0, namely
  0 = s_0 < s_1 < ... < s_m = L with L = g.sum.
* Completeness says every d with 1 <= d <= L satisfies s_j = s_i + d for
  some prefix sums s_i, s_j in that list.
* a(n) is the least length of such a gap list, defined as sInf of the
  set of attainable lengths. Determining a(n) itself is not expressible
  without a conjectured value, so the main statement asserts that a(n)
  is indeed that least attainable length for n >= 11.
-/

namespace OMA.S_minimal_prime_complete_rulers_gap_count

/-- The i-th prime, 0-indexed: primeAt 0 = 2, primeAt 1 = 3, and so on. -/
def primeAt (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

/-- A prime-complete ruler for the first n primes, as a list of gaps. -/
def IsPrimeCompleteRuler (n : ℕ) (g : List ℕ) : Prop :=
  (∀ i : ℕ, i < n → g.count (primeAt i) = 1) ∧
  (∀ x : ℕ, x ∈ g → x = 1 ∨ ∃ i : ℕ, i < n ∧ x = primeAt i) ∧
  (∀ d : ℕ, 1 ≤ d → d ≤ g.sum →
    ∃ s t : ℕ, s ∈ g.scanl (fun a b => a + b) 0 ∧
      t ∈ g.scanl (fun a b => a + b) 0 ∧ t = s + d)

/-- The set of attainable numbers of gaps for the first n primes. -/
def gapCounts (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ g : List ℕ, IsPrimeCompleteRuler n g ∧ g.length = m}

/-- a(n): the minimum possible number of gaps. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf (gapCounts n)

/-- Determine a(n) for n >= 11: a(n) is the least attainable number of
gaps in a prime-complete ruler for the first n primes. -/
theorem main :
    ∀ n : ℕ, 11 ≤ n → IsLeast (gapCounts n) (a n) := by
  sorry

end OMA.S_minimal_prime_complete_rulers_gap_count

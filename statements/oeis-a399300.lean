import Mathlib

/-!
# Conditional existence of the terms of A399300

Source: https://oeis.org/A399300
Definition of the least congruence-permitted prime: https://oeis.org/A398545

For every positive index, the OEIS claim under the Hardy–Littlewood prime k-tuple conjecture
is true. The least permitted prime is the minimum of the maxima of admissible sets of the
specified size of odd primes. A prime has the specified rank for an even integer if it is
at most half that integer, has prime complement, and the number of primes up to and
including it with prime complement equals the index. We prove that the even integers
realizing the least permitted prime have a least member.

We use the infinitude version of the prime k-tuple conjecture in the form of translates
of finite sets of offsets with a minus sign. Reflecting the sets turns this into the
usual plus sign convention. The finite search claim for indices 10, 11 and 12 is outside
scope. The related entry A398545 also states the conditional attainment claim.
-/

namespace OMA.S_oeis_a399300

def Admissible (offsets : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ residue < p, ∀ x ∈ offsets, x % p ≠ residue

def PrimeTuples : Prop :=
  ∀ offsets : Finset ℕ, Admissible offsets →
    ∀ bound : ℕ, ∃ N > bound, ∀ x ∈ offsets, (N - x).Prime

def Permitted (n Q : ℕ) : Prop :=
  ∃ primes : Finset ℕ, primes.card = n ∧ Q ∈ primes ∧
    (∀ q ∈ primes, q.Prime ∧ Odd q ∧ q ≤ Q) ∧ Admissible primes

def Attains (n Q N : ℕ) : Prop :=
  Even N ∧ 2 * Q ≤ N ∧ Q.Prime ∧ (N - Q).Prime ∧
    ((Finset.range (Q + 1)).filter (fun q => q.Prime ∧ (N - q).Prime)).card = n

theorem main : PrimeTuples → ∀ n : ℕ, 0 < n →
    ∃ Q, IsLeast {q | Permitted n q} Q ∧ ∃ N, IsLeast {M | Attains n Q M} N := by
  sorry

end OMA.S_oeis_a399300

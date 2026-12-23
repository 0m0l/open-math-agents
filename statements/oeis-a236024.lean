import Mathlib

/-!
# A236024: Record values in A236022.

Source: https://oeis.org/A236024
Credit: @trnorga

A236022 lists the composite numbers sorted by increasing values of
gamma(n) = log_2(n+1) - log_{tau(n)}(sigma(n)), where sigma(n) is the sum of the divisors of n
(A000203) and tau(n) is the number of divisors of n (A000005). In the words of the comment in
A236024, that sequence is the numbers from A236022 such that A236022(n) > A236022(k) for all
k < n, i.e. the record values of the term sequence A236022. They begin
4, 9, 10, 25, 49, 121, 169, 289, 361, 529, 841, 961, 1369, ...

Conjecture (A236024): union of 10 and the squares of the primes (A001248).

Reading of the source:
* A236022 is sorted by gamma, so the term at position k precedes the term at position n exactly
  when gamma(A236022(k)) <= gamma(A236022(n)). Hence a composite n is a record value exactly
  when no composite number of smaller gamma value is larger than n: that is `IsRecord`. The
  reading does not depend on how ties in gamma would be ordered; there are none among the
  composites below 3*10^5, and A236022 itself conjectures that gamma values are all distinct.
* 4 = 2^2 and 9 = 3^2, so the conjectured set is n = 10 together with n = p^2 for a prime p.
* Checked for every composite n <= 30000: the records are 4, 9, 10 and the squares of the primes
  5 <= p <= 173 (41 records), and the first 43 computed records are exactly the 43 terms listed
  in the entry, up to 32761.
-/

namespace OMA.S_oeis_a236024

/-- sigma(n), the sum of the positive divisors of n (A000203). -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- tau(n), the number of positive divisors of n (A000005). -/
def tau (n : ℕ) : ℕ := n.divisors.card

/-- gamma(n) = log_2(n+1) - log_{tau(n)}(sigma(n)), the gamma-deviation from primality of
A236022 (which is 0 exactly when n is prime). -/
noncomputable def gamma (n : ℕ) : ℝ :=
  Real.log (n + 1) / Real.log 2 - Real.log (sigma n) / Real.log (tau n)

/-- A composite number: at least 2 and not prime. -/
def IsComposite (n : ℕ) : Prop := 2 ≤ n ∧ ¬ n.Prime

/-- `n` is a record value of A236022: `n` is composite and exceeds every composite number whose
gamma value is smaller. -/
def IsRecord (n : ℕ) : Prop :=
  IsComposite n ∧ ∀ m : ℕ, IsComposite m → gamma m < gamma n → m < n

theorem main :
    ∀ n : ℕ, IsRecord n ↔ n = 10 ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ 2 := by
  sorry

end OMA.S_oeis_a236024

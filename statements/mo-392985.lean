import Mathlib

/-!
# Sum involving consecutive prime numbers

Source: https://mathoverflow.net/questions/392985
Credit: @jaredwilder

READING CHOICES
- We use the zero-based index primeAt i = the (i+1)-st prime, from Mathlib Nat.nth Nat.Prime.
- n is the number of primes p_i at most the cutoff x (n = pi(x)); primeAt n is the following prime.
- The fractional-part strict descent of ((p_(i+1)-1)/q^m) relative to ((p_i-1)/q^m) is exactly a strict decrease of the corresponding integer remainders.
- B is a digit-position cutoff larger than log_q(primeAt (i+1)-1) for every i<n. No higher powers contribute; hence the sum over m=1,...,B-1 equals the source's infinite sum over m>=1.
- q is a prime; Kummer's theorem identifies the number of carries from (p_i-1) to (p_(i+1)-1) as the q-adic valuation of the binomial coefficient of the endpoints.
- The result is a non-asymptotic exact reduction of the asked sum to consecutive-prime binomial valuations. It is an identity rather than a fully evaluated asymptotic constant.
-/

namespace OMA.S_mo_392985

noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

noncomputable def totalDescents (q n B : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ∑ m ∈ Finset.Ico 1 B,
    if (primeAt (i + 1) - 1) % (q ^ m) < (primeAt i - 1) % (q ^ m)
      then 1 else 0

noncomputable def totalValuations (q n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n,
    padicValNat q (Nat.choose (primeAt (i + 1) - 1) (primeAt i - 1))

/-- Exact finite-interval evaluation of the consecutive-prime descent sum by Kummer's theorem. -/
theorem main :
  ∀ (q n B : ℕ), Nat.Prime q →
    (∀ i < n, Nat.log q (primeAt (i + 1) - 1) < B) →
    totalDescents q n B = totalValuations q n := by
  sorry

end OMA.S_mo_392985

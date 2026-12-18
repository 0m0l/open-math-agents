import FormalConjectures.Wikipedia.FibonacciPrimes

-- Reduction FibonacciPrimes.fib_primes_infinite.variant.R2
-- Credit: @RianKoja

namespace OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R2

/-- Arbitrarily large prime indices are the first index of occurrence of
exactly one prime divisor. A divisor is counted once regardless of multiplicity. -/
def H1 : Prop := ∀ B : ℕ, ∃ p > B, p.Prime ∧ ∃! q : ℕ,
  q.Prime ∧ q ∣ p.fib ∧ ∀ j : ℕ, 0 < j → j < p → ¬ q ∣ j.fib

/-- Eventually, prime-indexed Fibonacci numbers avoid proper prime powers.
This follows from Theorem 1 of Bugeaud, Mignotte and Siksek (2006). -/
def H2 : Prop := ∃ B : ℕ, ∀ p > B, p.Prime → ∀ q k : ℕ,
  q.Prime → 2 ≤ k → p.fib ≠ q ^ k

lemma first_occurrence {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : q ∣ p.fib)
    {j : ℕ} (hj : 0 < j) (hlt : j < p) : ¬ q ∣ j.fib := by
  intro h
  have hc := Nat.coprime_of_lt_prime hj.ne' hlt hp
  have hg := Nat.dvd_gcd hd h
  rw [← Nat.fib_gcd, hc.gcd_eq_one, Nat.fib_one] at hg
  exact hq.not_dvd_one hg

theorem main : H1 → H2 → type_of% @FibonacciPrimes.fib_primes_infinite.variant := by
  intro single noPowers
  obtain ⟨B, hB⟩ := noPowers
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hp, hpPrime, q, hq, hunique⟩ := single (max B N)
  have hpow : IsPrimePow p.fib := by
    apply isPrimePow_iff_unique_prime_dvd.mpr
    refine ⟨q, ⟨hq.1, hq.2.1⟩, ?_⟩
    intro r hr
    exact hunique r ⟨hr.1, hr.2, fun _ => first_occurrence hpPrime hr.1 hr.2⟩
  obtain ⟨r, k, hr, hk, heq⟩ := (isPrimePow_nat_iff _).mp hpow
  have hkOne : k = 1 := by
    by_contra h
    exact hB p (by omega) hpPrime r k hr (by omega) heq.symm
  refine ⟨p, ?_, by omega⟩
  change p.fib.Prime
  simpa [← heq, hkOne] using hr

end OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R2

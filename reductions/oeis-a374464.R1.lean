import OMAStatements.S_oeis_a374464
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Squarefree

-- Reduction of OEIS A374464. Credit: @ilakkmanoharan.
-- The squarefree family can be treated separately. For a repeated prime factor,
-- a large odd divisor of the shifted prime-power divisor sum bounds its exponent.

namespace OMA.R_oeis_a374464_R1

open OMA.S_oeis_a374464 (S nextPrime oddPart A003961)

/-- Finiteness for members with no repeated prime factor. -/
def H1 : Prop := {n : ℕ | n ∈ S ∧ Squarefree n}.Finite

/-- Uniform bound on primes in the remaining members. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n ∈ S, ¬ Squarefree n → ∀ p ∈ n.primeFactors, p ≤ B

/-- A primitive-divisor consequence of Bang–Zsigmondy for odd prime powers. -/
def H3 : Prop :=
  ∀ q a : ℕ, q.Prime → Odd q → 2 ≤ a →
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ ArithmeticFunction.sigma 1 (q ^ a) ∧ a + 2 ≤ r

theorem prime_lt_nextPrime {p : ℕ} (hp : Nat.Prime p) : p < nextPrime p := by
  unfold nextPrime
  calc
    p = Nat.nth Nat.Prime (Nat.count Nat.Prime p) := (Nat.nth_count hp).symm
    _ < Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self _)

theorem nextPrime_prime (p : ℕ) : Nat.Prime (nextPrime p) := by
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem finite_of_factorization_bounds (primeBound exponentBound : ℕ)
    (boundPrime : ∀ k ∈ S, ∀ p ∈ k.primeFactors, p ≤ primeBound)
    (boundExponent : ∀ k ∈ S, ∀ p ∈ k.primeFactors,
      k.factorization p ≤ exponentBound) :
    S.Finite := by
  have factorialNonzero : primeBound.factorial ≠ 0 :=
    Nat.factorial_ne_zero primeBound
  have powerPositive : 0 < primeBound.factorial ^ exponentBound :=
    pow_pos (Nat.pos_of_ne_zero factorialNonzero) _
  refine (Set.finite_Iic (primeBound.factorial ^ exponentBound)).subset ?_
  intro k hk
  have kNonzero : k ≠ 0 := Nat.ne_of_gt hk.1
  apply Nat.le_of_dvd powerPositive
  apply (Nat.factorization_le_iff_dvd kNonzero (Nat.ne_of_gt powerPositive)).mp
  intro p
  by_cases hp : p ∈ k.primeFactors
  · have prime := Nat.prime_of_mem_primeFactors hp
    have dividesFactorial := Nat.dvd_factorial prime.pos (boundPrime k hk p hp)
    have exponentPositive := prime.factorization_pos_of_dvd factorialNonzero dividesFactorial
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    calc
      k.factorization p ≤ exponentBound := boundExponent k hk p hp
      _ = exponentBound * 1 := (Nat.mul_one _).symm
      _ ≤ exponentBound * primeBound.factorial.factorization p :=
        Nat.mul_le_mul_left _ exponentPositive
  · have exponentZero : k.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hp
    rw [exponentZero]
    exact Nat.zero_le _

theorem oddPart_dvd (n : ℕ) : oddPart n ∣ n := by
  simpa only [oddPart, Nat.factorization_def _ Nat.prime_two] using Nat.ordCompl_dvd n 2

lemma nextPrime_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : nextPrime p = nextPrime q) : p = q := by
  unfold nextPrime at h
  have hc := (Nat.nth_injective Nat.infinite_setOfPred_prime) h
  apply Nat.count_injective hp hq
  omega

theorem sigma_shift_factor_dvd {n p : ℕ} (hp : p ∈ n.primeFactors) :
    ArithmeticFunction.sigma 1 ((nextPrime p) ^ n.factorization p) ∣
      ArithmeticFunction.sigma 1 (A003961 n) := by
  have hprod : ArithmeticFunction.sigma 1 (A003961 n) =
      ∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 ((nextPrime p) ^ n.factorization p) := by
    unfold A003961
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    apply ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma
    intro p hp q hq hpq
    apply Nat.Coprime.pow
    apply (Nat.coprime_primes (nextPrime_prime p) (nextPrime_prime q)).mpr
    intro heq
    exact hpq (nextPrime_inj (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) heq)
  rw [hprod]
  exact Finset.dvd_prod_of_mem _ hp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a374464.main := by
  intro hsquarefree hnonsquarefree hprimitive
  obtain ⟨A, hA⟩ := hsquarefree.bddAbove
  obtain ⟨D, hD⟩ := hnonsquarefree
  let B := max 3 (max A D)
  have hB : 3 ≤ B := le_max_left _ _
  have hbound : ∀ n ∈ S, ∀ p ∈ n.primeFactors, p ≤ B := by
    intro n hn p hp
    by_cases hs : Squarefree n
    · have hp_le : p ≤ n := Nat.le_of_dvd hn.1 (Nat.dvd_of_mem_primeFactors hp)
      exact hp_le.trans ((hA ⟨hn, hs⟩).trans ((le_max_left A D).trans (le_max_right 3 _)))
    · exact (hD n hn hs p hp).trans ((le_max_right A D).trans (le_max_right 3 _))
  apply finite_of_factorization_bounds B (B - 2) hbound
  intro n hn p hp
  by_cases ha : 2 ≤ n.factorization p
  · have hpprime := Nat.prime_of_mem_primeFactors hp
    have hne : nextPrime p ≠ 2 := by
      have hgt := prime_lt_nextPrime hpprime
      have htwo := hpprime.two_le
      omega
    have hqprime := nextPrime_prime p
    obtain ⟨r, hr, hodd, hdiv, hlarge⟩ :=
      hprimitive (nextPrime p) (n.factorization p) hqprime (hqprime.odd_of_ne_two hne) ha
    have hdiv' := hdiv.trans (sigma_shift_factor_dvd hp)
    have hnot : ¬ 2 ∣ r := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
    have hpart : r ∣ oddPart (ArithmeticFunction.sigma 1 (A003961 n)) := by
      simpa only [oddPart, Nat.factorization_def _ Nat.prime_two] using
        Nat.dvd_ordCompl_of_dvd_not_dvd hdiv' hnot
    rw [← hn.2] at hpart
    have hrn := hpart.trans (oddPart_dvd n)
    have hrbound := hbound n hn r (hr.mem_primeFactors hrn (Nat.ne_of_gt hn.1))
    omega
  · omega

end OMA.R_oeis_a374464_R1

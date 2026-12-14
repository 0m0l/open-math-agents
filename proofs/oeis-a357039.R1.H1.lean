import OMAReductions.R_oeis_a357039_R1
import Mathlib

open OMA.S_oeis_a357039

private lemma ad_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ad (p * q) = p + q := by
  unfold ad
  by_cases hpq : p = q
  · subst hpq
    have hpf : (p * p).primeFactors = {p} := by
      rw [← sq]
      exact Nat.primeFactors_prime_pow (by decide) hp
    have hfac : (p * p).factorization p = 2 := by
      rw [← sq, hp.factorization_pow]
      simp
    rw [hpf, Finset.sum_singleton, hfac, Nat.mul_div_right _ hp.pos]
    omega
  · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hpf : (p * q).primeFactors = {p, q} := by
      rw [hcop.primeFactors_mul, hp.primeFactors, hq.primeFactors]
      rfl
    rw [hpf, Finset.sum_pair hpq]
    have hfac1 : (p * q).factorization p = 1 := by
      rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.coe_add, Pi.add_apply,
        hp.factorization_self, hq.factorization, Finsupp.single_eq_of_ne hpq, add_zero]
    have hfac2 : (p * q).factorization q = 1 := by
      rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.coe_add, Pi.add_apply,
        hq.factorization_self, hp.factorization, Finsupp.single_eq_of_ne (Ne.symm hpq), zero_add]
    rw [hfac1, hfac2, Nat.mul_div_right _ hp.pos, Nat.mul_div_left _ hq.pos]
    omega

private def smallPrimesList : List ℕ := [2, 3, 5, 7, 11, 13, 19]

private def allPrimesList : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199]

private lemma allPrimesList_prime : ∀ q ∈ allPrimesList, q.Prime := by
  intro q hq
  simp only [allPrimesList, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma smallPrimesList_prime : ∀ p ∈ smallPrimesList, p.Prime := by
  intro p hp
  simp only [smallPrimesList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def checkRow (n : ℕ) : Bool :=
  smallPrimesList.any fun p => decide (p ≤ 2 * n) && (2 * n - p ∈ allPrimesList)

private def checkAll : Bool :=
  (List.range 99).all fun i => checkRow (i + 2)

private lemma checkAll_true : checkAll = true := rfl

theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := by
  intro n hn100 hn2
  have hi : n - 2 ∈ List.range 99 := List.mem_range.mpr (by omega)
  have hrow : checkRow n = true := by
    have h := List.all_eq_true.mp checkAll_true (n - 2) hi
    simpa [Nat.sub_add_cancel hn2] using h
  obtain ⟨p, hpMem, hcond⟩ := List.any_eq_true.mp hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  refine ⟨p * (2 * n - p), ?_⟩
  rw [ad_prime_mul_prime (smallPrimesList_prime p hpMem) (allPrimesList_prime (2 * n - p) hcond.2)]
  omega

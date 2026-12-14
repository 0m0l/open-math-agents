import OMAReductions.R_oeis_a400171_R2_H1_R1

open OMA.S_oeis_a400171

theorem OMA.solution : OMA.R_oeis_a400171_R2_H1_R1.H1 := by
  intro k hk hcap hd hpk
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff k).mp hpk
  have hdiv : p ^ e / p = p ^ (e - 1) := by
    rw [show p ^ e = p ^ (e - 1) * p by rw [← pow_succ]; congr 1; omega]
    exact Nat.mul_div_cancel _ hp.pos
  have hAD : arithmeticDerivative (p ^ e) = e * p ^ (e - 1) := by
    unfold arithmeticDerivative
    rw [Nat.primeFactors_prime_pow he.ne' hp, Finset.sum_singleton, hp.factorization_pow,
      Finsupp.single_eq_same, hdiv]
  have hPL : primorialLog (p ^ e) = e * primorial (p - 1) := by
    unfold primorialLog
    rw [Nat.primeFactors_prime_pow he.ne' hp, Finset.sum_singleton, hp.factorization_pow,
      Finsupp.single_eq_same]
  rw [hAD, hPL] at hd
  have hd2 : primorial (p - 1) ∣ p ^ (e - 1) := Nat.dvd_of_mul_dvd_mul_left he hd
  have hp2 : p = 2 := by
    by_contra hne
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have h2 : 2 ∣ primorial (p - 1) := by
      unfold primorial
      apply Finset.dvd_prod_of_mem
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Nat.prime_two⟩
    have : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (h2.trans hd2)
    exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp this).symm
  subst hp2
  have he1 : e = 1 := by
    by_contra hne
    exact hcap 2 Nat.prime_two (pow_dvd_pow 2 (by omega))
  subst he1
  refine ⟨by decide, ?_, Nat.prime_two.squarefree⟩
  rw [hAD, hPL]
  decide

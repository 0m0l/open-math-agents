import OMAReductions.R_oeis_a387421_R1_H2_R1

/-!
Step oeis-a387421.R1.H2.R1.H1:
For an odd perfect number `q * m^2` with `q` prime, `q ≡ 1 (mod 4)`, and `q.Coprime m`,
no prime `p ∈ m.primeFactors` satisfies `q^2 ∣ σ(p^(2 v_p(m)))`, since otherwise
`q^2 ∣ σ(m^2) ∣ σ(q * m^2) = 2 * q * m^2`, contradicting `q ∤ 2 * m^2`.
-/

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a387421_R1_H2_R1.H1 := by
  intro q m hq hq4 hcop hodd hperf p hp hq2_dvd_sig
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hodd
  have hsigma_eq : sigma 1 (q * m ^ 2) = 2 * (q * m ^ 2) := by
    rw [sigma_one_apply]
    have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := q * m ^ 2)
    rw [hperf.1] at hsum
    omega
  have hsigma_mul : sigma 1 (q * m ^ 2) = sigma 1 q * sigma 1 (m ^ 2) :=
    isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right 2)
  have hm2_prod : ∏ r ∈ m.primeFactors, r ^ (2 * m.factorization r) = m ^ 2 := by
    have h1 : ∏ r ∈ m.primeFactors, r ^ m.factorization r = m :=
      Nat.prod_factorization_pow_eq_self hm0
    calc
      ∏ r ∈ m.primeFactors, r ^ (2 * m.factorization r)
          = ∏ r ∈ m.primeFactors, (r ^ m.factorization r) ^ 2 := by
            refine Finset.prod_congr rfl fun r _ => ?_
            rw [mul_comm, pow_mul]
      _ = (∏ r ∈ m.primeFactors, r ^ m.factorization r) ^ 2 := Finset.prod_pow ..
      _ = m ^ 2 := by rw [h1]
  have hsigma_m2 : sigma 1 (m ^ 2) =
      ∏ r ∈ m.primeFactors, sigma 1 (r ^ (2 * m.factorization r)) := by
    rw [← hm2_prod]
    apply isMultiplicative_sigma.map_prod
    intro a ha b hb hab
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr hab).pow _ _
  have hmem_dvd : sigma 1 (p ^ (2 * m.factorization p)) ∣ sigma 1 (m ^ 2) := by
    rw [hsigma_m2]
    exact Finset.dvd_prod_of_mem (fun r => sigma 1 (r ^ (2 * m.factorization r))) hp
  have hq2_dvd : q * q ∣ 2 * (q * m ^ 2) := by
    have h1 : q * q ∣ sigma 1 (p ^ (2 * m.factorization p)) := by
      rwa [← sq]
    have h2 : sigma 1 (m ^ 2) ∣ 2 * (q * m ^ 2) := by
      rw [← hsigma_eq, hsigma_mul]
      exact dvd_mul_left _ _
    exact h1.trans (hmem_dvd.trans h2)
  have hq_dvd : q ∣ 2 * m ^ 2 := by
    rw [show 2 * (q * m ^ 2) = q * (2 * m ^ 2) by ring] at hq2_dvd
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos hq2_dvd
  rcases hq.dvd_mul.mp hq_dvd with hq2 | hqm2
  · have := Nat.le_of_dvd (by decide) hq2
    have := hq.two_le
    omega
  · have hqm : q ∣ m := hq.dvd_of_dvd_pow hqm2
    have hgcd : q ∣ Nat.gcd q m := Nat.dvd_gcd dvd_rfl hqm
    rw [hcop.gcd_eq_one] at hgcd
    exact hq.not_dvd_one hgcd

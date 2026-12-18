import OMAReductions.R_oeis_a387421_R1_H1_R1

/-!
Step oeis-a387421.R1.H1.R1.H1:
For an odd perfect number `q * m^2` with `q` prime, `q ≡ 1 (mod 4)`, and `q.Coprime m`,
at most one prime `p ∈ m.primeFactors` satisfies `q ∣ σ(p^(2 v_p(m)))`, since otherwise
`q^2 ∣ σ(m^2) ∣ σ(q * m^2) = 2 * q * m^2`, contradicting `q ∤ 2 * m^2`.
-/

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a387421_R1_H1_R1.H1 := by
  intro q m hq hq4 hcop hodd hperf
  by_contra hgt
  have hlt : 1 < (m.primeFactors.filter (fun p ↦ q ∣ sigma 1 (p ^ (2 * m.factorization p)))).card := by
    omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hlt
  rw [Finset.mem_filter] at hp₁ hp₂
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
  have hm2_prod : ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) = m ^ 2 := by
    have h1 : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
      Nat.prod_factorization_pow_eq_self hm0
    calc
      ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p)
          = ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
            refine Finset.prod_congr rfl fun p _ => ?_
            rw [mul_comm, pow_mul]
      _ = (∏ p ∈ m.primeFactors, p ^ m.factorization p) ^ 2 := Finset.prod_pow ..
      _ = m ^ 2 := by rw [h1]
  have hsigma_m2 : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [← hm2_prod]
    apply isMultiplicative_sigma.map_prod
    intro a ha b hb hab
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr hab).pow _ _
  have hpair_dvd : sigma 1 (p₁ ^ (2 * m.factorization p₁)) *
      sigma 1 (p₂ ^ (2 * m.factorization p₂)) ∣ sigma 1 (m ^ 2) := by
    rw [hsigma_m2]
    have hsub : ({p₁, p₂} : Finset ℕ) ⊆ m.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp₁.1
      · exact hp₂.1
    have hdvd := Finset.prod_dvd_prod_of_subset {p₁, p₂} m.primeFactors
      (fun p => sigma 1 (p ^ (2 * m.factorization p))) hsub
    rwa [Finset.prod_pair hne] at hdvd
  have hq2_dvd : q * q ∣ 2 * (q * m ^ 2) := by
    have h1 : q * q ∣ sigma 1 (p₁ ^ (2 * m.factorization p₁)) *
        sigma 1 (p₂ ^ (2 * m.factorization p₂)) := mul_dvd_mul hp₁.2 hp₂.2
    have h2 : sigma 1 (m ^ 2) ∣ 2 * (q * m ^ 2) := by
      rw [← hsigma_eq, hsigma_mul]
      exact dvd_mul_left _ _
    exact h1.trans (hpair_dvd.trans h2)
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

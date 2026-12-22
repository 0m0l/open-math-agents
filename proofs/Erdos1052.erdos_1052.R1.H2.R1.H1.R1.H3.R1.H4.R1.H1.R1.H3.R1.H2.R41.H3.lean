import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPdvd : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    exact Dvd.dvd.mul_left (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hPr⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hPdvd
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two] at hPr
    rwa [add_comm] at hPr
  · have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hepos : 1 ≤ n.factorization r := by
      have hsupp : r ∈ n.factorization.support := by
        rw [Nat.support_factorization]
        exact hr
      have hne : n.factorization r ≠ 0 := Finsupp.mem_support_iff.mp hsupp
      omega
    by_cases he2 : 2 ≤ n.factorization r
    · exact Or.inr ⟨r, hr, hr2, he2, hPr⟩
    · exfalso
      have he1 : n.factorization r = 1 := by omega
      rw [he1, pow_one] at hPr
      have hrle : r ≤ P := hmax r hr
      have hrge : 3 ≤ r := by
        have h2le := hrprime.two_le
        omega
      have hP2 : P ≠ 2 := by omega
      have hcop : Nat.Coprime P 2 := (Nat.coprime_primes hPprime Nat.prime_two).mpr hP2
      have hrodd : r % 2 = 1 := Nat.odd_iff.mp (hrprime.odd_of_ne_two hr2)
      have hdiv : P ∣ (r + 1) / 2 := by
        apply hcop.dvd_of_dvd_mul_left
        have hEq : 2 * ((r + 1) / 2) = 1 + r := by omega
        rw [hEq]
        exact hPr
      have hpos : 0 < (r + 1) / 2 := by omega
      have hle : P ≤ (r + 1) / 2 := Nat.le_of_dvd hpos hdiv
      omega

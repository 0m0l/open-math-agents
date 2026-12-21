import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R3.H3 := by
  intro n hn hprod
  have hdvd1 : 2 ^ (n.primeFactors.erase 2).card ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp_mem := Finset.mem_erase.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.2
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_mem.1
    have heven : Even (1 + p ^ n.factorization p) := odd_one.add_odd hp_odd.pow
    exact heven.two_dvd
  have hdvd2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_sdiff (Finset.erase_subset 2 n.primeFactors)]
    exact dvd_mul_left _ _
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := hprod ▸ dvd_trans hdvd1 hdvd2
  have hle : (n.primeFactors.erase 2).card ≤ (2 * n).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hdvd
  rw [Nat.factorization_mul (by norm_num) hn.ne'] at hle
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two] at hle
  omega

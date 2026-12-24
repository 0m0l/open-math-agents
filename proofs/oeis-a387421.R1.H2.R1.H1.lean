import OMAReductions.R_oeis_a387421_R1_H2_R1

-- Credit: @manolosake
-- uses note #1363397
-- Multiplicativity argument suggested by @pankajarm.

open ArithmeticFunction

private lemma sigma_factor_dvd (m p : ℕ) (hp : p ∈ m.primeFactors) :
    sigma 1 (p ^ (2 * m.factorization p)) ∣ sigma 1 (m ^ 2) := by
  have hm := (Nat.mem_primeFactors.mp hp).2.2
  have hmem : p ∈ (m ^ 2).factorization.support := by
    rw [Nat.support_factorization, Nat.primeFactors_pow m (by decide : 2 ≠ 0)]
    exact hp
  have hexp : (m ^ 2).factorization p = 2 * m.factorization p := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  rw [← hexp, isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hm)]
  exact Finset.dvd_prod_of_mem (fun r => sigma 1 (r ^ (m ^ 2).factorization r)) hmem

theorem OMA.solution : OMA.R_oeis_a387421_R1_H2_R1.H1 := by
  intro q m hq hmod hcop _ hperf p hp hsq
  have hs : sigma 1 (q * m ^ 2) = 2 * (q * m ^ 2) := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hd : q ^ 2 ∣ sigma 1 (q * m ^ 2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right 2)]
    exact dvd_mul_of_dvd_right (hsq.trans (sigma_factor_dvd m p hp)) _
  rw [hs, pow_two q, mul_left_comm] at hd
  have hqdiv : q ∣ 2 * m ^ 2 := Nat.dvd_of_mul_dvd_mul_left hq.pos hd
  rcases hq.dvd_mul.mp hqdiv with h2 | hm
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2
    have := hq.two_le
    omega
  · exact hq.coprime_iff_not_dvd.mp hcop (hq.dvd_of_dvd_pow hm)

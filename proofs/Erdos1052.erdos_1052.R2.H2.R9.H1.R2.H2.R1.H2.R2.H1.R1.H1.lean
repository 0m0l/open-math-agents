import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R9.H1.R2.H2.R1.H2.R2.H1.R1.H1: 65 divides 1 + 64^b for odd b, and the product over the prime factors of 2^(6b)*c splits into the factor for 2 and the product over the prime factors of the odd part c
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1.H1 := by
  show ∀ c b : ℕ, Odd c → Odd b →
    (∏ q ∈ (2^(6*b)*c).primeFactors, (1+q^(2^(6*b)*c).factorization q)) =
    65 * ((1+2^(6*b))/65) * ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  intro c b hc hb
  have hb0 : 6 * b ≠ 0 := by
    obtain ⟨t, rfl⟩ := hb
    omega
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hc
    omega
  have hA0 : 2 ^ (6 * b) ≠ 0 := by positivity
  have hcop : Nat.Coprime (2 ^ (6 * b)) c := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hc)
  have h65 : 65 ∣ 1 + 2 ^ (6 * b) := by
    have h : 65 ∣ 64 ^ b + 1 ^ b := Odd.nat_add_dvd_pow_add_pow 64 1 hb
    have e : 1 + 2 ^ (6 * b) = 64 ^ b + 1 ^ b := by
      rw [pow_mul, one_pow, add_comm]
      norm_num
    rw [e]
    exact h
  rw [Nat.mul_div_cancel' h65]
  have h2c : 2 ∉ c.primeFactors := by
    intro h
    have hd := Nat.dvd_of_mem_primeFactors h
    exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr hd)
  have hpf : (2 ^ (6 * b) * c).primeFactors = {2} ∪ c.primeFactors := by
    rw [Nat.Coprime.primeFactors_mul hcop, Nat.primeFactors_prime_pow hb0 Nat.prime_two]
  have hdisj : Disjoint ({2} : Finset ℕ) c.primeFactors := Finset.disjoint_singleton_left.mpr h2c
  have hz : c.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => h2c (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hc0⟩))
  have hp2 : (2 ^ (6 * b)).factorization 2 = 6 * b := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
      smul_eq_mul, mul_one]
  have hf2 : (2 ^ (6 * b) * c).factorization 2 = 6 * b := by
    rw [Nat.factorization_mul hA0 hc0, Finsupp.add_apply, hp2, hz, add_zero]
  have hfq : ∀ q ∈ c.primeFactors, (2 ^ (6 * b) * c).factorization q = c.factorization q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => h2c (h ▸ hq)
    have hnd : ¬ q ∣ 2 ^ (6 * b) := by
      intro h
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h))
    rw [Nat.factorization_mul hA0 hc0, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd,
      zero_add]
  rw [hpf, Finset.prod_union hdisj, Finset.prod_singleton, hf2]
  congr 1
  exact Finset.prod_congr rfl (fun q hq => by rw [hfq q hq])

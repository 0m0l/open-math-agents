import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1_H4_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R1.H4.R3.H1
-- Primitive prime divisor of 2 ^ (2 * a) - 1 inside 2 ^ a + 1, for 4 dividing a.
-- Put n = 2 * a and Phi = value of the n-th cyclotomic polynomial at 2. Phi divides
-- 2 ^ a + 1 and, since n = 2 * a with a even, Phi equals the value at 4 of the a-th
-- cyclotomic polynomial, which exceeds 3 ^ totient a. A prime q dividing Phi with the
-- order of 2 smaller than n must divide n, must be the only prime factor of Phi, and
-- appears to the first power only (the geometric sum has valuation one); then Phi = q,
-- q divides a, and q - 1 <= totient a gives q <= 3 ^ totient a < Phi, a contradiction.
-- So some prime q dividing Phi has order exactly n, and then n divides q - 1.

open Polynomial

namespace OMAZsigS3

private lemma phi_dvd_geom (d p : ℕ) (hp : p.Prime) (hd : 0 < d) :
    (cyclotomic (p * d) ℤ).eval 2 ∣ ∑ i ∈ Finset.range p, ((2 : ℤ) ^ d) ^ i := by
  have hmem : d ∈ (p * d).properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p, by ring⟩, ?_⟩
    have := hp.two_le
    nlinarith
  obtain ⟨g, hg⟩ := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem
  have h1 : ((X : ℤ[X]) ^ d - 1) * ∑ i ∈ Finset.range p, ((X : ℤ[X]) ^ d) ^ i
      = X ^ (p * d) - 1 := by
    rw [mul_geom_sum, ← pow_mul, mul_comm d p]
  have hne : ((X : ℤ[X]) ^ d - 1) ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero hd (1 : ℤ)
  have h3 : ∑ i ∈ Finset.range p, ((X : ℤ[X]) ^ d) ^ i = cyclotomic (p * d) ℤ * g := by
    apply mul_left_cancel₀ hne
    rw [h1, hg]
    ring
  have h4 := eval_dvd (x := (2 : ℤ)) (Dvd.intro g h3.symm)
  simpa [eval_finset_sum] using h4

private lemma phi_gt (a : ℕ) (ha0 : 0 < a) (ha2 : 2 ∣ a) :
    3 ^ Nat.totient a < ((cyclotomic (2 * a) ℤ).eval 2).natAbs := by
  have h2 : 1 < a := by
    obtain ⟨r, hr⟩ := ha2
    omega
  have h := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n := a) (q := 4) h2 (by norm_num)
  have e : (cyclotomic (2 * a) ℤ).eval 2 = (cyclotomic a ℤ).eval ((4 : ℕ) : ℤ) := by
    rw [mul_comm, ← cyclotomic_expand_eq_cyclotomic Nat.prime_two ha2 ℤ, expand_eval]
    norm_num
  rw [e]
  have h3 : (4 - 1 : ℕ) = 3 := rfl
  rw [h3] at h
  exact h

private lemma prime_facts (a q : ℕ) (ha0 : 0 < a) (hq : q.Prime) (h : q ∣ 2 ^ a + 1) :
    (2 : ZMod q) ≠ 0 ∧ (2 : ZMod q) ^ (2 * a) = 1 := by
  haveI := Fact.mk hq
  have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at h0
  constructor
  · intro h2
    rw [h2, zero_pow ha0.ne'] at h0
    simp at h0
  · have h5 : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left h0
    rw [pow_mul', h5]
    norm_num

private lemma key (a : ℕ) (ha4 : 4 ≤ a) (ha : 4 ∣ a) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod q) = 2 * a ∧ 2 * a ∣ q - 1 := by
  classical
  by_contra hcon
  have ha0 : 0 < a := by omega
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℤ, Φ = (cyclotomic (2 * a) ℤ).eval 2 := ⟨_, rfl⟩
  have hΦa : Φ ∣ 2 ^ a + 1 := by
    have h := phi_dvd_geom a 2 Nat.prime_two ha0
    rw [← hΦ] at h
    simpa [Finset.sum_range_succ, add_comm] using h
  have hΦgt : 3 ^ Nat.totient a < Φ.natAbs := by
    have h := phi_gt a ha0 (by omega)
    rw [← hΦ] at h
    exact h
  have hM2 : 2 ≤ Φ.natAbs := by
    have : 1 ≤ 3 ^ Nat.totient a := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hq_of : ∀ q : ℕ, q.Prime → q ∣ Φ.natAbs → q ∣ 2 ^ a + 1 := by
    intro q hq hqd
    have h1 : (q : ℤ) ∣ Φ := Int.natCast_dvd.2 hqd
    have h2 : (q : ℤ) ∣ 2 ^ a + 1 := h1.trans hΦa
    exact_mod_cast h2
  have hodd : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → Odd q := by
    intro q hq h
    rcases hq.eq_two_or_odd' with rfl | ho
    · exfalso
      have := (Nat.dvd_add_right (dvd_pow_self 2 ha0.ne')).1 h
      omega
    · exact ho
  have hH : ∀ q : ℕ, q.Prime → q ∣ Φ.natAbs →
      q ∣ 2 * a ∧ (2 : ZMod q) ^ ((2 * a) / q) = 1 ∧
        ∀ p : ℕ, p.Prime → p ∣ 2 * a → p ≠ q → p < q := by
    intro q hq hqd
    have hqa := hq_of q hq hqd
    obtain ⟨h2ne, h2pow⟩ := prime_facts a q ha0 hq hqa
    haveI := Fact.mk hq
    obtain ⟨k, hk⟩ : ∃ k, k = orderOf (2 : ZMod q) := ⟨_, rfl⟩
    have hkdvd : k ∣ 2 * a := hk ▸ orderOf_dvd_of_pow_eq_one h2pow
    have hkq : k ∣ q - 1 := hk ▸ ZMod.orderOf_dvd_card_sub_one h2ne
    have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd (by omega)
    have hkne : k ≠ 2 * a := by
      intro h
      apply hcon
      refine ⟨q, hq, hqa, hk.symm.trans h, ?_⟩
      rw [← h]
      exact hkq
    obtain ⟨c, hc⟩ := hkdvd
    have hc1 : c ≠ 1 := by
      rintro rfl
      apply hkne
      omega
    have hprime : ∀ p : ℕ, p.Prime → p ∣ c → p = q := by
      intro p hp hpc
      obtain ⟨m, hm⟩ := hpc
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hm
        rw [hm, mul_zero] at hc
        omega
      have hkm : 0 < k * m := Nat.mul_pos hkpos (Nat.pos_of_ne_zero hm0)
      have hn' : 2 * a = p * (k * m) := by rw [hc, hm]; ring
      have hpow : (2 : ZMod q) ^ (k * m) = 1 := by
        rw [pow_mul, hk, pow_orderOf_eq_one, one_pow]
      have hdv := phi_dvd_geom (k * m) p hp hkm
      rw [← hn', ← hΦ] at hdv
      have hq1 : (q : ℤ) ∣ Φ := Int.natCast_dvd.2 hqd
      have hq2 := hq1.trans hdv
      have hz : ((∑ i ∈ Finset.range p, ((2 : ℤ) ^ (k * m)) ^ i : ℤ) : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hq2
      push_cast at hz
      rw [hpow] at hz
      simp at hz
      have hqp : q ∣ p := (ZMod.natCast_eq_zero_iff _ _).1 hz
      exact ((Nat.prime_dvd_prime_iff_eq hq hp).1 hqp).symm
    have hqc : q ∣ c := by
      obtain ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd hc1
      have := hprime p hp hpc
      rw [this] at hpc
      exact hpc
    obtain ⟨m, hm⟩ := hqc
    have hn' : 2 * a = q * (k * m) := by rw [hc, hm]; ring
    refine ⟨Dvd.intro _ hn'.symm, ?_, ?_⟩
    · rw [hn', Nat.mul_div_cancel_left _ hq.pos, pow_mul, hk, pow_orderOf_eq_one, one_pow]
    · intro p hp hpa hpq
      rw [hc] at hpa
      rcases hp.dvd_mul.1 hpa with hpk | hpc
      · have h1 : p ≤ k := Nat.le_of_dvd hkpos hpk
        have h2 : k ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hkq
        have := hq.two_le
        omega
      · exact absurd (hprime p hp hpc) hpq
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show Φ.natAbs ≠ 1 by omega)
  obtain ⟨hq1, hq4, hq5⟩ := hH q hq hqd
  have huniq : ∀ p : ℕ, p.Prime → p ∣ Φ.natAbs → p = q := by
    intro p hp hpd
    obtain ⟨hp1, hp4, hp5⟩ := hH p hp hpd
    by_contra hne
    have h1 := hq5 p hp hp1 hne
    have h2 := hp5 q hq hq1 (Ne.symm hne)
    omega
  have hqodd : Odd q := hodd q hq (hq_of q hq hqd)
  have hnosq : ¬ q * q ∣ Φ.natAbs := by
    intro hsq
    haveI := Fact.mk hq
    obtain ⟨d, hd⟩ : ∃ d, d = (2 * a) / q := ⟨_, rfl⟩
    have hn'' : 2 * a = q * d := by rw [hd]; exact (Nat.mul_div_cancel' hq1).symm
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h, mul_zero] at hn''
        omega
      · exact h
    have hy : ((q : ℤ)) ∣ (2 : ℤ) ^ d - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1
      push_cast
      rw [hd, hq4]
      simp
    obtain ⟨t, ht⟩ := hy
    have hy2 : (2 : ℤ) ^ d = 1 + q * t := by linarith
    have hdv := phi_dvd_geom d q hq hd0
    rw [← hn'', ← hΦ] at hdv
    have hsq' : ((q : ℤ) * q) ∣ Φ := by
      have : ((q * q : ℕ) : ℤ) ∣ Φ := Int.natCast_dvd.2 hsq
      exact_mod_cast this
    have hS := hsq'.trans hdv
    have hlte := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) t hqodd
    simp only [one_pow, mul_one] at hlte
    rw [← hy2] at hlte
    have hlte2 : (q : ℤ) * q ∣ (∑ i ∈ Finset.range q, ((2 : ℤ) ^ d) ^ i) - q := by
      rw [← pow_two]
      exact hlte
    have hqq : (q : ℤ) * q ∣ q := by
      have := dvd_sub hS hlte2
      simpa using this
    have hqq' : q * q ∣ q := by exact_mod_cast hqq
    have := Nat.le_of_dvd hq.pos hqq'
    have := hq.two_le
    nlinarith
  have hMq : Φ.natAbs = q := by
    obtain ⟨r, hr⟩ := hqd
    by_cases hr1 : r = 1
    · rw [hr, hr1, mul_one]
    · exfalso
      obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
      have hpM : p ∣ Φ.natAbs := by
        rw [hr]
        exact Dvd.dvd.mul_left hpr q
      have hpq := huniq p hp hpM
      rw [hpq] at hpr
      apply hnosq
      rw [hr]
      exact mul_dvd_mul_left _ hpr
  have hqa : q ∣ a := by
    rcases hq.dvd_mul.1 hq1 with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h
      obtain ⟨r, hr⟩ := hqodd
      omega
    · exact h
  have hphi : q - 1 ≤ Nat.totient a := by
    have h1 := Nat.totient_dvd_of_dvd hqa
    rw [Nat.totient_prime hq] at h1
    exact Nat.le_of_dvd (Nat.totient_pos.2 ha0) h1
  have h3 : 3 ^ (q - 1) ≤ 3 ^ Nat.totient a := Nat.pow_le_pow_right (by norm_num) hphi
  have h4 : q - 1 < 3 ^ (q - 1) := Nat.lt_pow_self (by norm_num)
  have h5 := hq.two_le
  rw [hMq] at hΦgt
  omega

end OMAZsigS3

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1_H4_R3.H1 := by
  intro a ha4 ha
  exact OMAZsigS3.key a ha4 ha

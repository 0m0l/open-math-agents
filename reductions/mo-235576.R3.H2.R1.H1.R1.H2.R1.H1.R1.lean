import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Elimination of 2-prime-factor cofactors and small-prime bounds for `3 || b`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1.H1`:
For `Odd m` with `m.primeFactors.Nontrivial`, all prime factors `p ≥ 29`, and
`26 * (σ(m ^ 2) - m ^ 2) = m ^ 2 - 1`:
1. Proves `13 ∣ m ^ 2 - 1` and `4 ∣ σ(m ^ 2) - m ^ 2`.
2. Completely eliminates `m.primeFactors.card = 2`:
   - upper bound `(p - 1)(q - 1) * σ(m^2) < p * q * m^2` forces `(p - 27)(q - 27) ≤ 702`,
     ruling out `p ≥ 53`;
   - lower bound `p^2 q^2 * σ(m^2) ≥ (p^2+p+1)(q^2+q+1) * m^2` forces
     `26(p^2+p+1)(q^2+q+1) < 27 p^2 q^2`, ruling out `31 ≤ p ≤ 47` and `p = 29, q ≤ 372`;
   - the sole remaining prime pair `(29, 373)` (`375, 377` being composite) is excluded
     for `e ≥ 2` by the 5-term lower bound at `p = 29`, and for `e = 1` by the exact gap
     `26 * 871 * 373 < 27 * 841 * 372` via `m ≥ 29 * 373`.
3. Eliminates `m.primeFactors.card = 3` when all prime factors are `≥ 79`
   (since `(79/78)(83/82)(89/88) = 583573 / 562848 < 27 / 26`).
4. Splits the surviving cases (`3 ≤ m.primeFactors.card`) into:
   - `H1`: `m.primeFactors.card = 3` with a prime factor `≤ 73`;
   - `H2`: `4 ≤ m.primeFactors.card`.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma prime_pow_sigma_lt {p e : ℕ} (hp : p.Prime) (_he : 1 ≤ e) :
    (p - 1) * sigma 1 (p ^ (2 * e)) < p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have hge : 1 ≤ p := hp.one_le
  have hsum : (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) = p ^ (2 * e + 1) - 1 := by
    induction (2 * e + 1) with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hge
      have hk2 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p hge
      zify [hge, hk1, hk2]
      rw [pow_succ]
      ring
  rw [hsum, pow_succ']
  have hpos : 0 < p * p ^ (2 * e) := Nat.mul_pos hp.pos (pow_pos hp.pos _)
  omega

private lemma prime_pow_sigma_lower {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  have h2e : 2 ≤ 2 * e := by omega
  have hsub : ({2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) ⊆ Finset.range (2 * e + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  have h1 : 2 * e - 2 ∉ ({2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h2 : 2 * e - 1 ∉ ({2 * e} : Finset ℕ) := by simp; omega
  have hsum : p ^ (2 * e - 2) + p ^ (2 * e - 1) + p ^ (2 * e) ≤
      ∑ i ∈ Finset.range (2 * e + 1), p ^ i := by
    calc p ^ (2 * e - 2) + p ^ (2 * e - 1) + p ^ (2 * e)
        = ∑ i ∈ ({2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ), p ^ i := by
          rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]; ring
      _ ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i :=
          Finset.sum_le_sum_of_subset hsub
  have hmul := Nat.mul_le_mul_left (p ^ 2) hsum
  have hpow1 : p ^ 2 * p ^ (2 * e - 2) = p ^ (2 * e) := by
    rw [← pow_add, show 2 + (2 * e - 2) = 2 * e by omega]
  have hpow2 : p ^ 2 * p ^ (2 * e - 1) = p * p ^ (2 * e) := by
    rw [← pow_add, ← pow_succ', show 2 + (2 * e - 1) = 2 * e + 1 by omega]
  calc (p ^ 2 + p + 1) * p ^ (2 * e)
      = p ^ 2 * p ^ (2 * e) + p * p ^ (2 * e) + p ^ (2 * e) := by ring
    _ = p ^ 2 * (p ^ (2 * e - 2) + p ^ (2 * e - 1) + p ^ (2 * e)) := by
        rw [mul_add, mul_add, hpow1, hpow2]; ring
    _ ≤ p ^ 2 * ∑ i ∈ Finset.range (2 * e + 1), p ^ i := hmul

private lemma prime_pow_29_sigma_lower4 {e : ℕ} (he : 2 ≤ e) :
    732541 * 29 ^ (2 * e) ≤ 29 ^ 4 * sigma 1 (29 ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 29)]
  have h2e : 4 ≤ 2 * e := by omega
  have hsub : ({2 * e - 4, 2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) ⊆
      Finset.range (2 * e + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  have h1 : 2 * e - 4 ∉ ({2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h2 : 2 * e - 3 ∉ ({2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h3 : 2 * e - 2 ∉ ({2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h4 : 2 * e - 1 ∉ ({2 * e} : Finset ℕ) := by simp; omega
  have hsum : 29 ^ (2 * e - 4) + 29 ^ (2 * e - 3) + 29 ^ (2 * e - 2) +
      29 ^ (2 * e - 1) + 29 ^ (2 * e) ≤ ∑ i ∈ Finset.range (2 * e + 1), 29 ^ i := by
    calc _ = ∑ i ∈ ({2 * e - 4, 2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ), 29 ^ i := by
            rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
              Finset.sum_insert h4, Finset.sum_singleton]; ring
      _ ≤ ∑ i ∈ Finset.range (2 * e + 1), 29 ^ i := Finset.sum_le_sum_of_subset hsub
  have hmul := Nat.mul_le_mul_left (29 ^ 4) hsum
  have hp4 : 29 ^ 4 * 29 ^ (2 * e - 4) = 29 ^ (2 * e) := by
    rw [← pow_add, show 4 + (2 * e - 4) = 2 * e by omega]
  have hp3 : 29 ^ 4 * 29 ^ (2 * e - 3) = 29 * 29 ^ (2 * e) := by
    rw [← pow_add, ← pow_succ', show 4 + (2 * e - 3) = 2 * e + 1 by omega]
  have hp2 : 29 ^ 4 * 29 ^ (2 * e - 2) = 29 ^ 2 * 29 ^ (2 * e) := by
    rw [← pow_add, ← pow_add, show 4 + (2 * e - 2) = 2 + 2 * e by omega]
  have hp1 : 29 ^ 4 * 29 ^ (2 * e - 1) = 29 ^ 3 * 29 ^ (2 * e) := by
    rw [← pow_add, ← pow_add, show 4 + (2 * e - 1) = 3 + 2 * e by omega]
  calc 732541 * 29 ^ (2 * e)
      = (29 ^ 4 + 29 ^ 3 + 29 ^ 2 + 29 + 1) * 29 ^ (2 * e) := by norm_num
    _ = 29 ^ 4 * (29 ^ (2 * e - 4) + 29 ^ (2 * e - 3) + 29 ^ (2 * e - 2) +
          29 ^ (2 * e - 1) + 29 ^ (2 * e)) := by
        rw [mul_add, mul_add, mul_add, mul_add, hp4, hp3, hp2, hp1]; ring
    _ ≤ 29 ^ 4 * ∑ i ∈ Finset.range (2 * e + 1), 29 ^ i := hmul

private lemma prod_primeFactors_sigma_lt : ∀ n : ℕ, 1 < n →
    (∏ p ∈ n.primeFactors, (p - 1)) * sigma 1 (n ^ 2) <
      (∏ p ∈ n.primeFactors, p) * n ^ 2
  | n, hn => by
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn.ne'
    have hpd : p ∣ n := Nat.minFac_dvd n
    have hn0 : n ≠ 0 := by omega
    let a := n.factorization p
    have ha1 : 1 ≤ a := (hp.dvd_iff_one_le_factorization hn0).mp hpd
    let m := n / p ^ a
    have hdvd_pa : p ^ a ∣ n := Nat.ordProj_dvd n p
    have hn_eq : n = p ^ a * m := (Nat.mul_div_cancel' hdvd_pa).symm
    have hpnd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
    have hm0 : m ≠ 0 := by
      intro hm0
      rw [hm0, mul_zero] at hn_eq
      exact hn0 hn_eq
    by_cases hm1 : m = 1
    · have hnp : n = p ^ a := by rw [hn_eq, hm1, mul_one]
      have hpf : n.primeFactors = {p} := by
        rw [hnp]
        exact Nat.primeFactors_prime_pow (by omega) hp
      rw [hpf, Finset.prod_singleton, Finset.prod_singleton, hnp, ← pow_mul, mul_comm a 2]
      exact prime_pow_sigma_lt hp ha1
    · have hm_gt1 : 1 < m := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩
      have hm_lt : m < n := by
        have hpa_gt1 : 1 < p ^ a := Nat.one_lt_pow (by omega) hp.one_lt
        rw [hn_eq]
        nlinarith
      have ih := prod_primeFactors_sigma_lt m hm_gt1
      have hcop_pm : Nat.Coprime (p ^ a) m :=
        Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpnd_m)
      have hcop_sq : Nat.Coprime (p ^ (2 * a)) (m ^ 2) := by
        convert hcop_pm.pow 2 2 using 1
        ring
      have hp_not_m : p ∉ m.primeFactors := by
        intro hmem
        exact hpnd_m (Nat.dvd_of_mem_primeFactors hmem)
      have hpf : n.primeFactors = insert p m.primeFactors := by
        rw [hn_eq, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm0,
          Nat.primeFactors_prime_pow (by omega) hp]
        ext q
        simp
      have hnsq : n ^ 2 = p ^ (2 * a) * m ^ 2 := by rw [hn_eq]; ring
      have h1 := prime_pow_sigma_lt hp ha1
      have h2_pos : 0 < (∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2) := by
        refine Nat.mul_pos ?_ (lt_of_lt_of_le (pow_pos (Nat.pos_of_ne_zero hm0) 2)
          (self_le_sigma_one (pow_ne_zero 2 hm0)))
        exact Finset.prod_pos fun q hq => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt
      have hmul := Nat.mul_lt_mul_of_pos_right h1 h2_pos
      have hmul2 := Nat.mul_lt_mul_of_pos_left ih (Nat.mul_pos hp.pos (pow_pos hp.pos (2 * a)))
      rw [hpf, Finset.prod_insert hp_not_m, Finset.prod_insert hp_not_m, hnsq,
        isMultiplicative_sigma.map_mul_of_coprime hcop_sq]
      calc ((p - 1) * ∏ q ∈ m.primeFactors, (q - 1)) * (sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2))
          = ((p - 1) * sigma 1 (p ^ (2 * a))) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) := by
            ring
        _ < (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) := hmul
        _ < (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, q) * m ^ 2) := hmul2
        _ = (p * ∏ q ∈ m.primeFactors, q) * (p ^ (2 * a) * m ^ 2) := by ring

private lemma ratio_mono {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hcd : c ≤ d) :
    (a - 1) * b * (c - 1) * d ≤ a * (b - 1) * c * (d - 1) := by
  have h1 : (a - 1) * b ≤ a * (b - 1) := by zify [ha, hb]; nlinarith
  have h2 : (c - 1) * d ≤ c * (d - 1) := by zify [hc, hd]; nlinarith
  calc (a - 1) * b * (c - 1) * d
      = ((a - 1) * b) * ((c - 1) * d) := by ring
    _ ≤ (a * (b - 1)) * (c * (d - 1)) := Nat.mul_le_mul h1 h2
    _ = a * (b - 1) * c * (d - 1) := by ring

private lemma no_two_prime_factors (m : ℕ) (hm_odd : Odd m)
    (hge29 : ∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hcard : m.primeFactors.card = 2) : False := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm_odd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have h26sig : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hm0)
    have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
    omega
  obtain ⟨p0, q0, hpq0, hpf0⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨p, q, hpq, hpf, hlt⟩ : ∃ p q : ℕ, p ≠ q ∧ m.primeFactors = {p, q} ∧ p < q := by
    rcases lt_trichotomy p0 q0 with h | rfl | h
    · exact ⟨p0, q0, hpq0, hpf0, h⟩
    · exact absurd rfl hpq0
    · exact ⟨q0, p0, hpq0.symm, by rw [hpf0, Finset.pair_comm], h⟩
  have hp_mem : p ∈ m.primeFactors := hpf ▸ Finset.mem_insert_self p {q}
  have hq_mem : q ∈ m.primeFactors := hpf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
  have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
  have hp29 : 29 ≤ p := hge29 p hp hpd
  have hq29 : 29 ≤ q := hge29 q hq hqd
  have hq_odd : Odd q := (Nat.odd_iff.mpr (by
    have := hq.eq_two_or_odd; omega))
  let e := m.factorization p
  let f := m.factorization q
  have he1 : 1 ≤ e := (hp.dvd_iff_one_le_factorization hm0).mp hpd
  have hf1 : 1 ≤ f := (hq.dvd_iff_one_le_factorization hm0).mp hqd
  have hm_eq : m = p ^ e * q ^ f := by
    have hprod := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hpq] at hprod
    exact hprod.symm
  have hcop : Nat.Coprime (p ^ (2 * e)) (q ^ (2 * f)) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow (2 * e) (2 * f)
  have hmsq : m ^ 2 = p ^ (2 * e) * q ^ (2 * f) := by rw [hm_eq]; ring
  have hsig_split : sigma 1 (m ^ 2) = sigma 1 (p ^ (2 * e)) * sigma 1 (q ^ (2 * f)) := by
    rw [hmsq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hp_lt := prime_pow_sigma_lt hp he1
  have hq_lt := prime_pow_sigma_lt hq hf1
  have hupper_sig : (p - 1) * (q - 1) * sigma 1 (m ^ 2) < p * q * m ^ 2 := by
    calc (p - 1) * (q - 1) * sigma 1 (m ^ 2)
        = ((p - 1) * sigma 1 (p ^ (2 * e))) * ((q - 1) * sigma 1 (q ^ (2 * f))) := by
          rw [hsig_split]; ring
      _ < (p * p ^ (2 * e)) * (q * q ^ (2 * f)) :=
          Nat.mul_lt_mul'' hp_lt hq_lt
      _ = p * q * m ^ 2 := by rw [hmsq]; ring
  have hupper : (p - 27) * (q - 27) ≤ 702 := by
    by_contra hbig
    have hbig' : 703 ≤ (p - 27) * (q - 27) := by omega
    have h27 : 26 * p * q + 1 ≤ 27 * (p - 1) * (q - 1) := by
      zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 27 ≤ p by omega, show 27 ≤ q by omega] at hbig' ⊢
      nlinarith
    have hm_ge : p * q ≤ m := by
      rw [hm_eq]
      exact Nat.mul_le_mul (Nat.le_self_pow (by omega) p) (Nat.le_self_pow (by omega) q)
    have hpq_lt : (p - 1) * (q - 1) < p * q := by
      zify [hp.one_le, hq.one_le]
      nlinarith only [hp.pos, hq.pos]
    have hm_le_m2 : m ≤ m ^ 2 := by nlinarith only [hm_pos]
    have hpq_lt_m2 : (p - 1) * (q - 1) < m ^ 2 :=
      lt_of_lt_of_le hpq_lt (le_trans hm_ge hm_le_m2)
    have h1 : 26 * ((p - 1) * (q - 1) * sigma 1 (m ^ 2)) < 26 * (p * q * m ^ 2) :=
      Nat.mul_lt_mul_of_pos_left hupper_sig (by decide)
    have h2 : 26 * ((p - 1) * (q - 1) * sigma 1 (m ^ 2)) =
        (p - 1) * (q - 1) * (27 * m ^ 2 - 1) := by rw [← h26sig]; ring
    rw [h2] at h1
    have hge_m2 : 1 ≤ 27 * m ^ 2 := by
      have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
      omega
    zify [hp.one_le, hq.one_le, hge_m2] at h1 h27 hpq_lt_m2
    nlinarith only [h1, h27, hpq_lt_m2]
  have hp_lo := prime_pow_sigma_lower hp he1
  have hq_lo := prime_pow_sigma_lower hq hf1
  have hlower_sig : (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * m ^ 2 ≤ p ^ 2 * q ^ 2 * sigma 1 (m ^ 2) := by
    calc (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * m ^ 2
        = ((p ^ 2 + p + 1) * p ^ (2 * e)) * ((q ^ 2 + q + 1) * q ^ (2 * f)) := by
          rw [hmsq]; ring
      _ ≤ (p ^ 2 * sigma 1 (p ^ (2 * e))) * (q ^ 2 * sigma 1 (q ^ (2 * f))) :=
          Nat.mul_le_mul hp_lo hq_lo
      _ = p ^ 2 * q ^ 2 * sigma 1 (m ^ 2) := by rw [hsig_split]; ring
  have hlower : 26 * (p ^ 2 + p + 1) * (q ^ 2 + q + 1) < 27 * p ^ 2 * q ^ 2 := by
    have hm2_pos : 0 < m ^ 2 := pow_pos hm_pos 2
    have hpq_pos : 0 < p ^ 2 * q ^ 2 := Nat.mul_pos (pow_pos hp.pos 2) (pow_pos hq.pos 2)
    have h1 : 26 * (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * m ^ 2 ≤
        p ^ 2 * q ^ 2 * (27 * m ^ 2 - 1) := by
      have hmul := Nat.mul_le_mul_left 26 hlower_sig
      have hrhs : 26 * (p ^ 2 * q ^ 2 * sigma 1 (m ^ 2)) = p ^ 2 * q ^ 2 * (27 * m ^ 2 - 1) := by
        rw [← h26sig]; ring
      have hlhs : 26 * ((p ^ 2 + p + 1) * (q ^ 2 + q + 1) * m ^ 2) =
          26 * (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * m ^ 2 := by ring
      rwa [hlhs, hrhs] at hmul
    have h2 : p ^ 2 * q ^ 2 * (27 * m ^ 2 - 1) < p ^ 2 * q ^ 2 * (27 * m ^ 2) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpq_pos
    exact Nat.lt_of_mul_lt_mul_right ((h1.trans_lt h2).trans_eq (by ring))
  have hq_odd_val : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  by_cases hp53 : 53 ≤ p
  · have hq55 : 55 ≤ q := by omega
    zify [show 27 ≤ p by omega, show 27 ≤ q by omega] at hupper
    nlinarith only [hp53, hq55, hupper]
  have hp_lt53 : p ≤ 52 := by omega
  by_cases hp29_eq : p = 29
  · subst hp29_eq
    have hq_le378 : q ≤ 378 := by omega
    have hq_ge373 : 373 ≤ q := by
      by_contra hlt373
      have hle372 : q ≤ 372 := by omega
      nlinarith only [hle372, hlower]
    have hq_eq : q = 373 := by
      interval_cases q <;> first | rfl | (exfalso; norm_num at hq)
    subst hq_eq
    by_cases he2 : 2 ≤ e
    · have h29_4 := prime_pow_29_sigma_lower4 he2
      have hm2_pos : 0 < m ^ 2 := pow_pos hm_pos 2
      have hcomb : 26 * 732541 * 139503 * m ^ 2 ≤
          29 ^ 4 * 373 ^ 2 * (27 * m ^ 2 - 1) := by
        calc 26 * 732541 * 139503 * m ^ 2
            = 26 * (732541 * 29 ^ (2 * e)) * ((373 ^ 2 + 373 + 1) * 373 ^ (2 * f)) := by
              rw [hmsq]; ring
          _ ≤ 26 * (29 ^ 4 * sigma 1 (29 ^ (2 * e))) * (373 ^ 2 * sigma 1 (373 ^ (2 * f))) := by
              have h1 := Nat.mul_le_mul h29_4 hq_lo
              have h2 := Nat.mul_le_mul_left 26 h1
              convert h2 using 1 <;> ring
          _ = 29 ^ 4 * 373 ^ 2 * (26 * sigma 1 (m ^ 2)) := by rw [hsig_split]; ring
          _ = 29 ^ 4 * 373 ^ 2 * (27 * m ^ 2 - 1) := by rw [h26sig]
      have hle_strict : 29 ^ 4 * 373 ^ 2 * (27 * m ^ 2 - 1) < 29 ^ 4 * 373 ^ 2 * (27 * m ^ 2) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      have h1 : 26 * 732541 * 139503 * m ^ 2 < 27 * 29 ^ 4 * 373 ^ 2 * m ^ 2 := by
        calc 26 * 732541 * 139503 * m ^ 2
            ≤ 29 ^ 4 * 373 ^ 2 * (27 * m ^ 2 - 1) := hcomb
          _ < 29 ^ 4 * 373 ^ 2 * (27 * m ^ 2) := hle_strict
          _ = 27 * 29 ^ 4 * 373 ^ 2 * m ^ 2 := by ring
      have hcmp : 27 * 29 ^ 4 * 373 ^ 2 < 26 * 732541 * 139503 := by norm_num
      have h2 : 27 * 29 ^ 4 * 373 ^ 2 * m ^ 2 < 26 * 732541 * 139503 * m ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hcmp hm2_pos
      exact h1.not_ge h2.le
    · have he_eq1 : e = 1 := by omega
      have h29_exact : sigma 1 (29 ^ (2 * e)) = 871 := by
        rw [he_eq1, mul_one, sigma_one_apply_prime_pow (by decide : Nat.Prime 29)]
        norm_num [Finset.sum_range_succ]
      have hq373_lt := prime_pow_sigma_lt hq hf1
      have hupper_29 : 26 * 871 * 372 * sigma 1 (373 ^ (2 * f)) * 29 ^ 2 <
          26 * 871 * 373 * m ^ 2 := by
        calc 26 * 871 * 372 * sigma 1 (373 ^ (2 * f)) * 29 ^ 2
            = 26 * 871 * 29 ^ 2 * ((373 - 1) * sigma 1 (373 ^ (2 * f))) := by ring
          _ < 26 * 871 * 29 ^ 2 * (373 * 373 ^ (2 * f)) :=
              Nat.mul_lt_mul_of_pos_left hq373_lt (by decide)
          _ = 26 * 871 * 373 * (29 ^ (2 * 1) * 373 ^ (2 * f)) := by ring
          _ = 26 * 871 * 373 * m ^ 2 := by rw [← he_eq1, ← hmsq]
      have hlhs_eq : 26 * 871 * 372 * sigma 1 (373 ^ (2 * f)) * 29 ^ 2 =
          372 * 29 ^ 2 * (27 * m ^ 2 - 1) := by
        calc 26 * 871 * 372 * sigma 1 (373 ^ (2 * f)) * 29 ^ 2
            = 372 * 29 ^ 2 * (26 * (sigma 1 (29 ^ (2 * e)) * sigma 1 (373 ^ (2 * f)))) := by
              rw [h29_exact]; ring
          _ = 372 * 29 ^ 2 * (27 * m ^ 2 - 1) := by rw [← hsig_split, h26sig]
      rw [hlhs_eq] at hupper_29
      have hm_ge : 29 * 373 ≤ m := by
        rw [hm_eq]
        exact Nat.mul_le_mul (Nat.le_self_pow (by omega) 29) (Nat.le_self_pow (by omega) 373)
      have hm2_ge : 29 ^ 2 * 373 ^ 2 ≤ m ^ 2 := by nlinarith only [hm_ge]
      zify [show 1 ≤ 27 * m ^ 2 by omega] at hupper_29
      nlinarith only [hupper_29, hm2_ge]
  · have hp_odd : Odd p := (Nat.odd_iff.mpr (by have := hp.eq_two_or_odd; omega))
    have hp30 : p ≠ 30 := by rintro rfl; norm_num at hp
    have hp_ge31 : 31 ≤ p := by omega
    have hp_cases : p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 := by
      interval_cases p <;> first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        | (exfalso; norm_num at hp)
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl
    · norm_num at hupper hlower
      have hqle : q ≤ 201 := by omega
      nlinarith only [hlower, hqle]
    · norm_num at hupper hlower
      have hqle : q ≤ 97 := by omega
      nlinarith only [hlower, hqle]
    · norm_num at hupper hlower
      have hqle : q ≤ 77 := by omega
      nlinarith only [hlower, hqle]
    · norm_num at hupper hlower
      have hqle : q ≤ 70 := by omega
      nlinarith only [hlower, hqle]
    · norm_num at hupper hlower
      have hqle : q ≤ 62 := by omega
      nlinarith only [hlower, hqle]

private lemma no_three_prime_factors_ge79 (m : ℕ) (hm_odd : Odd m)
    (hge79 : ∀ p : ℕ, p.Prime → p ∣ m → 79 ≤ p)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hcard : m.primeFactors.card = 3) : False := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm_odd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hgt1 : 1 < m := by
    have hne := Finset.card_pos.mp (by omega : 0 < m.primeFactors.card)
    obtain ⟨p, hp⟩ := hne
    exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp).one_lt
      (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hp))
  have h26sig : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hm0)
    have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
    omega
  have hcomb : (∏ p ∈ m.primeFactors, (p - 1)) * (27 * m ^ 2 - 1) <
      26 * (∏ p ∈ m.primeFactors, p) * m ^ 2 := by
    have hsig := prod_primeFactors_sigma_lt m hgt1
    have hmul := Nat.mul_lt_mul_of_pos_left hsig (by decide : 0 < 26)
    have hlhs : 26 * ((∏ p ∈ m.primeFactors, (p - 1)) * sigma 1 (m ^ 2)) =
        (∏ p ∈ m.primeFactors, (p - 1)) * (26 * sigma 1 (m ^ 2)) := by ring
    have hrhs : 26 * ((∏ p ∈ m.primeFactors, p) * m ^ 2) =
        26 * (∏ p ∈ m.primeFactors, p) * m ^ 2 := by ring
    rw [hlhs, hrhs, h26sig] at hmul
    exact hmul
  have hlen : (m.primeFactors.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, hcard]
  have hnd : (m.primeFactors.sort (· ≤ ·)).Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : (m.primeFactors.sort (· ≤ ·)).Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  have hmem_p : ∀ x ∈ m.primeFactors.sort (· ≤ ·), x.Prime ∧ 79 ≤ x := fun x hx => by
    have hx' : x ∈ m.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
    exact ⟨Nat.prime_of_mem_primeFactors hx', hge79 x (Nat.prime_of_mem_primeFactors hx')
      (Nat.dvd_of_mem_primeFactors hx')⟩
  rcases hL : m.primeFactors.sort (· ≤ ·) with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem_p <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try omega
  obtain ⟨hp0, h79_0⟩ := hmem_p p0 (by simp)
  obtain ⟨hp1, _⟩ := hmem_p p1 (by simp)
  obtain ⟨hp2, _⟩ := hmem_p p2 (by simp)
  have hlt01 : p0 < p1 := by
    have hnd01 : p0 ≠ p1 := by
      have := (List.nodup_cons.mp hnd).1
      exact fun h => this (by simp [h])
    have hle01 : p0 ≤ p1 := (List.pairwise_cons.mp hsorted).1 p1 (by simp)
    omega
  have hlt12 : p1 < p2 := by
    have hnd12 : p1 ≠ p2 := by
      have := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
      exact fun h => this (by simp [h])
    have hle12 : p1 ≤ p2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp)
    omega
  have h83_1 : 83 ≤ p1 := by
    by_contra hlt
    have : p1 = 80 ∨ p1 = 81 ∨ p1 = 82 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num at hp1
  have h89_2 : 89 ≤ p2 := by
    by_contra hlt
    have : p2 = 84 ∨ p2 = 85 ∨ p2 = 86 ∨ p2 = 87 ∨ p2 = 88 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp2
  have hpf_eq : m.primeFactors = {p0, p1, p2} := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·), hL]
    ext x; simp
  have hp0_nin : p0 ∉ ({p1, p2} : Finset ℕ) := by simp [hlt01.ne, (hlt01.trans hlt12).ne]
  have hp1_nin : p1 ∉ ({p2} : Finset ℕ) := by simp [hlt12.ne]
  have hprod1 : (∏ p ∈ m.primeFactors, p) = p0 * p1 * p2 := by
    rw [hpf_eq, Finset.prod_insert hp0_nin, Finset.prod_insert hp1_nin, Finset.prod_singleton]
    ring
  have hprod2 : (∏ p ∈ m.primeFactors, (p - 1)) = (p0 - 1) * (p1 - 1) * (p2 - 1) := by
    rw [hpf_eq, Finset.prod_insert hp0_nin, Finset.prod_insert hp1_nin, Finset.prod_singleton]
    ring
  rw [hprod1, hprod2] at hcomb
  have hr1 := ratio_mono (by decide : 1 ≤ 79) hp0.one_lt.le h79_0 (by decide : 1 ≤ 83) hp1.one_lt.le h83_1
  have hr2 : (79 - 1) * p0 * (83 - 1) * p1 * ((89 - 1) * p2) ≤
      79 * (p0 - 1) * 83 * (p1 - 1) * (89 * (p2 - 1)) :=
    Nat.mul_le_mul hr1 (by zify [hp2.one_lt.le]; nlinarith)
  have hratio : 78 * 82 * 88 * (p0 * p1 * p2) ≤ 79 * 83 * 89 * ((p0 - 1) * (p1 - 1) * (p2 - 1)) := by
    linarith [show 78 * 82 * 88 * (p0 * p1 * p2) = (79 - 1) * p0 * (83 - 1) * p1 * ((89 - 1) * p2) by ring,
              show 79 * 83 * 89 * ((p0 - 1) * (p1 - 1) * (p2 - 1)) = 79 * (p0 - 1) * 83 * (p1 - 1) * (89 * (p2 - 1)) by ring]
  have hm_ge : p0 * p1 * p2 ≤ m := by
    rw [← hprod1]
    exact Nat.le_of_dvd hm_pos (Nat.prod_primeFactors_dvd m)
  have hlt_P : (p0 - 1) * (p1 - 1) * (p2 - 1) < p0 * p1 * p2 := by
    have h0 : p0 - 1 < p0 := by omega
    have h1' : p1 - 1 < p1 := by omega
    have h2' : p2 - 1 < p2 := by omega
    exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h0 h1') h2'
  have hP_lo : 79 * 83 * 89 ≤ p0 * p1 * p2 :=
    Nat.mul_le_mul (Nat.mul_le_mul h79_0 h83_1) h89_2
  have hm_sq_gt : 79 * 83 * 89 * ((p0 - 1) * (p1 - 1) * (p2 - 1)) < 23998 * (p0 * p1 * p2) * m ^ 2 := by
    have hm_lo : 79 * 83 * 89 ≤ m := hP_lo.trans hm_ge
    have h1' : 79 * 83 * 89 < 23998 * m ^ 2 := by
      have : 79 * 83 * 89 ≤ m ^ 2 := hm_lo.trans (Nat.le_self_pow (by decide) m)
      omega
    calc 79 * 83 * 89 * ((p0 - 1) * (p1 - 1) * (p2 - 1))
        < (23998 * m ^ 2) * (p0 * p1 * p2) := Nat.mul_lt_mul'' h1' hlt_P
      _ = 23998 * (p0 * p1 * p2) * m ^ 2 := by ring
  have h1 := Nat.mul_lt_mul_of_pos_left hcomb (by decide : 0 < 79 * 83 * 89)
  have h27 : 26 * (79 * 83 * 89) * (p0 * p1 * p2) + 23998 * (p0 * p1 * p2) ≤
      27 * (79 * 83 * 89) * ((p0 - 1) * (p1 - 1) * (p2 - 1)) := by
    calc 26 * (79 * 83 * 89) * (p0 * p1 * p2) + 23998 * (p0 * p1 * p2)
        = 27 * (78 * 82 * 88 * (p0 * p1 * p2)) := by ring
      _ ≤ 27 * (79 * 83 * 89 * ((p0 - 1) * (p1 - 1) * (p2 - 1))) := Nat.mul_le_mul_left 27 hratio
      _ = 27 * (79 * 83 * 89) * ((p0 - 1) * (p1 - 1) * (p2 - 1)) := by ring
  have h27m : 26 * (79 * 83 * 89) * (p0 * p1 * p2) * m ^ 2 + 23998 * (p0 * p1 * p2) * m ^ 2 ≤
      27 * (79 * 83 * 89) * ((p0 - 1) * (p1 - 1) * (p2 - 1)) * m ^ 2 := by
    calc 26 * (79 * 83 * 89) * (p0 * p1 * p2) * m ^ 2 + 23998 * (p0 * p1 * p2) * m ^ 2
        = (26 * (79 * 83 * 89) * (p0 * p1 * p2) + 23998 * (p0 * p1 * p2)) * m ^ 2 := by ring
      _ ≤ 27 * (79 * 83 * 89) * ((p0 - 1) * (p1 - 1) * (p2 - 1)) * m ^ 2 :=
          Nat.mul_le_mul_right (m ^ 2) h27
  have h1' : 27 * (79 * 83 * 89) * ((p0 - 1) * (p1 - 1) * (p2 - 1)) * m ^ 2 <
      26 * (79 * 83 * 89) * (p0 * p1 * p2) * m ^ 2 + 79 * 83 * 89 * ((p0 - 1) * (p1 - 1) * (p2 - 1)) := by
    have hge1 : 1 ≤ 27 * m ^ 2 :=
      le_trans (by decide) (Nat.le_mul_of_pos_right 27 (pow_pos hm_pos 2))
    zify [hge1] at h1 ⊢
    linarith only [h1]
  linarith only [h27m, h1', hm_sq_gt]

/-- Three-prime-factor cofactors in `3 || b`, always having a prime factor at most `73`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 3 →
    (∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 73) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Cofactors in `3 || b` with at least four distinct prime factors. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hm_odd hm_nt hge29 heq
  have hm_card2 : 2 ≤ m.primeFactors.card := Finset.one_lt_card.mpr hm_nt
  have h13 : 13 ∣ m ^ 2 - 1 := ⟨2 * (sigma 1 (m ^ 2) - m ^ 2), by omega⟩
  have h4 : 4 ∣ sigma 1 (m ^ 2) - m ^ 2 := by
    obtain ⟨k, hk⟩ := hm_odd
    have hmsq8 : (m ^ 2 - 1) % 8 = 0 := by
      have hm2 : m ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
      have heven : 2 ∣ k * (k + 1) := by
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
        · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hk0) (k + 1)
        · exact dvd_mul_of_dvd_right (by omega) k
      obtain ⟨t, ht⟩ := heven
      rw [hm2, ht]
      omega
    exact Nat.dvd_of_mod_eq_zero (by omega : (sigma 1 (m ^ 2) - m ^ 2) % 4 = 0)
  by_cases hc2 : m.primeFactors.card = 2
  · exact no_two_prime_factors m hm_odd hge29 heq hc2
  · by_cases hc3 : m.primeFactors.card = 3
    · by_cases h73 : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 73
      · exact h1 m hm_odd hc3 hge29 h73 h13 h4 heq
      · push Not at h73
        have h79 : ∀ p : ℕ, p.Prime → p ∣ m → 79 ≤ p := by
          intro p hp hpd
          have hge74 : 74 ≤ p := Nat.succ_le_of_lt (h73 p hp hpd)
          by_contra hlt79
          have : p = 74 ∨ p = 75 ∨ p = 76 ∨ p = 77 ∨ p = 78 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp
        exact no_three_prime_factors_ge79 m hm_odd h79 heq hc3
    · exact h2 m hm_odd (by omega) hge29 h13 h4 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1

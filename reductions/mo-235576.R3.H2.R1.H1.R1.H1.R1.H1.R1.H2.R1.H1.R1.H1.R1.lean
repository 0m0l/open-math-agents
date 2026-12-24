import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Classification of `¬ 7 ∣ b ∧ ¬ 11 ∣ b` (`25 ∣ b`, `¬ 3 ∣ b`, `ω(b) = 5`) into 9 exact prime-factor sets with `125 ∣ b`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1`:
1. In `13 ∣ b ∧ 17 ∣ b`, eliminates `p3 ∈ {19, 23, 37, 43}` and `p3 ≥ 47`, forcing `p4 ∈ {149, 151}`
   for `p3 = 29`, `p4 = 113` for `p3 = 31`, and `p4 = 59` for `p3 = 41` (4 exact tuples).
2. In `13 ∣ b ∧ 19 ∣ b ∧ ¬ 17 ∣ b`, eliminates `p3 ∈ {29, 31, 37}` and `p3 ≥ 43`, forcing
   `p4 ∈ {251, 257, 263}` for `p3 = 23` and `p4 = 43` for `p3 = 41` (4 exact tuples).
3. On all 9 resulting tuples (including `{5, 17, 19, 29, 31}`), eliminates `b.factorization 5 = 2`
   via `(781 / 625) * ∏_{i≥1} p_i / (p_i - 1) < 3 / 2`, proving `125 ∣ b`.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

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

private lemma upper_prod_ratio {b : ℕ} (hb : 1 < b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p) := by
  set P := ∏ p ∈ b.primeFactors, p
  set Q := ∏ p ∈ b.primeFactors, (p - 1)
  have hlt_sig := prod_primeFactors_sigma_lt b hb
  have h1 : Q * (3 * b ^ 2 - 1) < 2 * P * b ^ 2 := by
    calc Q * (3 * b ^ 2 - 1) = Q * (2 * sigma 1 (b ^ 2)) := by rw [heq]
      _ = 2 * (Q * sigma 1 (b ^ 2)) := by ring
      _ < 2 * (P * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt_sig (by decide)
      _ = 2 * P * b ^ 2 := by ring
  have hb_pos : 0 < b := by omega
  have hP_le : P ≤ b := Nat.le_of_dvd hb_pos (Nat.prod_primeFactors_dvd b)
  have hQ_lt_P : Q < P := by
    have hp := Nat.minFac_prime hb.ne'
    have hmem : b.minFac ∈ b.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd b, hb_pos.ne'⟩
    have hrest_pos : 0 < ∏ q ∈ b.primeFactors.erase b.minFac, q :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos
    have hrest_le : ∏ q ∈ b.primeFactors.erase b.minFac, (q - 1) ≤
        ∏ q ∈ b.primeFactors.erase b.minFac, q :=
      Finset.prod_le_prod' fun q _ => Nat.sub_le q 1
    have hlt1 : b.minFac - 1 < b.minFac := Nat.sub_lt hp.pos Nat.one_pos
    calc Q = (b.minFac - 1) * ∏ q ∈ b.primeFactors.erase b.minFac, (q - 1) :=
          (Finset.mul_prod_erase b.primeFactors (fun q => q - 1) hmem).symm
      _ ≤ (b.minFac - 1) * ∏ q ∈ b.primeFactors.erase b.minFac, q :=
          Nat.mul_le_mul_left _ hrest_le
      _ < b.minFac * ∏ q ∈ b.primeFactors.erase b.minFac, q :=
          Nat.mul_lt_mul_of_pos_right hlt1 hrest_pos
      _ = P := Finset.mul_prod_erase b.primeFactors id hmem
  have hb_le_b2 : b ≤ b ^ 2 := by nlinarith only [hb_pos]
  have hQ_lt_b2 : Q < b ^ 2 := lt_of_lt_of_le hQ_lt_P (le_trans hP_le hb_le_b2)
  by_contra hbad
  have hge : 2 * P + 1 ≤ 3 * Q := Nat.succ_le_of_lt (Nat.lt_of_not_ge hbad)
  have hge_b : 2 * P * b ^ 2 + b ^ 2 ≤ 3 * Q * b ^ 2 := by
    have hmul := Nat.mul_le_mul_right (b ^ 2) hge
    linarith only [hmul]
  have hge_b2 : 1 ≤ 3 * b ^ 2 :=
    le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (pow_pos hb_pos 2))
  have hdiff : Q * (3 * b ^ 2 - 1) + Q = 3 * Q * b ^ 2 := by
    zify [hge_b2]
    ring
  linarith only [h1, hge_b, hdiff, hQ_lt_b2]

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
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
    calc _ = ∑ i ∈ ({2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ), p ^ i := by
            rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]; ring
      _ ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i := Finset.sum_le_sum_of_subset hsub
  have hmul := Nat.mul_le_mul_left (p ^ 2) hsum
  have hp2 : p ^ 2 * p ^ (2 * e - 2) = p ^ (2 * e) := by
    rw [← pow_add, show 2 + (2 * e - 2) = 2 * e by omega]
  have hp1 : p ^ 2 * p ^ (2 * e - 1) = p * p ^ (2 * e) := by
    rw [← pow_add, ← pow_succ', show 2 + (2 * e - 1) = 2 * e + 1 by omega]
  calc (p ^ 2 + p + 1) * p ^ (2 * e)
      = p ^ 2 * (p ^ (2 * e - 2) + p ^ (2 * e - 1) + p ^ (2 * e)) := by
        rw [mul_add, mul_add, hp2, hp1]; ring
    _ ≤ p ^ 2 * ∑ i ∈ Finset.range (2 * e + 1), p ^ i := hmul

private lemma lower_e1_of_le (K : ℕ) {p e : ℕ} (hp : p.Prime) (hle : p ≤ K) (he : 1 ≤ e) :
    (K ^ 2 + K + 1) * p ^ (2 * e) ≤ K ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h1 : K * p ^ 2 ≤ K ^ 2 * p := by
    calc K * p ^ 2 = (K * p) * p := by ring
      _ ≤ (K * p) * K := Nat.mul_le_mul_left _ hle
      _ = K ^ 2 * p := by ring
  have h0 : p ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hle 2
  have hmono : (K ^ 2 + K + 1) * p ^ 2 ≤ K ^ 2 * (p ^ 2 + p + 1) := by linarith only [h1, h0]
  have hmul : (K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 2 ≤ (K ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by
    calc (K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 2
        = ((K ^ 2 + K + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (K ^ 2 * (p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = K ^ 2 * ((p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ K ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ (prime_pow_sigma_lower2 hp he)
      _ = (K ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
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
  have hsum : p ^ (2 * e - 4) + p ^ (2 * e - 3) + p ^ (2 * e - 2) +
      p ^ (2 * e - 1) + p ^ (2 * e) ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i := by
    calc _ = ∑ i ∈ ({2 * e - 4, 2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ), p ^ i := by
            rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
              Finset.sum_insert h4, Finset.sum_singleton]; ring
      _ ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i := Finset.sum_le_sum_of_subset hsub
  have hmul := Nat.mul_le_mul_left (p ^ 4) hsum
  have hp4 : p ^ 4 * p ^ (2 * e - 4) = p ^ (2 * e) := by
    rw [← pow_add, show 4 + (2 * e - 4) = 2 * e by omega]
  have hp3 : p ^ 4 * p ^ (2 * e - 3) = p * p ^ (2 * e) := by
    rw [← pow_add, ← pow_succ', show 4 + (2 * e - 3) = 2 * e + 1 by omega]
  have hp2 : p ^ 4 * p ^ (2 * e - 2) = p ^ 2 * p ^ (2 * e) := by
    rw [← pow_add, ← pow_add, show 4 + (2 * e - 2) = 2 + 2 * e by omega]
  have hp1 : p ^ 4 * p ^ (2 * e - 1) = p ^ 3 * p ^ (2 * e) := by
    rw [← pow_add, ← pow_add, show 4 + (2 * e - 1) = 3 + 2 * e by omega]
  calc (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e)
      = p ^ 4 * (p ^ (2 * e - 4) + p ^ (2 * e - 3) + p ^ (2 * e - 2) +
          p ^ (2 * e - 1) + p ^ (2 * e)) := by
        rw [mul_add, mul_add, mul_add, mul_add, hp4, hp3, hp2, hp1]; ring
    _ ≤ p ^ 4 * ∑ i ∈ Finset.range (2 * e + 1), p ^ i := hmul

private lemma lower_e2_of_le (K : ℕ) {p e : ℕ} (hp : p.Prime) (hle : p ≤ K) (he : 2 ≤ e) :
    (K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ (2 * e) ≤ K ^ 4 * sigma 1 (p ^ (2 * e)) := by
  have h3 : K ^ 3 * p ^ 4 ≤ K ^ 4 * p ^ 3 := by
    calc K ^ 3 * p ^ 4 = (K ^ 3 * p ^ 3) * p := by ring
      _ ≤ (K ^ 3 * p ^ 3) * K := Nat.mul_le_mul_left _ hle
      _ = K ^ 4 * p ^ 3 := by ring
  have h2 : K ^ 2 * p ^ 4 ≤ K ^ 4 * p ^ 2 := by
    have hpk := Nat.pow_le_pow_left hle 2
    calc K ^ 2 * p ^ 4 = (K ^ 2 * p ^ 2) * p ^ 2 := by ring
      _ ≤ (K ^ 2 * p ^ 2) * K ^ 2 := Nat.mul_le_mul_left _ hpk
      _ = K ^ 4 * p ^ 2 := by ring
  have h1 : K * p ^ 4 ≤ K ^ 4 * p := by
    have hpk := Nat.pow_le_pow_left hle 3
    calc K * p ^ 4 = (K * p) * p ^ 3 := by ring
      _ ≤ (K * p) * K ^ 3 := Nat.mul_le_mul_left _ hpk
      _ = K ^ 4 * p := by ring
  have h0 : p ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left hle 4
  have hmono : (K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ 4 ≤
      K ^ 4 * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) := by linarith only [h3, h2, h1, h0]
  have hmul : (K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 4 ≤
      (K ^ 4 * sigma 1 (p ^ (2 * e))) * p ^ 4 := by
    calc (K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 4
        = ((K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ 4) * p ^ (2 * e) := by ring
      _ ≤ (K ^ 4 * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = K ^ 4 * ((p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ K ^ 4 * (p ^ 4 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ (prime_pow_sigma_lower4 hp he)
      _ = (K ^ 4 * sigma 1 (p ^ (2 * e))) * p ^ 4 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 4)

private lemma dvd_sigma_of_factorization_one {b p q : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hfa : b.factorization p = 1) (hq : q ∣ p ^ 2 + p + 1) : q ∣ sigma 1 (b ^ 2) := by
  let a := b.factorization p
  have ha1 : a = 1 := hfa
  let m := b / p ^ a
  have hbm : b = p ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd b p)).symm
  have hpnd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hb0
  have hcop : Nat.Coprime (p ^ a) m := Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpnd)
  have hcop2 : Nat.Coprime (p ^ (2 * a)) (m ^ 2) := by convert hcop.pow 2 2 using 1; ring
  have hbsq : b ^ 2 = p ^ (2 * a) * m ^ 2 := by
    conv_lhs => rw [hbm]
    ring
  have hsig : sigma 1 (b ^ 2) = sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2) := by
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  have hp2 : sigma 1 (p ^ (2 * a)) = p ^ 2 + p + 1 := by
    rw [ha1, mul_one, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hsig, hp2]
  exact dvd_mul_of_dvd_left hq _

private lemma sq_dvd_of_prime_dvd {b p q : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hpd : p ∣ b) (hns : ¬ q ∣ sigma 1 (b ^ 2)) (hq : q ∣ p ^ 2 + p + 1) : p ^ 2 ∣ b := by
  have he1 : 1 ≤ b.factorization p := (hp.dvd_iff_one_le_factorization hb0).mp hpd
  have he2 : 2 ≤ b.factorization p := by
    by_contra hlt
    exact hns (dvd_sigma_of_factorization_one hb0 hp (by omega) hq)
  exact dvd_trans (Nat.pow_dvd_pow p he2) (Nat.ordProj_dvd b p)

private lemma ratio_step {Q0 P0 Q P a p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hap : a ≤ p)
    (hprev : Q0 * P ≤ P0 * Q) :
    ((a - 1) * Q0) * (p * P) ≤ (a * P0) * ((p - 1) * Q) := by
  have h1 : (a - 1) * p ≤ a * (p - 1) := by zify [ha, hp]; nlinarith
  calc ((a - 1) * Q0) * (p * P)
      = ((a - 1) * p) * (Q0 * P) := by ring
    _ ≤ (a * (p - 1)) * (P0 * Q) := Nat.mul_le_mul h1 hprev
    _ = (a * P0) * ((p - 1) * Q) := by ring

private lemma elim_ratio5 (K0 K1 K2 K3 K4 : ℕ) {b p0 p1 p2 p3 p4 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hk0 : K0 ≤ p0) (hk1 : K1 ≤ p1) (hk2 : K2 ≤ p2) (hk3 : K3 ≤ p3) (hk4 : K4 ≤ p4)
    (hk0_1 : 1 ≤ K0) (hk1_1 : 1 ≤ K1) (hk2_1 : 1 ≤ K2) (hk3_1 : 1 ≤ K3) (hk4_1 : 1 ≤ K4)
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p4 * (p3 * (p2 * (p1 * (p0 * 1)))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (hgt : 2 * (K0 * K1 * K2 * K3 * K4) <
      3 * ((K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1))) : False := by
  have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
  have hr1 := ratio_step hk0_1 hp0.one_lt.le hk0 hr0
  have hr2 := ratio_step hk1_1 hp1.one_lt.le hk1 hr1
  have hr3 := ratio_step hk2_1 hp2.one_lt.le hk2 hr2
  have hr4 := ratio_step hk3_1 hp3.one_lt.le hk3 hr3
  have hr5 := ratio_step hk4_1 hp4.one_lt.le hk4 hr4
  set P := ∏ p ∈ b.primeFactors, p
  set Q := ∏ p ∈ b.primeFactors, (p - 1)
  have hrat : ((K4 - 1) * ((K3 - 1) * ((K2 - 1) * ((K1 - 1) * ((K0 - 1) * 1))))) * P ≤
      (K4 * (K3 * (K2 * (K1 * (K0 * 1))))) * Q := by
    rw [hP_eq, hQ_eq]
    exact hr5
  set Q0 := (K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1)
  set P0 := K0 * K1 * K2 * K3 * K4
  have hrat' : Q0 * P ≤ P0 * Q := by
    have hq_id : Q0 = (K4 - 1) * ((K3 - 1) * ((K2 - 1) * ((K1 - 1) * ((K0 - 1) * 1)))) := by ring
    have hp_id : P0 = K4 * (K3 * (K2 * (K1 * (K0 * 1)))) := by ring
    rw [hq_id, hp_id]; exact hrat
  have h1 : 3 * Q0 * P ≤ 3 * P0 * Q := by linarith only [hrat']
  have h2 : 3 * P0 * Q ≤ 2 * P0 * P := by
    have := Nat.mul_le_mul_left P0 hup
    linarith only [this]
  have h3 : 2 * P0 * P < 3 * Q0 * P := Nat.mul_lt_mul_of_pos_right hgt hP_pos
  linarith only [h1, h2, h3]

private lemma elim_5pow_fac {b p0 p1 p2 p3 p4 N0 D0 N1 D1 N2 D2 N3 D3 N4 D4 : ℕ}
    (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : b.primeFactors = {p0, p1, p2, p3, p4})
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : N0 * p0 ^ (2 * b.factorization p0) ≤ D0 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : N1 * p1 ^ (2 * b.factorization p1) ≤ D1 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : N2 * p2 ^ (2 * b.factorization p2) ≤ D2 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (hl3 : N3 * p3 ^ (2 * b.factorization p3) ≤ D3 * sigma 1 (p3 ^ (2 * b.factorization p3)))
    (hl4 : N4 * p4 ^ (2 * b.factorization p4) ≤ D4 * sigma 1 (p4 ^ (2 * b.factorization p4)))
    (hDpos : 0 < D0 * D1 * D2 * D3 * D4)
    (hbig : 3 * (D0 * D1 * D2 * D3 * D4) ≤ 2 * (N0 * N1 * N2 * N3 * N4)) : False := by
  set e0 := b.factorization p0
  set e1 := b.factorization p1
  set e2 := b.factorization p2
  set e3 := b.factorization p3
  set e4 := b.factorization p4
  have hb_eq : b = p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have hprod : b.factorization.prod (fun x k => x ^ k) =
        p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
          (h01.trans (h12.trans (h23.trans h34))).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
        Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
        Finset.prod_insert (by simp [h34.ne]), Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hcop01 : Nat.Coprime (p0 ^ e0) (p1 ^ e1) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp1).mpr h01.ne)
  have hcop02 : Nat.Coprime (p0 ^ e0) (p2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp2).mpr (h01.trans h12).ne)
  have hcop03 : Nat.Coprime (p0 ^ e0) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp3).mpr (h01.trans (h12.trans h23)).ne)
  have hcop04 : Nat.Coprime (p0 ^ e0) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp4).mpr (h01.trans (h12.trans (h23.trans h34))).ne)
  have hcop12 : Nat.Coprime (p1 ^ e1) (p2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp2).mpr h12.ne)
  have hcop13 : Nat.Coprime (p1 ^ e1) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp3).mpr (h12.trans h23).ne)
  have hcop14 : Nat.Coprime (p1 ^ e1) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp4).mpr (h12.trans (h23.trans h34)).ne)
  have hcop23 : Nat.Coprime (p2 ^ e2) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp2 hp3).mpr h23.ne)
  have hcop24 : Nat.Coprime (p2 ^ e2) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp2 hp4).mpr (h23.trans h34).ne)
  have hcop34 : Nat.Coprime (p3 ^ e3) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp3 hp4).mpr h34.ne)
  have hcop01_2 : Nat.Coprime (p0 ^ (2 * e0)) (p1 ^ (2 * e1)) := by convert hcop01.pow 2 2 using 1 <;> ring
  have hcop012_2 : Nat.Coprime (p0 ^ (2 * e0) * p1 ^ (2 * e1)) (p2 ^ (2 * e2)) := by
    have h := (Nat.coprime_mul_iff_left.mpr ⟨hcop02, hcop12⟩).pow 2 2
    convert h using 1 <;> ring
  have hcop0123_2 : Nat.Coprime (p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2)) (p3 ^ (2 * e3)) := by
    have h := (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop03, hcop13⟩, hcop23⟩).pow 2 2
    convert h using 1 <;> ring
  have hcop01234_2 : Nat.Coprime (p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3)) (p4 ^ (2 * e4)) := by
    have h := (Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop04, hcop14⟩, hcop24⟩, hcop34⟩).pow 2 2
    convert h using 1 <;> ring
  have hbsq : b ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4) := by
    rw [hb_eq]; ring
  have hsig : sigma 1 (b ^ 2) =
      sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) *
      sigma 1 (p2 ^ (2 * e2)) * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)) := by
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop01234_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop0123_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop012_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop01_2]
  have h01' := Nat.mul_le_mul hl0 hl1
  have h012' := Nat.mul_le_mul h01' hl2
  have h0123' := Nat.mul_le_mul h012' hl3
  have hprod := Nat.mul_le_mul h0123' hl4
  have hlow : (N0 * N1 * N2 * N3 * N4) * b ^ 2 ≤ (D0 * D1 * D2 * D3 * D4) * sigma 1 (b ^ 2) := by
    calc (N0 * N1 * N2 * N3 * N4) * b ^ 2
        = (N0 * p0 ^ (2 * e0)) * (N1 * p1 ^ (2 * e1)) * (N2 * p2 ^ (2 * e2)) *
            (N3 * p3 ^ (2 * e3)) * (N4 * p4 ^ (2 * e4)) := by rw [hbsq]; ring
      _ ≤ (D0 * sigma 1 (p0 ^ (2 * e0))) * (D1 * sigma 1 (p1 ^ (2 * e1))) *
            (D2 * sigma 1 (p2 ^ (2 * e2))) * (D3 * sigma 1 (p3 ^ (2 * e3))) *
            (D4 * sigma 1 (p4 ^ (2 * e4))) := hprod
      _ = (D0 * D1 * D2 * D3 * D4) * sigma 1 (b ^ 2) := by rw [hsig]; ring
  have h3D : 3 * (D0 * D1 * D2 * D3 * D4) * b ^ 2 ≤ 2 * (N0 * N1 * N2 * N3 * N4) * b ^ 2 :=
    Nat.mul_le_mul_right (b ^ 2) hbig
  have h2low : 2 * ((N0 * N1 * N2 * N3 * N4) * b ^ 2) ≤
      2 * ((D0 * D1 * D2 * D3 * D4) * sigma 1 (b ^ 2)) :=
    Nat.mul_le_mul_left 2 hlow
  have hlt : 2 * ((D0 * D1 * D2 * D3 * D4) * sigma 1 (b ^ 2)) <
      3 * (D0 * D1 * D2 * D3 * D4) * b ^ 2 := by
    have hD_sig : (D0 * D1 * D2 * D3 * D4) * (2 * sigma 1 (b ^ 2)) =
        (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2 - 1) := by rw [heq]
    have hD_lt : (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2 - 1) <
        (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2) := by
      have : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0)
      exact Nat.mul_lt_mul_of_pos_left (by omega) hDpos
    calc 2 * ((D0 * D1 * D2 * D3 * D4) * sigma 1 (b ^ 2))
        = (D0 * D1 * D2 * D3 * D4) * (2 * sigma 1 (b ^ 2)) := by ring
      _ = (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2 - 1) := hD_sig
      _ < (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2) := hD_lt
      _ = 3 * (D0 * D1 * D2 * D3 * D4) * b ^ 2 := by ring
  linarith only [h3D, h2low, hlt]

private lemma force_125_dvd {b K1 K2 K3 K4 : ℕ} (hb0 : b ≠ 0) (h25 : 25 ∣ b)
    (hk1 : Nat.Prime K1) (hk2 : Nat.Prime K2) (hk3 : Nat.Prime K3) (hk4 : Nat.Prime K4)
    (h51 : 5 < K1) (h12 : K1 < K2) (h23 : K2 < K3) (h34 : K3 < K4)
    (hpf : b.primeFactors = {5, K1, K2, K3, K4})
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hbig : 2 * (781 * K1 * K2 * K3 * K4) <
      3 * (625 * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1))) : 125 ∣ b := by
  have he0_2 : 2 ≤ b.factorization 5 := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h25
  by_contra hn125
  have hn3 : ¬ 3 ≤ b.factorization 5 := fun h =>
    hn125 (dvd_trans (Nat.pow_dvd_pow 5 h) (Nat.ordProj_dvd b 5))
  have he0 : b.factorization 5 = 2 := by omega
  set e1 := b.factorization K1
  set e2 := b.factorization K2
  set e3 := b.factorization K3
  set e4 := b.factorization K4
  have he1 : 1 ≤ e1 := (hk1.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  have he2 : 1 ≤ e2 := (hk2.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  have he3 : 1 ≤ e3 := (hk3.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  have he4 : 1 ≤ e4 := (hk4.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  have hb_eq : b = 5 ^ 2 * K1 ^ e1 * K2 ^ e2 * K3 ^ e3 * K4 ^ e4 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have hprod : b.factorization.prod (fun x k => x ^ k) =
        5 ^ b.factorization 5 * K1 ^ e1 * K2 ^ e2 * K3 ^ e3 * K4 ^ e4 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert (by simp [h51.ne, (h51.trans h12).ne, (h51.trans (h12.trans h23)).ne,
          (h51.trans (h12.trans (h23.trans h34))).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
        Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
        Finset.prod_insert (by simp [h34.ne]), Finset.prod_singleton]
      ring
    rw [← hfac, hprod, he0]
  have h5p : Nat.Prime 5 := by decide
  have hcop01 : Nat.Coprime (5 ^ 2) (K1 ^ e1) := Nat.Coprime.pow _ _ ((Nat.coprime_primes h5p hk1).mpr h51.ne)
  have hcop02 : Nat.Coprime (5 ^ 2) (K2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes h5p hk2).mpr (h51.trans h12).ne)
  have hcop03 : Nat.Coprime (5 ^ 2) (K3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes h5p hk3).mpr (h51.trans (h12.trans h23)).ne)
  have hcop04 : Nat.Coprime (5 ^ 2) (K4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes h5p hk4).mpr (h51.trans (h12.trans (h23.trans h34))).ne)
  have hcop12 : Nat.Coprime (K1 ^ e1) (K2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hk1 hk2).mpr h12.ne)
  have hcop13 : Nat.Coprime (K1 ^ e1) (K3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hk1 hk3).mpr (h12.trans h23).ne)
  have hcop14 : Nat.Coprime (K1 ^ e1) (K4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hk1 hk4).mpr (h12.trans (h23.trans h34)).ne)
  have hcop23 : Nat.Coprime (K2 ^ e2) (K3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hk2 hk3).mpr h23.ne)
  have hcop24 : Nat.Coprime (K2 ^ e2) (K4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hk2 hk4).mpr (h23.trans h34).ne)
  have hcop34 : Nat.Coprime (K3 ^ e3) (K4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hk3 hk4).mpr h34.ne)
  have hcop01_2 : Nat.Coprime (5 ^ 4) (K1 ^ (2 * e1)) := by convert hcop01.pow 2 2 using 1 <;> ring
  have hcop012_2 : Nat.Coprime (5 ^ 4 * K1 ^ (2 * e1)) (K2 ^ (2 * e2)) := by
    have h := (Nat.coprime_mul_iff_left.mpr ⟨hcop02, hcop12⟩).pow 2 2
    convert h using 1 <;> ring
  have hcop0123_2 : Nat.Coprime (5 ^ 4 * K1 ^ (2 * e1) * K2 ^ (2 * e2)) (K3 ^ (2 * e3)) := by
    have h := (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop03, hcop13⟩, hcop23⟩).pow 2 2
    convert h using 1 <;> ring
  have hcop01234_2 : Nat.Coprime (5 ^ 4 * K1 ^ (2 * e1) * K2 ^ (2 * e2) * K3 ^ (2 * e3)) (K4 ^ (2 * e4)) := by
    have h := (Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop04, hcop14⟩, hcop24⟩, hcop34⟩).pow 2 2
    convert h using 1 <;> ring
  have hbsq : b ^ 2 = 5 ^ 4 * K1 ^ (2 * e1) * K2 ^ (2 * e2) * K3 ^ (2 * e3) * K4 ^ (2 * e4) := by
    rw [hb_eq]; ring
  have hsig : sigma 1 (b ^ 2) =
      sigma 1 (5 ^ 4) * sigma 1 (K1 ^ (2 * e1)) *
      sigma 1 (K2 ^ (2 * e2)) * sigma 1 (K3 ^ (2 * e3)) * sigma 1 (K4 ^ (2 * e4)) := by
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop01234_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop0123_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop012_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop01_2]
  have hs5_4 : sigma 1 (5 ^ 4) = 781 := by
    rw [sigma_one_apply_prime_pow h5p]
    decide
  have h0 : 625 * sigma 1 (5 ^ 4) = 781 * 5 ^ 4 := by rw [hs5_4]; decide
  have hu1 := prime_pow_sigma_lt hk1 he1
  have hu2 := prime_pow_sigma_lt hk2 he2
  have hu3 := prime_pow_sigma_lt hk3 he3
  have hu4 := prime_pow_sigma_lt hk4 he4
  have hp12 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hu1.le)
    (Nat.mul_lt_mul_of_pos_left hu2 (Nat.mul_pos hk1.pos (pow_pos hk1.pos _)))
  have hp123 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hp12.le)
    (Nat.mul_lt_mul_of_pos_left hu3
      (Nat.mul_pos (Nat.mul_pos hk1.pos (pow_pos hk1.pos _)) (Nat.mul_pos hk2.pos (pow_pos hk2.pos _))))
  have hp1234 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hp123.le)
    (Nat.mul_lt_mul_of_pos_left hu4
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hk1.pos (pow_pos hk1.pos _))
        (Nat.mul_pos hk2.pos (pow_pos hk2.pos _))) (Nat.mul_pos hk3.pos (pow_pos hk3.pos _))))
  set D := 625 * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1)
  set N := 781 * K1 * K2 * K3 * K4
  have hup_mul : D * sigma 1 (b ^ 2) < N * b ^ 2 := by
    calc D * sigma 1 (b ^ 2)
        = (625 * sigma 1 (5 ^ 4)) * (((K1 - 1) * sigma 1 (K1 ^ (2 * e1))) *
            ((K2 - 1) * sigma 1 (K2 ^ (2 * e2))) * ((K3 - 1) * sigma 1 (K3 ^ (2 * e3))) *
            ((K4 - 1) * sigma 1 (K4 ^ (2 * e4)))) := by rw [hsig]; ring
      _ = (781 * 5 ^ 4) * (((K1 - 1) * sigma 1 (K1 ^ (2 * e1))) *
            ((K2 - 1) * sigma 1 (K2 ^ (2 * e2))) * ((K3 - 1) * sigma 1 (K3 ^ (2 * e3))) *
            ((K4 - 1) * sigma 1 (K4 ^ (2 * e4)))) := by rw [h0]
      _ < (781 * 5 ^ 4) * ((K1 * K1 ^ (2 * e1)) * (K2 * K2 ^ (2 * e2)) *
            (K3 * K3 ^ (2 * e3)) * (K4 * K4 ^ (2 * e4))) :=
          Nat.mul_lt_mul_of_pos_left hp1234 (by decide)
      _ = N * b ^ 2 := by rw [hbsq]; ring
  have h2up : D * (3 * b ^ 2 - 1) < 2 * N * b ^ 2 := by
    calc D * (3 * b ^ 2 - 1) = D * (2 * sigma 1 (b ^ 2)) := by rw [heq]
      _ = 2 * (D * sigma 1 (b ^ 2)) := by ring
      _ < 2 * (N * b ^ 2) := Nat.mul_lt_mul_of_pos_left hup_mul (by decide)
      _ = 2 * N * b ^ 2 := by ring
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb2_pos : 0 < b ^ 2 := pow_pos hb_pos 2
  have hD_lt_b2 : D < b ^ 2 := by
    have hD_le_5 : D ≤ 625 * K1 * K2 * K3 * K4 := by
      have hk1' : K1 - 1 ≤ K1 := Nat.sub_le K1 1
      have hk2' : K2 - 1 ≤ K2 := Nat.sub_le K2 1
      have hk3' : K3 - 1 ≤ K3 := Nat.sub_le K3 1
      have hk4' : K4 - 1 ≤ K4 := Nat.sub_le K4 1
      have hm1 := Nat.mul_le_mul_left 625 hk1'
      have hm2 := Nat.mul_le_mul hm1 hk2'
      have hm3 := Nat.mul_le_mul hm2 hk3'
      have hm4 := Nat.mul_le_mul hm3 hk4'
      dsimp [D]; exact hm4
    have h625 : 625 * K1 * K2 * K3 * K4 < 5 ^ 4 * K1 ^ (2 * e1) * K2 ^ (2 * e2) * K3 ^ (2 * e3) * K4 ^ (2 * e4) := by
      have hp1 : K1 ≤ K1 ^ (2 * e1) := le_self_pow₀ hk1.one_lt.le (by omega)
      have hp2 : K2 ≤ K2 ^ (2 * e2) := le_self_pow₀ hk2.one_lt.le (by omega)
      have hp3 : K3 ≤ K3 ^ (2 * e3) := le_self_pow₀ hk3.one_lt.le (by omega)
      have hp4 : K4 < K4 ^ (2 * e4) := by
        calc K4 = K4 ^ 1 := (pow_one K4).symm
          _ < K4 ^ (2 * e4) := Nat.pow_lt_pow_right hk4.one_lt (by omega)
      have h12' := Nat.mul_le_mul (Nat.mul_le_mul_left (5 ^ 4) hp1) hp2
      have h123' := Nat.mul_le_mul h12' hp3
      have hpos123 : 0 < 5 ^ 4 * K1 ^ (2 * e1) * K2 ^ (2 * e2) * K3 ^ (2 * e3) :=
        mul_pos (mul_pos (mul_pos (by decide) (pow_pos hk1.pos _)) (pow_pos hk2.pos _))
          (pow_pos hk3.pos _)
      have h1234' := lt_of_le_of_lt (Nat.mul_le_mul_right K4 h123')
        (Nat.mul_lt_mul_of_pos_left hp4 hpos123)
      rw [show (625 : ℕ) = 5 ^ 4 from by decide]; exact h1234'
    rw [hbsq]; exact lt_of_le_of_lt hD_le_5 h625
  have hge : 2 * N + 1 ≤ 3 * D := Nat.succ_le_of_lt hbig
  have hge_b : 2 * N * b ^ 2 + b ^ 2 ≤ 3 * D * b ^ 2 := by
    have hmul := Nat.mul_le_mul_right (b ^ 2) hge
    linarith only [hmul]
  have hdiff : D * (3 * b ^ 2 - 1) + D = 3 * D * b ^ 2 := by
    have : 1 ≤ 3 * b ^ 2 := by omega
    zify [this]; ring
  linarith only [h2up, hge_b, hdiff, hD_lt_b2]

private lemma odd_ge_of_gt {a b : ℕ} (hab : a < b) (hao : a % 2 = 1) (hbo : b % 2 = 1) :
    a + 2 ≤ b := by omega

private lemma prod_toFinset_of_nodup {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℕ) :
    ∏ x ∈ L.toFinset, f x = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simp [hnd.1]
    rw [List.toFinset_cons, Finset.prod_insert ha, List.map_cons, List.prod_cons, ih hnd.2]

private lemma find_13_eq_p1 {p0 p1 p2 p3 p4 : ℕ} (hp1 : p1.Prime) (h01 : p0 < p1) (h12 : p1 < p2)
    (h23 : p2 < p3) (h34 : p3 < p4) (hp0_eq : p0 = 5) (h1o : p1 % 2 = 1)
    (h7n : p1 ≠ 7) (h11n : p1 ≠ 11)
    (hmem : 13 ∈ ([p0, p1, p2, p3, p4] : List ℕ).toFinset) : p1 = 13 := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · exfalso; omega
  · exact h.symm
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1

private lemma find_17_eq_p2 {p0 p1 p2 p3 p4 : ℕ} (hp2 : p2.Prime) (_h01 : p0 < p1) (h12 : p1 < p2)
    (h23 : p2 < p3) (h34 : p3 < p4) (hp1_eq : p1 = 13) (h2o : p2 % 2 = 1)
    (hmem : 17 ∈ ([p0, p1, p2, p3, p4] : List ℕ).toFinset) : p2 = 17 := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exact h.symm
  · exfalso; have : p2 = 15 := by omega
    rw [this] at hp2; norm_num at hp2
  · exfalso; have : p2 = 15 := by omega
    rw [this] at hp2; norm_num at hp2

private lemma find_19_eq_p2 {p0 p1 p2 p3 p4 : ℕ} (hp2 : p2.Prime) (_h01 : p0 < p1) (h12 : p1 < p2)
    (h23 : p2 < p3) (h34 : p3 < p4) (hp1_eq : p1 = 13) (hp2_ne17 : p2 ≠ 17) (h2o : p2 % 2 = 1)
    (hmem : 19 ∈ ([p0, p1, p2, p3, p4] : List ℕ).toFinset) : p2 = 19 := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exact h.symm
  · exfalso; have : p2 = 15 := by omega
    rw [this] at hp2; norm_num at hp2
  · exfalso; have : p2 = 15 := by omega
    rw [this] at hp2; norm_num at hp2

private lemma branch_13_17 {b p0 p1 p2 p3 p4 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h3o : p3 % 2 = 1) (h4o : p4 % 2 = 1) (h3d : p3 ∣ b) (h4d : p4 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp0_eq : p0 = 5) (hp1_eq : p1 = 13) (hp2_eq : p2 = 17)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p4 * (p3 * (p2 * (p1 * (p0 * 1)))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : 781 * p0 ^ (2 * b.factorization p0) ≤ 625 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : 30941 * p1 ^ (2 * b.factorization p1) ≤ 28561 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : 88741 * p2 ^ (2 * b.factorization p2) ≤ 83521 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (hsq_uni : ∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b)
    (hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    b.primeFactors = {5, 13, 17, 29, 149} ∨ b.primeFactors = {5, 13, 17, 29, 151} ∨
      b.primeFactors = {5, 13, 17, 31, 113} ∨ b.primeFactors = {5, 13, 17, 41, 59} := by
  have he4_1 : 1 ≤ b.factorization p4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have hl4_triv : 1 * p4 ^ (2 * b.factorization p4) ≤ 1 * sigma 1 (p4 ^ (2 * b.factorization p4)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero (2 * b.factorization p4) hp4.ne_zero)
  have h3_19 : 19 ≤ p3 := odd_ge_of_gt (hp2_eq ▸ h23) (by decide) h3o
  have hp3_le43 : p3 ≤ 43 := by
    by_contra hgt43
    have h3_47 : 47 ≤ p3 := by
      by_contra hlt
      have heq45 : p3 = 45 := by omega
      rw [heq45] at hp3; norm_num at hp3
    have h4_53 : 53 ≤ p4 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h3_47 h34) (by decide) h4o
      by_contra hlt
      have heq : p4 = 49 ∨ p4 = 51 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp4
    exact elim_ratio5 5 13 17 47 53 hp0 hp1 hp2 hp3 hp4
      hp0_eq.ge hp1_eq.ge hp2_eq.ge h3_47 h4_53
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  have hp3_cases : p3 = 19 ∨ p3 = 23 ∨ p3 = 29 ∨ p3 = 31 ∨ p3 = 37 ∨ p3 = 41 ∨ p3 = 43 := by
    by_contra hbad
    have heq : p3 = 21 ∨ p3 = 25 ∨ p3 = 27 ∨ p3 = 33 ∨ p3 = 35 ∨ p3 = 39 := by omega
    rcases heq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp3
  rcases hp3_cases with h19 | hp3_23 | h29 | h31 | h37 | h41 | h43
  · have he3_2 : 2 ≤ b.factorization p3 := (Nat.Prime.pow_dvd_iff_le_factorization hp3 hb0).mp <|
      hsq_uni p3 hp3 h3d (Or.inl (by omega))
    exact absurd (elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig
      hl0 hl1 hl2 (lower_e2_of_le 19 hp3 h19.le he3_2) hl4_triv (by decide) (by norm_num)) id
  · have he3_2 : 2 ≤ b.factorization p3 := (Nat.Prime.pow_dvd_iff_le_factorization hp3 hb0).mp <|
      hsq_uni p3 hp3 h3d (Or.inr (Or.inl (by omega)))
    exact absurd (elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig
      hl0 hl1 hl2 (lower_e2_of_le 23 hp3 hp3_23.le he3_2) hl4_triv (by decide) (by norm_num)) id
  · have he3_2 : 2 ≤ b.factorization p3 := by
      rw [h29]
      have h841 : 841 ∣ b := by
        have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 29) (h29 ▸ h3d) hs67 ⟨13, by decide⟩
        norm_num at this; exact this
      exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h841
    have hl3 := lower_e2_of_le 29 hp3 h29.le he3_2
    have h4_le151 : p4 ≤ 151 := by
      by_contra hgt151
      have h4_157 : 157 ≤ p4 := by
        by_contra hlt
        have heq : p4 = 153 ∨ p4 = 155 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp4
      exact elim_ratio5 5 13 17 29 157 hp0 hp1 hp2 hp3 hp4
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h29.ge h4_157
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    have h4_ge149 : 149 ≤ p4 := by
      by_contra hlt149
      have h4_139 : p4 ≤ 139 := by
        by_contra hgt
        have heq : p4 = 141 ∨ p4 = 143 ∨ p4 = 145 ∨ p4 = 147 := by omega
        rcases heq with rfl | rfl | rfl | rfl <;> norm_num at hp4
      exact elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 139 hp4 h4_139 he4_1) (by decide) (by norm_num)
    rcases (by omega : p4 = 149 ∨ p4 = 151) with hp4_eq | hp4_eq
    · rw [hp0_eq, hp1_eq, hp2_eq, h29, hp4_eq] at hpf_set; exact Or.inl hpf_set
    · rw [hp0_eq, hp1_eq, hp2_eq, h29, hp4_eq] at hpf_set; exact Or.inr (Or.inl hpf_set)
  · have he3_2 : 2 ≤ b.factorization p3 := (Nat.Prime.pow_dvd_iff_le_factorization hp3 hb0).mp <|
      hsq_uni p3 hp3 h3d (Or.inl (by omega))
    have hl3 := lower_e2_of_le 31 hp3 h31.le he3_2
    have h4_le113 : p4 ≤ 113 := by
      by_contra hgt113
      have h4_127 : 127 ≤ p4 := by
        by_contra hlt
        have heq : p4 = 115 ∨ p4 = 117 ∨ p4 = 119 ∨ p4 = 121 ∨ p4 = 123 ∨ p4 = 125 := by omega
        rcases heq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp4
      exact elim_ratio5 5 13 17 31 127 hp0 hp1 hp2 hp3 hp4
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h31.ge h4_127
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    have h4_ge113 : 113 ≤ p4 := by
      by_contra hlt113
      have h4_109 : p4 ≤ 109 := by
        by_contra hgt
        have heq111 : p4 = 111 := by omega
        rw [heq111] at hp4; norm_num at hp4
      exact elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 109 hp4 h4_109 he4_1) (by decide) (by norm_num)
    have hp4_eq : p4 = 113 := le_antisymm h4_le113 h4_ge113
    rw [hp0_eq, hp1_eq, hp2_eq, h31, hp4_eq] at hpf_set; exact Or.inr (Or.inr (Or.inl hpf_set))
  · have he3_2 : 2 ≤ b.factorization p3 := (Nat.Prime.pow_dvd_iff_le_factorization hp3 hb0).mp <|
      hsq_uni p3 hp3 h3d (Or.inl (by omega))
    have hl3 := lower_e2_of_le 37 hp3 h37.le he3_2
    exfalso
    by_cases h71 : 71 ≤ p4
    · exact elim_ratio5 5 13 17 37 71 hp0 hp1 hp2 hp3 hp4
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h37.ge h71
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h67 : p4 ≤ 67 := by
        by_contra hgt
        have heq69 : p4 = 69 := by omega
        rw [heq69] at hp4; norm_num at hp4
      exact elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 67 hp4 h67 he4_1) (by decide) (by norm_num)
  · have he3_2 : 2 ≤ b.factorization p3 := by
      rw [h41]
      have h1681 : 1681 ∣ b := by
        have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 41) (h41 ▸ h3d) hs1723 ⟨1, by decide⟩
        norm_num at this; exact this
      exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h1681
    have hl3 := lower_e2_of_le 41 hp3 h41.le he3_2
    have h4_le59 : p4 ≤ 59 := by
      by_contra hgt59
      have h4_61 : 61 ≤ p4 := by omega
      exact elim_ratio5 5 13 17 41 61 hp0 hp1 hp2 hp3 hp4
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h41.ge h4_61
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    have h4_ge59 : 59 ≤ p4 := by
      by_contra hlt59
      have h4_53 : p4 ≤ 53 := by
        by_contra hgt
        have heq : p4 = 55 ∨ p4 = 57 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp4
      exact elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 53 hp4 h4_53 he4_1) (by decide) (by norm_num)
    have hp4_eq : p4 = 59 := le_antisymm h4_le59 h4_ge59
    rw [hp0_eq, hp1_eq, hp2_eq, h41, hp4_eq] at hpf_set; exact Or.inr (Or.inr (Or.inr hpf_set))
  · have he3_2 : 2 ≤ b.factorization p3 := (Nat.Prime.pow_dvd_iff_le_factorization hp3 hb0).mp <|
      hsq_uni p3 hp3 h3d (Or.inl (by omega))
    have hl3 := lower_e2_of_le 43 hp3 h43.le he3_2
    exfalso
    by_cases h59 : 59 ≤ p4
    · exact elim_ratio5 5 13 17 43 59 hp0 hp1 hp2 hp3 hp4
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h43.ge h59
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h53 : p4 ≤ 53 := by
        by_contra hgt
        have heq : p4 = 55 ∨ p4 = 57 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp4
      exact elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 53 hp4 h53 he4_1) (by decide) (by norm_num)

private lemma branch_13_19 {b p0 p1 p2 p3 p4 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h3o : p3 % 2 = 1) (h4o : p4 % 2 = 1) (h3d : p3 ∣ b) (h4d : p4 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp0_eq : p0 = 5) (hp1_eq : p1 = 13) (hp2_eq : p2 = 19)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p4 * (p3 * (p2 * (p1 * (p0 * 1)))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : 781 * p0 ^ (2 * b.factorization p0) ≤ 625 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : 30941 * p1 ^ (2 * b.factorization p1) ≤ 28561 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : 137561 * p2 ^ (2 * b.factorization p2) ≤ 130321 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (hsq_uni : ∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b)
    (hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    b.primeFactors = {5, 13, 19, 23, 251} ∨ b.primeFactors = {5, 13, 19, 23, 257} ∨
      b.primeFactors = {5, 13, 19, 23, 263} ∨ b.primeFactors = {5, 13, 19, 41, 43} := by
  have he4_1 : 1 ≤ b.factorization p4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have h3_23 : 23 ≤ p3 := by
    have := odd_ge_of_gt (hp2_eq ▸ h23) (by decide) h3o
    by_contra hlt
    have heq21 : p3 = 21 := by omega
    rw [heq21] at hp3; norm_num at hp3
  have hp3_le41 : p3 ≤ 41 := by
    by_contra hgt41
    have h3_43 : 43 ≤ p3 := by omega
    have h4_47 : 47 ≤ p4 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h3_43 h34) (by decide) h4o
      by_contra hlt
      have heq45 : p4 = 45 := by omega
      rw [heq45] at hp4; norm_num at hp4
    exact elim_ratio5 5 13 19 43 47 hp0 hp1 hp2 hp3 hp4
      hp0_eq.ge hp1_eq.ge hp2_eq.ge h3_43 h4_47
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  have hp3_cases : p3 = 23 ∨ p3 = 29 ∨ p3 = 31 ∨ p3 = 37 ∨ p3 = 41 := by
    by_contra hbad
    have heq : p3 = 25 ∨ p3 = 27 ∨ p3 = 33 ∨ p3 = 35 ∨ p3 = 39 := by omega
    rcases heq with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp3
  rcases hp3_cases with hp3_23 | h29 | h31 | h37 | h41
  · have he3_2 : 2 ≤ b.factorization p3 := (Nat.Prime.pow_dvd_iff_le_factorization hp3 hb0).mp <|
      hsq_uni p3 hp3 h3d (Or.inr (Or.inl (by omega)))
    have hl3 := lower_e2_of_le 23 hp3 hp3_23.le he3_2
    have h4_le263 : p4 ≤ 263 := by
      by_contra hgt263
      have h4_269 : 269 ≤ p4 := by
        by_contra hlt
        have heq : p4 = 265 ∨ p4 = 267 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp4
      exact elim_ratio5 5 13 19 23 269 hp0 hp1 hp2 hp3 hp4
        hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_23.ge h4_269
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    have h4_ge251 : 251 ≤ p4 := by
      by_contra hlt251
      have h4_241 : p4 ≤ 241 := by
        by_contra hgt
        have heq : p4 = 243 ∨ p4 = 245 ∨ p4 = 247 ∨ p4 = 249 := by omega
        rcases heq with rfl | rfl | rfl | rfl <;> norm_num at hp4
      exact elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 241 hp4 h4_241 he4_1) (by decide) (by norm_num)
    have hp4_cases : p4 = 251 ∨ p4 = 257 ∨ p4 = 263 := by
      by_contra hbad
      have heq : p4 = 253 ∨ p4 = 255 ∨ p4 = 259 ∨ p4 = 261 := by omega
      rcases heq with rfl | rfl | rfl | rfl <;> norm_num at hp4
    rcases hp4_cases with hp4_eq | hp4_eq | hp4_eq
    · rw [hp0_eq, hp1_eq, hp2_eq, hp3_23, hp4_eq] at hpf_set; exact Or.inl hpf_set
    · rw [hp0_eq, hp1_eq, hp2_eq, hp3_23, hp4_eq] at hpf_set; exact Or.inr (Or.inl hpf_set)
    · rw [hp0_eq, hp1_eq, hp2_eq, hp3_23, hp4_eq] at hpf_set; exact Or.inr (Or.inr (Or.inl hpf_set))
  · have he3_2 : 2 ≤ b.factorization p3 := by
      rw [h29]
      have h841 : 841 ∣ b := by
        have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 29) (h29 ▸ h3d) hs67 ⟨13, by decide⟩
        norm_num at this; exact this
      exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h841
    have hl3 := lower_e2_of_le 29 hp3 h29.le he3_2
    exfalso
    by_cases h79 : 79 ≤ p4
    · exact elim_ratio5 5 13 19 29 79 hp0 hp1 hp2 hp3 hp4
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h29.ge h79
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h73 : p4 ≤ 73 := by
        by_contra hgt
        have heq : p4 = 75 ∨ p4 = 77 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp4
      exact elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 73 hp4 h73 he4_1) (by decide) (by norm_num)
  · have he3_2 : 2 ≤ b.factorization p3 := (Nat.Prime.pow_dvd_iff_le_factorization hp3 hb0).mp <|
      hsq_uni p3 hp3 h3d (Or.inl (by omega))
    have hl3 := lower_e2_of_le 31 hp3 h31.le he3_2
    exfalso
    by_cases h67 : 67 ≤ p4
    · exact elim_ratio5 5 13 19 31 67 hp0 hp1 hp2 hp3 hp4
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h31.ge h67
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h61 : p4 ≤ 61 := by
        by_contra hgt
        have heq : p4 = 63 ∨ p4 = 65 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp4
      exact elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 61 hp4 h61 he4_1) (by decide) (by norm_num)
  · have he3_2 : 2 ≤ b.factorization p3 := (Nat.Prime.pow_dvd_iff_le_factorization hp3 hb0).mp <|
      hsq_uni p3 hp3 h3d (Or.inl (by omega))
    have hl3 := lower_e2_of_le 37 hp3 h37.le he3_2
    exfalso
    by_cases h53 : 53 ≤ p4
    · exact elim_ratio5 5 13 19 37 53 hp0 hp1 hp2 hp3 hp4
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h37.ge h53
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h47 : p4 ≤ 47 := by
        by_contra hgt
        have heq : p4 = 49 ∨ p4 = 51 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp4
      exact elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 47 hp4 h47 he4_1) (by decide) (by norm_num)
  · have h4_le43 : p4 ≤ 43 := by
      by_contra hgt43
      have h4_47 : 47 ≤ p4 := by
        by_contra hlt
        have heq45 : p4 = 45 := by omega
        rw [heq45] at hp4; norm_num at hp4
      exact elim_ratio5 5 13 19 41 47 hp0 hp1 hp2 hp3 hp4
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h41.ge h4_47
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    have hp4_eq : p4 = 43 := by
      have := odd_ge_of_gt (h41 ▸ h34) (by decide) h4o
      omega
    rw [hp0_eq, hp1_eq, hp2_eq, h41, hp4_eq] at hpf_set; exact Or.inr (Or.inr (Or.inr hpf_set))

/-- Unique `{5, 17, 19, 29, 31}` case, with `125 ∣ b` forced. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 125 ∣ b → ¬ 7 ∣ b → ¬ 11 ∣ b →
    b.primeFactors = {5, 17, 19, 29, 31} →
    (∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b) →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) → ¬ 67 ∣ sigma 1 (b ^ 2) →
    ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

/-- The 4 surviving `13 ∣ b ∧ 17 ∣ b` sets, with `125 ∣ b`, `169 ∣ b`, `289 ∣ b`. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 125 ∣ b → ¬ 7 ∣ b → ¬ 11 ∣ b → 169 ∣ b → 289 ∣ b →
    (b.primeFactors = {5, 13, 17, 29, 149} ∨ b.primeFactors = {5, 13, 17, 29, 151} ∨
      b.primeFactors = {5, 13, 17, 31, 113} ∨ b.primeFactors = {5, 13, 17, 41, 59}) →
    (∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b) →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) → ¬ 67 ∣ sigma 1 (b ^ 2) →
    ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

/-- The 4 surviving `13 ∣ b ∧ 19 ∣ b` sets, with `125 ∣ b`, `169 ∣ b`, `361 ∣ b`. -/
def H3 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 125 ∣ b → ¬ 7 ∣ b → ¬ 11 ∣ b → 169 ∣ b → 361 ∣ b →
    (b.primeFactors = {5, 13, 19, 23, 251} ∨ b.primeFactors = {5, 13, 19, 23, 257} ∨
      b.primeFactors = {5, 13, 19, 23, 263} ∨ b.primeFactors = {5, 13, 19, 41, 43}) →
    (∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b) →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) → ¬ 67 ∣ sigma 1 (b ^ 2) →
    ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 b hodd hb3 h25 hn7 hn11 hc5 hor hsq_uni h4 h3dvd
    hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb5 : 5 ∣ b := dvd_trans (by decide) h25
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_of_dvd hb_pos hb5)
  have h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hb0)
    have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
    omega
  rcases hor with hset5 | ⟨h13, h169, h17or19⟩
  · have h125 := force_125_dvd hb0 h25 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hset5 h2sig (by norm_num)
    exact h1 b hodd hb3 h125 hn7 hn11 hset5 hsq_uni h4 h3dvd
      hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
  · have hup := upper_prod_ratio hb_gt1 h2sig
    set L := b.primeFactors.sort (· ≤ ·)
    have hlen : L.length = 5 := by rw [Finset.length_sort, hc5]
    have hnd : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
    have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
    have hmem : ∀ x ∈ L, x.Prime ∧ 5 ≤ x ∧ x % 2 = 1 ∧ x ∣ b := fun x hx => by
      have hx' : x ∈ b.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
      have hpx := Nat.prime_of_mem_primeFactors hx'
      have hdx := Nat.dvd_of_mem_primeFactors hx'
      have hxo : x % 2 = 1 := by
        rcases hpx.eq_two_or_odd with rfl | ho
        · exact absurd hdx (fun h2' => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2'))
        · exact ho
      have hx2 : 2 ≤ x := hpx.two_le
      have h5x : 5 ≤ x := by
        by_contra hlt5
        have hx3 : x = 3 := by omega
        rw [hx3] at hdx
        exact hb3 hdx
      exact ⟨hpx, h5x, hxo, hdx⟩
    rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
      rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
      try (exfalso; linarith only [hlen])
    obtain ⟨hp0, h0_5, _, _⟩ := hmem p0 (by simp)
    obtain ⟨hp1, _, h1o, h1d⟩ := hmem p1 (by simp)
    obtain ⟨hp2, _, h2o, h2d⟩ := hmem p2 (by simp)
    obtain ⟨hp3, _, h3o, h3d⟩ := hmem p3 (by simp)
    obtain ⟨hp4, _, h4o, h4d⟩ := hmem p4 (by simp)
    have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
      (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
    have h12 : p1 < p2 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
        (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
        (List.nodup_cons.mp hnd).2).2).2).1 (by simp [h]))
    have hpf_to : b.primeFactors = ([p0, p1, p2, p3, p4] : List ℕ).toFinset := by
      rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
      exact congrArg List.toFinset hL
    have hpf_set : b.primeFactors = {p0, p1, p2, p3, p4} := by
      rw [hpf_to]
      ext x; simp
    have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hP_eq : (∏ p ∈ b.primeFactors, p) = p4 * (p3 * (p2 * (p1 * (p0 * 1)))) := by
      rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
      change ∏ x ∈ L.toFinset, id x = _
      rw [hL, prod_toFinset_of_nodup hnd id]
      simp; ring
    have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
        (p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))) := by
      rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
      change ∏ x ∈ L.toFinset, (x - 1) = _
      rw [hL, prod_toFinset_of_nodup hnd (fun q => q - 1)]
      simp; ring
    have h5_mem : 5 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb5, hb0⟩
    have hp0_eq : p0 = 5 := by
      rw [hpf_to] at h5_mem
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h5_mem
      rcases h5_mem with h | h | h | h | h
      · exact h.symm
      · exfalso; linarith only [h01, h0_5, h]
      · exfalso; linarith only [h01, h12, h0_5, h]
      · exfalso; linarith only [h01, h12, h23, h0_5, h]
      · exfalso; linarith only [h01, h12, h23, h34, h0_5, h]
    have h7n : p1 ≠ 7 := by rintro rfl; exact hn7 h1d
    have h11n : p1 ≠ 11 := by rintro rfl; exact hn11 h1d
    have h13_mem : 13 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hb0⟩
    have hp1_eq : p1 = 13 := by
      rw [hpf_to] at h13_mem
      exact find_13_eq_p1 hp1 h01 h12 h23 h34 hp0_eq h1o h7n h11n h13_mem
    have he0_2 : 2 ≤ b.factorization p0 := by
      rw [hp0_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h25
    have hl0 : 781 * p0 ^ (2 * b.factorization p0) ≤ 625 * sigma 1 (p0 ^ (2 * b.factorization p0)) := by
      have h := prime_pow_sigma_lower4 hp0 he0_2; rw [hp0_eq] at h ⊢; norm_num at h ⊢; exact h
    have he1_2 : 2 ≤ b.factorization p1 := by
      rw [hp1_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h169
    have hl1 : 30941 * p1 ^ (2 * b.factorization p1) ≤ 28561 * sigma 1 (p1 ^ (2 * b.factorization p1)) := by
      have h := lower_e2_of_le 13 hp1 hp1_eq.le he1_2; norm_num at h ⊢; exact h
    by_cases h17 : 17 ∣ b
    · have h289 : 289 ∣ b := by
        rcases h17or19 with ⟨_, h⟩ | ⟨_, _⟩
        · exact h
        · have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 17) h17 hs307 ⟨1, by decide⟩
          norm_num at this; exact this
      have h17_mem : 17 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17, hb0⟩
      have hp2_eq : p2 = 17 := by
        rw [hpf_to] at h17_mem
        exact find_17_eq_p2 hp2 h01 h12 h23 h34 hp1_eq h2o h17_mem
      have he2_2 : 2 ≤ b.factorization p2 := by
        rw [hp2_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h289
      have hl2 : 88741 * p2 ^ (2 * b.factorization p2) ≤ 83521 * sigma 1 (p2 ^ (2 * b.factorization p2)) := by
        have h := lower_e2_of_le 17 hp2 hp2_eq.le he2_2; norm_num at h ⊢; exact h
      have hdisj := branch_13_17 hb0 hp0 hp1 hp2 hp3 hp4 h3o h4o h3d h4d h01 h12 h23 h34
        hp0_eq hp1_eq hp2_eq hpf_set hP_eq hQ_eq hP_pos hup h2sig hl0 hl1 hl2 hsq_uni hs67 hs1723
      have h125 : 125 ∣ b := by
        rcases hdisj with hs | hs | hs | hs <;>
          exact force_125_dvd hb0 h25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs h2sig (by norm_num)
      exact h2 b hodd hb3 h125 hn7 hn11 h169 h289 hdisj hsq_uni h4 h3dvd
        hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
    · rcases h17or19.resolve_left (fun h => h17 h.1) with ⟨h19, h361⟩
      have hp2_ne17 : p2 ≠ 17 := by rintro rfl; exact h17 h2d
      have h19_mem : 19 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19, hb0⟩
      have hp2_eq : p2 = 19 := by
        rw [hpf_to] at h19_mem
        exact find_19_eq_p2 hp2 h01 h12 h23 h34 hp1_eq hp2_ne17 h2o h19_mem
      have he2_2 : 2 ≤ b.factorization p2 := by
        rw [hp2_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h361
      have hl2 : 137561 * p2 ^ (2 * b.factorization p2) ≤ 130321 * sigma 1 (p2 ^ (2 * b.factorization p2)) := by
        have h := lower_e2_of_le 19 hp2 hp2_eq.le he2_2; norm_num at h ⊢; exact h
      have hdisj := branch_13_19 hb0 hp0 hp1 hp2 hp3 hp4 h3o h4o h3d h4d h01 h12 h23 h34
        hp0_eq hp1_eq hp2_eq hpf_set hP_eq hQ_eq hP_pos hup h2sig hl0 hl1 hl2 hsq_uni hs67 hs1723
      have h125 : 125 ∣ b := by
        rcases hdisj with hs | hs | hs | hs <;>
          exact force_125_dvd hb0 h25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs h2sig (by norm_num)
      exact h3 b hodd hb3 h125 hn7 hn11 h169 h361 hdisj hsq_uni h4 h3dvd
        hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Six-prime-factor cofactors (`¬ 3 ∣ b`, `¬ 5 ∣ b`, `7 ∣ b`): exact classification outside `11 ∣ b ∧ 13 ∣ b` and sharp bounds inside `11 ∣ b ∧ 13 ∣ b`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1`:
For odd `b` with `¬ 3 ∣ b`, `¬ 5 ∣ b`, `7 ∣ b`, `ω(b) = 6`, and `2 * σ(b^2) = 3 * b^2 - 1`:
1. In `¬ 11 ∣ b` (`H1`), eliminates `p3 = 23`, `(p3, p4) = (19, 23)`, `(19, 31)`, and all `p5 ≠ 47`
   when `(p3, p4) = (19, 29)`, forcing `b.primeFactors = {7, 13, 17, 19, 29, 47}`.
2. In `11 ∣ b ∧ ¬ 13 ∣ b` (`H2`), eliminates `(19 ∣ b ∧ 23 ∣ b)`, `p3 = 19`, and all `(23, p4, p5)`
   except `(23, 37, 43)`, forcing `b.primeFactors = {7, 11, 17, 23, 37, 43}`.
3. In `11 ∣ b ∧ 13 ∣ b` (`H3`), eliminates `p3 ≥ 29` completely, forcing `p3 ∈ {17, 19, 23}` with
   `67 ≤ p4 ≤ 127` (for `17 ∣ b`), `47 ≤ p4 ≤ 83` (for `19 ∣ b`), or `37 ≤ p4 ≤ 61` (for `23 ∣ b`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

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

private lemma ratio_step {Q0 P0 Q P a p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hap : a ≤ p)
    (hprev : Q0 * P ≤ P0 * Q) :
    ((a - 1) * Q0) * (p * P) ≤ (a * P0) * ((p - 1) * Q) := by
  have h1 : (a - 1) * p ≤ a * (p - 1) := by zify [ha, hp]; nlinarith
  calc ((a - 1) * Q0) * (p * P)
      = ((a - 1) * p) * (Q0 * P) := by ring
    _ ≤ (a * (p - 1)) * (P0 * Q) := Nat.mul_le_mul h1 hprev
    _ = (a * P0) * ((p - 1) * Q) := by ring

private lemma elim_ratio6 (K0 K1 K2 K3 K4 K5 : ℕ) {b p0 p1 p2 p3 p4 p5 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hk0 : K0 ≤ p0) (hk1 : K1 ≤ p1) (hk2 : K2 ≤ p2) (hk3 : K3 ≤ p3) (hk4 : K4 ≤ p4) (hk5 : K5 ≤ p5)
    (hk0_1 : 1 ≤ K0) (hk1_1 : 1 ≤ K1) (hk2_1 : 1 ≤ K2) (hk3_1 : 1 ≤ K3) (hk4_1 : 1 ≤ K4) (hk5_1 : 1 ≤ K5)
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (hgt : 2 * (K0 * K1 * K2 * K3 * K4 * K5) <
      3 * ((K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1) * (K5 - 1))) : False := by
  have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
  have hr1 := ratio_step hk0_1 hp0.one_lt.le hk0 hr0
  have hr2 := ratio_step hk1_1 hp1.one_lt.le hk1 hr1
  have hr3 := ratio_step hk2_1 hp2.one_lt.le hk2 hr2
  have hr4 := ratio_step hk3_1 hp3.one_lt.le hk3 hr3
  have hr5 := ratio_step hk4_1 hp4.one_lt.le hk4 hr4
  have hr6 := ratio_step hk5_1 hp5.one_lt.le hk5 hr5
  set P := ∏ p ∈ b.primeFactors, p
  set Q := ∏ p ∈ b.primeFactors, (p - 1)
  have hrat : ((K5 - 1) * ((K4 - 1) * ((K3 - 1) * ((K2 - 1) * ((K1 - 1) * ((K0 - 1) * 1)))))) * P ≤
      (K5 * (K4 * (K3 * (K2 * (K1 * (K0 * 1)))))) * Q := by
    rw [hP_eq, hQ_eq]
    exact hr6
  set Q0 := (K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1) * (K5 - 1)
  set P0 := K0 * K1 * K2 * K3 * K4 * K5
  have hrat' : Q0 * P ≤ P0 * Q := by
    have hq_id : Q0 = (K5 - 1) * ((K4 - 1) * ((K3 - 1) * ((K2 - 1) * ((K1 - 1) * ((K0 - 1) * 1))))) := by ring
    have hp_id : P0 = K5 * (K4 * (K3 * (K2 * (K1 * (K0 * 1))))) := by ring
    rw [hq_id, hp_id]; exact hrat
  have h1 : 3 * Q0 * P ≤ 3 * P0 * Q := by linarith only [hrat']
  have h2 : 3 * P0 * Q ≤ 2 * P0 * P := by
    have := Nat.mul_le_mul_left P0 hup
    linarith only [this]
  have h3 : 2 * P0 * P < 3 * Q0 * P := Nat.mul_lt_mul_of_pos_right hgt hP_pos
  linarith only [h1, h2, h3]

private lemma elim_6pow_fac {b p0 p1 p2 p3 p4 p5 N0 D0 N1 D1 N2 D2 N3 D3 N4 D4 N5 D5 : ℕ}
    (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hpf : b.primeFactors = {p0, p1, p2, p3, p4, p5})
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : N0 * p0 ^ (2 * b.factorization p0) ≤ D0 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : N1 * p1 ^ (2 * b.factorization p1) ≤ D1 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : N2 * p2 ^ (2 * b.factorization p2) ≤ D2 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (hl3 : N3 * p3 ^ (2 * b.factorization p3) ≤ D3 * sigma 1 (p3 ^ (2 * b.factorization p3)))
    (hl4 : N4 * p4 ^ (2 * b.factorization p4) ≤ D4 * sigma 1 (p4 ^ (2 * b.factorization p4)))
    (hl5 : N5 * p5 ^ (2 * b.factorization p5) ≤ D5 * sigma 1 (p5 ^ (2 * b.factorization p5)))
    (hDpos : 0 < D0 * D1 * D2 * D3 * D4 * D5)
    (hbig : 3 * (D0 * D1 * D2 * D3 * D4 * D5) ≤ 2 * (N0 * N1 * N2 * N3 * N4 * N5)) : False := by
  set e0 := b.factorization p0
  set e1 := b.factorization p1
  set e2 := b.factorization p2
  set e3 := b.factorization p3
  set e4 := b.factorization p4
  set e5 := b.factorization p5
  have hb_eq : b = p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have hprod : b.factorization.prod (fun x k => x ^ k) =
        p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
          (h01.trans (h12.trans (h23.trans h34))).ne, (h01.trans (h12.trans (h23.trans (h34.trans h45)))).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne,
          (h12.trans (h23.trans (h34.trans h45))).ne]),
        Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne, (h23.trans (h34.trans h45)).ne]),
        Finset.prod_insert (by simp [h34.ne, (h34.trans h45).ne]),
        Finset.prod_insert (by simp [h45.ne]), Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hcop01 : Nat.Coprime (p0 ^ e0) (p1 ^ e1) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp1).mpr h01.ne)
  have hcop02 : Nat.Coprime (p0 ^ e0) (p2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp2).mpr (h01.trans h12).ne)
  have hcop03 : Nat.Coprime (p0 ^ e0) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp3).mpr (h01.trans (h12.trans h23)).ne)
  have hcop04 : Nat.Coprime (p0 ^ e0) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp4).mpr (h01.trans (h12.trans (h23.trans h34))).ne)
  have hcop05 : Nat.Coprime (p0 ^ e0) (p5 ^ e5) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp5).mpr (h01.trans (h12.trans (h23.trans (h34.trans h45)))).ne)
  have hcop12 : Nat.Coprime (p1 ^ e1) (p2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp2).mpr h12.ne)
  have hcop13 : Nat.Coprime (p1 ^ e1) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp3).mpr (h12.trans h23).ne)
  have hcop14 : Nat.Coprime (p1 ^ e1) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp4).mpr (h12.trans (h23.trans h34)).ne)
  have hcop15 : Nat.Coprime (p1 ^ e1) (p5 ^ e5) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp5).mpr (h12.trans (h23.trans (h34.trans h45))).ne)
  have hcop23 : Nat.Coprime (p2 ^ e2) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp2 hp3).mpr h23.ne)
  have hcop24 : Nat.Coprime (p2 ^ e2) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp2 hp4).mpr (h23.trans h34).ne)
  have hcop25 : Nat.Coprime (p2 ^ e2) (p5 ^ e5) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp2 hp5).mpr (h23.trans (h34.trans h45)).ne)
  have hcop34 : Nat.Coprime (p3 ^ e3) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp3 hp4).mpr h34.ne)
  have hcop35 : Nat.Coprime (p3 ^ e3) (p5 ^ e5) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp3 hp5).mpr (h34.trans h45).ne)
  have hcop45 : Nat.Coprime (p4 ^ e4) (p5 ^ e5) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp4 hp5).mpr h45.ne)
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
  have hcop012345_2 : Nat.Coprime (p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
      (p5 ^ (2 * e5)) := by
    have h := (Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
        ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop05, hcop15⟩, hcop25⟩, hcop35⟩, hcop45⟩).pow 2 2
    convert h using 1 <;> ring
  have hbsq : b ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4) * p5 ^ (2 * e5) := by
    rw [hb_eq]; ring
  have hsig : sigma 1 (b ^ 2) =
      sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) *
      sigma 1 (p2 ^ (2 * e2)) * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)) * sigma 1 (p5 ^ (2 * e5)) := by
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop012345_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop01234_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop0123_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop012_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop01_2]
  have h01' := Nat.mul_le_mul hl0 hl1
  have h012' := Nat.mul_le_mul h01' hl2
  have h0123' := Nat.mul_le_mul h012' hl3
  have h01234' := Nat.mul_le_mul h0123' hl4
  have hprod := Nat.mul_le_mul h01234' hl5
  have hlow : (N0 * N1 * N2 * N3 * N4 * N5) * b ^ 2 ≤ (D0 * D1 * D2 * D3 * D4 * D5) * sigma 1 (b ^ 2) := by
    calc (N0 * N1 * N2 * N3 * N4 * N5) * b ^ 2
        = (N0 * p0 ^ (2 * e0)) * (N1 * p1 ^ (2 * e1)) * (N2 * p2 ^ (2 * e2)) *
            (N3 * p3 ^ (2 * e3)) * (N4 * p4 ^ (2 * e4)) * (N5 * p5 ^ (2 * e5)) := by rw [hbsq]; ring
      _ ≤ (D0 * sigma 1 (p0 ^ (2 * e0))) * (D1 * sigma 1 (p1 ^ (2 * e1))) *
            (D2 * sigma 1 (p2 ^ (2 * e2))) * (D3 * sigma 1 (p3 ^ (2 * e3))) *
            (D4 * sigma 1 (p4 ^ (2 * e4))) * (D5 * sigma 1 (p5 ^ (2 * e5))) := hprod
      _ = (D0 * D1 * D2 * D3 * D4 * D5) * sigma 1 (b ^ 2) := by rw [hsig]; ring
  have h3D : 3 * (D0 * D1 * D2 * D3 * D4 * D5) * b ^ 2 ≤ 2 * (N0 * N1 * N2 * N3 * N4 * N5) * b ^ 2 :=
    Nat.mul_le_mul_right (b ^ 2) hbig
  have h2low : 2 * ((N0 * N1 * N2 * N3 * N4 * N5) * b ^ 2) ≤
      2 * ((D0 * D1 * D2 * D3 * D4 * D5) * sigma 1 (b ^ 2)) :=
    Nat.mul_le_mul_left 2 hlow
  have hlt : 2 * ((D0 * D1 * D2 * D3 * D4 * D5) * sigma 1 (b ^ 2)) <
      3 * (D0 * D1 * D2 * D3 * D4 * D5) * b ^ 2 := by
    have hb2_pos : 0 < b ^ 2 := pow_pos (Nat.pos_of_ne_zero hb0) 2
    have hD_sig : (D0 * D1 * D2 * D3 * D4 * D5) * (2 * sigma 1 (b ^ 2)) =
        (D0 * D1 * D2 * D3 * D4 * D5) * (3 * b ^ 2 - 1) := by rw [heq]
    have hD_lt : (D0 * D1 * D2 * D3 * D4 * D5) * (3 * b ^ 2 - 1) <
        (D0 * D1 * D2 * D3 * D4 * D5) * (3 * b ^ 2) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hDpos
    calc 2 * ((D0 * D1 * D2 * D3 * D4 * D5) * sigma 1 (b ^ 2))
        = (D0 * D1 * D2 * D3 * D4 * D5) * (2 * sigma 1 (b ^ 2)) := by ring
      _ = (D0 * D1 * D2 * D3 * D4 * D5) * (3 * b ^ 2 - 1) := hD_sig
      _ < (D0 * D1 * D2 * D3 * D4 * D5) * (3 * b ^ 2) := hD_lt
      _ = 3 * (D0 * D1 * D2 * D3 * D4 * D5) * b ^ 2 := by ring
  linarith only [h3D, h2low, hlt]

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

private lemma find_11_eq_p1 {p0 p1 p2 p3 p4 p5 : ℕ} (hp1 : p1.Prime) (h01 : p0 < p1) (h12 : p1 < p2)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (hp0_eq : p0 = 7) (h1o : p1 % 2 = 1)
    (hmem : 11 ∈ ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset) : p1 = 11 := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h
  · exfalso; omega
  · exact h.symm
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1

private lemma find_13_eq_p1 {p0 p1 p2 p3 p4 p5 : ℕ} (hp1 : p1.Prime) (h01 : p0 < p1)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (hp0_eq : p0 = 7)
    (hp1_ne11 : p1 ≠ 11) (h1o : p1 % 2 = 1)
    (hmem : 13 ∈ ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset) : p1 = 13 := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h
  · exfalso; omega
  · exact h.symm
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1

private lemma find_17_eq_p2 {p0 p1 p2 p3 p4 p5 : ℕ} (hp2 : p2.Prime) (_h01 : p0 < p1)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (hp1_eq : p1 = 13)
    (h2o : p2 % 2 = 1) (hmem : 17 ∈ ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset) : p2 = 17 := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exact h.symm
  · exfalso; have : p2 = 15 := by omega
    rw [this] at hp2; norm_num at hp2
  · exfalso; have : p2 = 15 := by omega
    rw [this] at hp2; norm_num at hp2
  · exfalso; have : p2 = 15 := by omega
    rw [this] at hp2; norm_num at hp2

private lemma find_13_eq_p2 {p0 p1 p2 p3 p4 p5 : ℕ} (_h01 : p0 < p1) (h12 : p1 < p2)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (hp1_eq : p1 = 11) (h2o : p2 % 2 = 1)
    (hmem : 13 ∈ ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset) : p2 = 13 := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exact h.symm
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private lemma find_17_eq_p2_11 {p0 p1 p2 p3 p4 p5 : ℕ} (hp2 : p2.Prime) (_h01 : p0 < p1)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (hp1_eq : p1 = 11)
    (hp2_ne13 : p2 ≠ 13) (h2o : p2 % 2 = 1)
    (hmem : 17 ∈ ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset) : p2 = 17 := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exact h.symm
  · exfalso; have : p2 = 15 := by omega
    rw [this] at hp2; norm_num at hp2
  · exfalso; have : p2 = 15 := by omega
    rw [this] at hp2; norm_num at hp2
  · exfalso; have : p2 = 15 := by omega
    rw [this] at hp2; norm_num at hp2

private lemma find_19_eq_p2_11 {p0 p1 p2 p3 p4 p5 : ℕ} (hp2 : p2.Prime) (_h01 : p0 < p1)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (hp1_eq : p1 = 11)
    (hp2_ne13 : p2 ≠ 13) (hp2_ne17 : p2 ≠ 17) (h2o : p2 % 2 = 1)
    (hmem : 19 ∈ ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset) : p2 = 19 := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exact h.symm
  · exfalso; have : p2 = 15 := by omega
    rw [this] at hp2; norm_num at hp2
  · exfalso; have : p2 = 15 := by omega
    rw [this] at hp2; norm_num at hp2
  · exfalso; have : p2 = 15 := by omega
    rw [this] at hp2; norm_num at hp2

private lemma find_23_eq_p3 {p0 p1 p2 p3 p4 p5 : ℕ} (hp3 : p3.Prime) (_h01 : p0 < p1)
    (_h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (hp2_eq : p2 = 19)
    (h3o : p3 % 2 = 1) (hmem : 23 ∈ ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset) : p3 = 23 := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact h.symm
  · exfalso; have : p3 = 21 := by omega
    rw [this] at hp3; norm_num at hp3
  · exfalso; have : p3 = 21 := by omega
    rw [this] at hp3; norm_num at hp3

private lemma branch_no11 {b p0 p1 p2 p3 p4 p5 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h1o : p1 % 2 = 1) (h3o : p3 % 2 = 1) (h4o : p4 % 2 = 1) (h5o : p5 % 2 = 1)
    (h1d : p1 ∣ b) (h3d : p3 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp0_eq : p0 = 7) (h11 : ¬ 11 ∣ b) (h13 : 13 ∣ b) (h17 : 17 ∣ b)
    (hpf_to : b.primeFactors = ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4, p5})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : 2801 * p0 ^ (2 * b.factorization p0) ≤ 2401 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (h13sq : 169 ∣ b) (h17sq : 289 ∣ b)
    (h19sq : 19 ∣ b → 361 ∣ b) (h23sq : 23 ∣ b → 529 ∣ b)
    (h29sq : 29 ∣ b → 841 ∣ b) (h31sq : 31 ∣ b → 961 ∣ b) :
    b.primeFactors = {7, 13, 17, 19, 29, 47} := by
  have hp1_ne11 : p1 ≠ 11 := by rintro rfl; exact h11 h1d
  have h13_mem : 13 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hb0⟩
  have hp1_eq : p1 = 13 := by
    rw [hpf_to] at h13_mem
    exact find_13_eq_p1 hp1 h01 h12 h23 h34 h45 hp0_eq hp1_ne11 h1o h13_mem
  have h17_mem : 17 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17, hb0⟩
  have hp2_eq : p2 = 17 := by
    rw [hpf_to] at h17_mem
    have h2o := Nat.Prime.eq_two_or_odd hp2
    rcases h2o with h2e | h2o
    · exfalso; omega
    · exact find_17_eq_p2 hp2 h01 h12 h23 h34 h45 hp1_eq h2o h17_mem
  have he1_2 : 2 ≤ b.factorization p1 := by
    rw [hp1_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h13sq
  have he2_2 : 2 ≤ b.factorization p2 := by
    rw [hp2_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h17sq
  have hl1 := lower_e2_of_le 13 hp1 (by omega) he1_2
  have hl2 := lower_e2_of_le 17 hp2 (by omega) he2_2
  have hp3_ge19 : 19 ≤ p3 := odd_ge_of_gt (hp2_eq ▸ h23) (by decide) h3o
  have hp3_le23 : p3 ≤ 23 := by
    by_contra hgt23
    have h3_29 : 29 ≤ p3 := by
      by_contra hlt
      have heq : p3 = 25 ∨ p3 = 27 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp3
    have h4_31 : 31 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_29 h34) (by decide) h4o
    have h5_37 : 37 ≤ p5 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h4_31 h45) (by decide) h5o
      by_contra hlt
      have heq : p5 = 33 ∨ p5 = 35 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp5
    exact elim_ratio6 7 13 17 29 31 37 hp0 hp1 hp2 hp3 hp4 hp5
      (by omega) (by omega) (by omega) h3_29 h4_31 h5_37
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  have hp3_eq : p3 = 19 := by
    by_contra hne19
    have h3_23 : p3 = 23 := by
      by_contra hne23
      have heq21 : p3 = 21 := by omega
      rw [heq21] at hp3; norm_num at hp3
    have he3_2 : 2 ≤ b.factorization p3 := by
      rw [h3_23]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h23sq (h3_23 ▸ h3d))
    have h4_29 : 29 ≤ p4 := by
      have := odd_ge_of_gt (h3_23 ▸ h34) (by decide) h4o
      by_contra hlt
      have heq : p4 = 25 ∨ p4 = 27 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp4
    have hp4_le29 : p4 ≤ 29 := by
      by_contra hgt29
      have h4_31 : 31 ≤ p4 := by omega
      have h5_37 : 37 ≤ p5 := by
        have := odd_ge_of_gt (lt_of_le_of_lt h4_31 h45) (by decide) h5o
        by_contra hlt
        have heq : p5 = 33 ∨ p5 = 35 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp5
      exact elim_ratio6 7 13 17 23 31 37 hp0 hp1 hp2 hp3 hp4 hp5
        (by omega) (by omega) (by omega) (by omega) h4_31 h5_37
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    have hp4_eq : p4 = 29 := le_antisymm hp4_le29 h4_29
    have he4_2 : 2 ≤ b.factorization p4 := by
      rw [hp4_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h29sq (hp4_eq ▸ h4d))
    have hp5_le31 : p5 ≤ 31 := by
      by_contra hgt31
      have h5_37 : 37 ≤ p5 := by
        by_contra hlt
        have heq : p5 = 33 ∨ p5 = 35 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp5
      exact elim_ratio6 7 13 17 23 29 37 hp0 hp1 hp2 hp3 hp4 hp5
        (by omega) (by omega) (by omega) (by omega) (by omega) h5_37
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    have hp5_eq : p5 = 31 := by
      have := odd_ge_of_gt (hp4_eq ▸ h45) (by decide) h5o; omega
    have he5_2 : 2 ≤ b.factorization p5 := by
      rw [hp5_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h31sq (hp5_eq ▸ h5d))
    exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
      hl0 hl1 hl2 (lower_e2_of_le 23 hp3 (by omega) he3_2)
      (lower_e2_of_le 29 hp4 (by omega) he4_2) (lower_e2_of_le 31 hp5 (by omega) he5_2)
      (by decide) (by norm_num)
  have he3_2 : 2 ≤ b.factorization p3 := by
    rw [hp3_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h19sq (hp3_eq ▸ h3d))
  have hl3 := lower_e2_of_le 19 hp3 (by omega) he3_2
  have he5_1 : 1 ≤ b.factorization p5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
  have hp4_ge23 : 23 ≤ p4 := by
    have := odd_ge_of_gt (hp3_eq ▸ h34) (by decide) h4o
    by_contra hlt
    have heq21 : p4 = 21 := by omega
    rw [heq21] at hp4; norm_num at hp4
  have hp4_le31 : p4 ≤ 31 := by
    by_contra hgt31
    have h4_37 : 37 ≤ p4 := by
      by_contra hlt
      have heq : p4 = 33 ∨ p4 = 35 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp4
    have h5_41 : 41 ≤ p5 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h4_37 h45) (by decide) h5o
      by_contra hlt
      have heq39 : p5 = 39 := by omega
      rw [heq39] at hp5; norm_num at hp5
    exact elim_ratio6 7 13 17 19 37 41 hp0 hp1 hp2 hp3 hp4 hp5
      (by omega) (by omega) (by omega) (by omega) h4_37 h5_41
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  have hp4_cases : p4 = 23 ∨ p4 = 29 ∨ p4 = 31 := by
    by_contra hbad
    have heq : p4 = 25 ∨ p4 = 27 := by omega
    rcases heq with rfl | rfl <;> norm_num at hp4
  have hp4_eq : p4 = 29 := by
    rcases hp4_cases with h23_eq | h29_eq | h31_eq
    · have he4_2 : 2 ≤ b.factorization p4 := by
        rw [h23_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h23sq (h23_eq ▸ h4d))
      exfalso
      by_cases h83 : 83 ≤ p5
      · exact elim_ratio6 7 13 17 19 23 83 hp0 hp1 hp2 hp3 hp4 hp5
          (by omega) (by omega) (by omega) (by omega) (by omega) h83
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hP_eq hQ_eq hP_pos hup (by norm_num)
      · have h79 : p5 ≤ 79 := by
          by_contra hgt
          have heq81 : p5 = 81 := by omega
          rw [heq81] at hp5; norm_num at hp5
        exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
          hl0 hl1 hl2 hl3 (lower_e2_of_le 23 hp4 (by omega) he4_2) (lower_e1_of_le 79 hp5 h79 he5_1)
          (by decide) (by norm_num)
    · exact h29_eq
    · have he4_2 : 2 ≤ b.factorization p4 := by
        rw [h31_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h31sq (h31_eq ▸ h4d))
      exfalso
      by_cases h43 : 43 ≤ p5
      · exact elim_ratio6 7 13 17 19 31 43 hp0 hp1 hp2 hp3 hp4 hp5
          (by omega) (by omega) (by omega) (by omega) (by omega) h43
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hP_eq hQ_eq hP_pos hup (by norm_num)
      · have h41 : p5 ≤ 41 := by omega
        exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
          hl0 hl1 hl2 hl3 (lower_e2_of_le 31 hp4 (by omega) he4_2) (lower_e1_of_le 41 hp5 h41 he5_1)
          (by decide) (by norm_num)
  have he4_2 : 2 ≤ b.factorization p4 := by
    rw [hp4_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h29sq (hp4_eq ▸ h4d))
  have hl4 := lower_e2_of_le 29 hp4 (by omega) he4_2
  have hp5_le47 : p5 ≤ 47 := by
    by_contra hgt47
    have h53 : 53 ≤ p5 := by
      by_contra hlt
      have heq : p5 = 49 ∨ p5 = 51 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp5
    exact elim_ratio6 7 13 17 19 29 53 hp0 hp1 hp2 hp3 hp4 hp5
      (by omega) (by omega) (by omega) (by omega) (by omega) h53
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  have hp5_eq : p5 = 47 := by
    by_contra hne47
    have h43 : p5 ≤ 43 := by
      have : 29 < p5 := hp4_eq ▸ h45
      by_contra hgt
      have heq45 : p5 = 45 := by omega
      rw [heq45] at hp5; norm_num at hp5
    exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
      hl0 hl1 hl2 hl3 hl4 (lower_e1_of_le 43 hp5 h43 he5_1) (by decide) (by norm_num)
  rw [hp0_eq, hp1_eq, hp2_eq, hp3_eq, hp4_eq, hp5_eq] at hpf_set
  exact hpf_set

private lemma branch_11_no13_17_19 {b p0 p1 p2 p3 p4 p5 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h4o : p4 % 2 = 1) (h5o : p5 % 2 = 1) (h4d : p4 ∣ b) (h5d : p5 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp0_eq : p0 = 7) (hp1_eq : p1 = 11) (hp2_eq : p2 = 17) (hp3_eq : p3 = 19)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4, p5})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : 2801 * p0 ^ (2 * b.factorization p0) ≤ 2401 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : 16105 * p1 ^ (2 * b.factorization p1) ≤ 14641 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : 88741 * p2 ^ (2 * b.factorization p2) ≤ 83521 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (hl3 : 137561 * p3 ^ (2 * b.factorization p3) ≤ 130321 * sigma 1 (p3 ^ (2 * b.factorization p3)))
    (h23sq : 23 ∣ b → 529 ∣ b) (h29sq : 29 ∣ b → 841 ∣ b) (h31sq : 31 ∣ b → 961 ∣ b) : False := by
  have he4_1 : 1 ≤ b.factorization p4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have he5_1 : 1 ≤ b.factorization p5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
  have hl5_triv : 1 * p5 ^ (2 * b.factorization p5) ≤ 1 * sigma 1 (p5 ^ (2 * b.factorization p5)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero (2 * b.factorization p5) hp5.ne_zero)
  have h4_23 : 23 ≤ p4 := by
    have := odd_ge_of_gt (hp3_eq ▸ h34) (by decide) h4o
    by_contra hlt
    have heq21 : p4 = 21 := by omega
    rw [heq21] at hp4; norm_num at hp4
  have hp4_le43 : p4 ≤ 43 := by
    by_contra hgt43
    have h4_47 : 47 ≤ p4 := by
      by_contra hlt
      have heq45 : p4 = 45 := by omega
      rw [heq45] at hp4; norm_num at hp4
    have h5_53 : 53 ≤ p5 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h4_47 h45) (by decide) h5o
      by_contra hlt
      have heq : p5 = 49 ∨ p5 = 51 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp5
    exact elim_ratio6 7 11 17 19 47 53 hp0 hp1 hp2 hp3 hp4 hp5
      hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge h4_47 h5_53
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  have hp4_cases : p4 = 23 ∨ p4 = 29 ∨ p4 = 31 ∨ p4 = 37 ∨ p4 = 41 ∨ p4 = 43 := by
    by_contra hbad
    have heq : p4 = 25 ∨ p4 = 27 ∨ p4 = 33 ∨ p4 = 35 ∨ p4 = 39 := by omega
    rcases heq with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp4
  rcases hp4_cases with h23_eq | h29_eq | h31_eq | h37_eq | h41_eq | h43_eq
  · have he4_2 : 2 ≤ b.factorization p4 := by
      rw [h23_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h23sq (h23_eq ▸ h4d))
    exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
      hl0 hl1 hl2 hl3 (lower_e2_of_le 23 hp4 h23_eq.le he4_2) hl5_triv (by decide) (by norm_num)
  · have he4_2 : 2 ≤ b.factorization p4 := by
      rw [h29_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h29sq (h29_eq ▸ h4d))
    by_cases h163 : 163 ≤ p5
    · exact elim_ratio6 7 11 17 19 29 163 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge h29_eq.ge h163
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h157 : p5 ≤ 157 := by
        by_contra hgt
        have heq : p5 = 159 ∨ p5 = 161 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp5
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e2_of_le 29 hp4 h29_eq.le he4_2) (lower_e1_of_le 157 hp5 h157 he5_1)
        (by decide) (by norm_num)
  · have he4_2 : 2 ≤ b.factorization p4 := by
      rw [h31_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h31sq (h31_eq ▸ h4d))
    by_cases h127 : 127 ≤ p5
    · exact elim_ratio6 7 11 17 19 31 127 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge h31_eq.ge h127
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h113 : p5 ≤ 113 := by
        by_contra hgt
        have heq : p5 = 115 ∨ p5 = 117 ∨ p5 = 119 ∨ p5 = 121 ∨ p5 = 123 ∨ p5 = 125 := by omega
        rcases heq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp5
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e2_of_le 31 hp4 h31_eq.le he4_2) (lower_e1_of_le 113 hp5 h113 he5_1)
        (by decide) (by norm_num)
  · by_cases h73 : 73 ≤ p5
    · exact elim_ratio6 7 11 17 19 37 73 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge h37_eq.ge h73
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h71 : p5 ≤ 71 := by omega
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 37 hp4 h37_eq.le he4_1) (lower_e1_of_le 71 hp5 h71 he5_1)
        (by decide) (by norm_num)
  · by_cases h61 : 61 ≤ p5
    · exact elim_ratio6 7 11 17 19 41 61 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge h41_eq.ge h61
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h59 : p5 ≤ 59 := by omega
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 41 hp4 h41_eq.le he4_1) (lower_e1_of_le 59 hp5 h59 he5_1)
        (by decide) (by norm_num)
  · by_cases h59 : 59 ≤ p5
    · exact elim_ratio6 7 11 17 19 43 59 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge h43_eq.ge h59
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h53 : p5 ≤ 53 := by
        by_contra hgt
        have heq : p5 = 55 ∨ p5 = 57 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp5
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 43 hp4 h43_eq.le he4_1) (lower_e1_of_le 53 hp5 h53 he5_1)
        (by decide) (by norm_num)

private lemma branch_11_no13_17_23 {b p0 p1 p2 p3 p4 p5 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h4o : p4 % 2 = 1) (h5o : p5 % 2 = 1) (h3d : p3 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp0_eq : p0 = 7) (hp1_eq : p1 = 11) (hp2_eq : p2 = 17) (hp3_eq : p3 = 23)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4, p5})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : 2801 * p0 ^ (2 * b.factorization p0) ≤ 2401 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : 16105 * p1 ^ (2 * b.factorization p1) ≤ 14641 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : 88741 * p2 ^ (2 * b.factorization p2) ≤ 83521 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (h23sq : 23 ∣ b → 529 ∣ b) (h29sq : 29 ∣ b → 841 ∣ b) (h31sq : 31 ∣ b → 961 ∣ b) :
    b.primeFactors = {7, 11, 17, 23, 37, 43} := by
  have he4_1 : 1 ≤ b.factorization p4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have he5_1 : 1 ≤ b.factorization p5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
  have he3_2 : 2 ≤ b.factorization p3 := by
    rw [hp3_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h23sq (hp3_eq ▸ h3d))
  have hl3 : 292561 * p3 ^ (2 * b.factorization p3) ≤ 279841 * sigma 1 (p3 ^ (2 * b.factorization p3)) := by
    have h := lower_e2_of_le 23 hp3 hp3_eq.le he3_2; norm_num at h ⊢; exact h
  have h4_29 : 29 ≤ p4 := by
    have := odd_ge_of_gt (hp3_eq ▸ h34) (by decide) h4o
    by_contra hlt
    have heq : p4 = 25 ∨ p4 = 27 := by omega
    rcases heq with rfl | rfl <;> norm_num at hp4
  have hp4_le37 : p4 ≤ 37 := by
    by_contra hgt37
    have h4_41 : 41 ≤ p4 := by
      by_contra hlt
      have heq39 : p4 = 39 := by omega
      rw [heq39] at hp4; norm_num at hp4
    have h5_43 : 43 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_41 h45) (by decide) h5o
    exact elim_ratio6 7 11 17 23 41 43 hp0 hp1 hp2 hp3 hp4 hp5
      hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge h4_41 h5_43
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  have hp4_cases : p4 = 29 ∨ p4 = 31 ∨ p4 = 37 := by
    by_contra hbad
    have heq : p4 = 33 ∨ p4 = 35 := by omega
    rcases heq with rfl | rfl <;> norm_num at hp4
  have hp4_eq : p4 = 37 := by
    rcases hp4_cases with h29_eq | h31_eq | h37_eq
    · have he4_2 : 2 ≤ b.factorization p4 := by
        rw [h29_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h29sq (h29_eq ▸ h4d))
      exfalso
      by_cases h67 : 67 ≤ p5
      · exact elim_ratio6 7 11 17 23 29 67 hp0 hp1 hp2 hp3 hp4 hp5
          hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge h29_eq.ge h67
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hP_eq hQ_eq hP_pos hup (by norm_num)
      · have h61 : p5 ≤ 61 := by
          by_contra hgt
          have heq : p5 = 63 ∨ p5 = 65 := by omega
          rcases heq with rfl | rfl <;> norm_num at hp5
        exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
          hl0 hl1 hl2 hl3 (lower_e2_of_le 29 hp4 h29_eq.le he4_2) (lower_e1_of_le 61 hp5 h61 he5_1)
          (by decide) (by norm_num)
    · have he4_2 : 2 ≤ b.factorization p4 := by
        rw [h31_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h31sq (h31_eq ▸ h4d))
      exfalso
      by_cases h59 : 59 ≤ p5
      · exact elim_ratio6 7 11 17 23 31 59 hp0 hp1 hp2 hp3 hp4 hp5
          hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge h31_eq.ge h59
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hP_eq hQ_eq hP_pos hup (by norm_num)
      · have h53 : p5 ≤ 53 := by
          by_contra hgt
          have heq : p5 = 55 ∨ p5 = 57 := by omega
          rcases heq with rfl | rfl <;> norm_num at hp5
        exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
          hl0 hl1 hl2 hl3 (lower_e2_of_le 31 hp4 h31_eq.le he4_2) (lower_e1_of_le 53 hp5 h53 he5_1)
          (by decide) (by norm_num)
    · exact h37_eq
  have hp5_le43 : p5 ≤ 43 := by
    by_contra hgt43
    have h47 : 47 ≤ p5 := by
      by_contra hlt
      have heq45 : p5 = 45 := by omega
      rw [heq45] at hp5; norm_num at hp5
    exact elim_ratio6 7 11 17 23 37 47 hp0 hp1 hp2 hp3 hp4 hp5
      hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge hp4_eq.ge h47
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  have hp5_eq : p5 = 43 := by
    by_contra hne43
    have h41 : p5 ≤ 41 := by
      have := odd_ge_of_gt (hp4_eq ▸ h45) (by decide) h5o; omega
    exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
      hl0 hl1 hl2 hl3 (lower_e1_of_le 37 hp4 hp4_eq.le he4_1) (lower_e1_of_le 41 hp5 h41 he5_1)
      (by decide) (by norm_num)
  rw [hp0_eq, hp1_eq, hp2_eq, hp3_eq, hp4_eq, hp5_eq] at hpf_set
  exact hpf_set

private lemma branch_11_no13_19_23 {b p0 p1 p2 p3 p4 p5 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h4o : p4 % 2 = 1) (h5o : p5 % 2 = 1) (h2d : p2 ∣ b) (h3d : p3 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp0_eq : p0 = 7) (hp1_eq : p1 = 11) (hp2_eq : p2 = 19) (hp3_eq : p3 = 23)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4, p5})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : 2801 * p0 ^ (2 * b.factorization p0) ≤ 2401 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : 16105 * p1 ^ (2 * b.factorization p1) ≤ 14641 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (h19sq : 19 ∣ b → 361 ∣ b) (h23sq : 23 ∣ b → 529 ∣ b)
    (h29sq : 29 ∣ b → 841 ∣ b) (h31sq : 31 ∣ b → 961 ∣ b) : False := by
  have he5_1 : 1 ≤ b.factorization p5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
  have he2_2 : 2 ≤ b.factorization p2 := by
    rw [hp2_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h19sq (hp2_eq ▸ h2d))
  have he3_2 : 2 ≤ b.factorization p3 := by
    rw [hp3_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h23sq (hp3_eq ▸ h3d))
  have hl2 : 137561 * p2 ^ (2 * b.factorization p2) ≤ 130321 * sigma 1 (p2 ^ (2 * b.factorization p2)) := by
    have h := lower_e2_of_le 19 hp2 hp2_eq.le he2_2; norm_num at h ⊢; exact h
  have hl3 : 292561 * p3 ^ (2 * b.factorization p3) ≤ 279841 * sigma 1 (p3 ^ (2 * b.factorization p3)) := by
    have h := lower_e2_of_le 23 hp3 hp3_eq.le he3_2; norm_num at h ⊢; exact h
  have h4_29 : 29 ≤ p4 := by
    have := odd_ge_of_gt (hp3_eq ▸ h34) (by decide) h4o
    by_contra hlt
    have heq : p4 = 25 ∨ p4 = 27 := by omega
    rcases heq with rfl | rfl <;> norm_num at hp4
  have hp4_le31 : p4 ≤ 31 := by
    by_contra hgt31
    have h4_37 : 37 ≤ p4 := by
      by_contra hlt
      have heq : p4 = 33 ∨ p4 = 35 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp4
    have h5_41 : 41 ≤ p5 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h4_37 h45) (by decide) h5o
      by_contra hlt
      have heq39 : p5 = 39 := by omega
      rw [heq39] at hp5; norm_num at hp5
    exact elim_ratio6 7 11 19 23 37 41 hp0 hp1 hp2 hp3 hp4 hp5
      hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge h4_37 h5_41
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  rcases (by omega : p4 = 29 ∨ p4 = 31) with h29_eq | h31_eq
  · have he4_2 : 2 ≤ b.factorization p4 := by
      rw [h29_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h29sq (h29_eq ▸ h4d))
    by_cases h47 : 47 ≤ p5
    · exact elim_ratio6 7 11 19 23 29 47 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge h29_eq.ge h47
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h43 : p5 ≤ 43 := by
        by_contra hgt
        have heq45 : p5 = 45 := by omega
        rw [heq45] at hp5; norm_num at hp5
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e2_of_le 29 hp4 h29_eq.le he4_2) (lower_e1_of_le 43 hp5 h43 he5_1)
        (by decide) (by norm_num)
  · have he4_2 : 2 ≤ b.factorization p4 := by
      rw [h31_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h31sq (h31_eq ▸ h4d))
    by_cases h41 : 41 ≤ p5
    · exact elim_ratio6 7 11 19 23 31 41 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge h31_eq.ge h41
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h37 : p5 ≤ 37 := by
        by_contra hgt
        have heq39 : p5 = 39 := by omega
        rw [heq39] at hp5; norm_num at hp5
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e2_of_le 31 hp4 h31_eq.le he4_2) (lower_e1_of_le 37 hp5 h37 he5_1)
        (by decide) (by norm_num)

private lemma branch_11_no13 {b p0 p1 p2 p3 p4 p5 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h1o : p1 % 2 = 1) (h3o : p3 % 2 = 1) (h4o : p4 % 2 = 1) (h5o : p5 % 2 = 1)
    (h2d : p2 ∣ b) (h3d : p3 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp0_eq : p0 = 7) (h11 : 11 ∣ b) (h13 : ¬ 13 ∣ b) (h11imp : 13 ∣ b ∨ 17 ∣ b ∨ (19 ∣ b ∧ 23 ∣ b))
    (hpf_to : b.primeFactors = ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4, p5})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : 2801 * p0 ^ (2 * b.factorization p0) ≤ 2401 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (h121 : 121 ∣ b)
    (h17sq : 17 ∣ b → 289 ∣ b) (h19sq : 19 ∣ b → 361 ∣ b) (h23sq : 23 ∣ b → 529 ∣ b)
    (h29sq : 29 ∣ b → 841 ∣ b) (h31sq : 31 ∣ b → 961 ∣ b) :
    b.primeFactors = {7, 11, 17, 23, 37, 43} := by
  have h11_mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hb0⟩
  have hp1_eq : p1 = 11 := by
    rw [hpf_to] at h11_mem
    exact find_11_eq_p1 hp1 h01 h12 h23 h34 h45 hp0_eq h1o h11_mem
  have he1_2 : 2 ≤ b.factorization p1 := by
    rw [hp1_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h121
  have hl1 : 16105 * p1 ^ (2 * b.factorization p1) ≤ 14641 * sigma 1 (p1 ^ (2 * b.factorization p1)) := by
    have h := lower_e2_of_le 11 hp1 hp1_eq.le he1_2; norm_num at h ⊢; exact h
  have h2o : p2 % 2 = 1 := by
    rcases hp2.eq_two_or_odd with h2e | h2o
    · exfalso; omega
    · exact h2o
  have hp2_ne13 : p2 ≠ 13 := by rintro rfl; exact h13 h2d
  by_cases h17 : 17 ∣ b
  · have h17_mem : 17 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17, hb0⟩
    have hp2_eq : p2 = 17 := by
      rw [hpf_to] at h17_mem
      exact find_17_eq_p2_11 hp2 h01 h12 h23 h34 h45 hp1_eq hp2_ne13 h2o h17_mem
    have he2_2 : 2 ≤ b.factorization p2 := by
      rw [hp2_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h17sq h17)
    have hl2 : 88741 * p2 ^ (2 * b.factorization p2) ≤ 83521 * sigma 1 (p2 ^ (2 * b.factorization p2)) := by
      have h := lower_e2_of_le 17 hp2 hp2_eq.le he2_2; norm_num at h ⊢; exact h
    have hp3_ge19 : 19 ≤ p3 := odd_ge_of_gt (hp2_eq ▸ h23) (by decide) h3o
    have hp3_le23 : p3 ≤ 23 := by
      by_contra hgt23
      have h3_29 : 29 ≤ p3 := by
        by_contra hlt
        have heq : p3 = 25 ∨ p3 = 27 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp3
      have h4_31 : 31 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_29 h34) (by decide) h4o
      have h5_37 : 37 ≤ p5 := by
        have := odd_ge_of_gt (lt_of_le_of_lt h4_31 h45) (by decide) h5o
        by_contra hlt
        have heq : p5 = 33 ∨ p5 = 35 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp5
      exact elim_ratio6 7 11 17 29 31 37 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h3_29 h4_31 h5_37
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    have hp3_eq : p3 = 23 := by
      by_contra hne23
      have h3_19 : p3 = 19 := by
        by_contra hne19
        have heq21 : p3 = 21 := by omega
        rw [heq21] at hp3; norm_num at hp3
      have he3_2 : 2 ≤ b.factorization p3 := by
        rw [h3_19]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h19sq (h3_19 ▸ h3d))
      have hl3 : 137561 * p3 ^ (2 * b.factorization p3) ≤ 130321 * sigma 1 (p3 ^ (2 * b.factorization p3)) := by
        have h := lower_e2_of_le 19 hp3 h3_19.le he3_2; norm_num at h ⊢; exact h
      exact branch_11_no13_17_19 hb0 hp0 hp1 hp2 hp3 hp4 hp5 h4o h5o h4d h5d
        h01 h12 h23 h34 h45 hp0_eq hp1_eq hp2_eq h3_19 hpf_set hP_eq hQ_eq hP_pos hup h2sig
        hl0 hl1 hl2 hl3 h23sq h29sq h31sq
    exact branch_11_no13_17_23 hb0 hp0 hp1 hp2 hp3 hp4 hp5 h4o h5o h3d h4d h5d
      h01 h12 h23 h34 h45 hp0_eq hp1_eq hp2_eq hp3_eq hpf_set hP_eq hQ_eq hP_pos hup h2sig
      hl0 hl1 hl2 h23sq h29sq h31sq
  · rcases h11imp with h | h | ⟨h19, hb23⟩
    · exact absurd h h13
    · exact absurd h h17
    · have h19_mem : 19 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19, hb0⟩
      have hp2_ne17 : p2 ≠ 17 := by rintro rfl; exact h17 h2d
      have hp2_eq : p2 = 19 := by
        rw [hpf_to] at h19_mem
        exact find_19_eq_p2_11 hp2 h01 h12 h23 h34 h45 hp1_eq hp2_ne13 hp2_ne17 h2o h19_mem
      have h23_mem : 23 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb23, hb0⟩
      have hp3_eq : p3 = 23 := by
        rw [hpf_to] at h23_mem
        exact find_23_eq_p3 hp3 h01 h12 h23 h34 h45 hp2_eq h3o h23_mem
      exfalso
      exact branch_11_no13_19_23 hb0 hp0 hp1 hp2 hp3 hp4 hp5 h4o h5o h2d h3d h4d h5d
        h01 h12 h23 h34 h45 hp0_eq hp1_eq hp2_eq hp3_eq hpf_set hP_eq hQ_eq hP_pos hup h2sig
        hl0 hl1 h19sq h23sq h29sq h31sq

private lemma branch_11_13_p29 {b p0 p1 p2 p3 p4 p5 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h4o : p4 % 2 = 1) (h5o : p5 % 2 = 1) (h3d : p3 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp0_eq : p0 = 7) (hp1_eq : p1 = 11) (hp2_eq : p2 = 13) (h29_eq : p3 = 29)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4, p5})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : 2801 * p0 ^ (2 * b.factorization p0) ≤ 2401 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : 16105 * p1 ^ (2 * b.factorization p1) ≤ 14641 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : 30941 * p2 ^ (2 * b.factorization p2) ≤ 28561 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (h29sq : 29 ∣ b → 841 ∣ b) (h31sq : 31 ∣ b → 961 ∣ b) : False := by
  have he4_1 : 1 ≤ b.factorization p4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have he5_1 : 1 ≤ b.factorization p5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
  have he3_2 : 2 ≤ b.factorization p3 := by
    rw [h29_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h29sq (h29_eq ▸ h3d))
  have hl3 : 732541 * p3 ^ (2 * b.factorization p3) ≤ 707281 * sigma 1 (p3 ^ (2 * b.factorization p3)) := by
    have h := lower_e2_of_le 29 hp3 h29_eq.le he3_2; norm_num at h ⊢; exact h
  have h4_31 : 31 ≤ p4 := odd_ge_of_gt (h29_eq ▸ h34) (by decide) h4o
  have hp4_le43 : p4 ≤ 43 := by
    by_contra hgt43
    have h4_47 : 47 ≤ p4 := by
      by_contra hlt
      have heq45 : p4 = 45 := by omega
      rw [heq45] at hp4; norm_num at hp4
    have h5_53 : 53 ≤ p5 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h4_47 h45) (by decide) h5o
      by_contra hlt
      have heq : p5 = 49 ∨ p5 = 51 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp5
    exact elim_ratio6 7 11 13 29 47 53 hp0 hp1 hp2 hp3 hp4 hp5
      hp0_eq.ge hp1_eq.ge hp2_eq.ge h29_eq.ge h4_47 h5_53
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  have hp4_cases : p4 = 31 ∨ p4 = 37 ∨ p4 = 41 ∨ p4 = 43 := by
    by_contra hbad
    have heq : p4 = 33 ∨ p4 = 35 ∨ p4 = 39 := by omega
    rcases heq with rfl | rfl | rfl <;> norm_num at hp4
  rcases hp4_cases with h31_eq | h37_eq | h41_eq | h43_eq
  · have he4_2 : 2 ≤ b.factorization p4 := by
      rw [h31_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h31sq (h31_eq ▸ h4d))
    by_cases h127 : 127 ≤ p5
    · exact elim_ratio6 7 11 13 29 31 127 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h29_eq.ge h31_eq.ge h127
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h113 : p5 ≤ 113 := by
        by_contra hgt
        have heq : p5 = 115 ∨ p5 = 117 ∨ p5 = 119 ∨ p5 = 121 ∨ p5 = 123 ∨ p5 = 125 := by omega
        rcases heq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp5
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e2_of_le 31 hp4 h31_eq.le he4_2) (lower_e1_of_le 113 hp5 h113 he5_1)
        (by decide) (by norm_num)
  · by_cases h79 : 79 ≤ p5
    · exact elim_ratio6 7 11 13 29 37 79 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h29_eq.ge h37_eq.ge h79
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h73 : p5 ≤ 73 := by
        by_contra hgt
        have heq : p5 = 75 ∨ p5 = 77 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp5
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 37 hp4 h37_eq.le he4_1) (lower_e1_of_le 73 hp5 h73 he5_1)
        (by decide) (by norm_num)
  · by_cases h67 : 67 ≤ p5
    · exact elim_ratio6 7 11 13 29 41 67 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h29_eq.ge h41_eq.ge h67
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h61 : p5 ≤ 61 := by
        by_contra hgt
        have heq : p5 = 63 ∨ p5 = 65 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp5
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 41 hp4 h41_eq.le he4_1) (lower_e1_of_le 61 hp5 h61 he5_1)
        (by decide) (by norm_num)
  · by_cases h59 : 59 ≤ p5
    · exact elim_ratio6 7 11 13 29 43 59 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h29_eq.ge h43_eq.ge h59
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h53 : p5 ≤ 53 := by
        by_contra hgt
        have heq : p5 = 55 ∨ p5 = 57 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp5
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 43 hp4 h43_eq.le he4_1) (lower_e1_of_le 53 hp5 h53 he5_1)
        (by decide) (by norm_num)

private lemma branch_11_13_p31 {b p0 p1 p2 p3 p4 p5 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h4o : p4 % 2 = 1) (h5o : p5 % 2 = 1) (h3d : p3 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp0_eq : p0 = 7) (hp1_eq : p1 = 11) (hp2_eq : p2 = 13) (h31_eq : p3 = 31)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4, p5})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : 2801 * p0 ^ (2 * b.factorization p0) ≤ 2401 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : 16105 * p1 ^ (2 * b.factorization p1) ≤ 14641 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : 30941 * p2 ^ (2 * b.factorization p2) ≤ 28561 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (h31sq : 31 ∣ b → 961 ∣ b) : False := by
  have he4_1 : 1 ≤ b.factorization p4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have he5_1 : 1 ≤ b.factorization p5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
  have he3_2 : 2 ≤ b.factorization p3 := by
    rw [h31_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h31sq (h31_eq ▸ h3d))
  have hl3 : 954305 * p3 ^ (2 * b.factorization p3) ≤ 923521 * sigma 1 (p3 ^ (2 * b.factorization p3)) := by
    have h := lower_e2_of_le 31 hp3 h31_eq.le he3_2; norm_num at h ⊢; exact h
  have h4_37 : 37 ≤ p4 := by
    have := odd_ge_of_gt (h31_eq ▸ h34) (by decide) h4o
    by_contra hlt
    have heq : p4 = 33 ∨ p4 = 35 := by omega
    rcases heq with rfl | rfl <;> norm_num at hp4
  have hp4_le43 : p4 ≤ 43 := by
    by_contra hgt43
    have h4_47 : 47 ≤ p4 := by
      by_contra hlt
      have heq45 : p4 = 45 := by omega
      rw [heq45] at hp4; norm_num at hp4
    have h5_53 : 53 ≤ p5 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h4_47 h45) (by decide) h5o
      by_contra hlt
      have heq : p5 = 49 ∨ p5 = 51 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp5
    exact elim_ratio6 7 11 13 31 47 53 hp0 hp1 hp2 hp3 hp4 hp5
      hp0_eq.ge hp1_eq.ge hp2_eq.ge h31_eq.ge h4_47 h5_53
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  have hp4_cases : p4 = 37 ∨ p4 = 41 ∨ p4 = 43 := by
    by_contra hbad
    have heq39 : p4 = 39 := by omega
    rw [heq39] at hp4; norm_num at hp4
  rcases hp4_cases with h37_eq | h41_eq | h43_eq
  · by_cases h67 : 67 ≤ p5
    · exact elim_ratio6 7 11 13 31 37 67 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h31_eq.ge h37_eq.ge h67
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h61 : p5 ≤ 61 := by
        by_contra hgt
        have heq : p5 = 63 ∨ p5 = 65 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp5
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 37 hp4 h37_eq.le he4_1) (lower_e1_of_le 61 hp5 h61 he5_1)
        (by decide) (by norm_num)
  · by_cases h59 : 59 ≤ p5
    · exact elim_ratio6 7 11 13 31 41 59 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h31_eq.ge h41_eq.ge h59
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h53 : p5 ≤ 53 := by
        by_contra hgt
        have heq : p5 = 55 ∨ p5 = 57 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp5
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 41 hp4 h41_eq.le he4_1) (lower_e1_of_le 53 hp5 h53 he5_1)
        (by decide) (by norm_num)
  · by_cases h53 : 53 ≤ p5
    · exact elim_ratio6 7 11 13 31 43 53 hp0 hp1 hp2 hp3 hp4 hp5
        hp0_eq.ge hp1_eq.ge hp2_eq.ge h31_eq.ge h43_eq.ge h53
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    · have h47 : p5 ≤ 47 := by
        by_contra hgt
        have heq : p5 = 49 ∨ p5 = 51 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp5
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e1_of_le 43 hp4 h43_eq.le he4_1) (lower_e1_of_le 47 hp5 h47 he5_1)
        (by decide) (by norm_num)

private lemma prime_le_of_not_ge_67 {p : ℕ} (hp : p.Prime) (h : ¬ 67 ≤ p) (ho : p % 2 = 1) : p ≤ 61 := by
  by_contra hgt
  have heq : p = 63 ∨ p = 65 := by omega
  rcases heq with rfl | rfl <;> norm_num at hp

private lemma branch_11_13_p17 {b p0 p1 p2 p3 p4 p5 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h4o : p4 % 2 = 1) (h5o : p5 % 2 = 1) (h3d : p3 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp0_eq : p0 = 7) (hp1_eq : p1 = 11) (hp2_eq : p2 = 13) (h17_eq : p3 = 17)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4, p5})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : 2801 * p0 ^ (2 * b.factorization p0) ≤ 2401 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : 16105 * p1 ^ (2 * b.factorization p1) ≤ 14641 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : 30941 * p2 ^ (2 * b.factorization p2) ≤ 28561 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (h17sq : 17 ∣ b → 289 ∣ b) :
    17 ∣ b ∧ 289 ∣ b ∧ (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 67 ≤ p ∧ p ≤ 127) := by
  have he4_1 : 1 ≤ b.factorization p4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have he5_1 : 1 ≤ b.factorization p5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
  have hl5_triv : 1 * p5 ^ (2 * b.factorization p5) ≤ 1 * sigma 1 (p5 ^ (2 * b.factorization p5)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero (2 * b.factorization p5) hp5.ne_zero)
  have h17d : 17 ∣ b := h17_eq ▸ h3d
  have h289 := h17sq h17d
  have he3_2 : 2 ≤ b.factorization p3 := by
    rw [h17_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h289
  have hl3 : 88741 * p3 ^ (2 * b.factorization p3) ≤ 83521 * sigma 1 (p3 ^ (2 * b.factorization p3)) := by
    have h := lower_e2_of_le 17 hp3 h17_eq.le he3_2; norm_num at h ⊢; exact h
  have h4_67 : 67 ≤ p4 := by
    by_contra hlt67
    have h61 : p4 ≤ 61 := prime_le_of_not_ge_67 hp4 hlt67 h4o
    exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
      hl0 hl1 hl2 hl3 (lower_e1_of_le 61 hp4 h61 he4_1) hl5_triv (by decide) (by norm_num)
  have h4_127 : p4 ≤ 127 := by
    by_contra hgt127
    have h4_131 : 131 ≤ p4 := by
      by_contra hlt
      have heq129 : p4 = 129 := by omega
      rw [heq129] at hp4; norm_num at hp4
    have h5_137 : 137 ≤ p5 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h4_131 h45) (by decide) h5o
      by_contra hlt
      have heq : p5 = 133 ∨ p5 = 135 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp5
    exact elim_ratio6 7 11 13 17 131 137 hp0 hp1 hp2 hp3 hp4 hp5
      hp0_eq.ge hp1_eq.ge hp2_eq.ge h17_eq.ge h4_131 h5_137
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  exact ⟨h17d, h289, p4, hp4, h4d, h4_67, h4_127⟩

private lemma branch_11_13_p19 {b p0 p1 p2 p3 p4 p5 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h4o : p4 % 2 = 1) (h5o : p5 % 2 = 1) (h3d : p3 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp0_eq : p0 = 7) (hp1_eq : p1 = 11) (hp2_eq : p2 = 13) (h19_eq : p3 = 19)
    (hpf_to : b.primeFactors = ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4, p5})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : 2801 * p0 ^ (2 * b.factorization p0) ≤ 2401 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : 16105 * p1 ^ (2 * b.factorization p1) ≤ 14641 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : 30941 * p2 ^ (2 * b.factorization p2) ≤ 28561 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (h19sq : 19 ∣ b → 361 ∣ b) :
    19 ∣ b ∧ 361 ∣ b ∧ ¬ 17 ∣ b ∧ (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 47 ≤ p ∧ p ≤ 83) := by
  have he4_1 : 1 ≤ b.factorization p4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have he5_1 : 1 ≤ b.factorization p5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
  have hl5_triv : 1 * p5 ^ (2 * b.factorization p5) ≤ 1 * sigma 1 (p5 ^ (2 * b.factorization p5)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero (2 * b.factorization p5) hp5.ne_zero)
  have h19d : 19 ∣ b := h19_eq ▸ h3d
  have h361 := h19sq h19d
  have h17n : ¬ 17 ∣ b := by
    intro h17d
    have h17_mem := Nat.mem_primeFactors.mpr ⟨by decide, h17d, hb0⟩
    rw [hpf_to] at h17_mem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h17_mem
    rcases h17_mem with h | h | h | h | h | h <;> omega
  have he3_2 : 2 ≤ b.factorization p3 := by
    rw [h19_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h361
  have hl3 : 137561 * p3 ^ (2 * b.factorization p3) ≤ 130321 * sigma 1 (p3 ^ (2 * b.factorization p3)) := by
    have h := lower_e2_of_le 19 hp3 h19_eq.le he3_2; norm_num at h ⊢; exact h
  have h4_47 : 47 ≤ p4 := by
    by_contra hlt47
    have h43 : p4 ≤ 43 := by
      by_contra hgt
      have heq45 : p4 = 45 := by omega
      rw [heq45] at hp4; norm_num at hp4
    exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
      hl0 hl1 hl2 hl3 (lower_e1_of_le 43 hp4 h43 he4_1) hl5_triv (by decide) (by norm_num)
  have h4_83 : p4 ≤ 83 := by
    by_contra hgt83
    have h4_89 : 89 ≤ p4 := by
      by_contra hlt
      have heq : p4 = 85 ∨ p4 = 87 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp4
    have h5_97 : 97 ≤ p5 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h4_89 h45) (by decide) h5o
      by_contra hlt
      have heq : p5 = 91 ∨ p5 = 93 ∨ p5 = 95 := by omega
      rcases heq with rfl | rfl | rfl <;> norm_num at hp5
    exact elim_ratio6 7 11 13 19 89 97 hp0 hp1 hp2 hp3 hp4 hp5
      hp0_eq.ge hp1_eq.ge hp2_eq.ge h19_eq.ge h4_89 h5_97
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  exact ⟨h19d, h361, h17n, p4, hp4, h4d, h4_47, h4_83⟩

private lemma branch_11_13_p23 {b p0 p1 p2 p3 p4 p5 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h4o : p4 % 2 = 1) (h5o : p5 % 2 = 1) (h3d : p3 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp0_eq : p0 = 7) (hp1_eq : p1 = 11) (hp2_eq : p2 = 13) (h23_eq : p3 = 23)
    (hpf_to : b.primeFactors = ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4, p5})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : 2801 * p0 ^ (2 * b.factorization p0) ≤ 2401 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : 16105 * p1 ^ (2 * b.factorization p1) ≤ 14641 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : 30941 * p2 ^ (2 * b.factorization p2) ≤ 28561 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (h23sq : 23 ∣ b → 529 ∣ b) (h29sq : 29 ∣ b → 841 ∣ b) (h31sq : 31 ∣ b → 961 ∣ b) :
    23 ∣ b ∧ 529 ∣ b ∧ ¬ 17 ∣ b ∧ ¬ 19 ∣ b ∧ (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 37 ≤ p ∧ p ≤ 61) := by
  have he5_1 : 1 ≤ b.factorization p5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
  have hl5_triv : 1 * p5 ^ (2 * b.factorization p5) ≤ 1 * sigma 1 (p5 ^ (2 * b.factorization p5)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero (2 * b.factorization p5) hp5.ne_zero)
  have h23d : 23 ∣ b := h23_eq ▸ h3d
  have h529 := h23sq h23d
  have h17n : ¬ 17 ∣ b := by
    intro h17d
    have h17_mem := Nat.mem_primeFactors.mpr ⟨by decide, h17d, hb0⟩
    rw [hpf_to] at h17_mem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h17_mem
    rcases h17_mem with h | h | h | h | h | h <;> omega
  have h19n : ¬ 19 ∣ b := by
    intro h19d
    have h19_mem := Nat.mem_primeFactors.mpr ⟨by decide, h19d, hb0⟩
    rw [hpf_to] at h19_mem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h19_mem
    rcases h19_mem with h | h | h | h | h | h <;> omega
  have he3_2 : 2 ≤ b.factorization p3 := by
    rw [h23_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h529
  have hl3 : 292561 * p3 ^ (2 * b.factorization p3) ≤ 279841 * sigma 1 (p3 ^ (2 * b.factorization p3)) := by
    have h := lower_e2_of_le 23 hp3 h23_eq.le he3_2; norm_num at h ⊢; exact h
  have h4_37 : 37 ≤ p4 := by
    by_contra hlt37
    have h4_2931 : p4 = 29 ∨ p4 = 31 := by
      have := odd_ge_of_gt (h23_eq ▸ h34) (by decide) h4o
      by_contra hbad
      have heq : p4 = 25 ∨ p4 = 27 ∨ p4 = 33 ∨ p4 = 35 := by omega
      rcases heq with rfl | rfl | rfl | rfl <;> norm_num at hp4
    rcases h4_2931 with h29 | h31
    · have he4_2 : 2 ≤ b.factorization p4 := by
        rw [h29]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h29sq (h29 ▸ h4d))
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e2_of_le 29 hp4 h29.le he4_2) hl5_triv (by decide) (by norm_num)
    · have he4_2 : 2 ≤ b.factorization p4 := by
        rw [h31]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp (h31sq (h31 ▸ h4d))
      exact elim_6pow_fac hb0 hp0 hp1 hp2 hp3 hp4 hp5 h01 h12 h23 h34 h45 hpf_set h2sig
        hl0 hl1 hl2 hl3 (lower_e2_of_le 31 hp4 h31.le he4_2) hl5_triv (by decide) (by norm_num)
  have h4_61 : p4 ≤ 61 := by
    by_contra hgt61
    have h4_67 : 67 ≤ p4 := by
      by_contra hlt
      have heq : p4 = 63 ∨ p4 = 65 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp4
    have h5_71 : 71 ≤ p5 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h4_67 h45) (by decide) h5o
      by_contra hlt
      have heq69 : p5 = 69 := by omega
      rw [heq69] at hp5; norm_num at hp5
    exact elim_ratio6 7 11 13 23 67 71 hp0 hp1 hp2 hp3 hp4 hp5
      hp0_eq.ge hp1_eq.ge hp2_eq.ge h23_eq.ge h4_67 h5_71
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  exact ⟨h23d, h529, h17n, h19n, p4, hp4, h4d, h4_37, h4_61⟩

private lemma branch_11_13 {b p0 p1 p2 p3 p4 p5 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h1o : p1 % 2 = 1) (h2o : p2 % 2 = 1) (h3o : p3 % 2 = 1) (h4o : p4 % 2 = 1) (h5o : p5 % 2 = 1)
    (h3d : p3 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp0_eq : p0 = 7) (h11 : 11 ∣ b) (h13 : 13 ∣ b)
    (hpf_to : b.primeFactors = ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4, p5})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : 2801 * p0 ^ (2 * b.factorization p0) ≤ 2401 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (h121 : 121 ∣ b) (h169 : 169 ∣ b)
    (h17sq : 17 ∣ b → 289 ∣ b) (h19sq : 19 ∣ b → 361 ∣ b) (h23sq : 23 ∣ b → 529 ∣ b)
    (h29sq : 29 ∣ b → 841 ∣ b) (h31sq : 31 ∣ b → 961 ∣ b) :
    (17 ∣ b ∧ 289 ∣ b ∧ (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 67 ≤ p ∧ p ≤ 127)) ∨
      (19 ∣ b ∧ 361 ∣ b ∧ ¬ 17 ∣ b ∧ (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 47 ≤ p ∧ p ≤ 83)) ∨
      (23 ∣ b ∧ 529 ∣ b ∧ ¬ 17 ∣ b ∧ ¬ 19 ∣ b ∧ (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 37 ≤ p ∧ p ≤ 61)) := by
  have h11_mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hb0⟩
  have hp1_eq : p1 = 11 := by
    rw [hpf_to] at h11_mem
    exact find_11_eq_p1 hp1 h01 h12 h23 h34 h45 hp0_eq h1o h11_mem
  have h13_mem : 13 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hb0⟩
  have hp2_eq : p2 = 13 := by
    rw [hpf_to] at h13_mem
    exact find_13_eq_p2 h01 h12 h23 h34 h45 hp1_eq h2o h13_mem
  have he1_2 : 2 ≤ b.factorization p1 := by
    rw [hp1_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h121
  have he2_2 : 2 ≤ b.factorization p2 := by
    rw [hp2_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h169
  have hl1 : 16105 * p1 ^ (2 * b.factorization p1) ≤ 14641 * sigma 1 (p1 ^ (2 * b.factorization p1)) := by
    have h := lower_e2_of_le 11 hp1 hp1_eq.le he1_2; norm_num at h ⊢; exact h
  have hl2 : 30941 * p2 ^ (2 * b.factorization p2) ≤ 28561 * sigma 1 (p2 ^ (2 * b.factorization p2)) := by
    have h := lower_e2_of_le 13 hp2 hp2_eq.le he2_2; norm_num at h ⊢; exact h
  have h3_17 : 17 ≤ p3 := by
    have := odd_ge_of_gt (hp2_eq ▸ h23) (by decide) h3o
    by_contra hlt
    have heq15 : p3 = 15 := by omega
    rw [heq15] at hp3; norm_num at hp3
  have hp3_le31 : p3 ≤ 31 := by
    by_contra hgt31
    have h3_37 : 37 ≤ p3 := by
      by_contra hlt
      have heq : p3 = 33 ∨ p3 = 35 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp3
    have h4_41 : 41 ≤ p4 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h3_37 h34) (by decide) h4o
      by_contra hlt
      have heq39 : p4 = 39 := by omega
      rw [heq39] at hp4; norm_num at hp4
    have h5_43 : 43 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_41 h45) (by decide) h5o
    exact elim_ratio6 7 11 13 37 41 43 hp0 hp1 hp2 hp3 hp4 hp5
      hp0_eq.ge hp1_eq.ge hp2_eq.ge h3_37 h4_41 h5_43
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP_eq hQ_eq hP_pos hup (by norm_num)
  have hp3_cases : p3 = 17 ∨ p3 = 19 ∨ p3 = 23 ∨ p3 = 29 ∨ p3 = 31 := by
    by_contra hbad
    have heq : p3 = 21 ∨ p3 = 25 ∨ p3 = 27 := by omega
    rcases heq with rfl | rfl | rfl <;> norm_num at hp3
  rcases hp3_cases with h17_eq | h19_eq | h23_eq | h29_eq | h31_eq
  · exact Or.inl (branch_11_13_p17 hb0 hp0 hp1 hp2 hp3 hp4 hp5 h4o h5o h3d h4d h5d
      h01 h12 h23 h34 h45 hp0_eq hp1_eq hp2_eq h17_eq hpf_set hP_eq hQ_eq hP_pos hup h2sig
      hl0 hl1 hl2 h17sq)
  · exact Or.inr (Or.inl (branch_11_13_p19 hb0 hp0 hp1 hp2 hp3 hp4 hp5 h4o h5o h3d h4d h5d
      h01 h12 h23 h34 h45 hp0_eq hp1_eq hp2_eq h19_eq hpf_to hpf_set hP_eq hQ_eq hP_pos hup h2sig
      hl0 hl1 hl2 h19sq))
  · exact Or.inr (Or.inr (branch_11_13_p23 hb0 hp0 hp1 hp2 hp3 hp4 hp5 h4o h5o h3d h4d h5d
      h01 h12 h23 h34 h45 hp0_eq hp1_eq hp2_eq h23_eq hpf_to hpf_set hP_eq hQ_eq hP_pos hup h2sig
      hl0 hl1 hl2 h23sq h29sq h31sq))
  · exact False.elim (branch_11_13_p29 hb0 hp0 hp1 hp2 hp3 hp4 hp5 h4o h5o h3d h4d h5d
      h01 h12 h23 h34 h45 hp0_eq hp1_eq hp2_eq h29_eq hpf_set hP_eq hQ_eq hP_pos hup h2sig
      hl0 hl1 hl2 h29sq h31sq)
  · exact False.elim (branch_11_13_p31 hb0 hp0 hp1 hp2 hp3 hp4 hp5 h4o h5o h3d h4d h5d
      h01 h12 h23 h34 h45 hp0_eq hp1_eq hp2_eq h31_eq hpf_set hP_eq hQ_eq hP_pos hup h2sig
      hl0 hl1 hl2 h31sq)

/-- Case `¬ 11 ∣ b`: uniquely forces `b.primeFactors = {7, 13, 17, 19, 29, 47}`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → 49 ∣ b → 169 ∣ b → 289 ∣ b → 361 ∣ b → 841 ∣ b →
    b.primeFactors = {7, 13, 17, 19, 29, 47} →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

/-- Case `11 ∣ b ∧ ¬ 13 ∣ b`: uniquely forces `b.primeFactors = {7, 11, 17, 23, 37, 43}`. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → 49 ∣ b → 121 ∣ b → 289 ∣ b → 529 ∣ b →
    b.primeFactors = {7, 11, 17, 23, 37, 43} →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

/-- Case `11 ∣ b ∧ 13 ∣ b`: forces `p3 ∈ {17, 19, 23}` with tight `p4` bounds. -/
def H3 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 6 → 49 ∣ b → 121 ∣ b → 169 ∣ b →
    ((17 ∣ b ∧ 289 ∣ b ∧ (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 67 ≤ p ∧ p ≤ 127)) ∨
      (19 ∣ b ∧ 361 ∣ b ∧ ¬ 17 ∣ b ∧ (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 47 ≤ p ∧ p ≤ 83)) ∨
      (23 ∣ b ∧ 529 ∣ b ∧ ¬ 17 ∣ b ∧ ¬ 19 ∣ b ∧ (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 37 ≤ p ∧ p ≤ 61))) →
    (17 ∣ b → 289 ∣ b) → (19 ∣ b → 361 ∣ b) → (23 ∣ b → 529 ∣ b) →
    (29 ∣ b → 841 ∣ b) → (31 ∣ b → 961 ∣ b) →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 b hodd hb3 hb5 hc6 h49 hor1 hor2 h11sq h13sq h17sq h19sq h23sq h29sq h31sq
    hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs4 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb7 : 7 ∣ b := dvd_trans (by decide) h49
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 7) (Nat.le_of_dvd hb_pos hb7)
  have hup := upper_prod_ratio hb_gt1 heq
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hc6]
  have hnd : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 7 ≤ x ∧ x % 2 = 1 ∧ x ∣ b := fun x hx => by
    have hx' : x ∈ b.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
    have hpx := Nat.prime_of_mem_primeFactors hx'
    have hdx := Nat.dvd_of_mem_primeFactors hx'
    have hxo : x % 2 = 1 := by
      rcases hpx.eq_two_or_odd with rfl | ho
      · exact absurd hdx (fun h2' => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2'))
      · exact ho
    have hx2 : 2 ≤ x := hpx.two_le
    have h7x : 7 ≤ x := by
      by_contra hlt7
      have hx35 : x = 3 ∨ x = 5 := by omega
      rcases hx35 with rfl | rfl
      · exact hb3 hdx
      · exact hb5 hdx
    exact ⟨hpx, h7x, hxo, hdx⟩
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  obtain ⟨hp0, h0_7, _, _⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, h1d⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, h2d⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, h3d⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4o, h4d⟩ := hmem p4 (by simp)
  obtain ⟨hp5, _, h5o, h5d⟩ := hmem p5 (by simp)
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
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).2).1 (by simp [h]))
  have hpf_to : b.primeFactors = ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    exact congrArg List.toFinset hL
  have hpf_set : b.primeFactors = {p0, p1, p2, p3, p4, p5} := by
    rw [hpf_to]
    ext x; simp
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))) := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, id x = _
    rw [hL, prod_toFinset_of_nodup hnd id]
    simp; ring
  have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))) := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, (x - 1) = _
    rw [hL, prod_toFinset_of_nodup hnd (fun q => q - 1)]
    simp; ring
  have h7_mem : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb7, hb0⟩
  have hp0_eq : p0 = 7 := by
    rw [hpf_to] at h7_mem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h7_mem
    rcases h7_mem with h | h | h | h | h | h
    · exact h.symm
    · exfalso; linarith only [h01, h0_7, h]
    · exfalso; linarith only [h01, h12, h0_7, h]
    · exfalso; linarith only [h01, h12, h23, h0_7, h]
    · exfalso; linarith only [h01, h12, h23, h34, h0_7, h]
    · exfalso; linarith only [h01, h12, h23, h34, h45, h0_7, h]
  have he0_2 : 2 ≤ b.factorization p0 := by
    rw [hp0_eq]; exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h49
  have hl0 : 2801 * p0 ^ (2 * b.factorization p0) ≤
      2401 * sigma 1 (p0 ^ (2 * b.factorization p0)) := by
    have h := prime_pow_sigma_lower4 hp0 he0_2
    rw [hp0_eq] at h ⊢; norm_num at h ⊢; exact h
  by_cases h11 : 11 ∣ b
  · have h121 := h11sq h11
    by_cases h13 : 13 ∣ b
    · have h169 := h13sq h13
      have hdisj := branch_11_13 hb0 hp0 hp1 hp2 hp3 hp4 hp5 h1o h2o h3o h4o h5o
        h3d h4d h5d h01 h12 h23 h34 h45 hp0_eq h11 h13 hpf_to hpf_set hP_eq hQ_eq hP_pos hup heq
        hl0 h121 h169 h17sq h19sq h23sq h29sq h31sq
      exact h3 b hodd hb3 hb5 hc6 h49 h121 h169 hdisj h17sq h19sq h23sq h29sq h31sq
        hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs4 heq
    · have hset := branch_11_no13 hb0 hp0 hp1 hp2 hp3 hp4 hp5 h1o h3o h4o h5o
        h2d h3d h4d h5d h01 h12 h23 h34 h45 hp0_eq h11 h13 (hor2 h11) hpf_to hpf_set
        hP_eq hQ_eq hP_pos hup heq hl0 h121 h17sq h19sq h23sq h29sq h31sq
      have h17d : 17 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hset]; simp)
      have h23d : 23 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hset]; simp)
      exact h2 b hodd hb3 hb5 h49 h121 (h17sq h17d) (h23sq h23d) hset
        hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs4 heq
  · rcases hor1 with h | ⟨h13, h17⟩
    · exact absurd h h11
    · have h169 := h13sq h13
      have h289 := h17sq h17
      have hset := branch_no11 hb0 hp0 hp1 hp2 hp3 hp4 hp5 h1o h3o h4o h5o
        h1d h3d h4d h5d h01 h12 h23 h34 h45 hp0_eq h11 h13 h17 hpf_to hpf_set
        hP_eq hQ_eq hP_pos hup heq hl0 h169 h289 h19sq h23sq h29sq h31sq
      have h19d : 19 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hset]; simp)
      have h29d : 29 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hset]; simp)
      exact h1 b hodd hb3 hb5 h49 h169 h289 (h19sq h19d) (h29sq h29d) hset
        hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs4 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

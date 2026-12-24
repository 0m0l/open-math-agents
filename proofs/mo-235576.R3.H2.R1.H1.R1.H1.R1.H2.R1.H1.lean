import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open ArithmeticFunction

private lemma self_le_sigma_one_h1 {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma prime_pow_sigma_lt_h1 {p e : ℕ} (hp : p.Prime) (_he : 1 ≤ e) :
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

private lemma prod_primeFactors_sigma_lt_h1 : ∀ n : ℕ, 1 < n →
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
      exact prime_pow_sigma_lt_h1 hp ha1
    · have hm_gt1 : 1 < m := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩
      have hm_lt : m < n := by
        have hpa_gt1 : 1 < p ^ a := Nat.one_lt_pow (by omega) hp.one_lt
        rw [hn_eq]
        nlinarith
      have ih := prod_primeFactors_sigma_lt_h1 m hm_gt1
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
      have h1 := prime_pow_sigma_lt_h1 hp ha1
      have h2_pos : 0 < (∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2) := by
        refine Nat.mul_pos ?_ (lt_of_lt_of_le (pow_pos (Nat.pos_of_ne_zero hm0) 2)
          (self_le_sigma_one_h1 (pow_ne_zero 2 hm0)))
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

private lemma prime_pow_sigma_lower2_h1 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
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
      _ ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i := Finset.sum_le_sum_of_subset hsub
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

private lemma prime_pow_sigma_lower2_le_h1 {p M e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpM : p ≤ M) :
    (M ^ 2 + M + 1) * p ^ (2 * e) ≤ M ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have hmono : (M ^ 2 + M + 1) * p ^ 2 ≤ M ^ 2 * (p ^ 2 + p + 1) := by
    have hA : M * p ^ 2 ≤ M ^ 2 * p := by
      calc M * p ^ 2 = (M * p) * p := by ring
        _ ≤ (M * p) * M := Nat.mul_le_mul_left _ hpM
        _ = M ^ 2 * p := by ring
    have hB : p ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hpM 2
    linarith only [hA, hB]
  have hmul : (M ^ 2 + M + 1) * p ^ (2 * e) * p ^ 2 ≤ (M ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by
    calc (M ^ 2 + M + 1) * p ^ (2 * e) * p ^ 2
        = ((M ^ 2 + M + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (M ^ 2 * (p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = M ^ 2 * ((p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ M ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ (prime_pow_sigma_lower2_h1 hp he)
      _ = (M ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma prime_pow_sigma_lower4_h1 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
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

private lemma dvd_sigma_of_factorization_one_h1 {b p q : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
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

private lemma upper_prod_ratio_h1 {b : ℕ} (hb : 1 < b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p) := by
  set P := ∏ p ∈ b.primeFactors, p
  set Q := ∏ p ∈ b.primeFactors, (p - 1)
  have hlt_sig := prod_primeFactors_sigma_lt_h1 b hb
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

private lemma ratio_step_h1 {Q0 P0 Q P a p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hap : a ≤ p)
    (hprev : Q0 * P ≤ P0 * Q) :
    ((a - 1) * Q0) * (p * P) ≤ (a * P0) * ((p - 1) * Q) := by
  have h1 : (a - 1) * p ≤ a * (p - 1) := by zify [ha, hp]; nlinarith
  calc ((a - 1) * Q0) * (p * P)
      = ((a - 1) * p) * (Q0 * P) := by ring
    _ ≤ (a * (p - 1)) * (P0 * Q) := Nat.mul_le_mul h1 hprev
    _ = (a * P0) * ((p - 1) * Q) := by ring

private lemma elim_ratio_h1 {Q0 P0 Q P : ℕ} (hP : 0 < P)
    (hratio : Q0 * P ≤ P0 * Q) (hup : 3 * Q ≤ 2 * P) (hgt : 2 * P0 < 3 * Q0) : False := by
  have h1 : 3 * Q0 * P ≤ 3 * P0 * Q := by linarith only [hratio]
  have h2 : 3 * P0 * Q ≤ 2 * P0 * P := by
    have := Nat.mul_le_mul_left P0 hup
    linarith only [this]
  have h3 : 2 * P0 * P < 3 * Q0 * P := Nat.mul_lt_mul_of_pos_right hgt hP
  linarith only [h1, h2, h3]

private lemma elim_5pow_lower_h1 {b p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 N0 D0 N1 D1 N2 D2 N3 D3 N4 D4 : ℕ}
    (hb0 : b ≠ 0)
    (hb_eq : b = p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4)
    (hsig_eq : sigma 1 (b ^ 2) = sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) *
      sigma 1 (p2 ^ (2 * e2)) * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : N0 * p0 ^ (2 * e0) ≤ D0 * sigma 1 (p0 ^ (2 * e0)))
    (hl1 : N1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1)))
    (hl2 : N2 * p2 ^ (2 * e2) ≤ D2 * sigma 1 (p2 ^ (2 * e2)))
    (hl3 : N3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3)))
    (hl4 : N4 * p4 ^ (2 * e4) ≤ D4 * sigma 1 (p4 ^ (2 * e4)))
    (hDpos : 0 < D0 * D1 * D2 * D3 * D4)
    (hbig : 3 * (D0 * D1 * D2 * D3 * D4) ≤ 2 * (N0 * N1 * N2 * N3 * N4)) : False := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb2_pos : 0 < b ^ 2 := pow_pos hb_pos 2
  have hbsq : b ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4) := by
    rw [hb_eq]; ring
  have h12 : (N0 * p0 ^ (2 * e0)) * (N1 * p1 ^ (2 * e1)) ≤
      (D0 * sigma 1 (p0 ^ (2 * e0))) * (D1 * sigma 1 (p1 ^ (2 * e1))) :=
    Nat.mul_le_mul hl0 hl1
  have h123 := Nat.mul_le_mul h12 hl2
  have h1234 := Nat.mul_le_mul h123 hl3
  have h12345 := Nat.mul_le_mul h1234 hl4
  have hcomb : (N0 * N1 * N2 * N3 * N4) * b ^ 2 ≤ (D0 * D1 * D2 * D3 * D4) * sigma 1 (b ^ 2) := by
    calc (N0 * N1 * N2 * N3 * N4) * b ^ 2
        = (N0 * N1 * N2 * N3 * N4) *
            (p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)) := by
          rw [hbsq]
      _ = (N0 * p0 ^ (2 * e0)) * (N1 * p1 ^ (2 * e1)) * (N2 * p2 ^ (2 * e2)) *
            (N3 * p3 ^ (2 * e3)) * (N4 * p4 ^ (2 * e4)) := by ring
      _ ≤ (D0 * sigma 1 (p0 ^ (2 * e0))) * (D1 * sigma 1 (p1 ^ (2 * e1))) *
            (D2 * sigma 1 (p2 ^ (2 * e2))) * (D3 * sigma 1 (p3 ^ (2 * e3))) *
            (D4 * sigma 1 (p4 ^ (2 * e4))) := h12345
      _ = (D0 * D1 * D2 * D3 * D4) * sigma 1 (b ^ 2) := by rw [hsig_eq]; ring
  have h1 : 2 * (N0 * N1 * N2 * N3 * N4) * b ^ 2 ≤ (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2 - 1) := by
    have hm := Nat.mul_le_mul_left 2 hcomb
    calc 2 * (N0 * N1 * N2 * N3 * N4) * b ^ 2 = 2 * ((N0 * N1 * N2 * N3 * N4) * b ^ 2) := by ring
      _ ≤ 2 * ((D0 * D1 * D2 * D3 * D4) * sigma 1 (b ^ 2)) := hm
      _ = (D0 * D1 * D2 * D3 * D4) * (2 * sigma 1 (b ^ 2)) := by ring
      _ = (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2 - 1) := by rw [heq]
  have h2 : (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2 - 1) < 3 * (D0 * D1 * D2 * D3 * D4) * b ^ 2 := by
    have hlt : 3 * b ^ 2 - 1 < 3 * b ^ 2 := by have : 1 ≤ b ^ 2 := hb2_pos; omega
    calc (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2 - 1)
        < (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hDpos
      _ = 3 * (D0 * D1 * D2 * D3 * D4) * b ^ 2 := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  exact h3.not_ge hbig

private lemma odd_ge_of_gt_h1 {a b : ℕ} (hab : a < b) (hao : a % 2 = 1) (hbo : b % 2 = 1) :
    a + 2 ≤ b := by omega

private lemma absurd_odd_between_h1 {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hao : a % 2 = 1) (hbo : b % 2 = 1) (hle : c ≤ a + 2) : False := by omega

private lemma eq_one_of_le_not_two_h1 {e : ℕ} (h1 : 1 ≤ e) (h2 : ¬ 2 ≤ e) : e = 1 := by omega

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro b hodd hb3 hb5 hc5 h7 h11 hor hs3 hs5 hs7 _ heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 7) (Nat.le_of_dvd hb_pos h7)
  have hup := upper_prod_ratio_h1 hb_gt1 heq
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 5 := by rw [Finset.length_sort, hc5]
  have hnd : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 7 ≤ x ∧ x % 2 = 1 ∧ x ∣ b := fun x hx => by
    have hx' : x ∈ b.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
    have hpx := Nat.prime_of_mem_primeFactors hx'
    have hdx := Nat.dvd_of_mem_primeFactors hx'
    have hxo : x % 2 = 1 := by
      rcases hpx.eq_two_or_odd with rfl | ho
      · exact absurd hdx (fun h2 => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2))
      · exact ho
    have hx2 : 2 ≤ x := hpx.two_le
    have h7x : 7 ≤ x := by
      by_contra hlt7
      have hx35 : x = 3 ∨ x = 5 := by omega
      rcases hx35 with rfl | rfl
      · exact hb3 hdx
      · exact hb5 hdx
    exact ⟨hpx, h7x, hxo, hdx⟩
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  obtain ⟨hp0, h0_7, h0o, h0d⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, h1d⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, h2d⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, h3d⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4o, h4d⟩ := hmem p4 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp hnd).2).2).2).1 (by simp [h]))
  have hpf : b.primeFactors = {p0, p1, p2, p3, p4} := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]; change L.toFinset = _; rw [hL]; ext x; simp
  have h7_mem : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hb0⟩
  have hp0_eq : p0 = 7 := by
    rw [hpf] at h7_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h7_mem
    rcases h7_mem with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; linarith only [h01, h0_7]
    · exfalso; linarith only [h01, h12, h0_7]
    · exfalso; linarith only [h01, h12, h23, h0_7]
    · exfalso; linarith only [h01, h12, h23, h34, h0_7]
  subst hp0_eq
  have h11_mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hb0⟩
  have hp1_eq : p1 = 11 := by
    rw [hpf] at h11_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h11_mem
    rcases h11_mem with h | h | h | h | h
    · exact absurd h (by decide)
    · exact h.symm
    · have heq9 : p1 = 9 := by omega
      rw [heq9] at hp1; norm_num at hp1
    · have heq9 : p1 = 9 := by omega
      rw [heq9] at hp1; norm_num at hp1
    · have heq9 : p1 = 9 := by omega
      rw [heq9] at hp1; norm_num at hp1
  subst hp1_eq
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ b.primeFactors, p) = 7 * 11 * p2 * p3 * p4 := by
    rw [hpf,
      Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
        (h01.trans (h12.trans (h23.trans h34))).ne]),
      Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
      Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
      Finset.prod_insert (by simp [h34.ne]),
      Finset.prod_singleton]
    ring
  have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      6 * 10 * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
    rw [hpf,
      Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
        (h01.trans (h12.trans (h23.trans h34))).ne]),
      Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
      Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
      Finset.prod_insert (by simp [h34.ne]),
      Finset.prod_singleton]
    ring
  set e0 := b.factorization 7
  set e1 := b.factorization 11
  set e2 := b.factorization p2
  set e3 := b.factorization p3
  set e4 := b.factorization p4
  have he0_1 : 1 ≤ e0 := (hp0.dvd_iff_one_le_factorization hb0).mp h0d
  have he1_1 : 1 ≤ e1 := (hp1.dvd_iff_one_le_factorization hb0).mp h1d
  have he2_1 : 1 ≤ e2 := (hp2.dvd_iff_one_le_factorization hb0).mp h2d
  have he3_1 : 1 ≤ e3 := (hp3.dvd_iff_one_le_factorization hb0).mp h3d
  have he4_1 : 1 ≤ e4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have hb_eq : b = 7 ^ e0 * 11 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have hprod : b.factorization.prod (fun x k => x ^ k) =
        7 ^ e0 * 11 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
          (h01.trans (h12.trans (h23.trans h34))).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
        Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
        Finset.prod_insert (by simp [h34.ne]),
        Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hcop01 : Nat.Coprime (7 ^ e0) (11 ^ e1) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp1).mpr h01.ne)
  have hcop02 : Nat.Coprime (7 ^ e0) (p2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp2).mpr (h01.trans h12).ne)
  have hcop03 : Nat.Coprime (7 ^ e0) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp3).mpr (h01.trans (h12.trans h23)).ne)
  have hcop04 : Nat.Coprime (7 ^ e0) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp4).mpr (h01.trans (h12.trans (h23.trans h34))).ne)
  have hcop12 : Nat.Coprime (11 ^ e1) (p2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp2).mpr h12.ne)
  have hcop13 : Nat.Coprime (11 ^ e1) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp3).mpr (h12.trans h23).ne)
  have hcop14 : Nat.Coprime (11 ^ e1) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp4).mpr (h12.trans (h23.trans h34)).ne)
  have hcop23 : Nat.Coprime (p2 ^ e2) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp2 hp3).mpr h23.ne)
  have hcop24 : Nat.Coprime (p2 ^ e2) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp2 hp4).mpr (h23.trans h34).ne)
  have hcop34 : Nat.Coprime (p3 ^ e3) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp3 hp4).mpr h34.ne)
  have hcop01_2 : Nat.Coprime (7 ^ (2 * e0)) (11 ^ (2 * e1)) := by convert hcop01.pow 2 2 using 1 <;> ring
  have hcop012_2 : Nat.Coprime (7 ^ (2 * e0) * 11 ^ (2 * e1)) (p2 ^ (2 * e2)) := by
    have h := (Nat.coprime_mul_iff_left.mpr ⟨hcop02, hcop12⟩).pow 2 2
    convert h using 1 <;> ring
  have hcop0123_2 : Nat.Coprime (7 ^ (2 * e0) * 11 ^ (2 * e1) * p2 ^ (2 * e2)) (p3 ^ (2 * e3)) := by
    have h := (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop03, hcop13⟩, hcop23⟩).pow 2 2
    convert h using 1 <;> ring
  have hcop01234_2 : Nat.Coprime (7 ^ (2 * e0) * 11 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3)) (p4 ^ (2 * e4)) := by
    have h := (Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop04, hcop14⟩, hcop24⟩, hcop34⟩).pow 2 2
    convert h using 1 <;> ring
  have hsig_eq : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e0)) * sigma 1 (11 ^ (2 * e1)) *
      sigma 1 (p2 ^ (2 * e2)) * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)) := by
    have hbsq : b ^ 2 = 7 ^ (2 * e0) * 11 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4) := by
      rw [hb_eq]; ring
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop01234_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop0123_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop012_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop01_2]
  have he0_2 : 2 ≤ e0 := by
    by_contra hlt; exact hs3 (dvd_sigma_of_factorization_one_h1 hb0 hp0 (eq_one_of_le_not_two_h1 he0_1 hlt) ⟨19, by decide⟩)
  have he1_2 : 2 ≤ e1 := by
    by_contra hlt; exact hs7 (dvd_sigma_of_factorization_one_h1 hb0 hp1 (eq_one_of_le_not_two_h1 he1_1 hlt) ⟨19, by decide⟩)
  rcases hor with h13 | h_set
  · have h13_mem : 13 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hb0⟩
    have hp2_eq : p2 = 13 := by
      rw [hpf] at h13_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at h13_mem
      rcases h13_mem with h | h | h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h.symm
      · exact False.elim (absurd_odd_between_h1 h12 (h ▸ h23) (by decide) h2o (by decide))
      · exact False.elim (absurd_odd_between_h1 h12 (lt_trans h23 (h ▸ h34)) (by decide) h2o (by decide))
    subst hp2_eq
    have he2_2 : 2 ≤ e2 := by
      by_contra hlt; exact hs3 (dvd_sigma_of_factorization_one_h1 hb0 hp2 (eq_one_of_le_not_two_h1 he2_1 hlt) ⟨61, by decide⟩)
    have h3_17 : 17 ≤ p3 := by
      by_contra hlt
      have heq15 : p3 = 15 := by omega
      rw [heq15] at hp3; norm_num at hp3
    have hp3_cases : p3 = 17 ∨ p3 = 19 ∨ p3 = 23 := by
      by_contra hnone
      have h3_29 : 29 ≤ p3 := by
        by_contra hlt
        have heq : p3 = 21 ∨ p3 = 25 ∨ p3 = 27 := by omega
        rcases heq with rfl | rfl | rfl <;> norm_num at hp3
      have h4_31 : 31 ≤ p4 := odd_ge_of_gt_h1 (lt_of_le_of_lt h3_29 h34) (by decide) h4o
      have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
      have hr1 := ratio_step_h1 (by decide : 1 ≤ 7) hp0.one_lt.le (by decide) hr0
      have hr2 := ratio_step_h1 (by decide : 1 ≤ 11) hp1.one_lt.le (by decide) hr1
      have hr3 := ratio_step_h1 (by decide : 1 ≤ 13) hp2.one_lt.le (by decide) hr2
      have hr4 := ratio_step_h1 (by decide : 1 ≤ 29) hp3.one_lt.le h3_29 hr3
      have hr5 := ratio_step_h1 (by decide : 1 ≤ 31) hp4.one_lt.le h4_31 hr4
      have hrat : (6 * 10 * 12 * 28 * 30) * (∏ p ∈ b.primeFactors, p) ≤
          (7 * 11 * 13 * 29 * 31) * (∏ p ∈ b.primeFactors, (p - 1)) := by
        rw [hP_eq, hQ_eq]; linarith only [hr5]
      exact elim_ratio_h1 hP_pos hrat hup (by norm_num)
    rcases hp3_cases with rfl | rfl | rfl
    · have hp4_le61 : p4 ≤ 61 := by
        by_contra hlt
        have h4_67 : 67 ≤ p4 := by
          by_contra hlt67
          have heq : p4 = 63 ∨ p4 = 65 := by omega
          rcases heq with rfl | rfl <;> norm_num at hp4
        have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
        have hr1 := ratio_step_h1 (by decide : 1 ≤ 7) hp0.one_lt.le (by decide) hr0
        have hr2 := ratio_step_h1 (by decide : 1 ≤ 11) hp1.one_lt.le (by decide) hr1
        have hr3 := ratio_step_h1 (by decide : 1 ≤ 13) hp2.one_lt.le (by decide) hr2
        have hr4 := ratio_step_h1 (by decide : 1 ≤ 17) hp3.one_lt.le (by decide) hr3
        have hr5 := ratio_step_h1 (by decide : 1 ≤ 67) hp4.one_lt.le h4_67 hr4
        have hrat : (6 * 10 * 12 * 16 * 66) * (∏ p ∈ b.primeFactors, p) ≤
            (7 * 11 * 13 * 17 * 67) * (∏ p ∈ b.primeFactors, (p - 1)) := by
          rw [hP_eq, hQ_eq]; linarith only [hr5]
        exact elim_ratio_h1 hP_pos hrat hup (by norm_num)
      exact elim_5pow_lower_h1 hb0 hb_eq hsig_eq heq
        (prime_pow_sigma_lower4_h1 hp0 he0_2) (prime_pow_sigma_lower4_h1 hp1 he1_2)
        (prime_pow_sigma_lower4_h1 hp2 he2_2) (prime_pow_sigma_lower2_h1 hp3 he3_1)
        (prime_pow_sigma_lower2_le_h1 hp4 he4_1 hp4_le61) (by decide) (by norm_num)
    · have hp4_le43 : p4 ≤ 43 := by
        by_contra hlt
        have h4_47 : 47 ≤ p4 := by
          by_contra hlt47
          have heq45 : p4 = 45 := by omega
          rw [heq45] at hp4; norm_num at hp4
        have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
        have hr1 := ratio_step_h1 (by decide : 1 ≤ 7) hp0.one_lt.le (by decide) hr0
        have hr2 := ratio_step_h1 (by decide : 1 ≤ 11) hp1.one_lt.le (by decide) hr1
        have hr3 := ratio_step_h1 (by decide : 1 ≤ 13) hp2.one_lt.le (by decide) hr2
        have hr4 := ratio_step_h1 (by decide : 1 ≤ 19) hp3.one_lt.le (by decide) hr3
        have hr5 := ratio_step_h1 (by decide : 1 ≤ 47) hp4.one_lt.le h4_47 hr4
        have hrat : (6 * 10 * 12 * 18 * 46) * (∏ p ∈ b.primeFactors, p) ≤
            (7 * 11 * 13 * 19 * 47) * (∏ p ∈ b.primeFactors, (p - 1)) := by
          rw [hP_eq, hQ_eq]; linarith only [hr5]
        exact elim_ratio_h1 hP_pos hrat hup (by norm_num)
      exact elim_5pow_lower_h1 hb0 hb_eq hsig_eq heq
        (prime_pow_sigma_lower4_h1 hp0 he0_2) (prime_pow_sigma_lower4_h1 hp1 he1_2)
        (prime_pow_sigma_lower4_h1 hp2 he2_2) (prime_pow_sigma_lower2_h1 hp3 he3_1)
        (prime_pow_sigma_lower2_le_h1 hp4 he4_1 hp4_le43) (by decide) (by norm_num)
    · have hp4_le31 : p4 ≤ 31 := by
        by_contra hlt
        have h4_37 : 37 ≤ p4 := by
          by_contra hlt37
          have heq : p4 = 33 ∨ p4 = 35 := by omega
          rcases heq with rfl | rfl <;> norm_num at hp4
        have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
        have hr1 := ratio_step_h1 (by decide : 1 ≤ 7) hp0.one_lt.le (by decide) hr0
        have hr2 := ratio_step_h1 (by decide : 1 ≤ 11) hp1.one_lt.le (by decide) hr1
        have hr3 := ratio_step_h1 (by decide : 1 ≤ 13) hp2.one_lt.le (by decide) hr2
        have hr4 := ratio_step_h1 (by decide : 1 ≤ 23) hp3.one_lt.le (by decide) hr3
        have hr5 := ratio_step_h1 (by decide : 1 ≤ 37) hp4.one_lt.le h4_37 hr4
        have hrat : (6 * 10 * 12 * 22 * 36) * (∏ p ∈ b.primeFactors, p) ≤
            (7 * 11 * 13 * 23 * 37) * (∏ p ∈ b.primeFactors, (p - 1)) := by
          rw [hP_eq, hQ_eq]; linarith only [hr5]
        exact elim_ratio_h1 hP_pos hrat hup (by norm_num)
      exact elim_5pow_lower_h1 hb0 hb_eq hsig_eq heq
        (prime_pow_sigma_lower4_h1 hp0 he0_2) (prime_pow_sigma_lower4_h1 hp1 he1_2)
        (prime_pow_sigma_lower4_h1 hp2 he2_2) (prime_pow_sigma_lower2_h1 hp3 he3_1)
        (prime_pow_sigma_lower2_le_h1 hp4 he4_1 hp4_le31) (by decide) (by norm_num)
  · have h17_mem : 17 ∈ b.primeFactors := by rw [h_set]; simp
    have h19_mem : 19 ∈ b.primeFactors := by rw [h_set]; simp
    have h23_mem : 23 ∈ b.primeFactors := by rw [h_set]; simp
    have hp2_eq : p2 = 17 := by
      rw [hpf] at h17_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at h17_mem
      rcases h17_mem with h | h | h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h.symm
      · have heq : p2 = 13 ∨ p2 = 15 := by omega
        rcases heq with rfl | rfl
        · exfalso
          have h13_in : 13 ∈ ({7, 11, 17, 19, 23} : Finset ℕ) := by rw [← h_set, hpf]; simp
          simp at h13_in
        · norm_num at hp2
      · exfalso
        have h13_or : p2 = 13 ∨ p2 = 15 := by omega
        rcases h13_or with rfl | rfl
        · have h13_in : 13 ∈ ({7, 11, 17, 19, 23} : Finset ℕ) := by rw [← h_set, hpf]; simp
          simp at h13_in
        · norm_num at hp2
    subst hp2_eq
    have hp3_eq : p3 = 19 := by
      rw [hpf] at h19_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at h19_mem
      rcases h19_mem with h | h | h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h.symm
      · exact False.elim (absurd_odd_between_h1 h23 (h ▸ h34) (by decide) h3o (by decide))
    subst hp3_eq
    have hp4_eq : p4 = 23 := by
      rw [hpf] at h23_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at h23_mem
      rcases h23_mem with h | h | h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h.symm
    subst hp4_eq
    have he3_2 : 2 ≤ e3 := by
      by_contra hlt; exact hs3 (dvd_sigma_of_factorization_one_h1 hb0 hp3 (eq_one_of_le_not_two_h1 he3_1 hlt) ⟨127, by decide⟩)
    have he4_2 : 2 ≤ e4 := by
      by_contra hlt; exact hs7 (dvd_sigma_of_factorization_one_h1 hb0 hp4 (eq_one_of_le_not_two_h1 he4_1 hlt) ⟨79, by decide⟩)
    exact elim_5pow_lower_h1 hb0 hb_eq hsig_eq heq
      (prime_pow_sigma_lower4_h1 hp0 he0_2) (prime_pow_sigma_lower4_h1 hp1 he1_2)
      (prime_pow_sigma_lower2_h1 hp2 he2_1) (prime_pow_sigma_lower4_h1 hp3 he3_2)
      (prime_pow_sigma_lower4_h1 hp4 he4_2) (by decide) (by norm_num)

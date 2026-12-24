import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha : (p - 1) * sigma 1 (p ^ a) = p ^ (a + 1) - 1 := mul_sub_one_sigma_prime_pow p a hp
  have hb : (p - 1) * sigma 1 (p ^ b) = p ^ (b + 1) - 1 := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma sigma_lower_of_ge {p e k v : ℕ} (hp : p.Prime) (hk : k ≤ e)
    (hv : (p - 1) * v = p ^ (2 * k + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  have hmono := sigma_prime_pow_mono p (2 * k) (2 * e) hp (by omega)
  rw [sigma_prime_pow_val p (2 * k) v hp hv] at hmono
  linarith only [hmono]

private lemma prime_pow_sigma_lt {p e : ℕ} (hp : p.Prime) (_he : 1 ≤ e) :
    (p - 1) * sigma 1 (p ^ (2 * e)) < p * p ^ (2 * e) := by
  rw [mul_sub_one_sigma_prime_pow p (2 * e) hp, pow_succ']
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
      have hp_not_m : p ∉ m.primeFactors := fun hmem =>
        hpnd_m (Nat.dvd_of_mem_primeFactors hmem)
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

private lemma ratio_step {Q0 P0 Q P a p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hap : a ≤ p)
    (hprev : Q0 * P ≤ P0 * Q) :
    ((a - 1) * Q0) * (p * P) ≤ (a * P0) * ((p - 1) * Q) := by
  have h1 : (a - 1) * p ≤ a * (p - 1) := by zify [ha, hp]; nlinarith
  calc ((a - 1) * Q0) * (p * P)
      = ((a - 1) * p) * (Q0 * P) := by ring
    _ ≤ (a * (p - 1)) * (P0 * Q) := Nat.mul_le_mul h1 hprev
    _ = (a * P0) * ((p - 1) * Q) := by ring

private lemma elim_ratio5 (K0 K1 K2 K3 K4 : ℕ) {p0 p1 p2 p3 p4 : ℕ} {b : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hk0 : K0 ≤ p0) (hk1 : K1 ≤ p1) (hk2 : K2 ≤ p2) (hk3 : K3 ≤ p3) (hk4 : K4 ≤ p4)
    (h1k0 : 1 ≤ K0) (h1k1 : 1 ≤ K1) (h1k2 : 1 ≤ K2) (h1k3 : 1 ≤ K3) (h1k4 : 1 ≤ K4)
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p4 * (p3 * (p2 * (p1 * (p0 * 1)))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (hgt : 2 * (K0 * K1 * K2 * K3 * K4) <
      3 * ((K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1))) : False := by
  have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
  have hr1 := ratio_step h1k0 hp0.one_lt.le hk0 hr0
  have hr2 := ratio_step h1k1 hp1.one_lt.le hk1 hr1
  have hr3 := ratio_step h1k2 hp2.one_lt.le hk2 hr2
  have hr4 := ratio_step h1k3 hp3.one_lt.le hk3 hr3
  have hr5 := ratio_step h1k4 hp4.one_lt.le hk4 hr4
  have hrat : ((K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1)) * (∏ p ∈ b.primeFactors, p) ≤
      (K0 * K1 * K2 * K3 * K4) * (∏ p ∈ b.primeFactors, (p - 1)) := by
    rw [hP_eq, hQ_eq]
    calc ((K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1)) *
          (p4 * (p3 * (p2 * (p1 * (p0 * 1)))))
        = ((K4 - 1) * ((K3 - 1) * ((K2 - 1) * ((K1 - 1) * ((K0 - 1) * 1))))) *
            (p4 * (p3 * (p2 * (p1 * (p0 * 1))))) := by ring
      _ ≤ (K4 * (K3 * (K2 * (K1 * (K0 * 1))))) *
            ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))) := hr5
      _ = (K0 * K1 * K2 * K3 * K4) *
            ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))) := by ring
  have h1 : 3 * ((K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1)) *
      (∏ p ∈ b.primeFactors, p) ≤
      3 * (K0 * K1 * K2 * K3 * K4) * (∏ p ∈ b.primeFactors, (p - 1)) := by linarith only [hrat]
  have h2 : 3 * (K0 * K1 * K2 * K3 * K4) * (∏ p ∈ b.primeFactors, (p - 1)) ≤
      2 * (K0 * K1 * K2 * K3 * K4) * (∏ p ∈ b.primeFactors, p) := by
    have := Nat.mul_le_mul_left (K0 * K1 * K2 * K3 * K4) hup
    linarith only [this]
  have h3 : 2 * (K0 * K1 * K2 * K3 * K4) * (∏ p ∈ b.primeFactors, p) <
      3 * ((K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1)) *
      (∏ p ∈ b.primeFactors, p) := Nat.mul_lt_mul_of_pos_right hgt hP_pos
  linarith only [h1, h2, h3]

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h1 : (p - 1) * (p ^ 2 + p + 1) = p ^ 3 - 1 := by
    have hp1 : 1 ≤ p := hp.one_le
    have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    zify [hp1, hp3]; ring
  exact sigma_lower_of_ge hp he h1

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  have h1 : (p - 1) * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) = p ^ 5 - 1 := by
    have hp1 : 1 ≤ p := hp.one_le
    have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    zify [hp1, hp5]; ring
  exact sigma_lower_of_ge hp he h1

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

private lemma dvd_sigma_of_factorization_eq {b p q k v : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hfa : b.factorization p = k) (hv : (p - 1) * v = p ^ (2 * k + 1) - 1) (hq : q ∣ v) :
    q ∣ sigma 1 (b ^ 2) := by
  let m := b / p ^ k
  have hbm : b = p ^ k * m := by
    dsimp [m]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd b p)).symm
  have hpnd : ¬ p ∣ m := by simpa [m, hfa] using Nat.not_dvd_ordCompl hp hb0
  have hcop2 : Nat.Coprime (p ^ (2 * k)) (m ^ 2) := by
    convert (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hbsq : b ^ 2 = p ^ (2 * k) * m ^ 2 := by rw [hbm]; ring
  rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop2, sigma_prime_pow_val p (2 * k) v hp hv]
  exact dvd_mul_of_dvd_left hq _

private def modPowFuel (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e == 0 then 1 % m
    else
      let half := modPowFuel a m fuel (e / 2)
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * a) % m else sq

private lemma modPowFuel_cast (a m : ℕ) : ∀ fuel e : ℕ, e < 2 ^ fuel →
    ((modPowFuel a m fuel e : ℕ) : ZMod m) = (a : ZMod m) ^ e
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [modPowFuel]
  | fuel + 1, e, he => by
    simp only [modPowFuel]
    split
    · rename_i he0
      have h0 : e = 0 := by simpa using he0
      subst h0
      simp
    · rename_i hne
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ'];
        omega
      have ih := modPowFuel_cast a m fuel (e / 2) hhalf_lt
      split
      · rename_i hodd
        have hodd' : e % 2 = 1 := by simpa using hodd
        have heq : 2 * (e / 2) + 1 = e := by omega
        push_cast [ZMod.natCast_mod]
        rw [ih, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega, ← pow_succ, heq]
      · rename_i heven
        have heven' : e % 2 = 0 := by simp at heven; omega
        have heq : 2 * (e / 2) = e := by omega
        push_cast [ZMod.natCast_mod]
        rw [ih, ← pow_add, show e / 2 + e / 2 = e by omega]

private lemma modPowFuel_lt (a m : ℕ) (hm : 0 < m) : ∀ fuel e : ℕ, modPowFuel a m fuel e < m
  | 0, _ => Nat.mod_lt _ hm
  | fuel + 1, e => by
    simp only [modPowFuel]
    split
    · exact Nat.mod_lt _ hm
    · split
      · exact Nat.mod_lt _ hm
      · exact Nat.mod_lt _ hm

private lemma not_dvd_sigma_of_euler {b q : ℕ} (hb0 : b ≠ 0) (hq : q.Prime) (hqo : q % 2 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hbad : modPowFuel 3 q 16 ((q - 1) / 2) ≠ 1) (h16 : (q - 1) / 2 < 2 ^ 16) :
    ¬ q ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have : Fact q.Prime := ⟨hq⟩
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have hnat : 3 * b ^ 2 = 1 + q * (2 * k) := by
    rw [hk] at heq; zify [h3b1] at heq ⊢; linarith only [heq]
  have h3b : (3 : ZMod q) * (b : ZMod q) ^ 2 = 1 := by
    have hz := congrArg (Nat.cast : ℕ → ZMod q) hnat
    push_cast at hz
    rw [ZMod.natCast_self, zero_mul, add_zero] at hz
    exact hz
  have hbz : (b : ZMod q) ≠ 0 := fun hb => by rw [hb] at h3b; simp at h3b
  have hflt : (b : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hbz
  have hpow := congrArg (fun x : ZMod q => x ^ ((q - 1) / 2)) h3b
  have h2mul : 2 * ((q - 1) / 2) = q - 1 := by have := hq.two_le; omega
  rw [mul_pow, ← pow_mul, h2mul, hflt, mul_one, one_pow] at hpow
  have hcast := modPowFuel_cast 3 q 16 ((q - 1) / 2) h16
  norm_num at hcast
  rw [← hcast] at hpow
  have hlt := modPowFuel_lt 3 q hq.pos 16 ((q - 1) / 2)
  have hval := congrArg ZMod.val hpow
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
  exact hbad hval

private lemma prod_toFinset_of_nodup {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℕ) :
    ∏ x ∈ L.toFinset, f x = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simp [hnd.1]
    rw [List.toFinset_cons, Finset.prod_insert ha, List.map_cons, List.prod_cons, ih hnd.2]

private lemma factor_b5 {b p0 p1 p2 p3 p4 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : b.primeFactors = {p0, p1, p2, p3, p4}) :
    b ^ 2 = p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
      p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) *
      p4 ^ (2 * b.factorization p4) ∧
    sigma 1 (b ^ 2) = sigma 1 (p0 ^ (2 * b.factorization p0)) *
      sigma 1 (p1 ^ (2 * b.factorization p1)) * sigma 1 (p2 ^ (2 * b.factorization p2)) *
      sigma 1 (p3 ^ (2 * b.factorization p3)) * sigma 1 (p4 ^ (2 * b.factorization p4)) := by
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
  have hbsq : b ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) *
      p3 ^ (2 * e3) * p4 ^ (2 * e4) := by rw [hb_eq]; ring
  have hcop : ∀ {a c : ℕ}, a.Prime → c.Prime → a < c → ∀ x y, Nat.Coprime (a ^ x) (c ^ y) :=
    fun ha hc hlt x y => ((Nat.coprime_primes ha hc).mpr hlt.ne).pow x y
  have c1 := hcop hp0 hp1 h01 (2 * e0) (2 * e1)
  have c2 : Nat.Coprime (p0 ^ (2 * e0) * p1 ^ (2 * e1)) (p2 ^ (2 * e2)) :=
    Nat.Coprime.mul_left (hcop hp0 hp2 (h01.trans h12) _ _) (hcop hp1 hp2 h12 _ _)
  have c3 : Nat.Coprime (p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2)) (p3 ^ (2 * e3)) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (hcop hp0 hp3 (h01.trans (h12.trans h23)) _ _)
        (hcop hp1 hp3 (h12.trans h23) _ _))
      (hcop hp2 hp3 h23 _ _)
  have c4 : Nat.Coprime (p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3))
      (p4 ^ (2 * e4)) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (hcop hp0 hp4 (h01.trans (h12.trans (h23.trans h34))) _ _)
          (hcop hp1 hp4 (h12.trans (h23.trans h34)) _ _))
        (hcop hp2 hp4 (h23.trans h34) _ _))
      (hcop hp3 hp4 h34 _ _)
  refine ⟨hbsq, ?_⟩
  rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime c4,
    isMultiplicative_sigma.map_mul_of_coprime c3,
    isMultiplicative_sigma.map_mul_of_coprime c2,
    isMultiplicative_sigma.map_mul_of_coprime c1]

private lemma elim_lower_comb {b B0 S0 B3 S3 B4 S4 N0 D0 N3 D3 N4 D4 : ℕ}
    (hb0 : b ≠ 0) (hbsq : b ^ 2 = B0 * B3 * B4) (hsig : sigma 1 (b ^ 2) = S0 * S3 * S4)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : N0 * B0 ≤ D0 * S0) (hl3 : N3 * B3 ≤ D3 * S3) (hl4 : N4 * B4 ≤ D4 * S4)
    (hDpos : 0 < D0 * D3 * D4) (hbig : 3 * (D0 * D3 * D4) ≤ 2 * (N0 * N3 * N4)) : False := by
  have hb2_pos : 0 < b ^ 2 := pow_pos (Nat.pos_of_ne_zero hb0) 2
  have hcomb : (N0 * N3 * N4) * b ^ 2 ≤ (D0 * D3 * D4) * sigma 1 (b ^ 2) := by
    calc (N0 * N3 * N4) * b ^ 2
        = (N0 * B0) * (N3 * B3) * (N4 * B4) := by rw [hbsq]; ring
      _ ≤ (D0 * S0) * (D3 * S3) * (D4 * S4) := Nat.mul_le_mul (Nat.mul_le_mul hl0 hl3) hl4
      _ = (D0 * D3 * D4) * sigma 1 (b ^ 2) := by rw [hsig]; ring
  have h1 : 2 * (N0 * N3 * N4) * b ^ 2 ≤ (D0 * D3 * D4) * (3 * b ^ 2 - 1) := by
    have hm := Nat.mul_le_mul_left 2 hcomb
    calc 2 * (N0 * N3 * N4) * b ^ 2 = 2 * ((N0 * N3 * N4) * b ^ 2) := by ring
      _ ≤ 2 * ((D0 * D3 * D4) * sigma 1 (b ^ 2)) := hm
      _ = (D0 * D3 * D4) * (2 * sigma 1 (b ^ 2)) := by ring
      _ = (D0 * D3 * D4) * (3 * b ^ 2 - 1) := by rw [heq]
  have h2 : (D0 * D3 * D4) * (3 * b ^ 2 - 1) < 3 * (D0 * D3 * D4) * b ^ 2 := by
    have hlt : 3 * b ^ 2 - 1 < 3 * b ^ 2 := by have : 1 ≤ b ^ 2 := hb2_pos; omega
    calc (D0 * D3 * D4) * (3 * b ^ 2 - 1)
        < (D0 * D3 * D4) * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hDpos
      _ = 3 * (D0 * D3 * D4) * b ^ 2 := by ring
  exact (Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)).not_ge hbig

private def hasSmallDiv (n : ℕ) : Bool :=
  (n % 2 == 0 && 2 < n) || (n % 3 == 0 && 3 < n) || (n % 5 == 0 && 5 < n) ||
  (n % 7 == 0 && 7 < n) || (n % 11 == 0 && 11 < n) || (n % 13 == 0 && 13 < n)

private lemma not_prime_of_mod_zero {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hmod : n % d = 0) :
    ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private lemma not_prime_of_hasSmallDiv {n : ℕ} (h : hasSmallDiv n = true) : ¬ n.Prime := by
  unfold hasSmallDiv at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · exact not_prime_of_mod_zero (by decide) h2 h1
  · exact not_prime_of_mod_zero (by decide) h2 h1
  · exact not_prime_of_mod_zero (by decide) h2 h1
  · exact not_prime_of_mod_zero (by decide) h2 h1
  · exact not_prime_of_mod_zero (by decide) h2 h1
  · exact not_prime_of_mod_zero (by decide) h2 h1

private def stepDown : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if hasSmallDiv m then stepDown fuel (m - 1) else m

private lemma prime_le_stepDown (fuel : ℕ) : ∀ m p : ℕ, p.Prime → p ≤ m → p ≤ stepDown fuel m := by
  induction fuel with
  | zero => intro m p _ h; exact h
  | succ f ih =>
    intro m p hp hpm
    simp only [stepDown]
    split
    · rename_i hsd
      have hne : p ≠ m := fun h => not_prime_of_hasSmallDiv hsd (h ▸ hp)
      exact ih (m - 1) p hp (by omega)
    · exact hpm

private def checkOne (N0 D0 p2 p3 : ℕ) : Bool :=
  if hasSmallDiv p3 then true
  else
    let A := 2 * 5 * 11 * p2 * p3
    let B := 3 * 4 * 10 * (p2 - 1) * (p3 - 1)
    let K4 := B / (B - A) + 1
    let M4 := stepDown 16 (K4 - 1)
    decide (1 ≤ K4) &&
    decide (2 * (5 * 11 * p2 * p3 * K4) < 3 * (4 * 10 * (p2 - 1) * (p3 - 1) * (K4 - 1))) &&
    (decide (3 * (D0 * p3 ^ 2 * M4 ^ 2) ≤
        2 * (N0 * (p3 ^ 2 + p3 + 1) * (M4 ^ 2 + M4 + 1))) ||
      ((p3 % 3 == 1 || p3 % 7 == 2 || p3 % 7 == 4 || p3 == 41) &&
       decide (3 * (D0 * p3 ^ 4 * M4 ^ 2) ≤
        2 * (N0 * (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1) * (M4 ^ 2 + M4 + 1)))))

private def checkRange (N0 D0 p2 : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => checkOne N0 D0 p2 lo && checkRange N0 D0 p2 (lo + 1) len

private lemma checkRange_sound (N0 D0 p2 : ℕ) : ∀ lo len : ℕ,
    checkRange N0 D0 p2 lo len = true →
    ∀ p3 : ℕ, lo ≤ p3 → p3 < lo + len → checkOne N0 D0 p2 p3 = true
  | _, 0, _, _, h1, h2 => by omega
  | lo, len + 1, h, p3, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : p3 = lo
    · exact heq ▸ h.1
    · exact checkRange_sound N0 D0 p2 (lo + 1) len h.2 p3 (by omega) (by omega)

private lemma elim_of_checkOne {b p0 p1 p2 p3 p4 N0 D0 : ℕ}
    (hb0 : b ≠ 0) (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp0_eq : p0 = 5) (hp1_eq : p1 = 11) (h3d : p3 ∣ b) (h4d : p4 ∣ b)
    (hbsq : b ^ 2 = (p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
        p2 ^ (2 * b.factorization p2)) * p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4))
    (hsig : sigma 1 (b ^ 2) = (sigma 1 (p0 ^ (2 * b.factorization p0)) *
        sigma 1 (p1 ^ (2 * b.factorization p1)) * sigma 1 (p2 ^ (2 * b.factorization p2))) *
        sigma 1 (p3 ^ (2 * b.factorization p3)) * sigma 1 (p4 ^ (2 * b.factorization p4)))
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p4 * (p3 * (p2 * (p1 * (p0 * 1)))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hD0 : 0 < D0)
    (hl012 : N0 * (p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
        p2 ^ (2 * b.factorization p2)) ≤
      D0 * (sigma 1 (p0 ^ (2 * b.factorization p0)) * sigma 1 (p1 ^ (2 * b.factorization p1)) *
        sigma 1 (p2 ^ (2 * b.factorization p2))))
    (hsq_uni : ∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b)
    (hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2))
    (hchk : checkOne N0 D0 p2 p3 = true) : False := by
  unfold checkOne at hchk
  split at hchk
  · rename_i hsd
    exact not_prime_of_hasSmallDiv hsd hp3
  · dsimp only at hchk
    set A := 2 * 5 * 11 * p2 * p3
    set B := 3 * 4 * 10 * (p2 - 1) * (p3 - 1)
    set K4 := B / (B - A) + 1
    set M4 := stepDown 16 (K4 - 1)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨h1K4, hupK4⟩, hlb⟩
    have hp4_lt : p4 < K4 := by
      by_contra hge
      exact elim_ratio5 5 11 p2 p3 K4 hp0 hp1 hp2 hp3 hp4
        (by omega) (by omega) le_rfl le_rfl (by omega)
        (by decide) (by decide) hp2.one_le hp3.one_le h1K4
        hP_eq hQ_eq hP_pos hup (by simpa using hupK4)
    have hp4_le : p4 ≤ M4 := prime_le_stepDown 16 (K4 - 1) p4 hp4 (by omega)
    have hM4_pos : 0 < M4 := lt_of_lt_of_le hp4.pos hp4_le
    have he3_1 : 1 ≤ b.factorization p3 := (hp3.dvd_iff_one_le_factorization hb0).mp h3d
    have he4_1 : 1 ≤ b.factorization p4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
    have hl4 := lower_e1_of_le M4 hp4 hp4_le he4_1
    rcases hlb with hlb1 | ⟨hcond, hlb2⟩
    · exact elim_lower_comb hb0 hbsq hsig h2sig hl012 (prime_pow_sigma_lower2 hp3 he3_1) hl4
        (Nat.mul_pos (Nat.mul_pos hD0 (pow_pos hp3.pos 2)) (pow_pos hM4_pos 2)) hlb1
    · have hp3_sq : p3 ^ 2 ∣ b := by
        rcases hcond with ((h3 | h72) | h74) | h41
        · exact hsq_uni p3 hp3 h3d (Or.inl h3)
        · exact hsq_uni p3 hp3 h3d (Or.inr (Or.inl h72))
        · exact hsq_uni p3 hp3 h3d (Or.inr (Or.inr h74))
        · rw [h41] at hp3 h3d ⊢
          have he2 : 2 ≤ b.factorization 41 := by
            by_contra hlt
            have hfa1 : b.factorization 41 = 1 := by
              have := (hp3.dvd_iff_one_le_factorization hb0).mp h3d; omega
            exact hs1723 (dvd_sigma_of_factorization_eq hb0 hp3 hfa1 (v := 1723) (by norm_num) ⟨1, by decide⟩)
          exact dvd_trans (Nat.pow_dvd_pow 41 he2) (Nat.ordProj_dvd b 41)
      have he3_2 : 2 ≤ b.factorization p3 := (hp3.pow_dvd_iff_le_factorization hb0).mp hp3_sq
      exact elim_lower_comb hb0 hbsq hsig h2sig hl012 (prime_pow_sigma_lower4 hp3 he3_2) hl4
        (Nat.mul_pos (Nat.mul_pos hD0 (pow_pos hp3.pos 4)) (pow_pos hM4_pos 2)) hlb2

private lemma elim_branch_p2 (N0 D0 lo hi : ℕ) {b p0 p1 p2 p3 p4 : ℕ}
    (hb0 : b ≠ 0) (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp0_eq : p0 = 5) (hp1_eq : p1 = 11) (h34 : p3 < p4) (h3o : p3 % 2 = 1) (h4o : p4 % 2 = 1)
    (h3d : p3 ∣ b) (h4d : p4 ∣ b)
    (hbsq : b ^ 2 = (p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
        p2 ^ (2 * b.factorization p2)) * p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4))
    (hsig : sigma 1 (b ^ 2) = (sigma 1 (p0 ^ (2 * b.factorization p0)) *
        sigma 1 (p1 ^ (2 * b.factorization p1)) * sigma 1 (p2 ^ (2 * b.factorization p2))) *
        sigma 1 (p3 ^ (2 * b.factorization p3)) * sigma 1 (p4 ^ (2 * b.factorization p4)))
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p4 * (p3 * (p2 * (p1 * (p0 * 1)))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hD0 : 0 < D0)
    (hl012 : N0 * (p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
        p2 ^ (2 * b.factorization p2)) ≤
      D0 * (sigma 1 (p0 ^ (2 * b.factorization p0)) * sigma 1 (p1 ^ (2 * b.factorization p1)) *
        sigma 1 (p2 ^ (2 * b.factorization p2))))
    (hsq_uni : ∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b)
    (hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2))
    (hlo_elim : p3 < lo → False)
    (hhi_ge1 : 1 ≤ hi)
    (hhi_up : 2 * (5 * 11 * p2 * hi * (hi + 2)) <
      3 * (4 * 10 * (p2 - 1) * (hi - 1) * (hi + 1)))
    (hrange : checkRange N0 D0 p2 lo (hi - lo) = true) : False := by
  by_cases hlt : p3 < lo
  · exact hlo_elim hlt
  · by_cases hhi : hi ≤ p3
    · have hp4_ge : hi + 2 ≤ p4 := by omega
      exact elim_ratio5 5 11 p2 hi (hi + 2) hp0 hp1 hp2 hp3 hp4
        (by omega) (by omega) le_rfl hhi hp4_ge
        (by decide) (by decide) hp2.one_le hhi_ge1 (by omega)
        hP_eq hQ_eq hP_pos hup (by simpa [Nat.add_sub_cancel] using hhi_up)
    · have hchk := checkRange_sound N0 D0 p2 lo (hi - lo) hrange p3 (by omega) (by omega)
      exact elim_of_checkOne hb0 hp0 hp1 hp2 hp3 hp4 hp0_eq hp1_eq h3d h4d hbsq hsig
        hP_eq hQ_eq hP_pos hup h2sig hD0 hl012 hsq_uni hs1723 hchk

private lemma check_p2_13 :
    checkRange 1821175492513758535692313 1222607368173127041015625 13 144 (287 - 144) = true := by
  decide

private lemma check_p2_17 :
    checkRange 30906790091640754573231 21155465235352744140625 17 39 (76 - 39) = true := by
  decide

private lemma check_p2_19 :
    checkRange 17295466692219242616156031 11916494054932797666015625 19 31 (61 - 31) = true := by
  decide

private lemma check_p2_23 :
    checkRange 101893391059380791276851 70882371462582431640625 23 24 (47 - 24) = true := by
  decide

private lemma check_p2_29 :
    checkRange 255129995385679787199031 179150855558787900390625 29 30 (39 - 30) = true := by
  decide

private lemma mul_lower3 {N0 D0 B0 S0 N1 D1 B1 S1 N2 D2 B2 S2 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : N1 * B1 ≤ D1 * S1) (h2 : N2 * B2 ≤ D2 * S2) :
    (N0 * N1 * N2) * (B0 * B1 * B2) ≤ (D0 * D1 * D2) * (S0 * S1 * S2) := by
  calc (N0 * N1 * N2) * (B0 * B1 * B2) = (N0 * B0) * (N1 * B1) * (N2 * B2) := by ring
    _ ≤ (D0 * S0) * (D1 * S1) * (D2 * S2) := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
    _ = (D0 * D1 * D2) * (S0 * S1 * S2) := by ring

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro b hodd hb3 h125 h7 h121 hc5 _ hsq_uni _ _ _ hs5 hs7 hs19 _ hs67 hs307 hs1723 heq_raw
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb5 : 5 ∣ b := dvd_trans (by decide) h125
  have hb11 : 11 ∣ b := dvd_trans (by decide) h121
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_of_dvd hb_pos hb5)
  have h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hb0)
    have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
    omega
  have hup := upper_prod_ratio hb_gt1 h2sig
  have hs43 : ¬ 43 ∣ sigma 1 (b ^ 2) :=
    not_dvd_sigma_of_euler hb0 (by norm_num) (by decide) h2sig (by decide) (by decide)
  have hs151 : ¬ 151 ∣ sigma 1 (b ^ 2) :=
    not_dvd_sigma_of_euler hb0 (by norm_num) (by decide) h2sig (by decide) (by decide)
  have hs19531 : ¬ 19531 ∣ sigma 1 (b ^ 2) :=
    not_dvd_sigma_of_euler hb0 (by norm_num) (by decide) h2sig (by decide) (by decide)
  have hs30941 : ¬ 30941 ∣ sigma 1 (b ^ 2) :=
    not_dvd_sigma_of_euler hb0 (by norm_num) (by decide) h2sig (by decide) (by decide)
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
    rw [hpf_to]; ext x; simp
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
  have hp0_eq : p0 = 5 := by
    have h5_mem : 5 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb5, hb0⟩
    rw [hpf_to] at h5_mem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h5_mem
    rcases h5_mem with h | h | h | h | h
    · exact h.symm
    · exfalso; linarith only [h01, h0_5, h]
    · exfalso; linarith only [h01, h12, h0_5, h]
    · exfalso; linarith only [h01, h12, h23, h0_5, h]
    · exfalso; linarith only [h01, h12, h23, h34, h0_5, h]
  have hp1_eq : p1 = 11 := by
    have h11_mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb11, hb0⟩
    have hp1_ne7 : p1 ≠ 7 := by rintro rfl; exact h7 h1d
    rw [hpf_to] at h11_mem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h11_mem
    rcases h11_mem with h | h | h | h | h
    · exfalso; omega
    · exact h.symm
    · exfalso; have : p1 = 9 := by omega
      rw [this] at hp1; norm_num at hp1
    · exfalso; have : p1 = 9 := by omega
      rw [this] at hp1; norm_num at hp1
    · exfalso; have : p1 = 9 := by omega
      rw [this] at hp1; norm_num at hp1
  obtain ⟨hbsq, hsig⟩ := factor_b5 hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set
  have he0_3 : 3 ≤ b.factorization p0 := by
    rw [hp0_eq]
    rw [show (125 : ℕ) = 5 ^ 3 by norm_num] at h125
    exact ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hb0).mp h125
  have he0_4 : 4 ≤ b.factorization p0 := by
    by_contra hlt
    have hfa : b.factorization p0 = 3 := by omega
    exact hs19531 (dvd_sigma_of_factorization_eq hb0 hp0 hfa (v := 19531)
      (by rw [hp0_eq]; norm_num) ⟨1, by decide⟩)
  have he0_5 : 5 ≤ b.factorization p0 := by
    by_contra hlt
    have hfa : b.factorization p0 = 4 := by omega
    exact hs19 (dvd_sigma_of_factorization_eq hb0 hp0 hfa (v := 488281)
      (by rw [hp0_eq]; norm_num) ⟨25699, by norm_num⟩)
  have he1_2 : 2 ≤ b.factorization p1 := by
    rw [hp1_eq]
    rw [show (121 : ℕ) = 11 ^ 2 by norm_num] at h121
    exact ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hb0).mp h121
  have he1_3 : 3 ≤ b.factorization p1 := by
    by_contra hlt
    have hfa : b.factorization p1 = 2 := by omega
    exact hs5 (dvd_sigma_of_factorization_eq hb0 hp1 hfa (v := 16105)
      (by rw [hp1_eq]; norm_num) ⟨3221, by norm_num⟩)
  have he1_4 : 4 ≤ b.factorization p1 := by
    by_contra hlt
    have hfa : b.factorization p1 = 3 := by omega
    exact hs43 (dvd_sigma_of_factorization_eq hb0 hp1 hfa (v := 1948717)
      (by rw [hp1_eq]; norm_num) ⟨45319, by norm_num⟩)
  have he1_5 : 5 ≤ b.factorization p1 := by
    by_contra hlt
    have hfa : b.factorization p1 = 4 := by omega
    exact hs7 (dvd_sigma_of_factorization_eq hb0 hp1 hfa (v := 235794769)
      (by rw [hp1_eq]; norm_num) ⟨33684967, by norm_num⟩)
  have hl0 : 12207031 * p0 ^ (2 * b.factorization p0) ≤
      9765625 * sigma 1 (p0 ^ (2 * b.factorization p0)) := by
    have h := sigma_lower_of_ge hp0 he0_5 (v := 12207031) (by rw [hp0_eq]; norm_num)
    rw [hp0_eq] at h ⊢; norm_num at h ⊢; exact h
  have hl1 : 28531167061 * p1 ^ (2 * b.factorization p1) ≤
      25937424601 * sigma 1 (p1 ^ (2 * b.factorization p1)) := by
    have h := sigma_lower_of_ge hp1 he1_5 (v := 28531167061) (by rw [hp1_eq]; norm_num)
    rw [hp1_eq] at h ⊢; norm_num at h ⊢; exact h
  have he3_1 : 1 ≤ b.factorization p3 := (hp3.dvd_iff_one_le_factorization hb0).mp h3d
  have hl4_triv : 1 * p4 ^ (2 * b.factorization p4) ≤
      1 * sigma 1 (p4 ^ (2 * b.factorization p4)) := by
    simpa only [one_mul] using
      self_le_sigma_one (pow_ne_zero (2 * b.factorization p4) hp4.ne_zero)
  have hp2_cases : (p2 = 13 ∧ 169 ∣ b) ∨ (p2 = 17 ∧ 289 ∣ b) ∨ (p2 = 19 ∧ 361 ∣ b) ∨
      (p2 = 23 ∧ 529 ∣ b) ∨ (p2 = 29 ∧ 841 ∣ b) := by
    have hp2_le29 : p2 ≤ 29 := by
      by_contra hgt
      have h2_31 : 31 ≤ p2 := by omega
      have h3_37 : 37 ≤ p3 := by
        have : 33 ≤ p3 := by omega
        by_contra hlt
        have heq : p3 = 33 ∨ p3 = 35 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp3
      have h4_41 : 41 ≤ p4 := by
        have : 39 ≤ p4 := by omega
        by_contra hlt
        have heq : p4 = 39 := by omega
        rw [heq] at hp4; norm_num at hp4
      exact elim_ratio5 5 11 31 37 41 hp0 hp1 hp2 hp3 hp4
        (by omega) (by omega) h2_31 h3_37 h4_41
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    have hp2_set : p2 = 13 ∨ p2 = 17 ∨ p2 = 19 ∨ p2 = 23 ∨ p2 = 29 := by
      have h2_13 : 13 ≤ p2 := by omega
      by_contra hbad
      have : p2 = 15 ∨ p2 = 21 ∨ p2 = 25 ∨ p2 = 27 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> norm_num at hp2
    rcases hp2_set with hval | hval | hval | hval | hval
    · have hsq : 169 ∣ b := by
        have := hsq_uni 13 (by decide) (hval ▸ h2d) (Or.inl (by decide))
        norm_num at this; exact this
      exact Or.inl ⟨hval, hsq⟩
    · have hsq : 289 ∣ b := by
        have he2 : 2 ≤ b.factorization 17 := by
          by_contra hlt
          have hfa : b.factorization 17 = 1 := by
            have := ((by decide : Nat.Prime 17).dvd_iff_one_le_factorization hb0).mp (hval ▸ h2d)
            omega
          exact hs307 (dvd_sigma_of_factorization_eq hb0 (by decide) hfa (v := 307)
            (by norm_num) ⟨1, by decide⟩)
        have := dvd_trans (Nat.pow_dvd_pow 17 he2) (Nat.ordProj_dvd b 17)
        norm_num at this; exact this
      exact Or.inr (Or.inl ⟨hval, hsq⟩)
    · have hsq : 361 ∣ b := by
        have := hsq_uni 19 (by decide) (hval ▸ h2d) (Or.inl (by decide))
        norm_num at this; exact this
      exact Or.inr (Or.inr (Or.inl ⟨hval, hsq⟩))
    · have hsq : 529 ∣ b := by
        have := hsq_uni 23 (by decide) (hval ▸ h2d) (Or.inr (Or.inl (by decide)))
        norm_num at this; exact this
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hval, hsq⟩)))
    · have hsq : 841 ∣ b := by
        have he2 : 2 ≤ b.factorization 29 := by
          by_contra hlt
          have hfa : b.factorization 29 = 1 := by
            have := ((by decide : Nat.Prime 29).dvd_iff_one_le_factorization hb0).mp (hval ▸ h2d)
            omega
          exact hs67 (dvd_sigma_of_factorization_eq hb0 (by decide) hfa (v := 871)
            (by norm_num) ⟨13, by norm_num⟩)
        have := dvd_trans (Nat.pow_dvd_pow 29 he2) (Nat.ordProj_dvd b 29)
        norm_num at this; exact this
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hval, hsq⟩)))
  rcases hp2_cases with ⟨hp2_eq, hsq2⟩ | ⟨hp2_eq, hsq2⟩ | ⟨hp2_eq, hsq2⟩ |
      ⟨hp2_eq, hsq2⟩ | ⟨hp2_eq, hsq2⟩
  · have he2_2 : 2 ≤ b.factorization p2 := by
      rw [hp2_eq]
      rw [show (169 : ℕ) = 13 ^ 2 by norm_num] at hsq2
      exact ((by decide : Nat.Prime 13).pow_dvd_iff_le_factorization hb0).mp hsq2
    have he2_3 : 3 ≤ b.factorization p2 := by
      by_contra hlt
      have hfa : b.factorization p2 = 2 := by omega
      exact hs30941 (dvd_sigma_of_factorization_eq hb0 hp2 hfa (v := 30941)
        (by rw [hp2_eq]; norm_num) ⟨1, by decide⟩)
    have hl2 : 5229043 * p2 ^ (2 * b.factorization p2) ≤
        4826809 * sigma 1 (p2 ^ (2 * b.factorization p2)) := by
      have h := sigma_lower_of_ge hp2 he2_3 (v := 5229043) (by rw [hp2_eq]; norm_num)
      rw [hp2_eq] at h ⊢; norm_num at h ⊢; exact h
    have hl012 : 1821175492513758535692313 *
        (p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
          p2 ^ (2 * b.factorization p2)) ≤
        1222607368173127041015625 *
        (sigma 1 (p0 ^ (2 * b.factorization p0)) * sigma 1 (p1 ^ (2 * b.factorization p1)) *
          sigma 1 (p2 ^ (2 * b.factorization p2))) := by
      simpa only [show 12207031 * 28531167061 * 5229043 = 1821175492513758535692313 by norm_num,
        show 9765625 * 25937424601 * 4826809 = 1222607368173127041015625 by norm_num] using
        mul_lower3 hl0 hl1 hl2
    refine elim_branch_p2 1821175492513758535692313 1222607368173127041015625 144 287
      hb0 hp0 hp1 hp2 hp3 hp4 hp0_eq hp1_eq h34 h3o h4o h3d h4d hbsq hsig
      hP_eq hQ_eq hP_pos hup h2sig (by decide) hl012 hsq_uni hs1723 ?_ (by decide)
      (by rw [hp2_eq]; norm_num) (by rw [hp2_eq]; exact check_p2_13)
    intro hlt
    exact elim_lower_comb hb0 hbsq hsig h2sig hl012
      (lower_e1_of_le 143 hp3 (by omega) he3_1) hl4_triv (by decide) (by norm_num)
  · have he2_2 : 2 ≤ b.factorization p2 := by
      rw [hp2_eq]
      rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq2
      exact ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization hb0).mp hsq2
    have hl2 : 88741 * p2 ^ (2 * b.factorization p2) ≤
        83521 * sigma 1 (p2 ^ (2 * b.factorization p2)) := by
      have h := sigma_lower_of_ge hp2 he2_2 (v := 88741) (by rw [hp2_eq]; norm_num)
      rw [hp2_eq] at h ⊢; norm_num at h ⊢; exact h
    have hl012 : 30906790091640754573231 *
        (p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
          p2 ^ (2 * b.factorization p2)) ≤
        21155465235352744140625 *
        (sigma 1 (p0 ^ (2 * b.factorization p0)) * sigma 1 (p1 ^ (2 * b.factorization p1)) *
          sigma 1 (p2 ^ (2 * b.factorization p2))) := by
      simpa only [show 12207031 * 28531167061 * 88741 = 30906790091640754573231 by norm_num,
        show 9765625 * 25937424601 * 83521 = 21155465235352744140625 by norm_num] using
        mul_lower3 hl0 hl1 hl2
    refine elim_branch_p2 30906790091640754573231 21155465235352744140625 39 76
      hb0 hp0 hp1 hp2 hp3 hp4 hp0_eq hp1_eq h34 h3o h4o h3d h4d hbsq hsig
      hP_eq hQ_eq hP_pos hup h2sig (by decide) hl012 hsq_uni hs1723 ?_ (by decide)
      (by rw [hp2_eq]; norm_num) (by rw [hp2_eq]; exact check_p2_17)
    intro hlt
    exact elim_lower_comb hb0 hbsq hsig h2sig hl012
      (lower_e1_of_le 38 hp3 (by omega) he3_1) hl4_triv (by decide) (by norm_num)
  · have he2_2 : 2 ≤ b.factorization p2 := by
      rw [hp2_eq]
      rw [show (361 : ℕ) = 19 ^ 2 by norm_num] at hsq2
      exact ((by decide : Nat.Prime 19).pow_dvd_iff_le_factorization hb0).mp hsq2
    have he2_3 : 3 ≤ b.factorization p2 := by
      by_contra hlt
      have hfa : b.factorization p2 = 2 := by omega
      exact hs151 (dvd_sigma_of_factorization_eq hb0 hp2 hfa (v := 137561)
        (by rw [hp2_eq]; norm_num) ⟨911, by norm_num⟩)
    have hl2 : 49659541 * p2 ^ (2 * b.factorization p2) ≤
        47045881 * sigma 1 (p2 ^ (2 * b.factorization p2)) := by
      have h := sigma_lower_of_ge hp2 he2_3 (v := 49659541) (by rw [hp2_eq]; norm_num)
      rw [hp2_eq] at h ⊢; norm_num at h ⊢; exact h
    have hl012 : 17295466692219242616156031 *
        (p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
          p2 ^ (2 * b.factorization p2)) ≤
        11916494054932797666015625 *
        (sigma 1 (p0 ^ (2 * b.factorization p0)) * sigma 1 (p1 ^ (2 * b.factorization p1)) *
          sigma 1 (p2 ^ (2 * b.factorization p2))) := by
      simpa only [show 12207031 * 28531167061 * 49659541 = 17295466692219242616156031 by norm_num,
        show 9765625 * 25937424601 * 47045881 = 11916494054932797666015625 by norm_num] using
        mul_lower3 hl0 hl1 hl2
    refine elim_branch_p2 17295466692219242616156031 11916494054932797666015625 31 61
      hb0 hp0 hp1 hp2 hp3 hp4 hp0_eq hp1_eq h34 h3o h4o h3d h4d hbsq hsig
      hP_eq hQ_eq hP_pos hup h2sig (by decide) hl012 hsq_uni hs1723 ?_ (by decide)
      (by rw [hp2_eq]; norm_num) (by rw [hp2_eq]; exact check_p2_19)
    intro hlt
    exact elim_lower_comb hb0 hbsq hsig h2sig hl012
      (lower_e1_of_le 30 hp3 (by omega) he3_1) hl4_triv (by decide) (by norm_num)
  · have he2_2 : 2 ≤ b.factorization p2 := by
      rw [hp2_eq]
      rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq2
      exact ((by decide : Nat.Prime 23).pow_dvd_iff_le_factorization hb0).mp hsq2
    have hl2 : 292561 * p2 ^ (2 * b.factorization p2) ≤
        279841 * sigma 1 (p2 ^ (2 * b.factorization p2)) := by
      have h := sigma_lower_of_ge hp2 he2_2 (v := 292561) (by rw [hp2_eq]; norm_num)
      rw [hp2_eq] at h ⊢; norm_num at h ⊢; exact h
    have hl012 : 101893391059380791276851 *
        (p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
          p2 ^ (2 * b.factorization p2)) ≤
        70882371462582431640625 *
        (sigma 1 (p0 ^ (2 * b.factorization p0)) * sigma 1 (p1 ^ (2 * b.factorization p1)) *
          sigma 1 (p2 ^ (2 * b.factorization p2))) := by
      simpa only [show 12207031 * 28531167061 * 292561 = 101893391059380791276851 by norm_num,
        show 9765625 * 25937424601 * 279841 = 70882371462582431640625 by norm_num] using
        mul_lower3 hl0 hl1 hl2
    refine elim_branch_p2 101893391059380791276851 70882371462582431640625 24 47
      hb0 hp0 hp1 hp2 hp3 hp4 hp0_eq hp1_eq h34 h3o h4o h3d h4d hbsq hsig
      hP_eq hQ_eq hP_pos hup h2sig (by decide) hl012 hsq_uni hs1723 ?_ (by decide)
      (by rw [hp2_eq]; norm_num) (by rw [hp2_eq]; exact check_p2_23)
    intro hlt
    omega
  · have he2_2 : 2 ≤ b.factorization p2 := by
      rw [hp2_eq]
      rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsq2
      exact ((by decide : Nat.Prime 29).pow_dvd_iff_le_factorization hb0).mp hsq2
    have hl2 : 732541 * p2 ^ (2 * b.factorization p2) ≤
        707281 * sigma 1 (p2 ^ (2 * b.factorization p2)) := by
      have h := sigma_lower_of_ge hp2 he2_2 (v := 732541) (by rw [hp2_eq]; norm_num)
      rw [hp2_eq] at h ⊢; norm_num at h ⊢; exact h
    have hl012 : 255129995385679787199031 *
        (p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
          p2 ^ (2 * b.factorization p2)) ≤
        179150855558787900390625 *
        (sigma 1 (p0 ^ (2 * b.factorization p0)) * sigma 1 (p1 ^ (2 * b.factorization p1)) *
          sigma 1 (p2 ^ (2 * b.factorization p2))) := by
      simpa only [show 12207031 * 28531167061 * 732541 = 255129995385679787199031 by norm_num,
        show 9765625 * 25937424601 * 707281 = 179150855558787900390625 by norm_num] using
        mul_lower3 hl0 hl1 hl2
    refine elim_branch_p2 255129995385679787199031 179150855558787900390625 30 39
      hb0 hp0 hp1 hp2 hp3 hp4 hp0_eq hp1_eq h34 h3o h4o h3d h4d hbsq hsig
      hP_eq hQ_eq hP_pos hup h2sig (by decide) hl012 hsq_uni hs1723 ?_ (by decide)
      (by rw [hp2_eq]; norm_num) (by rw [hp2_eq]; exact check_p2_29)
    intro hlt
    omega

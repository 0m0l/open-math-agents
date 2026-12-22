import OMAReductions.R_mo_235576_R2

-- Reduction mo-235576.R2.H3.R1 of step mo-235576.R2.H3
-- Credit: @Qwert-ly
-- Uses note #1107809

namespace OMA.R_mo_235576_R2_H3_R1

open ArithmeticFunction OMA.S_mo_235576

lemma balance_of_peeled {prime power core quotient : ℕ} (hp : prime.Prime) (hqlt : quotient < prime)
    (hpeel : (1 + (prime - 1 - quotient) * properSigmaSq (prime ^ power)) * core ^ 2 =
      quotient * sigma 1 ((prime ^ power) ^ 2) * properSigmaSq core + 1) :
    (quotient + 1) * (prime ^ power) ^ 2 * core ^ 2 =
      quotient * sigma 1 ((prime ^ power) ^ 2) * sigma 1 (core ^ 2) + 1 := by
  have geom := OMA.R_mo_235576_R2.prime_geom hp power
  rw [show prime - 1 = quotient + (prime - 1 - quotient) by omega] at geom
  rw [OMA.R_mo_235576_R2.parts core, OMA.R_mo_235576_R2.parts (prime ^ power), geom]
  rw [OMA.R_mo_235576_R2.parts (prime ^ power), geom] at hpeel
  nlinarith only [hpeel]

lemma isolate_leading_square {prime power core quotient : ℕ} (hp : prime.Prime)
    (hbal : (quotient + 1) * (prime ^ power) ^ 2 * core ^ 2 =
      quotient * sigma 1 ((prime ^ power) ^ 2) * sigma 1 (core ^ 2) + 1) :
    ((prime : ℤ) ^ power) ^ 2 *
      ((prime : ℤ) * quotient * (sigma 1 (core ^ 2) : ℤ) -
        ((quotient : ℤ) + 1) * ((prime : ℤ) - 1) * (core : ℤ) ^ 2) =
      (quotient : ℤ) * (sigma 1 (core ^ 2) : ℤ) - ((prime : ℤ) - 1) := by
  have hgeom := OMA.R_mo_235576_R2.geometric_int hp power
  have heq : ((quotient : ℤ) + 1) * ((prime : ℤ) ^ power) ^ 2 * (core : ℤ) ^ 2 =
      quotient * (sigma 1 ((prime ^ power) ^ 2) : ℤ) * (sigma 1 (core ^ 2) : ℤ) + 1 := by
    exact_mod_cast hbal
  linear_combination -((prime : ℤ) - 1) * heq - (quotient : ℤ) * (sigma 1 (core ^ 2) : ℤ) * hgeom

lemma sigma_sq_ident {p m : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 ((p ^ m) ^ 2) + 1 = p * (p ^ m) ^ 2 := by
  have hgeom := OMA.R_mo_235576_R2.prime_geom hp m
  rw [OMA.R_mo_235576_R2.parts (p ^ m)]
  have hp1 : 1 ≤ p := hp.one_lt.le
  zify [hp1] at hgeom ⊢
  linear_combination -hgeom

lemma sigma_sq_lt {p m : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 ((p ^ m) ^ 2) < p * (p ^ m) ^ 2 := by
  have h := sigma_sq_ident (p := p) (m := m) hp
  omega

lemma sigma_sq_ge {p m0 m : ℕ} (hp : p.Prime) (hm : m0 ≤ m) :
    sigma 1 ((p ^ m0) ^ 2) * (p ^ m) ^ 2 ≤ (p ^ m0) ^ 2 * sigma 1 ((p ^ m) ^ 2) := by
  have h0 := sigma_sq_ident (p := p) (m := m0) hp
  have h1 := sigma_sq_ident (p := p) (m := m) hp
  have hpow : (p ^ m0) ^ 2 ≤ (p ^ m) ^ 2 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos hm) 2
  have hp_pos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hp_pos
  nlinarith only [h0, h1, hpow]

lemma sigma_sq_one {p : ℕ} (hp : p.Prime) :
    sigma 1 ((p ^ 1) ^ 2) = p ^ 2 + p + 1 := by
  have h := sigma_sq_ident (p := p) (m := 1) hp
  have hp2 : 2 ≤ p := hp.two_le
  zify [show 1 ≤ p by omega] at h
  have hz : ((p : ℤ) - 1) * ((sigma 1 ((p ^ 1) ^ 2) : ℤ) - ((p : ℤ) ^ 2 + p + 1)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hz with h1 | h2
  · omega
  · exact_mod_cast sub_eq_zero.mp h2

lemma sigma_sq_two {p : ℕ} (hp : p.Prime) :
    sigma 1 ((p ^ 2) ^ 2) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  have h := sigma_sq_ident (p := p) (m := 2) hp
  have hp2 : 2 ≤ p := hp.two_le
  zify [show 1 ≤ p by omega] at h
  have hz : ((p : ℤ) - 1) * ((sigma 1 ((p ^ 2) ^ 2) : ℤ) - ((p : ℤ) ^ 4 + p ^ 3 + p ^ 2 + p + 1)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hz with h1 | h2
  · omega
  · exact_mod_cast sub_eq_zero.mp h2

lemma sigma_sq_three {p : ℕ} (hp : p.Prime) :
    sigma 1 ((p ^ 3) ^ 2) = p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  have h := sigma_sq_ident (p := p) (m := 3) hp
  have hp2 : 2 ≤ p := hp.two_le
  zify [show 1 ≤ p by omega] at h
  have hz : ((p : ℤ) - 1) * ((sigma 1 ((p ^ 3) ^ 2) : ℤ) -
      ((p : ℤ) ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hz with h1 | h2
  · omega
  · exact_mod_cast sub_eq_zero.mp h2

lemma core_lower_bound {prime power core quotient : ℕ} (hp : prime.Prime) (hq : quotient.Prime)
    (hc : 1 < core) (hmin : prime < core.minFac)
    (hbal : (quotient + 1) * (prime ^ power) ^ 2 * core ^ 2 =
      quotient * sigma 1 ((prime ^ power) ^ 2) * sigma 1 (core ^ 2) + 1) :
    (quotient + 1) * (prime - 1) * core ^ 2 < prime * quotient * sigma 1 (core ^ 2) := by
  have hiso := isolate_leading_square hp hbal
  have hmin_le : core.minFac ≤ core := Nat.le_of_dvd (by omega) (Nat.minFac_dvd core)
  have hc_le : core ≤ core ^ 2 := by nlinarith
  have hsc_ge : core ^ 2 ≤ sigma 1 (core ^ 2) := by
    rw [OMA.R_mo_235576_R2.parts]; omega
  have hq1 : 1 ≤ quotient := hq.pos
  have hnum_pos : 0 < (quotient : ℤ) * (sigma 1 (core ^ 2) : ℤ) - ((prime : ℤ) - 1) := by
    have : prime < quotient * sigma 1 (core ^ 2) := by nlinarith
    omega
  have he_pos : (0 : ℤ) < ((prime : ℤ) ^ power) ^ 2 := by
    exact_mod_cast Nat.pow_pos (Nat.pow_pos hp.pos : 0 < prime ^ power)
  have hden_pos : 0 < (prime : ℤ) * quotient * (sigma 1 (core ^ 2) : ℤ) -
      ((quotient : ℤ) + 1) * ((prime : ℤ) - 1) * (core : ℤ) ^ 2 := by
    by_contra! hle
    have hbad := mul_nonpos_of_nonneg_of_nonpos he_pos.le hle
    linarith
  have hp1 : 1 ≤ prime := hp.one_lt.le
  zify [hp1]
  linarith

lemma core_upper_bound_pow {prime k0 power core quotient : ℕ} (hp : prime.Prime) (hk0 : k0 ≤ power)
    (hbal : (quotient + 1) * (prime ^ power) ^ 2 * core ^ 2 =
      quotient * sigma 1 ((prime ^ power) ^ 2) * sigma 1 (core ^ 2) + 1) :
    quotient * sigma 1 ((prime ^ k0) ^ 2) * sigma 1 (core ^ 2) + 1 ≤
      (quotient + 1) * (prime ^ k0) ^ 2 * core ^ 2 := by
  have hge := sigma_sq_ge (p := prime) hp hk0
  have hmul := Nat.mul_le_mul_left (quotient * sigma 1 (core ^ 2)) hge
  have hk0_pos : 0 < (prime ^ k0) ^ 2 := Nat.pow_pos (Nat.pow_pos hp.pos)
  have hlt : quotient * sigma 1 ((prime ^ k0) ^ 2) * sigma 1 (core ^ 2) * (prime ^ power) ^ 2 <
      (quotient + 1) * (prime ^ k0) ^ 2 * core ^ 2 * (prime ^ power) ^ 2 := by
    have hbal_lt : (prime ^ k0) ^ 2 * (quotient * sigma 1 ((prime ^ power) ^ 2) * sigma 1 (core ^ 2)) <
        (prime ^ k0) ^ 2 * ((quotient + 1) * (prime ^ power) ^ 2 * core ^ 2) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hk0_pos
    nlinarith only [hmul, hbal_lt]
  have hstrict := Nat.lt_of_mul_lt_mul_right hlt
  omega

lemma quotient_succ_lt_prime {prime quotient : ℕ} (hp : prime.Prime) (h5 : 5 ≤ prime)
    (hq : quotient.Prime) (hqlt : quotient < prime) :
    quotient + 1 < prime := by
  rcases hp.eq_two_or_odd with hp2 | hpodd
  · omega
  · rcases hq.eq_two_or_odd with rfl | hqodd <;> omega

lemma not_prime_dvd_den {prime core quotient : ℕ} (hp : prime.Prime) (h5 : 5 ≤ prime)
    (hmin : prime < core.minFac) (hq : quotient.Prime) (hqlt : quotient < prime) :
    ¬ (prime : ℤ) ∣
      ((prime : ℤ) * quotient * (sigma 1 (core ^ 2) : ℤ) -
        ((quotient : ℤ) + 1) * ((prime : ℤ) - 1) * (core : ℤ) ^ 2) := by
  intro hdvd
  have hshift : (prime : ℤ) ∣
      ((prime : ℤ) * quotient * (sigma 1 (core ^ 2) : ℤ) -
        ((quotient : ℤ) + 1) * ((prime : ℤ) - 1) * (core : ℤ) ^ 2) -
      ((quotient : ℤ) + 1) * (core : ℤ) ^ 2 := by
    refine ⟨(quotient : ℤ) * (sigma 1 (core ^ 2) : ℤ) - ((quotient : ℤ) + 1) * (core : ℤ) ^ 2, ?_⟩
    ring
  have hdvd_prod_z : (prime : ℤ) ∣ ((quotient : ℤ) + 1) * (core : ℤ) ^ 2 := by
    have h := dvd_sub hdvd hshift
    simpa using h
  have hdvd_prod : prime ∣ (quotient + 1) * core ^ 2 := by
    exact_mod_cast hdvd_prod_z
  rcases hp.dvd_mul.mp hdvd_prod with hq_dvd | hc2_dvd
  · have hqsucc := quotient_succ_lt_prime hp h5 hq hqlt
    have hle := Nat.le_of_dvd (by omega) hq_dvd
    omega
  · have hc_dvd : prime ∣ core := hp.dvd_of_dvd_pow hc2_dvd
    have hle : core.minFac ≤ prime := Nat.minFac_le_of_dvd hp.two_le hc_dvd
    omega

lemma sigma_mul_coprime_sq {a b : ℕ} (hcop : Nat.Coprime a b) :
    sigma 1 ((a * b) ^ 2) = sigma 1 (a ^ 2) * sigma 1 (b ^ 2) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)]

lemma biprime_minFac_gt {prime r u s v : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hu : 0 < u) (hv : 0 < v) (hpr : prime < r) (hrs : r < s) :
    1 < r ^ u * s ^ v ∧ prime < (r ^ u * s ^ v).minFac := by
  have hru1 : 1 < r ^ u := one_lt_pow' hr.one_lt hu.ne'
  have hsv1 : 1 < s ^ v := one_lt_pow' hs.one_lt hv.ne'
  have hc1 : 1 < r ^ u * s ^ v := by nlinarith
  refine ⟨hc1, ?_⟩
  have hmp : (r ^ u * s ^ v).minFac.Prime := Nat.minFac_prime (by omega)
  have hmp2 : 2 ≤ (r ^ u * s ^ v).minFac := hmp.two_le
  rcases hmp.dvd_mul.mp (Nat.minFac_dvd (r ^ u * s ^ v)) with hd | hd
  · rcases (Nat.dvd_prime hr).mp (hmp.dvd_of_dvd_pow hd) with h1 | h2 <;> omega
  · rcases (Nat.dvd_prime hs).mp (hmp.dvd_of_dvd_pow hd) with h1 | h2 <;> omega

lemma biprime_coprime {r u s v : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r < s) :
    Nat.Coprime (r ^ u) (s ^ v) := by
  apply Nat.Coprime.pow
  refine hr.coprime_iff_not_dvd.mpr (fun hd => ?_)
  have hr2 := hr.two_le
  rcases (Nat.dvd_prime hs).mp hd with h1 | h2 <;> omega

lemma biprime_global_lt {prime power r u s v quotient : ℕ}
    (hp : prime.Prime) (hr : r.Prime) (hs : s.Prime) (hq : quotient.Prime)
    (hu : 0 < u) (hv : 0 < v) (hpr : prime < r) (hrs : r < s)
    (hbal : (quotient + 1) * (prime ^ power) ^ 2 * (r ^ u * s ^ v) ^ 2 =
      quotient * sigma 1 ((prime ^ power) ^ 2) * sigma 1 ((r ^ u * s ^ v) ^ 2) + 1) :
    (quotient + 1) * (prime - 1) * (r - 1) * (s - 1) < prime * quotient * r * s := by
  have hcop := biprime_coprime (u := u) (v := v) hr hs hrs
  obtain ⟨hc1, hmin⟩ := biprime_minFac_gt hr hs hu hv hpr hrs
  have hlo := core_lower_bound hp hq hc1 hmin hbal
  rw [sigma_mul_coprime_sq hcop, mul_pow] at hlo
  have hrl := sigma_sq_lt (p := r) (m := u) hr
  have hsl := sigma_sq_lt (p := s) (m := v) hs
  have hr_pos : 0 < r - 1 := by have := hr.two_le; omega
  have hs_pos : 0 < s - 1 := by have := hs.two_le; omega
  have hprod_lt : (r - 1) * (s - 1) * (sigma 1 ((r ^ u) ^ 2) * sigma 1 ((s ^ v) ^ 2)) <
      r * s * ((r ^ u) ^ 2 * (s ^ v) ^ 2) := by
    have h1 := Nat.mul_lt_mul'' hrl hsl
    nlinarith only [h1]
  have hcomb : (quotient + 1) * (prime - 1) * (r - 1) * (s - 1) * ((r ^ u) ^ 2 * (s ^ v) ^ 2) <
      prime * quotient * r * s * ((r ^ u) ^ 2 * (s ^ v) ^ 2) := by
    have h1 := Nat.mul_lt_mul_of_pos_left hlo (Nat.mul_pos hr_pos hs_pos)
    have h2 := Nat.mul_lt_mul_of_pos_left hprod_lt (Nat.mul_pos hp.pos hq.pos)
    nlinarith only [h1, h2]
  exact Nat.lt_of_mul_lt_mul_right hcomb

lemma ratio_mono_two {a0 b0 a b : ℕ} (ha0 : 1 ≤ a0) (hb0 : 1 ≤ b0) (ha : a0 ≤ a) (hb : b0 ≤ b) :
    a * b * ((a0 - 1) * (b0 - 1)) ≤ a0 * b0 * ((a - 1) * (b - 1)) := by
  have h1 : a * (a0 - 1) ≤ a0 * (a - 1) := by zify [ha0, ha0.trans ha]; nlinarith
  have h2 : b * (b0 - 1) ≤ b0 * (b - 1) := by zify [hb0, hb0.trans hb]; nlinarith
  have h3 := Nat.mul_le_mul h1 h2
  nlinarith only [h3]

lemma ratio_mono_three {a0 b0 c0 a b c : ℕ} (ha0 : 1 ≤ a0) (hb0 : 1 ≤ b0) (hc0 : 1 ≤ c0)
    (ha : a0 ≤ a) (hb : b0 ≤ b) (hc : c0 ≤ c) :
    a * b * c * ((a0 - 1) * (b0 - 1) * (c0 - 1)) ≤
      a0 * b0 * c0 * ((a - 1) * (b - 1) * (c - 1)) := by
  have h12 := ratio_mono_two ha0 hb0 ha hb
  have h3 : c * (c0 - 1) ≤ c0 * (c - 1) := by zify [hc0, hc0.trans hc]; nlinarith
  have h123 := Nat.mul_le_mul h12 h3
  nlinarith only [h123]

lemma refute_global_three {prime r s q a0 b0 c0 : ℕ}
    (ha0 : 2 ≤ a0) (hb0 : 2 ≤ b0) (hc0 : 2 ≤ c0)
    (ha : a0 ≤ prime) (hb : b0 ≤ r) (hc : c0 ≤ s)
    (hglob : (q + 1) * (prime - 1) * (r - 1) * (s - 1) < prime * q * r * s)
    (hnum : q * (a0 * b0 * c0) ≤ (q + 1) * ((a0 - 1) * (b0 - 1) * (c0 - 1))) : False := by
  have hmono := ratio_mono_three (by omega) (by omega) (by omega) ha hb hc
  set P := prime * r * s
  set Q := (prime - 1) * (r - 1) * (s - 1)
  have hpos : 0 < (a0 - 1) * (b0 - 1) * (c0 - 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hg : (q + 1) * Q < q * P := by
    calc (q + 1) * Q = (q + 1) * (prime - 1) * (r - 1) * (s - 1) := by dsimp [Q]; ring
    _ < prime * q * r * s := hglob
    _ = q * P := by dsimp [P]; ring
  have hlt : ((q + 1) * ((a0 - 1) * (b0 - 1) * (c0 - 1))) * Q <
      ((q + 1) * ((a0 - 1) * (b0 - 1) * (c0 - 1))) * Q := by
    calc ((q + 1) * ((a0 - 1) * (b0 - 1) * (c0 - 1))) * Q
        = ((q + 1) * Q) * ((a0 - 1) * (b0 - 1) * (c0 - 1)) := by ring
      _ < (q * P) * ((a0 - 1) * (b0 - 1) * (c0 - 1)) := Nat.mul_lt_mul_of_pos_right hg hpos
      _ = q * (P * ((a0 - 1) * (b0 - 1) * (c0 - 1))) := by ring
      _ ≤ q * (a0 * b0 * c0 * Q) := Nat.mul_le_mul_left q hmono
      _ = (q * (a0 * b0 * c0)) * Q := by ring
      _ ≤ ((q + 1) * ((a0 - 1) * (b0 - 1) * (c0 - 1))) * Q := Nat.mul_le_mul_right Q hnum
  omega

lemma refute_global_two {r s q p b0 c0 : ℕ}
    (hb0 : 2 ≤ b0) (hc0 : 2 ≤ c0) (hb : b0 ≤ r) (hc : c0 ≤ s)
    (hglob : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (hnum : (p * q) * (b0 * c0) ≤ ((q + 1) * (p - 1)) * ((b0 - 1) * (c0 - 1))) : False := by
  have hmono := ratio_mono_two (by omega) (by omega) hb hc
  set P := r * s
  set Q := (r - 1) * (s - 1)
  have hpos : 0 < (b0 - 1) * (c0 - 1) := Nat.mul_pos (by omega) (by omega)
  have hg : ((q + 1) * (p - 1)) * Q < (p * q) * P := by
    calc ((q + 1) * (p - 1)) * Q = (q + 1) * (p - 1) * (r - 1) * (s - 1) := by dsimp [Q]; ring
    _ < p * q * r * s := hglob
    _ = (p * q) * P := by dsimp [P]; ring
  have hlt : (((q + 1) * (p - 1)) * ((b0 - 1) * (c0 - 1))) * Q <
      (((q + 1) * (p - 1)) * ((b0 - 1) * (c0 - 1))) * Q := by
    calc (((q + 1) * (p - 1)) * ((b0 - 1) * (c0 - 1))) * Q
        = (((q + 1) * (p - 1)) * Q) * ((b0 - 1) * (c0 - 1)) := by ring
      _ < ((p * q) * P) * ((b0 - 1) * (c0 - 1)) := Nat.mul_lt_mul_of_pos_right hg hpos
      _ = (p * q) * (P * ((b0 - 1) * (c0 - 1))) := by ring
      _ ≤ (p * q) * (b0 * c0 * Q) := Nat.mul_le_mul_left (p * q) hmono
      _ = ((p * q) * (b0 * c0)) * Q := by ring
      _ ≤ (((q + 1) * (p - 1)) * ((b0 - 1) * (c0 - 1))) * Q := Nat.mul_le_mul_right Q hnum
  omega

lemma quad_s_mono {s s_hi : ℕ} (hle : s ≤ s_hi) :
    (s_hi ^ 2 + s_hi + 1) * s ^ 2 ≤ (s ^ 2 + s + 1) * s_hi ^ 2 := by
  zify at hle ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show (0 : ℤ) ≤ (s : ℤ) + s_hi + s * s_hi by positivity)]

lemma s_bounds_of_st {s T ST L_up R_up A_lo B_lo : ℕ} (hs : s.Prime)
    (_ht_pos : 0 < T) (hst_lt : (s - 1) * ST < s * T)
    (hst_ge : (s ^ 2 + s + 1) * T ≤ s ^ 2 * ST)
    (hup : L_up * ST < R_up * T) (hlo : A_lo * T ≤ B_lo * ST) (hb_pos : 0 < B_lo) :
    A_lo * (s - 1) < B_lo * s ∧ L_up * (s ^ 2 + s + 1) < R_up * s ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h1 : A_lo * (s - 1) * T ≤ B_lo * ((s - 1) * ST) := by
      have := Nat.mul_le_mul_left (s - 1) hlo
      nlinarith only [this]
    have h2 : B_lo * ((s - 1) * ST) < B_lo * (s * T) := Nat.mul_lt_mul_of_pos_left hst_lt hb_pos
    exact Nat.lt_of_mul_lt_mul_right (a := T) (by nlinarith only [h1, h2])
  · have h1 : L_up * ((s ^ 2 + s + 1) * T) ≤ L_up * (s ^ 2 * ST) := Nat.mul_le_mul_left L_up hst_ge
    have hs2_pos : 0 < s ^ 2 := Nat.pow_pos hs.pos
    have h2 : L_up * (s ^ 2 * ST) < R_up * s ^ 2 * T := by
      have := Nat.mul_lt_mul_of_pos_left hup hs2_pos
      nlinarith only [this]
    exact Nat.lt_of_mul_lt_mul_right (a := T) (by nlinarith only [h1, h2])

lemma close_s_box {s T ST L_up R_up A_lo B_lo s_hi : ℕ} (hs : s.Prime)
    (ht_pos : 0 < T) (hst_lt : (s - 1) * ST < s * T)
    (hst_ge : (s ^ 2 + s + 1) * T ≤ s ^ 2 * ST)
    (hup : L_up * ST < R_up * T) (hlo : A_lo * T ≤ B_lo * ST) (hb_pos : 0 < B_lo)
    (hlin_bound : s_hi + 1 ≤ s → B_lo * s ≤ A_lo * (s - 1))
    (hquad_bound : R_up * s_hi ^ 2 ≤ L_up * (s_hi ^ 2 + s_hi + 1)) : False := by
  obtain ⟨hlin, hquad⟩ := s_bounds_of_st hs ht_pos hst_lt hst_ge hup hlo hb_pos
  have hs_le : s ≤ s_hi := by
    by_contra! hgt; have := hlin_bound hgt; omega
  have hq_mono := quad_s_mono hs_le
  have hs2_pos : 0 < s ^ 2 := Nat.pow_pos hs.pos
  nlinarith only [hquad, hq_mono, hquad_bound, hs2_pos]

lemma pin_s_box {s T ST L_up R_up A_lo B_lo s_hi : ℕ} (hs : s.Prime)
    (ht_pos : 0 < T) (hst_lt : (s - 1) * ST < s * T)
    (hst_ge : (s ^ 2 + s + 1) * T ≤ s ^ 2 * ST)
    (hup : L_up * ST < R_up * T) (hlo : A_lo * T ≤ B_lo * ST) (hb_pos : 0 < B_lo)
    (hlin_bound : s_hi + 1 ≤ s → B_lo * s ≤ A_lo * (s - 1))
    (hquad_prev : R_up * (s_hi - 1) ^ 2 ≤ L_up * ((s_hi - 1) ^ 2 + (s_hi - 1) + 1)) :
    s = s_hi := by
  obtain ⟨hlin, hquad⟩ := s_bounds_of_st hs ht_pos hst_lt hst_ge hup hlo hb_pos
  have hs_le : s ≤ s_hi := by
    by_contra! hgt; have := hlin_bound hgt; omega
  have hs_ge : s_hi ≤ s := by
    by_contra! hlt
    have hs_prev : s ≤ s_hi - 1 := by omega
    have hq_mono := quad_s_mono hs_prev
    have hs2_pos : 0 < s ^ 2 := Nat.pow_pos hs.pos
    nlinarith only [hquad, hq_mono, hquad_prev, hs2_pos]
  omega

lemma biprime_st_exact {prime k0 r u0 u s v quotient rf_lo_n rf_lo_d rf_hi_n rf_hi_d sp_k0 : ℕ}
    (hr : r.Prime) (hs : s.Prime)
    (h3r : 3 ≤ r) (hrs : r < s) (hu0 : u0 ≤ u) (hv : 1 ≤ v)
    (hr_lo : rf_lo_n * (r ^ u) ^ 2 ≤ rf_lo_d * sigma 1 ((r ^ u) ^ 2))
    (hr_hi : rf_hi_d * sigma 1 ((r ^ u) ^ 2) ≤ rf_hi_n * (r ^ u) ^ 2)
    (hfd_pos : 0 < rf_lo_d) (hq_pos : 0 < quotient) (hsp_pos : 0 < sp_k0)
    (hsp_eq : sigma 1 ((prime ^ k0) ^ 2) = sp_k0)
    (hbal : (quotient + 1) * (prime ^ k0) ^ 2 * (r ^ u * s ^ v) ^ 2 =
      quotient * sigma 1 ((prime ^ k0) ^ 2) * sigma 1 ((r ^ u * s ^ v) ^ 2) + 1) :
    let c0 := (r ^ u0) ^ 2 * (r + 2) ^ 2
    (quotient * sp_k0 * rf_lo_n) * sigma 1 ((s ^ v) ^ 2) <
      ((quotient + 1) * (prime ^ k0) ^ 2 * rf_lo_d) * (s ^ v) ^ 2 ∧
    (((quotient + 1) * (prime ^ k0) ^ 2 * c0 - 1) * rf_hi_d) * (s ^ v) ^ 2 ≤
      (quotient * sp_k0 * c0 * rf_hi_n) * sigma 1 ((s ^ v) ^ 2) := by
  have hcop := biprime_coprime (u := u) (v := v) hr hs hrs
  rw [sigma_mul_coprime_sq hcop, mul_pow, hsp_eq] at hbal
  have hr_pos : 0 < (r ^ u) ^ 2 := Nat.pow_pos (Nat.pow_pos hr.pos)
  have hs_odd : r + 2 ≤ s := by
    rcases hr.eq_two_or_odd with h | h <;> rcases hs.eq_two_or_odd with h' | h' <;> omega
  have hru_ge : (r ^ u0) ^ 2 ≤ (r ^ u) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_right hr.pos hu0) 2
  have hsv_ge : (r + 2) ^ 2 ≤ (s ^ v) ^ 2 :=
    Nat.pow_le_pow_left (hs_odd.trans (Nat.le_self_pow (by omega) s)) 2
  have hc0_le : (r ^ u0) ^ 2 * (r + 2) ^ 2 ≤ (r ^ u) ^ 2 * (s ^ v) ^ 2 := Nat.mul_le_mul hru_ge hsv_ge
  refine ⟨?_, ?_⟩
  · have h1 : quotient * sp_k0 * (rf_lo_n * (r ^ u) ^ 2) * sigma 1 ((s ^ v) ^ 2) ≤
        quotient * sp_k0 * (rf_lo_d * sigma 1 ((r ^ u) ^ 2)) * sigma 1 ((s ^ v) ^ 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr_lo)
    have h2 : rf_lo_d * (quotient * sp_k0 * (sigma 1 ((r ^ u) ^ 2) * sigma 1 ((s ^ v) ^ 2))) <
        rf_lo_d * ((quotient + 1) * (prime ^ k0) ^ 2 * ((r ^ u) ^ 2 * (s ^ v) ^ 2)) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hfd_pos
    exact Nat.lt_of_mul_lt_mul_right (a := (r ^ u) ^ 2) (by nlinarith only [h1, h2])
  · set c0 := (r ^ u0) ^ 2 * (r + 2) ^ 2
    set C := (r ^ u) ^ 2 * (s ^ v) ^ 2
    set S := sigma 1 ((r ^ u) ^ 2) * sigma 1 ((s ^ v) ^ 2)
    have hstep1 : ((quotient + 1) * (prime ^ k0) ^ 2 * c0 - 1) * C ≤
        quotient * sp_k0 * c0 * S := by
      by_cases hpos : 1 ≤ (quotient + 1) * (prime ^ k0) ^ 2 * c0
      · have h1 : ((quotient + 1) * (prime ^ k0) ^ 2 * c0 - 1) * C + c0 ≤
            ((quotient + 1) * (prime ^ k0) ^ 2 * c0 - 1) * C + C := Nat.add_le_add_left hc0_le _
        have h2 : ((quotient + 1) * (prime ^ k0) ^ 2 * c0 - 1) * C + C =
            ((quotient + 1) * (prime ^ k0) ^ 2 * c0 - 1 + 1) * C := by ring
        rw [Nat.sub_add_cancel hpos] at h2
        have h3 : (quotient + 1) * (prime ^ k0) ^ 2 * c0 * C =
            c0 * ((quotient + 1) * (prime ^ k0) ^ 2 * C) := by ring
        rw [hbal] at h3
        have h4 : c0 * (quotient * sp_k0 * S + 1) = quotient * sp_k0 * c0 * S + c0 := by ring
        omega
      · simp [show (quotient + 1) * (prime ^ k0) ^ 2 * c0 - 1 = 0 by omega]
    have hstep3 : quotient * sp_k0 * c0 * (rf_hi_d * sigma 1 ((r ^ u) ^ 2)) * sigma 1 ((s ^ v) ^ 2) ≤
        quotient * sp_k0 * c0 * (rf_hi_n * (r ^ u) ^ 2) * sigma 1 ((s ^ v) ^ 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr_hi)
    apply Nat.le_of_mul_le_mul_right _ hr_pos
    calc (((quotient + 1) * (prime ^ k0) ^ 2 * c0 - 1) * rf_hi_d) * (s ^ v) ^ 2 * (r ^ u) ^ 2
        = rf_hi_d * (((quotient + 1) * (prime ^ k0) ^ 2 * c0 - 1) * C) := by dsimp [C]; ring
      _ ≤ rf_hi_d * (quotient * sp_k0 * c0 * S) := Nat.mul_le_mul_left rf_hi_d hstep1
      _ = quotient * sp_k0 * c0 * (rf_hi_d * sigma 1 ((r ^ u) ^ 2)) * sigma 1 ((s ^ v) ^ 2) := by dsimp [S]; ring
      _ ≤ quotient * sp_k0 * c0 * (rf_hi_n * (r ^ u) ^ 2) * sigma 1 ((s ^ v) ^ 2) := hstep3
      _ = (quotient * sp_k0 * c0 * rf_hi_n) * sigma 1 ((s ^ v) ^ 2) * (r ^ u) ^ 2 := by ring

lemma biprime_st_tail {prime k0 power r u s v quotient rf_lo_n rf_lo_d rf_hi_n rf_hi_d sp_k0 : ℕ}
    (hp : prime.Prime) (hr : r.Prime) (hs : s.Prime) (hq : quotient.Prime)
    (hu : 0 < u) (hv : 0 < v) (hpr : prime < r) (hrs : r < s) (hk0 : k0 ≤ power)
    (hr_lo : rf_lo_n * (r ^ u) ^ 2 ≤ rf_lo_d * sigma 1 ((r ^ u) ^ 2))
    (hr_hi : rf_hi_d * sigma 1 ((r ^ u) ^ 2) ≤ rf_hi_n * (r ^ u) ^ 2)
    (hfd_pos : 0 < rf_lo_d) (hsp_eq : sigma 1 ((prime ^ k0) ^ 2) = sp_k0)
    (hbal : (quotient + 1) * (prime ^ power) ^ 2 * (r ^ u * s ^ v) ^ 2 =
      quotient * sigma 1 ((prime ^ power) ^ 2) * sigma 1 ((r ^ u * s ^ v) ^ 2) + 1) :
    (quotient * sp_k0 * rf_lo_n) * sigma 1 ((s ^ v) ^ 2) <
      ((quotient + 1) * (prime ^ k0) ^ 2 * rf_lo_d) * (s ^ v) ^ 2 ∧
    ((quotient + 1) * (prime - 1) * rf_hi_d) * (s ^ v) ^ 2 ≤
      (prime * quotient * rf_hi_n) * sigma 1 ((s ^ v) ^ 2) := by
  have hcop := biprime_coprime (u := u) (v := v) hr hs hrs
  obtain ⟨hc1, hmin⟩ := biprime_minFac_gt hr hs hu hv hpr hrs
  have hup_core := core_upper_bound_pow hp hk0 hbal
  have hlo_core := core_lower_bound hp hq hc1 hmin hbal
  rw [sigma_mul_coprime_sq hcop, mul_pow, hsp_eq] at hup_core
  rw [sigma_mul_coprime_sq hcop, mul_pow] at hlo_core
  have hr_pos : 0 < (r ^ u) ^ 2 := Nat.pow_pos (Nat.pow_pos hr.pos)
  refine ⟨?_, ?_⟩
  · have h1 : quotient * sp_k0 * (rf_lo_n * (r ^ u) ^ 2) * sigma 1 ((s ^ v) ^ 2) ≤
        quotient * sp_k0 * (rf_lo_d * sigma 1 ((r ^ u) ^ 2)) * sigma 1 ((s ^ v) ^ 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr_lo)
    have h2 : rf_lo_d * (quotient * sp_k0 * (sigma 1 ((r ^ u) ^ 2) * sigma 1 ((s ^ v) ^ 2))) <
        rf_lo_d * ((quotient + 1) * (prime ^ k0) ^ 2 * ((r ^ u) ^ 2 * (s ^ v) ^ 2)) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hfd_pos
    exact Nat.lt_of_mul_lt_mul_right (a := (r ^ u) ^ 2) (by nlinarith only [h1, h2])
  · have h1 := Nat.mul_le_mul_left rf_hi_d hlo_core.le
    have h2 : prime * quotient * (rf_hi_d * sigma 1 ((r ^ u) ^ 2)) * sigma 1 ((s ^ v) ^ 2) ≤
        prime * quotient * (rf_hi_n * (r ^ u) ^ 2) * sigma 1 ((s ^ v) ^ 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr_hi)
    apply Nat.le_of_mul_le_mul_right _ hr_pos
    nlinarith only [h1, h2]

lemma exclude_qpr_k2 {prime power r u s v quotient sp1 sp2 r_s1 r_s2 s11 s12 s21 s22 : ℕ}
    (hp : prime.Prime) (hr : r.Prime) (hs : s.Prime) (hq : quotient.Prime)
    (hk : 0 < power) (hu : 0 < u) (hv : 0 < v) (hpr : prime < r) (hrs : r < s) (h3r : 3 ≤ r)
    (hsp1 : sigma 1 ((prime ^ 1) ^ 2) = sp1) (hsp2 : sigma 1 ((prime ^ 2) ^ 2) = sp2)
    (hrs1 : sigma 1 ((r ^ 1) ^ 2) = r_s1) (hrs2 : sigma 1 ((r ^ 2) ^ 2) = r_s2)
    (hbal : (quotient + 1) * (prime ^ power) ^ 2 * (r ^ u * s ^ v) ^ 2 =
      quotient * sigma 1 ((prime ^ power) ^ 2) * sigma 1 ((r ^ u * s ^ v) ^ 2) + 1)
    (hsp1_pos : 0 < sp1) (hr_pos1 : 0 < r ^ 2) (hr_pos2 : 0 < r ^ 4)
    (hb11 : 0 < quotient * sp1 * ((r ^ 1) ^ 2 * (r + 2) ^ 2) * r_s1)
    (hl11 : s11 + 1 ≤ s → (quotient * sp1 * ((r ^ 1) ^ 2 * (r + 2) ^ 2) * r_s1) * s ≤
      (((quotient + 1) * (prime ^ 1) ^ 2 * ((r ^ 1) ^ 2 * (r + 2) ^ 2) - 1) * r ^ 2) * (s - 1))
    (hq11 : ((quotient + 1) * (prime ^ 1) ^ 2 * r ^ 2) * s11 ^ 2 ≤
      (quotient * sp1 * r_s1) * (s11 ^ 2 + s11 + 1))
    (hb12 : 0 < prime * quotient * r_s1)
    (hl12 : s12 + 1 ≤ s → (prime * quotient * r_s1) * s ≤
      ((quotient + 1) * (prime - 1) * r ^ 2) * (s - 1))
    (hq12 : ((quotient + 1) * (prime ^ 2) ^ 2 * r ^ 2) * s12 ^ 2 ≤
      (quotient * sp2 * r_s1) * (s12 ^ 2 + s12 + 1))
    (hb21 : 0 < quotient * sp1 * ((r ^ 2) ^ 2 * (r + 2) ^ 2) * r)
    (hl21 : s21 + 1 ≤ s → (quotient * sp1 * ((r ^ 2) ^ 2 * (r + 2) ^ 2) * r) * s ≤
      (((quotient + 1) * (prime ^ 1) ^ 2 * ((r ^ 2) ^ 2 * (r + 2) ^ 2) - 1) * (r - 1)) * (s - 1))
    (hq21 : ((quotient + 1) * (prime ^ 1) ^ 2 * r ^ 4) * s21 ^ 2 ≤
      (quotient * sp1 * r_s2) * (s21 ^ 2 + s21 + 1))
    (hb22 : 0 < prime * quotient * r)
    (hl22 : s22 + 1 ≤ s → (prime * quotient * r) * s ≤
      ((quotient + 1) * (prime - 1) * (r - 1)) * (s - 1))
    (hq22 : ((quotient + 1) * (prime ^ 2) ^ 2 * r ^ 4) * s22 ^ 2 ≤
      (quotient * sp2 * r_s2) * (s22 ^ 2 + s22 + 1)) : False := by
  have ht_pos : 0 < (s ^ v) ^ 2 := Nat.pow_pos (Nat.pow_pos hs.pos)
  have hst_lt := sigma_sq_lt (p := s) (m := v) hs
  have hst_ge : (s ^ 2 + s + 1) * (s ^ v) ^ 2 ≤ s ^ 2 * sigma 1 ((s ^ v) ^ 2) := by
    have h := sigma_sq_ge (p := s) (m0 := 1) (m := v) hs (by omega)
    rw [sigma_sq_one hs] at h; simpa using h
  rcases (show u = 1 ∨ 2 ≤ u by omega) with rfl | hu2
  · have hr_lo : r_s1 * (r ^ 1) ^ 2 ≤ r ^ 2 * sigma 1 ((r ^ 1) ^ 2) := by rw [hrs1]; ring_nf; rfl
    have hr_hi : r ^ 2 * sigma 1 ((r ^ 1) ^ 2) ≤ r_s1 * (r ^ 1) ^ 2 := by rw [hrs1]; ring_nf; rfl
    rcases (show power = 1 ∨ 2 ≤ power by omega) with rfl | hk2
    · obtain ⟨hup, hlo⟩ := biprime_st_exact hr hs h3r hrs (u0 := 1) (le_refl 1) hv hr_lo hr_hi hr_pos1 hq.pos hsp1_pos hsp1 hbal
      exact close_s_box hs ht_pos hst_lt hst_ge hup hlo hb11 hl11 hq11
    · obtain ⟨hup, hlo⟩ := biprime_st_tail hp hr hs hq hu hv hpr hrs hk2 hr_lo hr_hi hr_pos1 hsp2 hbal
      exact close_s_box hs ht_pos hst_lt hst_ge hup hlo hb12 hl12 hq12
  · have hr_lo : r_s2 * (r ^ u) ^ 2 ≤ r ^ 4 * sigma 1 ((r ^ u) ^ 2) := by
      have h := sigma_sq_ge (p := r) (m0 := 2) (m := u) hr hu2
      rw [hrs2] at h; simpa [ ← pow_mul ] using h
    have hr_hi : (r - 1) * sigma 1 ((r ^ u) ^ 2) ≤ r * (r ^ u) ^ 2 := (sigma_sq_lt hr).le
    rcases (show power = 1 ∨ 2 ≤ power by omega) with rfl | hk2
    · obtain ⟨hup, hlo⟩ := biprime_st_exact hr hs h3r hrs hu2 hv hr_lo hr_hi hr_pos2 hq.pos hsp1_pos hsp1 hbal
      exact close_s_box hs ht_pos hst_lt hst_ge hup hlo hb21 hl21 hq21
    · obtain ⟨hup, hlo⟩ := biprime_st_tail hp hr hs hq hu hv hpr hrs hk2 hr_lo hr_hi hr_pos2 hsp2 hbal
      exact close_s_box hs ht_pos hst_lt hst_ge hup hlo hb22 hl22 hq22

lemma exclude_qpr_k3 {prime power r u s v quotient sp1 sp2 sp3 r_s1 r_s2 s11 s12 s21 s22 s23 : ℕ}
    (hp : prime.Prime) (hr : r.Prime) (hs : s.Prime) (hq : quotient.Prime)
    (hk : 0 < power) (hu : 0 < u) (hv : 0 < v) (hpr : prime < r) (hrs : r < s) (h3r : 3 ≤ r)
    (hsp1 : sigma 1 ((prime ^ 1) ^ 2) = sp1) (hsp2 : sigma 1 ((prime ^ 2) ^ 2) = sp2)
    (hsp3 : sigma 1 ((prime ^ 3) ^ 2) = sp3)
    (hrs1 : sigma 1 ((r ^ 1) ^ 2) = r_s1) (hrs2 : sigma 1 ((r ^ 2) ^ 2) = r_s2)
    (hbal : (quotient + 1) * (prime ^ power) ^ 2 * (r ^ u * s ^ v) ^ 2 =
      quotient * sigma 1 ((prime ^ power) ^ 2) * sigma 1 ((r ^ u * s ^ v) ^ 2) + 1)
    (hsp1_pos : 0 < sp1) (hsp2_pos : 0 < sp2) (hr_pos1 : 0 < r ^ 2) (hr_pos2 : 0 < r ^ 4)
    (hb11 : 0 < quotient * sp1 * ((r ^ 1) ^ 2 * (r + 2) ^ 2) * r_s1)
    (hl11 : s11 + 1 ≤ s → (quotient * sp1 * ((r ^ 1) ^ 2 * (r + 2) ^ 2) * r_s1) * s ≤
      (((quotient + 1) * (prime ^ 1) ^ 2 * ((r ^ 1) ^ 2 * (r + 2) ^ 2) - 1) * r ^ 2) * (s - 1))
    (hq11 : ((quotient + 1) * (prime ^ 1) ^ 2 * r ^ 2) * s11 ^ 2 ≤
      (quotient * sp1 * r_s1) * (s11 ^ 2 + s11 + 1))
    (hb12 : 0 < quotient * sp2 * ((r ^ 1) ^ 2 * (r + 2) ^ 2) * r_s1)
    (hl12 : s12 + 1 ≤ s → (quotient * sp2 * ((r ^ 1) ^ 2 * (r + 2) ^ 2) * r_s1) * s ≤
      (((quotient + 1) * (prime ^ 2) ^ 2 * ((r ^ 1) ^ 2 * (r + 2) ^ 2) - 1) * r ^ 2) * (s - 1))
    (hq12 : ((quotient + 1) * (prime ^ 2) ^ 2 * r ^ 2) * s12 ^ 2 ≤
      (quotient * sp2 * r_s1) * (s12 ^ 2 + s12 + 1))
    (h13_close : (quotient * sp3 * r_s1) * sigma 1 ((s ^ v) ^ 2) <
        ((quotient + 1) * (prime ^ 3) ^ 2 * r ^ 2) * (s ^ v) ^ 2 →
      ((quotient + 1) * (prime - 1) * r ^ 2) * (s ^ v) ^ 2 ≤
        (prime * quotient * r_s1) * sigma 1 ((s ^ v) ^ 2) → False)
    (hb21 : 0 < quotient * sp1 * ((r ^ 2) ^ 2 * (r + 2) ^ 2) * r)
    (hl21 : s21 + 1 ≤ s → (quotient * sp1 * ((r ^ 2) ^ 2 * (r + 2) ^ 2) * r) * s ≤
      (((quotient + 1) * (prime ^ 1) ^ 2 * ((r ^ 2) ^ 2 * (r + 2) ^ 2) - 1) * (r - 1)) * (s - 1))
    (hq21 : ((quotient + 1) * (prime ^ 1) ^ 2 * r ^ 4) * s21 ^ 2 ≤
      (quotient * sp1 * r_s2) * (s21 ^ 2 + s21 + 1))
    (hb22 : 0 < quotient * sp2 * ((r ^ 2) ^ 2 * (r + 2) ^ 2) * r)
    (hl22 : s22 + 1 ≤ s → (quotient * sp2 * ((r ^ 2) ^ 2 * (r + 2) ^ 2) * r) * s ≤
      (((quotient + 1) * (prime ^ 2) ^ 2 * ((r ^ 2) ^ 2 * (r + 2) ^ 2) - 1) * (r - 1)) * (s - 1))
    (hq22 : ((quotient + 1) * (prime ^ 2) ^ 2 * r ^ 4) * s22 ^ 2 ≤
      (quotient * sp2 * r_s2) * (s22 ^ 2 + s22 + 1))
    (hb23 : 0 < prime * quotient * r)
    (hl23 : s23 + 1 ≤ s → (prime * quotient * r) * s ≤
      ((quotient + 1) * (prime - 1) * (r - 1)) * (s - 1))
    (hq23 : ((quotient + 1) * (prime ^ 3) ^ 2 * r ^ 4) * s23 ^ 2 ≤
      (quotient * sp3 * r_s2) * (s23 ^ 2 + s23 + 1)) : False := by
  have ht_pos : 0 < (s ^ v) ^ 2 := Nat.pow_pos (Nat.pow_pos hs.pos)
  have hst_lt := sigma_sq_lt (p := s) (m := v) hs
  have hst_ge : (s ^ 2 + s + 1) * (s ^ v) ^ 2 ≤ s ^ 2 * sigma 1 ((s ^ v) ^ 2) := by
    have h := sigma_sq_ge (p := s) (m0 := 1) (m := v) hs (by omega)
    rw [sigma_sq_one hs] at h; simpa using h
  rcases (show u = 1 ∨ 2 ≤ u by omega) with rfl | hu2
  · have hr_lo : r_s1 * (r ^ 1) ^ 2 ≤ r ^ 2 * sigma 1 ((r ^ 1) ^ 2) := by rw [hrs1]; ring_nf; rfl
    have hr_hi : r ^ 2 * sigma 1 ((r ^ 1) ^ 2) ≤ r_s1 * (r ^ 1) ^ 2 := by rw [hrs1]; ring_nf; rfl
    rcases (show power = 1 ∨ power = 2 ∨ 3 ≤ power by omega) with rfl | rfl | hk3
    · obtain ⟨hup, hlo⟩ := biprime_st_exact hr hs h3r hrs (u0 := 1) (le_refl 1) hv hr_lo hr_hi hr_pos1 hq.pos hsp1_pos hsp1 hbal
      exact close_s_box hs ht_pos hst_lt hst_ge hup hlo hb11 hl11 hq11
    · obtain ⟨hup, hlo⟩ := biprime_st_exact hr hs h3r hrs (u0 := 1) (le_refl 1) hv hr_lo hr_hi hr_pos1 hq.pos hsp2_pos hsp2 hbal
      exact close_s_box hs ht_pos hst_lt hst_ge hup hlo hb12 hl12 hq12
    · obtain ⟨hup, hlo⟩ := biprime_st_tail hp hr hs hq hu hv hpr hrs hk3 hr_lo hr_hi hr_pos1 hsp3 hbal
      exact h13_close hup hlo
  · have hr_lo : r_s2 * (r ^ u) ^ 2 ≤ r ^ 4 * sigma 1 ((r ^ u) ^ 2) := by
      have h := sigma_sq_ge (p := r) (m0 := 2) (m := u) hr hu2
      rw [hrs2] at h; simpa [ ← pow_mul ] using h
    have hr_hi : (r - 1) * sigma 1 ((r ^ u) ^ 2) ≤ r * (r ^ u) ^ 2 := (sigma_sq_lt hr).le
    rcases (show power = 1 ∨ power = 2 ∨ 3 ≤ power by omega) with rfl | rfl | hk3
    · obtain ⟨hup, hlo⟩ := biprime_st_exact hr hs h3r hrs hu2 hv hr_lo hr_hi hr_pos2 hq.pos hsp1_pos hsp1 hbal
      exact close_s_box hs ht_pos hst_lt hst_ge hup hlo hb21 hl21 hq21
    · obtain ⟨hup, hlo⟩ := biprime_st_exact hr hs h3r hrs hu2 hv hr_lo hr_hi hr_pos2 hq.pos hsp2_pos hsp2 hbal
      exact close_s_box hs ht_pos hst_lt hst_ge hup hlo hb22 hl22 hq22
    · obtain ⟨hup, hlo⟩ := biprime_st_tail hp hr hs hq hu hv hpr hrs hk3 hr_lo hr_hi hr_pos2 hsp3 hbal
      exact close_s_box hs ht_pos hst_lt hst_ge hup hlo hb23 hl23 hq23

lemma prime_ge_11_of_gt_7 {n : ℕ} (hn : n.Prime) (hgt : 7 < n) : 11 ≤ n := by
  by_contra! hlt
  interval_cases n <;> norm_num at hn

lemma prime_ge_13_of_gt_11 {n : ℕ} (hn : n.Prime) (hgt : 11 < n) : 13 ≤ n := by
  by_contra! hlt
  have hn12 : n = 12 := by omega
  rw [hn12] at hn; norm_num at hn

lemma prime_ge_17_of_gt_13 {n : ℕ} (hn : n.Prime) (hgt : 13 < n) : 17 ≤ n := by
  by_contra! hlt
  interval_cases n <;> norm_num at hn

lemma prime_ge_19_of_gt_17 {n : ℕ} (hn : n.Prime) (hgt : 17 < n) : 19 ≤ n := by
  by_contra! hlt
  have hn18 : n = 18 := by omega
  rw [hn18] at hn; norm_num at hn

lemma prime_ge_37_of_gt_31 {n : ℕ} (hn : n.Prime) (hgt : 31 < n) : 37 ≤ n := by
  by_contra! hlt
  interval_cases n <;> norm_num at hn

lemma biprime_core_not_two {prime power r u s v : ℕ}
    (hp : prime.Prime) (h5 : 5 ≤ prime) (hk : 0 < power)
    (hr : r.Prime) (hs : s.Prime) (hu : 0 < u) (hv : 0 < v) (hpr : prime < r) (hrs : r < s)
    (hbal : (2 + 1) * (prime ^ power) ^ 2 * (r ^ u * s ^ v) ^ 2 =
      2 * sigma 1 ((prime ^ power) ^ 2) * sigma 1 ((r ^ u * s ^ v) ^ 2) + 1) : False := by
  have hglob := biprime_global_lt hp hr hs Nat.prime_two hu hv hpr hrs hbal
  by_cases hp7 : 7 ≤ prime
  · have hr11 : 11 ≤ r := prime_ge_11_of_gt_7 hr (by omega)
    have hs13 : 13 ≤ s := prime_ge_13_of_gt_11 hs (by omega)
    exact refute_global_three (a0 := 7) (b0 := 11) (c0 := 13)
      (by omega) (by omega) (by omega) hp7 hr11 hs13 hglob (by norm_num)
  · have hp_eq : prime = 5 := by
      have hp6 : prime ≠ 6 := fun h => by rw [h] at hp; norm_num at hp
      omega
    subst hp_eq
    by_cases hr11 : 11 ≤ r
    · have hs13 : 13 ≤ s := prime_ge_13_of_gt_11 hs (by omega)
      exact refute_global_two (b0 := 11) (c0 := 13) (by omega) (by omega) hr11 hs13 hglob (by norm_num)
    · have hr_eq : r = 7 := by
        rcases (show r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 by omega) with rfl | rfl | rfl | rfl | rfl
        · norm_num at hr
        · rfl
        · norm_num at hr
        · norm_num at hr
        · norm_num at hr
      subst hr_eq
      exact exclude_qpr_k2 (sp1 := 31) (sp2 := 781) (r_s1 := 57) (r_s2 := 2801)
        (s11 := 26) (s12 := 32) (s21 := 28) (s22 := 35)
        hp hr hs Nat.prime_two hk hu hv hpr hrs (by omega)
        (by rw [sigma_sq_one hp]; norm_num) (by rw [sigma_sq_two hp]; norm_num)
        (by rw [sigma_sq_one hr]; norm_num) (by rw [sigma_sq_two hr]; norm_num)
        hbal (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num; omega) (by norm_num)
        (by norm_num) (by norm_num; omega) (by norm_num)
        (by norm_num) (by norm_num; omega) (by norm_num)
        (by norm_num) (by norm_num; omega) (by norm_num)

lemma biprime_core_not_three {prime power r u s v : ℕ}
    (hp : prime.Prime) (h5 : 5 ≤ prime) (hk : 0 < power)
    (hr : r.Prime) (hs : s.Prime) (hu : 0 < u) (hv : 0 < v) (hpr : prime < r) (hrs : r < s)
    (hbal : (3 + 1) * (prime ^ power) ^ 2 * (r ^ u * s ^ v) ^ 2 =
      3 * sigma 1 ((prime ^ power) ^ 2) * sigma 1 ((r ^ u * s ^ v) ^ 2) + 1) : False := by
  have hglob := biprime_global_lt hp hr hs Nat.prime_three hu hv hpr hrs hbal
  by_cases hp11 : 11 ≤ prime
  · have hr13 : 13 ≤ r := prime_ge_13_of_gt_11 hr (by omega)
    have hs17 : 17 ≤ s := prime_ge_17_of_gt_13 hs (by omega)
    exact refute_global_three (a0 := 11) (b0 := 13) (c0 := 17)
      (by omega) (by omega) (by omega) hp11 hr13 hs17 hglob (by norm_num)
  · have hp_cases : prime = 5 ∨ prime = 7 := by
      by_contra! hne
      interval_cases prime <;> (try norm_num at hp) <;> omega
    rcases hp_cases with rfl | rfl
    · by_cases hr31 : 31 ≤ r
      · have hs37 : 37 ≤ s := prime_ge_37_of_gt_31 hs (by omega)
        exact refute_global_two (b0 := 31) (c0 := 37) (by omega) (by omega) hr31 hs37 hglob (by norm_num)
      · by_cases hr13 : r ≤ 13
        · have hcop := biprime_coprime (u := u) (v := v) hr hs hrs
          have hup := core_upper_bound_pow (k0 := 1) hp hk hbal
          rw [sigma_sq_one hp, sigma_mul_coprime_sq hcop, mul_pow] at hup
          have hr_ge : (r ^ 2 + r + 1) * (r ^ u) ^ 2 ≤ r ^ 2 * sigma 1 ((r ^ u) ^ 2) := by
            have h := sigma_sq_ge (p := r) (m0 := 1) (m := u) hr hu
            rw [sigma_sq_one hr] at h; simpa using h
          have hs_gt : (s ^ v) ^ 2 < sigma 1 ((s ^ v) ^ 2) := by
            have h := sigma_sq_ge (p := s) (m0 := 1) (m := v) hs hv
            rw [sigma_sq_one hs] at h
            have hs_pos : 0 < s := hs.pos
            have ht_pos : 0 < (s ^ v) ^ 2 := Nat.pow_pos (Nat.pow_pos hs.pos)
            have : s ^ 2 * (s ^ v) ^ 2 < s ^ 2 * sigma 1 ((s ^ v) ^ 2) := by nlinarith
            exact Nat.lt_of_mul_lt_mul_left this
          have hsr_pos : 0 < sigma 1 ((r ^ u) ^ 2) := by
            rw [OMA.R_mo_235576_R2.parts]; have : 0 < (r ^ u) ^ 2 := Nat.pow_pos (Nat.pow_pos hr.pos); omega
          have hup_r : 93 * sigma 1 ((r ^ u) ^ 2) < 100 * (r ^ u) ^ 2 := by
            have : 93 * sigma 1 ((r ^ u) ^ 2) * (s ^ v) ^ 2 < 100 * (r ^ u) ^ 2 * (s ^ v) ^ 2 := by
              have h1 := Nat.mul_lt_mul_of_pos_left hs_gt (show 0 < 93 * sigma 1 ((r ^ u) ^ 2) by positivity)
              nlinarith only [h1, hup]
            exact Nat.lt_of_mul_lt_mul_right this
          have hr_pos : 0 < (r ^ u) ^ 2 := Nat.pow_pos (Nat.pow_pos hr.pos)
          have hr2_pos : 0 < r ^ 2 := Nat.pow_pos hr.pos
          have hquad : 93 * (r ^ 2 + r + 1) < 100 * r ^ 2 := by
            have h1 := Nat.mul_le_mul_left 93 hr_ge
            have h2 := Nat.mul_lt_mul_of_pos_left hup_r hr2_pos
            exact Nat.lt_of_mul_lt_mul_right (a := (r ^ u) ^ 2) (by nlinarith only [h1, h2])
          nlinarith only [hquad, hr13]
        · have hr_cases : r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by
            by_contra! hne
            interval_cases r <;> (try norm_num at hr) <;> omega
          rcases hr_cases with rfl | rfl | rfl | rfl
          · refine exclude_qpr_k3 (sp1 := 31) (sp2 := 781) (sp3 := 19531) (r_s1 := 307) (r_s2 := 88741)
              (s11 := 82) (s12 := 225) (s21 := 84) (s22 := 236) (s23 := 255)
              hp hr hs Nat.prime_three hk hu hv hpr hrs (by omega)
              (by rw [sigma_sq_one hp]; norm_num) (by rw [sigma_sq_two hp]; norm_num)
              (by rw [sigma_sq_three hp]; norm_num)
              (by rw [sigma_sq_one hr]; norm_num) (by rw [sigma_sq_two hr]; norm_num)
              hbal (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
              ?_
              (by norm_num) (by norm_num; omega) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
            intro hup hlo
            have ht_pos : 0 < (s ^ v) ^ 2 := Nat.pow_pos (Nat.pow_pos hs.pos)
            have hst_lt := sigma_sq_lt (p := s) (m := v) hs
            have hst_ge : (s ^ 2 + s + 1) * (s ^ v) ^ 2 ≤ s ^ 2 * sigma 1 ((s ^ v) ^ 2) := by
              have h := sigma_sq_ge (p := s) (m0 := 1) (m := v) hs hv
              rw [sigma_sq_one hs] at h; simpa using h
            have hs_eq := pin_s_box (s_hi := 243) hs ht_pos hst_lt hst_ge hup hlo
              (by norm_num) (by norm_num; omega) (by norm_num)
            rw [hs_eq] at hs; norm_num at hs
          · exact exclude_qpr_k3 (sp1 := 31) (sp2 := 781) (sp3 := 19531) (r_s1 := 381) (r_s2 := 137561)
              (s11 := 54) (s12 := 91) (s21 := 54) (s22 := 93) (s23 := 95)
              hp hr hs Nat.prime_three hk hu hv hpr hrs (by omega)
              (by rw [sigma_sq_one hp]; norm_num) (by rw [sigma_sq_two hp]; norm_num)
              (by rw [sigma_sq_three hp]; norm_num)
              (by rw [sigma_sq_one hr]; norm_num) (by rw [sigma_sq_two hr]; norm_num)
              hbal (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
              (fun hup hlo => close_s_box (s_hi := 94) hs (Nat.pow_pos (Nat.pow_pos hs.pos))
                (sigma_sq_lt hs)
                (by have h := sigma_sq_ge (p := s) (m0 := 1) (m := v) hs hv; rw [sigma_sq_one hs] at h; simpa using h)
                hup hlo (by norm_num) (by norm_num; omega) (by norm_num))
              (by norm_num) (by norm_num; omega) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
          · exact exclude_qpr_k3 (sp1 := 31) (sp2 := 781) (sp3 := 19531) (r_s1 := 553) (r_s2 := 292561)
              (s11 := 35) (s12 := 49) (s21 := 36) (s22 := 49) (s23 := 50)
              hp hr hs Nat.prime_three hk hu hv hpr hrs (by omega)
              (by rw [sigma_sq_one hp]; norm_num) (by rw [sigma_sq_two hp]; norm_num)
              (by rw [sigma_sq_three hp]; norm_num)
              (by rw [sigma_sq_one hr]; norm_num) (by rw [sigma_sq_two hr]; norm_num)
              hbal (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
              (fun hup hlo => close_s_box (s_hi := 50) hs (Nat.pow_pos (Nat.pow_pos hs.pos))
                (sigma_sq_lt hs)
                (by have h := sigma_sq_ge (p := s) (m0 := 1) (m := v) hs hv; rw [sigma_sq_one hs] at h; simpa using h)
                hup hlo (by norm_num) (by norm_num; omega) (by norm_num))
              (by norm_num) (by norm_num; omega) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
          · exact exclude_qpr_k2 (sp1 := 31) (sp2 := 781) (r_s1 := 871) (r_s2 := 732541)
              (s11 := 27) (s12 := 34) (s21 := 27) (s22 := 34)
              hp hr hs Nat.prime_three hk hu hv hpr hrs (by omega)
              (by rw [sigma_sq_one hp]; norm_num) (by rw [sigma_sq_two hp]; norm_num)
              (by rw [sigma_sq_one hr]; norm_num) (by rw [sigma_sq_two hr]; norm_num)
              hbal (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
              (by norm_num) (by norm_num; omega) (by norm_num)
    · by_cases hr17 : 17 ≤ r
      · have hs19 : 19 ≤ s := prime_ge_19_of_gt_17 hs (by omega)
        exact refute_global_two (b0 := 17) (c0 := 19) (by omega) (by omega) hr17 hs19 hglob (by norm_num)
      · have hr_cases : r = 11 ∨ r = 13 := by
          by_contra! hne
          interval_cases r <;> (try norm_num at hr) <;> omega
        rcases hr_cases with rfl | rfl
        · exact exclude_qpr_k2 (sp1 := 57) (sp2 := 2801) (r_s1 := 133) (r_s2 := 16105)
            (s11 := 24) (s12 := 26) (s21 := 24) (s22 := 26)
            hp hr hs Nat.prime_three hk hu hv hpr hrs (by omega)
            (by rw [sigma_sq_one hp]; norm_num) (by rw [sigma_sq_two hp]; norm_num)
            (by rw [sigma_sq_one hr]; norm_num) (by rw [sigma_sq_two hr]; norm_num)
            hbal (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num; omega) (by norm_num)
            (by norm_num) (by norm_num; omega) (by norm_num)
            (by norm_num) (by norm_num; omega) (by norm_num)
            (by norm_num) (by norm_num; omega) (by norm_num)
        · have ht_pos : 0 < (s ^ v) ^ 2 := Nat.pow_pos (Nat.pow_pos hs.pos)
          have hst_lt := sigma_sq_lt (p := s) (m := v) hs
          have hst_ge : (s ^ 2 + s + 1) * (s ^ v) ^ 2 ≤ s ^ 2 * sigma 1 ((s ^ v) ^ 2) := by
            have h := sigma_sq_ge (p := s) (m0 := 1) (m := v) hs hv
            rw [sigma_sq_one hs] at h; simpa using h
          have hsp1 : sigma 1 ((7 ^ 1) ^ 2) = 57 := by rw [sigma_sq_one hp]; norm_num
          have hsp2 : sigma 1 ((7 ^ 2) ^ 2) = 2801 := by rw [sigma_sq_two hp]; norm_num
          have hrs1 : sigma 1 ((13 ^ 1) ^ 2) = 183 := by rw [sigma_sq_one hr]; norm_num
          have hrs2 : sigma 1 ((13 ^ 2) ^ 2) = 30941 := by rw [sigma_sq_two hr]; norm_num
          rcases (show u = 1 ∨ 2 ≤ u by omega) with rfl | hu2
          · have hr_lo : 183 * (13 ^ 1) ^ 2 ≤ 13 ^ 2 * sigma 1 ((13 ^ 1) ^ 2) := by rw [hrs1]; norm_num
            have hr_hi : 13 ^ 2 * sigma 1 ((13 ^ 1) ^ 2) ≤ 183 * (13 ^ 1) ^ 2 := by rw [hrs1]; norm_num
            rcases (show power = 1 ∨ 2 ≤ power by omega) with rfl | hk2
            · obtain ⟨hup, hlo⟩ := biprime_st_exact hr hs (by omega) hrs (u0 := 1) (le_refl 1) hv
                hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) hsp1 hbal
              exact close_s_box (s_hi := 18) hs ht_pos hst_lt hst_ge hup hlo
                (by norm_num) (by norm_num; omega) (by norm_num)
            · obtain ⟨hup, hlo⟩ := biprime_st_tail hp hr hs Nat.prime_three hu hv hpr hrs hk2
                hr_lo hr_hi (by norm_num) hsp2 hbal
              have hs_eq := pin_s_box (s_hi := 19) hs ht_pos hst_lt hst_ge hup hlo
                (by norm_num) (by norm_num; omega) (by norm_num)
              subst hs_eq
              rcases (show v = 1 ∨ 2 ≤ v by omega) with rfl | hv2
              · rw [sigma_sq_one hs] at hlo
                norm_num at hlo
              · have hs2_ge := sigma_sq_ge (p := 19) (m0 := 2) (m := v) hs hv2
                rw [sigma_sq_two hs] at hs2_ge
                nlinarith only [hup, hs2_ge, ht_pos]
          · have hr_lo : 30941 * (13 ^ u) ^ 2 ≤ 13 ^ 4 * sigma 1 ((13 ^ u) ^ 2) := by
              have h := sigma_sq_ge (p := 13) (m0 := 2) (m := u) hr hu2
              rw [hrs2] at h; simpa using h
            have hr_hi : (13 - 1) * sigma 1 ((13 ^ u) ^ 2) ≤ 13 * (13 ^ u) ^ 2 := (sigma_sq_lt hr).le
            rcases (show power = 1 ∨ 2 ≤ power by omega) with rfl | hk2
            · obtain ⟨hup, hlo⟩ := biprime_st_exact hr hs (by omega) hrs hu2 hv
                hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) hsp1 hbal
              exact close_s_box (s_hi := 18) hs ht_pos hst_lt hst_ge hup hlo
                (by norm_num) (by norm_num; omega) (by norm_num)
            · obtain ⟨hup, hlo⟩ := biprime_st_tail hp hr hs Nat.prime_three hu hv hpr hrs hk2
                hr_lo hr_hi (by norm_num) hsp2 hbal
              exact close_s_box (s_hi := 19) hs ht_pos hst_lt hst_ge hup hlo
                (by norm_num) (by norm_num; omega) (by norm_num)

def H1 : Prop := ∀ prime power second exponent third degree quotient : ℕ,
  prime.Prime → second.Prime → third.Prime → quotient.Prime →
  3 < quotient → quotient + 1 < prime → prime < second → second < third →
  0 < power → 0 < exponent → 0 < degree →
  (quotient + 1) * (prime - 1) * (second - 1) * (third - 1) < prime * quotient * second * third →
  let coreSq : ℤ := ((second : ℤ) ^ exponent) ^ 2 * ((third : ℤ) ^ degree) ^ 2
  let coreSigma : ℤ := (sigma 1 ((second ^ exponent) ^ 2) : ℤ) * (sigma 1 ((third ^ degree) ^ 2) : ℤ)
  let den : ℤ := (prime : ℤ) * quotient * coreSigma - ((quotient : ℤ) + 1) * ((prime : ℤ) - 1) * coreSq
  ¬ (prime : ℤ) ∣ den →
  ((prime : ℤ) ^ power) ^ 2 * den ≠ (quotient : ℤ) * coreSigma - ((prime : ℤ) - 1)

def H2 : Prop := ∀ prime power second exponent rem : ℕ,
  prime.Prime → second.Prime → 5 ≤ prime → prime < second →
  0 < power → 0 < exponent → 1 < rem → Odd rem → ¬ IsPrimePow rem → second < rem.minFac →
  let coreSq : ℤ := ((second : ℤ) ^ exponent) ^ 2 * (rem : ℤ) ^ 2
  let coreSigma : ℤ := (sigma 1 ((second ^ exponent) ^ 2) : ℤ) * (sigma 1 (rem ^ 2) : ℤ)
  let den : ℤ := 2 * (prime : ℤ) * coreSigma - 3 * ((prime : ℤ) - 1) * coreSq
  0 < den → ¬ (prime : ℤ) ∣ den →
  ((prime : ℤ) ^ power) ^ 2 * den ≠ 2 * coreSigma - ((prime : ℤ) - 1)

def H3 : Prop := ∀ prime power second exponent rem quotient : ℕ,
  prime.Prime → second.Prime → quotient.Prime →
  3 ≤ quotient → quotient + 1 < prime → prime < second →
  0 < power → 0 < exponent → 1 < rem → Odd rem → ¬ IsPrimePow rem → second < rem.minFac →
  let coreSq : ℤ := ((second : ℤ) ^ exponent) ^ 2 * (rem : ℤ) ^ 2
  let coreSigma : ℤ := (sigma 1 ((second ^ exponent) ^ 2) : ℤ) * (sigma 1 (rem ^ 2) : ℤ)
  let den : ℤ := (prime : ℤ) * quotient * coreSigma - ((quotient : ℤ) + 1) * ((prime : ℤ) - 1) * coreSq
  0 < den → ¬ (prime : ℤ) ∣ den →
  ((prime : ℤ) ^ power) ^ 2 * den ≠ (quotient : ℤ) * coreSigma - ((prime : ℤ) - 1)

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R2.H3 := by
  intro h_biprime h_multi_two h_multi_odd prime power core quotient hp h5 hk hc1 hcodd hcnp hmin hq hqlt _hdvd hpeel
  have hbal := balance_of_peeled hp hqlt hpeel
  have hiso := isolate_leading_square hp hbal
  have hqsucc := quotient_succ_lt_prime hp h5 hq hqlt
  have hcop_den := not_prime_dvd_den hp h5 hmin hq hqlt
  have hlo := core_lower_bound hp hq hc1 hmin hbal
  let second := core.minFac
  have hsec : second.Prime := Nat.minFac_prime (by omega)
  have hpsec : prime < second := hmin
  obtain ⟨exponent, rem, hfree, hdecomp⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (show core ≠ 0 by omega) second hsec.ne_one
  have hexp : 0 < exponent := by
    by_contra! h0
    have hsame : core = rem := by simpa [show exponent = 0 by omega] using hdecomp
    exact hfree (hsame ▸ Nat.minFac_dvd core)
  have hrem_ne1 : rem ≠ 1 := by
    intro h1
    apply hcnp
    exact (isPrimePow_nat_iff core).mpr ⟨second, exponent, hsec, hexp, by simpa [h1] using hdecomp.symm⟩
  have hrem1 : 1 < rem := by
    by_contra! hsmall
    have h0 : rem = 0 := by omega
    simp [h0] at hdecomp; omega
  have hremodd : Odd rem := (Nat.odd_mul.mp (hdecomp ▸ hcodd)).2
  have hrem_prime : rem.minFac.Prime := Nat.minFac_prime hrem_ne1
  have hrem_dvd : rem ∣ core := hdecomp ▸ dvd_mul_left rem (second ^ exponent)
  have hsec_rem : second < rem.minFac := by
    have hle : second ≤ rem.minFac :=
      Nat.minFac_le_of_dvd hrem_prime.two_le ((Nat.minFac_dvd rem).trans hrem_dvd)
    exact lt_of_le_of_ne hle (fun heq => hfree (heq ▸ Nat.minFac_dvd rem))
  have hcop_sr : Nat.Coprime (second ^ exponent) rem :=
    (hsec.coprime_iff_not_dvd.mpr hfree).pow_left exponent
  have hcore_sq : (core : ℤ) ^ 2 = ((second : ℤ) ^ exponent) ^ 2 * (rem : ℤ) ^ 2 := by
    rw [hdecomp]; push_cast; ring
  have hcore_sig : (sigma 1 (core ^ 2) : ℤ) =
      (sigma 1 ((second ^ exponent) ^ 2) : ℤ) * (sigma 1 (rem ^ 2) : ℤ) := by
    rw [hdecomp, sigma_mul_coprime_sq hcop_sr]; push_cast; rfl
  by_cases hpow_rem : IsPrimePow rem
  · obtain ⟨third, degree, hthird, hdeg, hrem_eq⟩ := (isPrimePow_nat_iff rem).mp hpow_rem
    have hthird_dvd : third ∣ rem := hrem_eq ▸ dvd_pow_self third hdeg.ne'
    have hsecthird : second < third :=
      hsec_rem.trans_le (Nat.minFac_le_of_dvd hthird.two_le hthird_dvd)
    have hcore_bi : core = second ^ exponent * third ^ degree := by rw [hdecomp, ← hrem_eq]
    have hbal_bi : (quotient + 1) * (prime ^ power) ^ 2 * (second ^ exponent * third ^ degree) ^ 2 =
        quotient * sigma 1 ((prime ^ power) ^ 2) * sigma 1 ((second ^ exponent * third ^ degree) ^ 2) + 1 := by
      simpa [hcore_bi] using hbal
    have hq_ne2 : quotient ≠ 2 := by
      rintro rfl
      exact biprime_core_not_two hp h5 hk hsec hthird hexp hdeg hpsec hsecthird hbal_bi
    have hq_ne3 : quotient ≠ 3 := by
      rintro rfl
      exact biprime_core_not_three hp h5 hk hsec hthird hexp hdeg hpsec hsecthird hbal_bi
    have hq_gt3 : 3 < quotient := by have := hq.two_le; omega
    have hglob := biprime_global_lt hp hsec hthird hq hexp hdeg hpsec hsecthird hbal_bi
    rw [← hrem_eq] at hcore_sq hcore_sig
    push_cast at hcore_sq
    rw [hcore_sq, hcore_sig] at hcop_den hiso
    exact h_biprime prime power second exponent third degree quotient
      hp hsec hthird hq hq_gt3 hqsucc hpsec hsecthird hk hexp hdeg hglob hcop_den hiso
  · have hden_pos : 0 < (prime : ℤ) * quotient *
        ((sigma 1 ((second ^ exponent) ^ 2) : ℤ) * (sigma 1 (rem ^ 2) : ℤ)) -
        ((quotient : ℤ) + 1) * ((prime : ℤ) - 1) * (((second : ℤ) ^ exponent) ^ 2 * (rem : ℤ) ^ 2) := by
      have hp1 : 1 ≤ prime := hp.one_lt.le
      zify [hp1] at hlo
      rw [hcore_sq, hcore_sig] at hlo
      linarith
    rw [hcore_sq, hcore_sig] at hcop_den hiso
    by_cases hq2 : quotient = 2
    · subst hq2
      push_cast at hden_pos hcop_den hiso
      have hden2 : 0 < 2 * (prime : ℤ) * ((sigma 1 ((second ^ exponent) ^ 2) : ℤ) * (sigma 1 (rem ^ 2) : ℤ)) -
          3 * ((prime : ℤ) - 1) * (((second : ℤ) ^ exponent) ^ 2 * (rem : ℤ) ^ 2) := by
        linarith only [hden_pos]
      have hcop2 : ¬ (prime : ℤ) ∣ (2 * (prime : ℤ) *
          ((sigma 1 ((second ^ exponent) ^ 2) : ℤ) * (sigma 1 (rem ^ 2) : ℤ)) -
          3 * ((prime : ℤ) - 1) * (((second : ℤ) ^ exponent) ^ 2 * (rem : ℤ) ^ 2)) := by
        intro hd
        apply hcop_den
        convert hd using 1
        ring
      have hiso2 : ((prime : ℤ) ^ power) ^ 2 * (2 * (prime : ℤ) *
          ((sigma 1 ((second ^ exponent) ^ 2) : ℤ) * (sigma 1 (rem ^ 2) : ℤ)) -
          3 * ((prime : ℤ) - 1) * (((second : ℤ) ^ exponent) ^ 2 * (rem : ℤ) ^ 2)) =
          2 * ((sigma 1 ((second ^ exponent) ^ 2) : ℤ) * (sigma 1 (rem ^ 2) : ℤ)) - ((prime : ℤ) - 1) := by
        linear_combination hiso
      exact h_multi_two prime power second exponent rem
        hp hsec h5 hpsec hk hexp hrem1 hremodd hpow_rem hsec_rem hden2 hcop2 hiso2
    · have hq3 : 3 ≤ quotient := by have := hq.two_le; omega
      exact h_multi_odd prime power second exponent rem quotient
        hp hsec hq hq3 hqsucc hpsec hk hexp hrem1 hremodd hpow_rem hsec_rem hden_pos hcop_den hiso

end OMA.R_mo_235576_R2_H3_R1

import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1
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

private lemma sigma_prime_pow_mul_sub_lt (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) < p ^ k * p := by
  rw [mul_comm, mul_sub_one_sigma_prime_pow p k hp, pow_succ]
  have hpos : 0 < p ^ k * p := Nat.mul_pos (pow_pos hp.pos k) hp.pos
  omega

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p ^ k * p :=
  (sigma_prime_pow_mul_sub_lt p k hp).le

private lemma sub_one_lt_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : p - 1 < p ^ k := by
  have h1 : p ≤ p ^ k := Nat.le_self_pow (by omega) p
  have h2 : 1 ≤ p := hp.one_le
  omega

private lemma sub_one_le_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : p - 1 ≤ p ^ k :=
  (sub_one_lt_pow hp hk).le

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

private lemma prime_pow_sigma_lb {p e a v : ℕ} (hp : p.Prime) (hae : a ≤ e)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * a) * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * a) (2 * e) hp (by omega)
  rw [sigma_prime_pow_val p (2 * a) v hp hv] at h
  linarith only [h]

private lemma prime_pow_sigma_ub_exact {p e a v : ℕ} (hp : p.Prime) (hae : e = a)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    sigma 1 (p ^ (2 * e)) * p ^ (2 * a) ≤ p ^ (2 * e) * v := by
  subst hae
  rw [sigma_prime_pow_val p (2 * e) v hp hv, mul_comm]

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]
  ring

private lemma quad_ratio_mono {p u : ℕ} (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ 2 ≤ u ^ 2 * (p ^ 2 + p + 1) := by
  have hA : u * p ^ 2 ≤ u ^ 2 * p := by
    calc u * p ^ 2 = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = u ^ 2 * p := by ring
  have hB : p ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hpu 2
  linarith only [hA, hB]

private lemma prime_pow_sigma_lower2_le {p u e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ (2 * e) ≤ u ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have hmono := quad_ratio_mono hpu
  have hmul : (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2 ≤ (u ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by
    calc (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2
        = ((u ^ 2 + u + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (u ^ 2 * (p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = u ^ 2 * ((p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ u ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) :=
          Nat.mul_le_mul_left _ (prime_pow_sigma_lower2 hp he)
      _ = (u ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma not_dvd_sigma_3 {m : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) : ¬ 3 ∣ sigma 1 (m ^ 2) := by
  intro ⟨k, hk⟩
  have h1 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  omega

private lemma not_dvd_sigma_of_euler {m q : ℕ} (hm0 : m ≠ 0) (hq : q.Prime)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hbad : (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1) : ¬ q ∣ sigma 1 (m ^ 2) := by
  intro ⟨k, hk⟩
  have : Fact q.Prime := ⟨hq⟩
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | ho
    · exfalso; exact hbad (by decide)
    · exact ho
  have hm1 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have hnat : 3 * (3 * m) ^ 2 = 1 + q * (26 * k) := by
    have h1 : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2 := by omega
    rw [hk] at h1
    linarith
  have hz : (3 : ZMod q) * ((3 * m : ℕ) : ZMod q) ^ 2 = 1 := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod q) hnat
    push_cast at hcast
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    simpa [Nat.cast_mul] using hcast
  have hne : ((3 * m : ℕ) : ZMod q) ≠ 0 := fun h0 => by
    rw [h0] at hz
    norm_num at hz
  have hflt : ((3 * m : ℕ) : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hpow := congrArg (fun x : ZMod q => x ^ ((q - 1) / 2)) hz
  have h2q : 2 * ((q - 1) / 2) = q - 1 := by omega
  rw [mul_pow, ← pow_mul, h2q, hflt, mul_one, one_pow] at hpow
  exact hbad hpow

private lemma not_dvd_sigma_5 {m : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) : ¬ 5 ∣ sigma 1 (m ^ 2) :=
  not_dvd_sigma_of_euler hm0 (by decide) heq (by decide)

private lemma not_dvd_sigma_7 {m : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) : ¬ 7 ∣ sigma 1 (m ^ 2) :=
  not_dvd_sigma_of_euler hm0 (by decide) heq (by decide)

private lemma not_dvd_sigma_19 {m : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) : ¬ 19 ∣ sigma 1 (m ^ 2) :=
  not_dvd_sigma_of_euler hm0 (by decide) heq (by decide)

private lemma not_dvd_sigma_31 {m : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) : ¬ 31 ∣ sigma 1 (m ^ 2) :=
  not_dvd_sigma_of_euler hm0 (by decide) heq (by decide)

private lemma not_dvd_sigma_41 {m : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) : ¬ 41 ∣ sigma 1 (m ^ 2) :=
  not_dvd_sigma_of_euler hm0 (by decide) heq (by decide)

private lemma not_dvd_sigma_67 {m : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) : ¬ 67 ∣ sigma 1 (m ^ 2) :=
  not_dvd_sigma_of_euler hm0 (by decide) heq (by decide)

private lemma force_exp_succ {m p e a q v : ℕ} (hp : p.Prime) (ha : a ≤ e)
    (hdvd_sig : sigma 1 (p ^ (2 * e)) ∣ sigma 1 (m ^ 2))
    (hnot : ¬ q ∣ sigma 1 (m ^ 2))
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1)
    (hqv : q ∣ v) : a + 1 ≤ e := by
  by_contra hlt
  have hea : e = a := by omega
  rw [hea, sigma_prime_pow_val p (2 * a) v hp hv] at hdvd_sig
  exact hnot (dvd_trans hqv hdvd_sig)

private lemma upper_ratio_of_strict {m M N : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM_lt : M < m ^ 2)
    (hbound : sigma 1 (m ^ 2) * M < m ^ 2 * N) :
    27 * M ≤ 26 * N := by
  have hm1 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : M * (27 * m ^ 2 - 1) < 26 * N * m ^ 2 := by
    calc M * (27 * m ^ 2 - 1) = M * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (sigma 1 (m ^ 2) * M) := by ring
      _ < 26 * (m ^ 2 * N) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = 26 * N * m ^ 2 := by ring
  by_contra hbad
  have hge : 26 * N + 1 ≤ 27 * M := by omega
  have hge_m : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * M * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) hge
    linarith only [this]
  have hdiff : M * (27 * m ^ 2 - 1) + M = 27 * M * m ^ 2 := by
    zify [hm1]
    ring
  linarith only [h1, hge_m, hdiff, hM_lt]

private lemma elim_lower_3 {m p0 p1 p2 e0 e1 e2 L0 D0 L1 D1 L2 D2 : ℕ}
    (hm0 : m ≠ 0)
    (hm2 : m ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2))
    (hsig : sigma 1 (m ^ 2) =
      sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : L0 * p0 ^ (2 * e0) ≤ D0 * sigma 1 (p0 ^ (2 * e0)))
    (hl1 : L1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1)))
    (hl2 : L2 * p2 ^ (2 * e2) ≤ D2 * sigma 1 (p2 ^ (2 * e2)))
    (hDpos : 0 < D0 * D1 * D2)
    (hbig : 27 * (D0 * D1 * D2) ≤ 26 * (L0 * L1 * L2)) : False := by
  have hm2_pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
  have h123 : (L0 * p0 ^ (2 * e0)) * (L1 * p1 ^ (2 * e1)) * (L2 * p2 ^ (2 * e2)) ≤
      (D0 * sigma 1 (p0 ^ (2 * e0))) * (D1 * sigma 1 (p1 ^ (2 * e1))) *
      (D2 * sigma 1 (p2 ^ (2 * e2))) :=
    Nat.mul_le_mul (Nat.mul_le_mul hl0 hl1) hl2
  have hcomb : (L0 * L1 * L2) * m ^ 2 ≤ (D0 * D1 * D2) * sigma 1 (m ^ 2) := by
    calc (L0 * L1 * L2) * m ^ 2
        = (L0 * p0 ^ (2 * e0)) * (L1 * p1 ^ (2 * e1)) * (L2 * p2 ^ (2 * e2)) := by
          rw [hm2]; ring
      _ ≤ _ := h123
      _ = (D0 * D1 * D2) * sigma 1 (m ^ 2) := by rw [hsig]; ring
  have h1 : 26 * (L0 * L1 * L2) * m ^ 2 ≤ (D0 * D1 * D2) * (27 * m ^ 2 - 1) := by
    have hm := Nat.mul_le_mul_left 26 hcomb
    calc 26 * (L0 * L1 * L2) * m ^ 2 = 26 * ((L0 * L1 * L2) * m ^ 2) := by ring
      _ ≤ 26 * ((D0 * D1 * D2) * sigma 1 (m ^ 2)) := hm
      _ = (D0 * D1 * D2) * (26 * sigma 1 (m ^ 2)) := by ring
      _ = (D0 * D1 * D2) * (27 * m ^ 2 - 1) := by rw [heq]
  have h2 : (D0 * D1 * D2) * (27 * m ^ 2 - 1) < 27 * (D0 * D1 * D2) * m ^ 2 := by
    have hlt : 27 * m ^ 2 - 1 < 27 * m ^ 2 := by omega
    calc (D0 * D1 * D2) * (27 * m ^ 2 - 1)
        < (D0 * D1 * D2) * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hDpos
      _ = 27 * (D0 * D1 * D2) * m ^ 2 := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  exact h3.not_ge hbig

private lemma p2_le_of_ub {m p0 p1 p2 e0 e1 e2 M0 N0 M1 N1 u : ℕ}
    (hm0 : m ≠ 0) (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp2o : p2 % 2 = 1) (he2 : 1 ≤ e2)
    (hm2 : m ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2))
    (hsig : sigma 1 (m ^ 2) =
      sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hub0 : sigma 1 (p0 ^ (2 * e0)) * M0 ≤ p0 ^ (2 * e0) * N0)
    (hM0 : M0 ≤ p0 ^ (2 * e0)) (hN0 : 0 < N0)
    (hub1 : sigma 1 (p1 ^ (2 * e1)) * M1 ≤ p1 ^ (2 * e1) * N1)
    (hM1 : M1 ≤ p1 ^ (2 * e1)) (hN1 : 0 < N1)
    (huo : u % 2 = 1)
    (hgap : 26 * N0 * N1 < 27 * M0 * M1)
    (hbound : 27 * M0 * M1 < (27 * M0 * M1 - 26 * N0 * N1) * (u + 2)) :
    p2 ≤ u := by
  have hlt2 := sigma_prime_pow_mul_sub_lt p2 (2 * e2) hp2
  have h12 : (sigma 1 (p0 ^ (2 * e0)) * M0) * (sigma 1 (p1 ^ (2 * e1)) * M1) ≤
      (p0 ^ (2 * e0) * N0) * (p1 ^ (2 * e1) * N1) := Nat.mul_le_mul hub0 hub1
  have hpos12 : 0 < (p0 ^ (2 * e0) * N0) * (p1 ^ (2 * e1) * N1) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp0.pos _) hN0) (Nat.mul_pos (pow_pos hp1.pos _) hN1)
  have hstrict : sigma 1 (m ^ 2) * (M0 * M1 * (p2 - 1)) < m ^ 2 * (N0 * N1 * p2) := by
    calc sigma 1 (m ^ 2) * (M0 * M1 * (p2 - 1))
        = ((sigma 1 (p0 ^ (2 * e0)) * M0) * (sigma 1 (p1 ^ (2 * e1)) * M1)) *
            (sigma 1 (p2 ^ (2 * e2)) * (p2 - 1)) := by rw [hsig]; ring
      _ ≤ ((p0 ^ (2 * e0) * N0) * (p1 ^ (2 * e1) * N1)) *
            (sigma 1 (p2 ^ (2 * e2)) * (p2 - 1)) := Nat.mul_le_mul_right _ h12
      _ < ((p0 ^ (2 * e0) * N0) * (p1 ^ (2 * e1) * N1)) * (p2 ^ (2 * e2) * p2) :=
          Nat.mul_lt_mul_of_pos_left hlt2 hpos12
      _ = m ^ 2 * (N0 * N1 * p2) := by rw [hm2]; ring
  have hMlt : M0 * M1 * (p2 - 1) < m ^ 2 := by
    have h2lt : p2 - 1 < p2 ^ (2 * e2) := sub_one_lt_pow hp2 (by omega)
    have h01 : M0 * M1 ≤ p0 ^ (2 * e0) * p1 ^ (2 * e1) := Nat.mul_le_mul hM0 hM1
    have h01_pos : 0 < p0 ^ (2 * e0) * p1 ^ (2 * e1) :=
      Nat.mul_pos (pow_pos hp0.pos _) (pow_pos hp1.pos _)
    calc M0 * M1 * (p2 - 1) ≤ (p0 ^ (2 * e0) * p1 ^ (2 * e1)) * (p2 - 1) :=
          Nat.mul_le_mul_right _ h01
      _ < (p0 ^ (2 * e0) * p1 ^ (2 * e1)) * p2 ^ (2 * e2) :=
          Nat.mul_lt_mul_of_pos_left h2lt h01_pos
      _ = m ^ 2 := hm2.symm
  have hrat := upper_ratio_of_strict hm0 heq hMlt hstrict
  have hp2_1 : 1 ≤ p2 := hp2.one_le
  have hmul : (27 * M0 * M1 - 26 * N0 * N1) * p2 ≤ 27 * M0 * M1 := by
    zify [hp2_1, hgap.le] at hrat ⊢
    nlinarith only [hrat]
  have hlt_u2 : p2 < u + 2 := by
    by_contra hge
    have hge' : u + 2 ≤ p2 := by omega
    have h1 := Nat.mul_le_mul_left (27 * M0 * M1 - 26 * N0 * N1) hge'
    omega
  omega

private lemma elim_leaf {m p0 p1 p2 e0 e1 e2 M0 N0 M1 N1 L0 D0 L1 D1 u : ℕ}
    (hm0 : m ≠ 0) (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp2o : p2 % 2 = 1) (he2 : 1 ≤ e2)
    (hm2 : m ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2))
    (hsig : sigma 1 (m ^ 2) =
      sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hub0 : sigma 1 (p0 ^ (2 * e0)) * M0 ≤ p0 ^ (2 * e0) * N0)
    (hM0 : M0 ≤ p0 ^ (2 * e0)) (hN0 : 0 < N0)
    (hub1 : sigma 1 (p1 ^ (2 * e1)) * M1 ≤ p1 ^ (2 * e1) * N1)
    (hM1 : M1 ≤ p1 ^ (2 * e1)) (hN1 : 0 < N1)
    (hlb0 : L0 * p0 ^ (2 * e0) ≤ D0 * sigma 1 (p0 ^ (2 * e0)))
    (hlb1 : L1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1)))
    (hDpos : 0 < D0 * D1 * u ^ 2)
    (huo : u % 2 = 1)
    (hgap : 26 * N0 * N1 < 27 * M0 * M1)
    (hbound : 27 * M0 * M1 < (27 * M0 * M1 - 26 * N0 * N1) * (u + 2))
    (hfail : 27 * (D0 * D1 * u ^ 2) ≤ 26 * (L0 * L1 * (u ^ 2 + u + 1))) : False := by
  have hp2_le := p2_le_of_ub hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq hub0 hM0 hN0 hub1 hM1 hN1
    huo hgap hbound
  exact elim_lower_3 hm0 hm2 hsig heq hlb0 hlb1 (prime_pow_sigma_lower2_le hp2 he2 hp2_le)
    hDpos hfail

private lemma elim_upper_exact_p2 {m p0 p1 p2 e0 e1 e2 M0 N0 M2 N2 : ℕ}
    (hm0 : m ≠ 0) (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (he1 : 1 ≤ e1)
    (hm2 : m ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2))
    (hsig : sigma 1 (m ^ 2) =
      sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hub0 : sigma 1 (p0 ^ (2 * e0)) * M0 ≤ p0 ^ (2 * e0) * N0)
    (hM0 : M0 ≤ p0 ^ (2 * e0)) (hN0 : 0 < N0)
    (hub2 : sigma 1 (p2 ^ (2 * e2)) * M2 ≤ p2 ^ (2 * e2) * N2)
    (hM2 : M2 ≤ p2 ^ (2 * e2)) (hN2 : 0 < N2)
    (hfail : 26 * (N0 * p1 * N2) < 27 * (M0 * (p1 - 1) * M2)) : False := by
  have hlt1 := sigma_prime_pow_mul_sub_lt p1 (2 * e1) hp1
  have h02 : (sigma 1 (p0 ^ (2 * e0)) * M0) * (sigma 1 (p2 ^ (2 * e2)) * M2) ≤
      (p0 ^ (2 * e0) * N0) * (p2 ^ (2 * e2) * N2) := Nat.mul_le_mul hub0 hub2
  have hpos02 : 0 < (p0 ^ (2 * e0) * N0) * (p2 ^ (2 * e2) * N2) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp0.pos _) hN0) (Nat.mul_pos (pow_pos hp2.pos _) hN2)
  have hstrict : sigma 1 (m ^ 2) * (M0 * (p1 - 1) * M2) < m ^ 2 * (N0 * p1 * N2) := by
    calc sigma 1 (m ^ 2) * (M0 * (p1 - 1) * M2)
        = ((sigma 1 (p0 ^ (2 * e0)) * M0) * (sigma 1 (p2 ^ (2 * e2)) * M2)) *
            (sigma 1 (p1 ^ (2 * e1)) * (p1 - 1)) := by rw [hsig]; ring
      _ ≤ ((p0 ^ (2 * e0) * N0) * (p2 ^ (2 * e2) * N2)) *
            (sigma 1 (p1 ^ (2 * e1)) * (p1 - 1)) := Nat.mul_le_mul_right _ h02
      _ < ((p0 ^ (2 * e0) * N0) * (p2 ^ (2 * e2) * N2)) * (p1 ^ (2 * e1) * p1) :=
          Nat.mul_lt_mul_of_pos_left hlt1 hpos02
      _ = m ^ 2 * (N0 * p1 * N2) := by rw [hm2]; ring
  have hMlt : M0 * (p1 - 1) * M2 < m ^ 2 := by
    have h1lt : p1 - 1 < p1 ^ (2 * e1) := sub_one_lt_pow hp1 (by omega)
    have h02' : M0 * M2 ≤ p0 ^ (2 * e0) * p2 ^ (2 * e2) := Nat.mul_le_mul hM0 hM2
    have h02_pos : 0 < p0 ^ (2 * e0) * p2 ^ (2 * e2) :=
      Nat.mul_pos (pow_pos hp0.pos _) (pow_pos hp2.pos _)
    calc M0 * (p1 - 1) * M2 = (M0 * M2) * (p1 - 1) := by ring
      _ ≤ (p0 ^ (2 * e0) * p2 ^ (2 * e2)) * (p1 - 1) := Nat.mul_le_mul_right _ h02'
      _ < (p0 ^ (2 * e0) * p2 ^ (2 * e2)) * p1 ^ (2 * e1) :=
          Nat.mul_lt_mul_of_pos_left h1lt h02_pos
      _ = m ^ 2 := by rw [hm2]; ring
  have hrat := upper_ratio_of_strict hm0 heq hMlt hstrict
  exact hfail.not_ge hrat

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def p1SmallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
private def p2SmallDivs : List ℕ := [3, 5, 7, 11, 13, 17]

private lemma p1SmallDivs_ge2 : ∀ d ∈ p1SmallDivs, 2 ≤ d := by decide
private lemma p2SmallDivs_ge2 : ∀ d ∈ p2SmallDivs, 2 ≤ d := by decide

private def lbFails (N0 D0 p1 u : ℕ) : Bool :=
  decide (27 * D0 * p1 ^ 2 * u ^ 2 ≤ 26 * N0 * (p1 ^ 2 + p1 + 1) * (u ^ 2 + u + 1))

private def p1Elim (p0 N0 D0 : ℕ) (S : List ℕ) (p1 : ℕ) : Bool :=
  if S.contains p1 then true
  else if hasSmallDiv p1 p1SmallDivs then true
  else
    let num := 27 * (p0 - 1) * (p1 - 1)
    let prod := 26 * p0 * p1
    if num ≤ prod then false
    else
      let den := num - prod
      let u0 := num / den
      let u := if u0 % 2 == 0 then u0 - 1 else u0
      if u == 0 then false
      else if lbFails N0 D0 p1 u then true
      else if hasSmallDiv u p2SmallDivs && 2 < u && lbFails N0 D0 p1 (u - 2) then true
      else false

private lemma mem_of_p1Elim {p0 N0 D0 p1 p2 : ℕ} {S : List ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp2o : p2 % 2 = 1)
    (hup : 27 * (p0 - 1) * (p1 - 1) * (p2 - 1) ≤ 26 * p0 * p1 * p2)
    (hlo : 26 * N0 * (p1 ^ 2 + p1 + 1) * (p2 ^ 2 + p2 + 1) < 27 * D0 * p1 ^ 2 * p2 ^ 2)
    (hcheck : p1Elim p0 N0 D0 S p1 = true) :
    p1 ∈ S := by
  unfold p1Elim at hcheck
  by_cases hS : S.contains p1 = true
  · exact List.contains_iff_mem.mp hS
  have hS' : S.contains p1 = false := Bool.eq_false_iff.mpr hS
  rw [hS'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases hdiv1 : hasSmallDiv p1 p1SmallDivs = true
  · exact absurd hp1 (not_prime_of_hasSmallDiv hdiv1 p1SmallDivs_ge2)
  have hdiv1' : hasSmallDiv p1 p1SmallDivs = false := Bool.eq_false_iff.mpr hdiv1
  rw [hdiv1'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  set num := 27 * (p0 - 1) * (p1 - 1)
  set prod := 26 * p0 * p1
  by_cases hle : num ≤ prod
  · simp [hle] at hcheck
  simp only [hle, ↓reduceIte] at hcheck
  have hgt : prod < num := Nat.lt_of_not_ge hle
  set den := num - prod
  have hden_pos : 0 < den := by omega
  have hmul : den * p2 ≤ num := by
    have hp2_1 : 1 ≤ p2 := hp2.one_le
    have hmul' : (num - prod) * p2 ≤ num := by
      zify [hp2_1, hgt.le] at hup ⊢
      nlinarith only [hup]
    exact hmul'
  set u0 := num / den
  have hp2_le_u0 : p2 ≤ u0 := (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if u0 % 2 == 0 then u0 - 1 else u0
  have hp2_le_u : p2 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      omega
    · exact hp2_le_u0
  have hu_odd : u % 2 = 1 := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      have : 1 ≤ u0 := le_trans hp2.one_le hp2_le_u0
      omega
    · simp only [beq_iff_eq] at hev
      omega
  have hu_ne : (u == 0) = false := by
    by_contra h0
    simp only [Bool.not_eq_false] at h0
    simp [h0] at hcheck
  simp only [hu_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
  have hmono_fail : ∀ w : ℕ, p2 ≤ w → lbFails N0 D0 p1 w = false := by
    intro w hpw
    simp only [lbFails, decide_eq_false_iff_not, not_le]
    have hq := quad_ratio_mono hpw
    have h1 : 26 * N0 * (p1 ^ 2 + p1 + 1) * (w ^ 2 + w + 1) * p2 ^ 2 ≤
        26 * N0 * (p1 ^ 2 + p1 + 1) * (p2 ^ 2 + p2 + 1) * w ^ 2 := by
      calc 26 * N0 * (p1 ^ 2 + p1 + 1) * (w ^ 2 + w + 1) * p2 ^ 2
          = (26 * N0 * (p1 ^ 2 + p1 + 1)) * ((w ^ 2 + w + 1) * p2 ^ 2) := by ring
        _ ≤ (26 * N0 * (p1 ^ 2 + p1 + 1)) * (w ^ 2 * (p2 ^ 2 + p2 + 1)) :=
            Nat.mul_le_mul_left _ hq
        _ = 26 * N0 * (p1 ^ 2 + p1 + 1) * (p2 ^ 2 + p2 + 1) * w ^ 2 := by ring
    have h2 : 26 * N0 * (p1 ^ 2 + p1 + 1) * (p2 ^ 2 + p2 + 1) * w ^ 2 <
        27 * D0 * p1 ^ 2 * p2 ^ 2 * w ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp2.pos hpw) 2)
    have h3 : 26 * N0 * (p1 ^ 2 + p1 + 1) * (w ^ 2 + w + 1) * p2 ^ 2 <
        27 * D0 * p1 ^ 2 * w ^ 2 * p2 ^ 2 := by
      have : 27 * D0 * p1 ^ 2 * p2 ^ 2 * w ^ 2 = 27 * D0 * p1 ^ 2 * w ^ 2 * p2 ^ 2 := by ring
      exact lt_of_le_of_lt h1 (this ▸ h2)
    exact Nat.lt_of_mul_lt_mul_right h3
  rw [hmono_fail u hp2_le_u] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hcond : (hasSmallDiv u p2SmallDivs && decide (2 < u) && lbFails N0 D0 p1 (u - 2)) = true := by
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    rw [hf] at hcheck
    simp at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hdiv2, h2u⟩, hlb2⟩
  have hne_u : p2 ≠ u := fun h => not_prime_of_hasSmallDiv hdiv2 p2SmallDivs_ge2 (h ▸ hp2)
  have hp2_le_u2 : p2 ≤ u - 2 := by omega
  have hfalse := hmono_fail (u - 2) hp2_le_u2
  rw [hfalse] at hlb2
  simp at hlb2

private def allP1ElimPow (p0 N0 D0 : ℕ) (S : List ℕ) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then p1Elim p0 N0 D0 S lo else true
  | d + 1, lo => allP1ElimPow p0 N0 D0 S hi d lo && allP1ElimPow p0 N0 D0 S hi d (lo + 2 ^ d)

private lemma p1Elim_of_allP1ElimPow {p0 N0 D0 hi : ℕ} {S : List ℕ} :
    ∀ (d lo p1 : ℕ), allP1ElimPow p0 N0 D0 S hi d lo = true →
      lo ≤ p1 → p1 < lo + 2 ^ d → p1 < hi → p1Elim p0 N0 D0 S p1 = true := by
  intro d
  induction d with
  | zero =>
    intro lo p1 h hlo hpow hhi
    have heq : p1 = lo := by omega
    subst heq
    simp only [allP1ElimPow, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo p1 h hlo hpow hhi
    simp only [allP1ElimPow, Bool.and_eq_true] at h
    by_cases hlt : p1 < lo + 2 ^ d
    · exact ih lo p1 h.1 hlo hlt hhi
    · exact ih (lo + 2 ^ d) p1 h.2 (by omega) (by rw [pow_succ] at hpow; omega) hhi

private lemma p1_gt_of_lb {m p0 p1 p2 e0 e1 e2 N0 D0 B : ℕ}
    (hm0 : m ≠ 0) (hp1 : p1.Prime) (hp2 : p2.Prime) (he1 : 1 ≤ e1)
    (hm2 : m ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2))
    (hsig : sigma 1 (m ^ 2) =
      sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : N0 * p0 ^ (2 * e0) ≤ D0 * sigma 1 (p0 ^ (2 * e0)))
    (hDpos : 0 < D0 * B ^ 2 * 1)
    (hfail : 27 * (D0 * B ^ 2 * 1) ≤ 26 * (N0 * (B ^ 2 + B + 1) * 1)) :
    B + 1 ≤ p1 := by
  by_contra hlt
  have hle : p1 ≤ B := by omega
  have hl2 : 1 * p2 ^ (2 * e2) ≤ 1 * sigma 1 (p2 ^ (2 * e2)) := by
    simp only [one_mul]
    exact self_le_sigma_one (pow_ne_zero _ hp2.ne_zero)
  exact elim_lower_3 hm0 hm2 hsig heq hl0 (prime_pow_sigma_lower2_le hp1 he1 hle) hl2 hDpos hfail

private lemma p1_lt_of_ub {p0 p1 p2 B : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (h12 : p1 < p2) (hp1o : p1 % 2 = 1) (hp2o : p2 % 2 = 1)
    (hup : 27 * (p0 - 1) * (p1 - 1) * (p2 - 1) ≤ 26 * p0 * p1 * p2)
    (hB : 2 ≤ B)
    (hfail : 26 * p0 * B * (B + 2) < 27 * (p0 - 1) * (B - 1) * (B + 1)) :
    p1 < B := by
  by_contra hge
  have hp1B : B ≤ p1 := by omega
  have hp2B : B + 2 ≤ p2 := by omega
  have r1 : (B - 1) * p1 ≤ B * (p1 - 1) := by
    zify [show 1 ≤ B by omega, hp1.one_le]
    nlinarith
  have r2 : (B + 1) * p2 ≤ (B + 2) * (p2 - 1) := by
    zify [hp2.one_le]
    nlinarith
  have r12 : (B - 1) * (B + 1) * (p1 * p2) ≤ B * (B + 2) * ((p1 - 1) * (p2 - 1)) := by
    have h := Nat.mul_le_mul r1 r2
    linarith only [h]
  have h1 : 27 * (p0 - 1) * (B - 1) * (B + 1) * (p1 * p2) ≤
      27 * (p0 - 1) * B * (B + 2) * ((p1 - 1) * (p2 - 1)) := by
    have := Nat.mul_le_mul_left (27 * (p0 - 1)) r12
    linarith only [this]
  have h2 : 27 * (p0 - 1) * B * (B + 2) * ((p1 - 1) * (p2 - 1)) ≤
      26 * p0 * B * (B + 2) * (p1 * p2) := by
    have := Nat.mul_le_mul_left (B * (B + 2)) hup
    linarith only [this]
  have h3 : 26 * p0 * B * (B + 2) * (p1 * p2) <
      27 * (p0 - 1) * (B - 1) * (B + 1) * (p1 * p2) :=
    Nat.mul_lt_mul_of_pos_right hfail (Nat.mul_pos hp1.pos hp2.pos)
  linarith only [h1, h2, h3]

private lemma p1_in_list {m p0 p1 p2 e0 e1 e2 N0 D0 hi d lo : ℕ} {S : List ℕ}
    (hm0 : m ≠ 0) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp2o : p2 % 2 = 1)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hm2 : m ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2))
    (hsig : sigma 1 (m ^ 2) =
      sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hup : 27 * (p0 - 1) * (p1 - 1) * (p2 - 1) ≤ 26 * p0 * p1 * p2)
    (hl0 : N0 * p0 ^ (2 * e0) ≤ D0 * sigma 1 (p0 ^ (2 * e0)))
    (hD0_pos : 0 < D0)
    (hlo_p1 : lo ≤ p1)
    (hhi_p1 : p1 < hi)
    (hcov : hi ≤ lo + 2 ^ d)
    (hall : allP1ElimPow p0 N0 D0 S hi d lo = true) :
    p1 ∈ S := by
  have hlb_strict : 26 * N0 * (p1 ^ 2 + p1 + 1) * (p2 ^ 2 + p2 + 1) <
      27 * D0 * p1 ^ 2 * p2 ^ 2 := by
    by_contra hge
    have hDpos : 0 < D0 * p1 ^ 2 * p2 ^ 2 :=
      Nat.mul_pos (Nat.mul_pos hD0_pos (pow_pos hp1.pos 2)) (pow_pos hp2.pos 2)
    exact elim_lower_3 hm0 hm2 hsig heq hl0
      (prime_pow_sigma_lower2 hp1 he1) (prime_pow_sigma_lower2 hp2 he2)
      hDpos (by linarith only [Nat.le_of_not_lt hge])
  exact mem_of_p1Elim hp1 hp2 hp2o hup hlb_strict
    (p1Elim_of_allP1ElimPow d lo p1 hall hlo_p1 (lt_of_lt_of_le hhi_p1 hcov) hhi_p1)

private lemma p0_cases {p0 : ℕ} (hp0 : p0.Prime) (h29 : 29 ≤ p0) (h73 : p0 ≤ 73) :
    p0 = 29 ∨ p0 = 31 ∨ p0 = 37 ∨ p0 = 41 ∨ p0 = 43 ∨ p0 = 47 ∨
    p0 = 53 ∨ p0 = 59 ∨ p0 = 61 ∨ p0 = 67 ∨ p0 = 71 ∨ p0 = 73 := by
  interval_cases p0 <;> first
    | (simp; done)
    | exact absurd hp0 (by decide)

private lemma hall_29 : allP1ElimPow 29 732541 707281 [379, 383, 389, 397, 419, 433, 467] 755 9 378 = true := by decide
private lemma hall_31 : allP1ElimPow 31 917087137 887503681 [] 404 8 203 = true := by decide
private lemma hall_37 : allP1ElimPow 37 2636996587 2565726409 [101, 103, 107, 151] 193 7 98 = true := by decide
private lemma hall_41 : allP1ElimPow 41 1723 1681 [79, 83, 89] 153 7 78 = true := by decide
private lemma hall_43 : allP1ElimPow 43 3500201 3418801 [71, 73, 83] 141 7 71 = true := by decide
private lemma hall_47 : allP1ElimPow 47 2257 2209 [67, 71, 73] 123 6 63 = true := by decide
private lemma hall_53 : allP1ElimPow 53 8042221 7890481 [] 107 6 54 = true := by decide
private lemma hall_59 : allP1ElimPow 59 3541 3481 [] 97 6 60 = true := by decide
private lemma hall_61 : allP1ElimPow 61 3783 3721 [] 94 5 62 = true := by decide
private lemma hall_67 : allP1ElimPow 67 4557 4489 [] 88 5 68 = true := by decide
private lemma hall_71 : allP1ElimPow 71 5113 5041 [] 85 4 72 = true := by decide
private lemma hall_73 : allP1ElimPow 73 5403 5329 [] 84 4 74 = true := by decide

private lemma elim_p0_29 {m p1 p2 e0 e1 e2 : ℕ}
    (hm0 : m ≠ 0) (hp0 : Nat.Prime 29) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp1o : p1 % 2 = 1) (hp2o : p2 % 2 = 1) (h12 : p1 < p2)
    (he0 : 1 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hm2 : m ^ 2 = 29 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2))
    (hsig : sigma 1 (m ^ 2) =
      sigma 1 (29 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hup : 27 * (29 - 1) * (p1 - 1) * (p2 - 1) ≤ 26 * 29 * p1 * p2) : False := by
  have hd0 : sigma 1 (29 ^ (2 * e0)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd1 : sigma 1 (p1 ^ (2 * e1)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he0_2 : 2 ≤ e0 := force_exp_succ hp0 he0 hd0 (not_dvd_sigma_67 hm0 heq)
    (v := 871) (by norm_num) ⟨13, by norm_num⟩
  have hl0_2 := prime_pow_sigma_lb hp0 he0_2 (v := 732541) (by norm_num)
  have hlo := p1_gt_of_lb hm0 hp1 hp2 he1 hm2 hsig heq hl0_2 (B := 377) (by decide) (by norm_num)
  have hhi := p1_lt_of_ub hp1 hp2 h12 hp1o hp2o hup (B := 755) (by decide) (by norm_num)
  have hmem := p1_in_list hm0 hp1 hp2 hp2o he1 he2 hm2 hsig heq hup hl0_2 (by decide) hlo hhi (by decide) hall_29
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hub0_inf := sigma_prime_pow_mul_sub_le 29 (2 * e0) hp0
  have hM0_inf := sub_one_le_pow hp0 (show 1 ≤ 2 * e0 by omega)
  have hub1_inf := sigma_prime_pow_mul_sub_le p1 (2 * e1) hp1
  have hM1_inf := sub_one_le_pow hp1 (show 1 ≤ 2 * e1 by omega)
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_3 hm0 heq)
      (v := 144021) (by norm_num) ⟨48007, by norm_num⟩
    have he1_3 : 3 ≤ e1 := force_exp_succ hp1 he1_2 hd1 (not_dvd_sigma_41 hm0 heq)
      (v := 20687320841) (by norm_num) ⟨504568801, by norm_num⟩
    have hl1_3 := prime_pow_sigma_lb hp1 he1_3 (v := 2971547452922461) (by norm_num)
    by_cases he0_eq2 : e0 = 2
    · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        (prime_pow_sigma_ub_exact hp0 he0_eq2 (v := 732541) (by norm_num))
        (by rw [he0_eq2]) (by decide) hub1_inf hM1_inf (by decide)
        hl0_2 hl1_3 (u := 141895) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he0_3 : 3 ≤ e0 := by omega
      have hl0_3 := prime_pow_sigma_lb hp0 he0_3 (v := 616067011) (by norm_num)
      have hp2_le := p2_le_of_ub hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
        (u := 142883) (by decide) (by norm_num) (by norm_num)
      have hp2_ne : p2 ≠ 142883 := by
        rintro rfl
        exact Nat.not_prime_mul (by decide : 13 ≠ 1) (by decide : 10991 ≠ 1)
          (show Nat.Prime (13 * 10991) from hp2)
      have hp2_le' : p2 ≤ 142881 := by omega
      exact elim_lower_3 hm0 hm2 hsig heq hl0_3 hl1_3
        (prime_pow_sigma_lower2_le hp2 he2 hp2_le') (by decide) (by norm_num)
  · by_cases he0_eq2 : e0 = 2
    · by_cases he1_eq1 : e1 = 1
      · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
          (prime_pow_sigma_ub_exact hp0 he0_eq2 (v := 732541) (by norm_num))
          (by rw [he0_eq2]) (by decide)
          (prime_pow_sigma_ub_exact hp1 he1_eq1 (v := 147073) (by norm_num))
          (by rw [he1_eq1]) (by decide)
          hl0_2 (prime_pow_sigma_lb hp1 he1 (v := 147073) (by norm_num))
          (u := 28823) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      · have he1_2 : 2 ≤ e1 := by omega
        exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
          (prime_pow_sigma_ub_exact hp0 he0_eq2 (v := 732541) (by norm_num))
          (by rw [he0_eq2]) (by decide) hub1_inf hM1_inf (by decide)
          hl0_2 (prime_pow_sigma_lb hp1 he1_2 (v := 21573991681) (by norm_num))
          (u := 28837) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he0_3 : 3 ≤ e0 := by omega
      have hl0_3 := prime_pow_sigma_lb hp0 he0_3 (v := 616067011) (by norm_num)
      by_cases he1_eq1 : e1 = 1
      · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
          hub0_inf hM0_inf (by decide)
          (prime_pow_sigma_ub_exact hp1 he1_eq1 (v := 147073) (by norm_num))
          (by rw [he1_eq1]) (by decide)
          hl0_3 (prime_pow_sigma_lb hp1 he1 (v := 147073) (by norm_num))
          (u := 28863) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      · have he1_2 : 2 ≤ e1 := by omega
        exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
          hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
          hl0_3 (prime_pow_sigma_lb hp1 he1_2 (v := 21573991681) (by norm_num))
          (u := 28879) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_7 hm0 heq)
      (v := 151711) (by norm_num) ⟨21673, by norm_num⟩
    have hl1_2 := prime_pow_sigma_lb hp1 he1_2 (v := 22957060621) (by norm_num)
    by_cases he0_eq2 : e0 = 2
    · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        (prime_pow_sigma_ub_exact hp0 he0_eq2 (v := 732541) (by norm_num))
        (by rw [he0_eq2]) (by decide) hub1_inf hM1_inf (by decide)
        hl0_2 hl1_2 (u := 13323) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he0_3 : 3 ≤ e0 := by omega
      exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
        (prime_pow_sigma_lb hp0 he0_3 (v := 616067011) (by norm_num)) hl1_2
        (u := 13333) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_3 hm0 heq)
      (v := 158007) (by norm_num) ⟨52669, by norm_num⟩
    have hl1_2 := prime_pow_sigma_lb hp1 he1_2 (v := 24903325661) (by norm_num)
    by_cases he0_eq2 : e0 = 2
    · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        (prime_pow_sigma_ub_exact hp0 he0_eq2 (v := 732541) (by norm_num))
        (by rw [he0_eq2]) (by decide) hub1_inf hM1_inf (by decide)
        hl0_2 hl1_2 (u := 7875) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he0_3 : 3 ≤ e0 := by omega
      exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
        (prime_pow_sigma_lb hp0 he0_3 (v := 616067011) (by norm_num)) hl1_2
        (u := 7877) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · by_cases he0_eq2 : e0 = 2
    · by_cases he1_eq1 : e1 = 1
      · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
          (prime_pow_sigma_ub_exact hp0 he0_eq2 (v := 732541) (by norm_num))
          (by rw [he0_eq2]) (by decide)
          (prime_pow_sigma_ub_exact hp1 he1_eq1 (v := 175981) (by norm_num))
          (by rw [he1_eq1]) (by decide)
          hl0_2 (prime_pow_sigma_lb hp1 he1 (v := 175981) (by norm_num))
          (u := 3851) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      · have he1_2 : 2 ≤ e1 := by omega
        exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
          (prime_pow_sigma_ub_exact hp0 he0_eq2 (v := 732541) (by norm_num))
          (by rw [he0_eq2]) (by decide) hub1_inf hM1_inf (by decide)
          hl0_2 (prime_pow_sigma_lb hp1 he1_2 (v := 30895400761) (by norm_num))
          (u := 3853) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he0_3 : 3 ≤ e0 := by omega
      exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
        (prime_pow_sigma_lb hp0 he0_3 (v := 616067011) (by norm_num))
        (prime_pow_sigma_lb hp1 he1 (v := 175981) (by norm_num))
        (u := 3853) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_3 hm0 heq)
      (v := 187923) (by norm_num) ⟨62641, by norm_num⟩
    have hl1_2 := prime_pow_sigma_lb hp1 he1_2 (v := 35233495781) (by norm_num)
    by_cases he0_eq2 : e0 = 2
    · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        (prime_pow_sigma_ub_exact hp0 he0_eq2 (v := 732541) (by norm_num))
        (by rw [he0_eq2]) (by decide) hub1_inf hM1_inf (by decide)
        hl0_2 hl1_2 (u := 2967) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he0_3 : 3 ≤ e0 := by omega
      exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
        (prime_pow_sigma_lb hp0 he0_3 (v := 616067011) (by norm_num)) hl1_2
        (u := 2969) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_19 hm0 heq)
      (v := 218557) (by norm_num) ⟨11503, by norm_num⟩
    have he1_3 : 3 ≤ e1 := force_exp_succ hp1 he1_2 hd1 (not_dvd_sigma_31 hm0 heq)
      (v := 47664878041) (by norm_num) ⟨1537576711, by norm_num⟩
    have hl1_3 := prime_pow_sigma_lb hp1 he1_3 (v := 10395185587084117) (by norm_num)
    by_cases he0_eq2 : e0 = 2
    · have hp2_le := p2_le_of_ub hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        (prime_pow_sigma_ub_exact hp0 he0_eq2 (v := 732541) (by norm_num))
        (by rw [he0_eq2]) (by decide) hub1_inf hM1_inf (by decide)
        (u := 1979) (by decide) (by norm_num) (by norm_num)
      by_cases hp2_eq : p2 = 1979
      · subst hp2_eq
        by_cases he2_eq1 : e2 = 1
        · exact elim_upper_exact_p2 hm0 hp0 hp1 hp2 he1 hm2 hsig heq
            (prime_pow_sigma_ub_exact hp0 he0_eq2 (v := 732541) (by norm_num))
            (by rw [he0_eq2]) (by decide)
            (prime_pow_sigma_ub_exact hp2 he2_eq1 (v := 3918421) (by norm_num))
            (by rw [he2_eq1]) (by decide) (by norm_num)
        · have he2_2 : 2 ≤ e2 := by omega
          exact elim_lower_3 hm0 hm2 hsig heq hl0_2 hl1_3
            (prime_pow_sigma_lb hp2 he2_2 (v := 15346264661641) (by norm_num))
            (by decide) (by norm_num)
      · have hp2_le' : p2 ≤ 1977 := by omega
        exact elim_lower_3 hm0 hm2 hsig heq hl0_2 hl1_3
          (prime_pow_sigma_lower2_le hp2 he2 hp2_le') (by decide) (by norm_num)
    · have he0_3 : 3 ≤ e0 := by omega
      exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
        (prime_pow_sigma_lb hp0 he0_3 (v := 616067011) (by norm_num)) hl1_3
        (u := 1979) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma elim_p0_37 {m p1 p2 e0 e1 e2 : ℕ}
    (hm0 : m ≠ 0) (hp0 : Nat.Prime 37) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp1o : p1 % 2 = 1) (hp2o : p2 % 2 = 1) (h12 : p1 < p2)
    (he0 : 1 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hm2 : m ^ 2 = 37 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2))
    (hsig : sigma 1 (m ^ 2) =
      sigma 1 (37 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hup : 27 * (37 - 1) * (p1 - 1) * (p2 - 1) ≤ 26 * 37 * p1 * p2) : False := by
  have hd0 : sigma 1 (37 ^ (2 * e0)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd1 : sigma 1 (p1 ^ (2 * e1)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he0_2 : 2 ≤ e0 := force_exp_succ hp0 he0 hd0 (not_dvd_sigma_3 hm0 heq)
    (v := 1407) (by norm_num) ⟨469, by norm_num⟩
  have he0_3 : 3 ≤ e0 := force_exp_succ hp0 he0_2 hd0 (not_dvd_sigma_41 hm0 heq)
    (v := 1926221) (by norm_num) ⟨46981, by norm_num⟩
  have hl0_3 := prime_pow_sigma_lb hp0 he0_3 (v := 2636996587) (by norm_num)
  have hlo := p1_gt_of_lb hm0 hp1 hp2 he1 hm2 hsig heq hl0_3 (B := 97) (by decide) (by norm_num)
  have hhi := p1_lt_of_ub hp1 hp2 h12 hp1o hp2o hup (B := 193) (by decide) (by norm_num)
  have hmem := p1_in_list hm0 hp1 hp2 hp2o he1 he2 hm2 hsig heq hup hl0_3 (by decide) hlo hhi (by decide) hall_37
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hub0_inf := sigma_prime_pow_mul_sub_le 37 (2 * e0) hp0
  have hM0_inf := sub_one_le_pow hp0 (show 1 ≤ 2 * e0 by omega)
  have hub1_inf := sigma_prime_pow_mul_sub_le p1 (2 * e1) hp1
  have hM1_inf := sub_one_le_pow hp1 (show 1 ≤ 2 * e1 by omega)
  rcases hmem with rfl | rfl | rfl | rfl
  · by_cases he1_eq1 : e1 = 1
    · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide)
        (prime_pow_sigma_ub_exact hp1 he1_eq1 (v := 10303) (by norm_num))
        (by rw [he1_eq1]) (by decide)
        hl0_3 (prime_pow_sigma_lb hp1 he1 (v := 10303) (by norm_num))
        (u := 2551) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he1_2 : 2 ≤ e1 := by omega
      have he1_3 : 3 ≤ e1 := force_exp_succ hp1 he1_2 hd1 (not_dvd_sigma_5 hm0 heq)
        (v := 105101005) (by norm_num) ⟨21020201, by norm_num⟩
      exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
        hl0_3 (prime_pow_sigma_lb hp1 he1_3 (v := 1072135352107) (by norm_num))
        (u := 2557) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_3 hm0 heq)
      (v := 10713) (by norm_num) ⟨3571, by norm_num⟩
    exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
      hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
      hl0_3 (prime_pow_sigma_lb hp1 he1_2 (v := 113654321) (by norm_num))
      (u := 1709) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_7 hm0 heq)
      (v := 11557) (by norm_num) ⟨1651, by norm_num⟩
    exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
      hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
      hl0_3 (prime_pow_sigma_lb hp1 he1_2 (v := 132316201) (by norm_num))
      (u := 1051) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_3 hm0 heq)
      (v := 22953) (by norm_num) ⟨7651, by norm_num⟩
    have he1_3 : 3 ≤ e1 := force_exp_succ hp1 he1_2 hd1 (not_dvd_sigma_5 hm0 heq)
      (v := 523351505) (by norm_num) ⟨104670301, by norm_num⟩
    exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
      hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
      hl0_3 (prime_pow_sigma_lb hp1 he1_3 (v := 11932937665657) (by norm_num))
      (u := 271) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma elim_p0_41 {m p1 p2 e0 e1 e2 : ℕ}
    (hm0 : m ≠ 0) (hp0 : Nat.Prime 41) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp1o : p1 % 2 = 1) (hp2o : p2 % 2 = 1) (h12 : p1 < p2)
    (he0 : 1 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hm2 : m ^ 2 = 41 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2))
    (hsig : sigma 1 (m ^ 2) =
      sigma 1 (41 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hup : 27 * (41 - 1) * (p1 - 1) * (p2 - 1) ≤ 26 * 41 * p1 * p2) : False := by
  have hd0 : sigma 1 (41 ^ (2 * e0)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd1 : sigma 1 (p1 ^ (2 * e1)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hl0_1 := prime_pow_sigma_lb hp0 he0 (v := 1723) (by norm_num)
  have hlo := p1_gt_of_lb hm0 hp1 hp2 he1 hm2 hsig heq hl0_1 (B := 77) (by decide) (by norm_num)
  have hhi := p1_lt_of_ub hp1 hp2 h12 hp1o hp2o hup (B := 153) (by decide) (by norm_num)
  have hmem := p1_in_list hm0 hp1 hp2 hp2o he1 he2 hm2 hsig heq hup hl0_1 (by decide) hlo hhi (by decide) hall_41
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hub0_inf := sigma_prime_pow_mul_sub_le 41 (2 * e0) hp0
  have hM0_inf := sub_one_le_pow hp0 (show 1 ≤ 2 * e0 by omega)
  have hub1_inf := sigma_prime_pow_mul_sub_le p1 (2 * e1) hp1
  have hM1_inf := sub_one_le_pow hp1 (show 1 ≤ 2 * e1 by omega)
  rcases hmem with rfl | rfl | rfl
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_3 hm0 heq)
      (v := 6321) (by norm_num) ⟨2107, by norm_num⟩
    have hl1_2 := prime_pow_sigma_lb hp1 he1_2 (v := 39449441) (by norm_num)
    by_cases he0_eq1 : e0 = 1
    · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        (prime_pow_sigma_ub_exact hp0 he0_eq1 (v := 1723) (by norm_num))
        (by rw [he0_eq1]) (by decide) hub1_inf hM1_inf (by decide)
        hl0_1 hl1_2 (u := 3093) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he0_2 : 2 ≤ e0 := by omega
      have he0_3 : 3 ≤ e0 := force_exp_succ hp0 he0_2 hd0 (not_dvd_sigma_5 hm0 heq)
        (v := 2896405) (by norm_num) ⟨579281, by norm_num⟩
      exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
        (prime_pow_sigma_lb hp0 he0_3 (v := 4868856847) (by norm_num)) hl1_2
        (u := 3239) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_19 hm0 heq)
      (v := 6973) (by norm_num) ⟨367, by norm_num⟩
    have hl1_2 := prime_pow_sigma_lb hp1 he1_2 (v := 48037081) (by norm_num)
    by_cases he0_eq1 : e0 = 1
    · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        (prime_pow_sigma_ub_exact hp0 he0_eq1 (v := 1723) (by norm_num))
        (by rw [he0_eq1]) (by decide) hub1_inf hM1_inf (by decide)
        hl0_1 hl1_2 (u := 1063) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he0_2 : 2 ≤ e0 := by omega
      have he0_3 : 3 ≤ e0 := force_exp_succ hp0 he0_2 hd0 (not_dvd_sigma_5 hm0 heq)
        (v := 2896405) (by norm_num) ⟨579281, by norm_num⟩
      exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
        (prime_pow_sigma_lb hp0 he0_3 (v := 4868856847) (by norm_num)) hl1_2
        (u := 1079) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · have hl1_1 := prime_pow_sigma_lb hp1 he1 (v := 8011) (by norm_num)
    by_cases he0_eq1 : e0 = 1
    · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        (prime_pow_sigma_ub_exact hp0 he0_eq1 (v := 1723) (by norm_num))
        (by rw [he0_eq1]) (by decide) hub1_inf hM1_inf (by decide)
        hl0_1 hl1_1 (u := 567) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he0_2 : 2 ≤ e0 := by omega
      have he0_3 : 3 ≤ e0 := force_exp_succ hp0 he0_2 hd0 (not_dvd_sigma_5 hm0 heq)
        (v := 2896405) (by norm_num) ⟨579281, by norm_num⟩
      exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
        (prime_pow_sigma_lb hp0 he0_3 (v := 4868856847) (by norm_num)) hl1_1
        (u := 571) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma elim_p0_43 {m p1 p2 e0 e1 e2 : ℕ}
    (hm0 : m ≠ 0) (hp0 : Nat.Prime 43) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp1o : p1 % 2 = 1) (hp2o : p2 % 2 = 1) (h12 : p1 < p2)
    (he0 : 1 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hm2 : m ^ 2 = 43 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2))
    (hsig : sigma 1 (m ^ 2) =
      sigma 1 (43 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hup : 27 * (43 - 1) * (p1 - 1) * (p2 - 1) ≤ 26 * 43 * p1 * p2) : False := by
  have hd0 : sigma 1 (43 ^ (2 * e0)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd1 : sigma 1 (p1 ^ (2 * e1)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he0_2 : 2 ≤ e0 := force_exp_succ hp0 he0 hd0 (not_dvd_sigma_3 hm0 heq)
    (v := 1893) (by norm_num) ⟨631, by norm_num⟩
  have hl0_2 := prime_pow_sigma_lb hp0 he0_2 (v := 3500201) (by norm_num)
  have hlo := p1_gt_of_lb hm0 hp1 hp2 he1 hm2 hsig heq hl0_2 (B := 70) (by decide) (by norm_num)
  have hhi := p1_lt_of_ub hp1 hp2 h12 hp1o hp2o hup (B := 141) (by decide) (by norm_num)
  have hmem := p1_in_list hm0 hp1 hp2 hp2o he1 he2 hm2 hsig heq hup hl0_2 (by decide) hlo hhi (by decide) hall_43
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hub0_inf := sigma_prime_pow_mul_sub_le 43 (2 * e0) hp0
  have hM0_inf := sub_one_le_pow hp0 (show 1 ≤ 2 * e0 by omega)
  have hub1_inf := sigma_prime_pow_mul_sub_le p1 (2 * e1) hp1
  have hM1_inf := sub_one_le_pow hp1 (show 1 ≤ 2 * e1 by omega)
  rcases hmem with rfl | rfl | rfl
  · by_cases he1_eq1 : e1 = 1
    · have hl1_1 := prime_pow_sigma_lb hp1 he1 (v := 5113) (by norm_num)
      by_cases he0_eq2 : e0 = 2
      · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
          (prime_pow_sigma_ub_exact hp0 he0_eq2 (v := 3500201) (by norm_num))
          (by rw [he0_eq2]) (by decide)
          (prime_pow_sigma_ub_exact hp1 he1_eq1 (v := 5113) (by norm_num))
          (by rw [he1_eq1]) (by decide)
          hl0_2 hl1_1 (u := 35719) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      · have he0_3 : 3 ≤ e0 := by omega
        exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
          hub0_inf hM0_inf (by decide)
          (prime_pow_sigma_ub_exact hp1 he1_eq1 (v := 5113) (by norm_num))
          (by rw [he1_eq1]) (by decide)
          (prime_pow_sigma_lb hp0 he0_3 (v := 6471871693) (by norm_num)) hl1_1
          (u := 35727) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he1_2 : 2 ≤ e1 := by omega
      have he1_3 : 3 ≤ e1 := force_exp_succ hp1 he1_2 hd1 (not_dvd_sigma_5 hm0 heq)
        (v := 25774705) (by norm_num) ⟨5154941, by norm_num⟩
      have hl1_3 := prime_pow_sigma_lb hp1 he1_3 (v := 129930287977) (by norm_num)
      by_cases he0_eq2 : e0 = 2
      · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
          (prime_pow_sigma_ub_exact hp0 he0_eq2 (v := 3500201) (by norm_num))
          (by rw [he0_eq2]) (by decide) hub1_inf hM1_inf (by decide)
          hl0_2 hl1_3 (u := 39679) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      · have he0_3 : 3 ≤ e0 := by omega
        exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
          hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
          (prime_pow_sigma_lb hp0 he0_3 (v := 6471871693) (by norm_num)) hl1_3
          (u := 39689) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_3 hm0 heq)
      (v := 5403) (by norm_num) ⟨1801, by norm_num⟩
    exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
      hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
      hl0_2 (prime_pow_sigma_lb hp1 he1_2 (v := 28792661) (by norm_num))
      (u := 2401) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_19 hm0 heq)
      (v := 6973) (by norm_num) ⟨367, by norm_num⟩
    exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
      hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
      hl0_2 (prime_pow_sigma_lb hp1 he1_2 (v := 48037081) (by norm_num))
      (u := 479) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

private lemma elim_p0_47 {m p1 p2 e0 e1 e2 : ℕ}
    (hm0 : m ≠ 0) (hp0 : Nat.Prime 47) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp1o : p1 % 2 = 1) (hp2o : p2 % 2 = 1) (h12 : p1 < p2)
    (he0 : 1 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hm2 : m ^ 2 = 47 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2))
    (hsig : sigma 1 (m ^ 2) =
      sigma 1 (47 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hup : 27 * (47 - 1) * (p1 - 1) * (p2 - 1) ≤ 26 * 47 * p1 * p2) : False := by
  have hd0 : sigma 1 (47 ^ (2 * e0)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd1 : sigma 1 (p1 ^ (2 * e1)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hl0_1 := prime_pow_sigma_lb hp0 he0 (v := 2257) (by norm_num)
  have hlo := p1_gt_of_lb hm0 hp1 hp2 he1 hm2 hsig heq hl0_1 (B := 62) (by decide) (by norm_num)
  have hhi := p1_lt_of_ub hp1 hp2 h12 hp1o hp2o hup (B := 123) (by decide) (by norm_num)
  have hmem := p1_in_list hm0 hp1 hp2 hp2o he1 he2 hm2 hsig heq hup hl0_1 (by decide) hlo hhi (by decide) hall_47
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hub0_inf := sigma_prime_pow_mul_sub_le 47 (2 * e0) hp0
  have hM0_inf := sub_one_le_pow hp0 (show 1 ≤ 2 * e0 by omega)
  have hub1_inf := sigma_prime_pow_mul_sub_le p1 (2 * e1) hp1
  have hM1_inf := sub_one_le_pow hp1 (show 1 ≤ 2 * e1 by omega)
  rcases hmem with rfl | rfl | rfl
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_3 hm0 heq)
      (v := 4557) (by norm_num) ⟨1519, by norm_num⟩
    have hl1_2 := prime_pow_sigma_lb hp1 he1_2 (v := 20456441) (by norm_num)
    by_cases he0_eq1 : e0 = 1
    · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        (prime_pow_sigma_ub_exact hp0 he0_eq1 (v := 2257) (by norm_num))
        (by rw [he0_eq1]) (by decide) hub1_inf hM1_inf (by decide)
        hl0_1 hl1_2 (u := 829) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he0_2 : 2 ≤ e0 := by omega
      have he0_3 : 3 ≤ e0 := force_exp_succ hp0 he0_2 hd0 (not_dvd_sigma_31 hm0 heq)
        (v := 4985761) (by norm_num) ⟨160831, by norm_num⟩
      exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
        (prime_pow_sigma_lb hp0 he0_3 (v := 11013546097) (by norm_num)) hl1_2
        (u := 835) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · have hl1_1 := prime_pow_sigma_lb hp1 he1 (v := 5113) (by norm_num)
    by_cases he0_eq1 : e0 = 1
    · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        (prime_pow_sigma_ub_exact hp0 he0_eq1 (v := 2257) (by norm_num))
        (by rw [he0_eq1]) (by decide) hub1_inf hM1_inf (by decide)
        hl0_1 hl1_1 (u := 485) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he0_2 : 2 ≤ e0 := by omega
      have he0_3 : 3 ≤ e0 := force_exp_succ hp0 he0_2 hd0 (not_dvd_sigma_31 hm0 heq)
        (v := 4985761) (by norm_num) ⟨160831, by norm_num⟩
      exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
        (prime_pow_sigma_lb hp0 he0_3 (v := 11013546097) (by norm_num)) hl1_1
        (u := 487) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · have he1_2 : 2 ≤ e1 := force_exp_succ hp1 he1 hd1 (not_dvd_sigma_3 hm0 heq)
      (v := 5403) (by norm_num) ⟨1801, by norm_num⟩
    have hl1_2 := prime_pow_sigma_lb hp1 he1_2 (v := 28792661) (by norm_num)
    by_cases he0_eq1 : e0 = 1
    · exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        (prime_pow_sigma_ub_exact hp0 he0_eq1 (v := 2257) (by norm_num))
        (by rw [he0_eq1]) (by decide) hub1_inf hM1_inf (by decide)
        hl0_1 hl1_2 (u := 407) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · have he0_2 : 2 ≤ e0 := by omega
      have he0_3 : 3 ≤ e0 := force_exp_succ hp0 he0_2 hd0 (not_dvd_sigma_31 hm0 heq)
        (v := 4985761) (by norm_num) ⟨160831, by norm_num⟩
      exact elim_leaf hm0 hp0 hp1 hp2 hp2o he2 hm2 hsig heq
        hub0_inf hM0_inf (by decide) hub1_inf hM1_inf (by decide)
        (prime_pow_sigma_lb hp0 he0_3 (v := 11013546097) (by norm_num)) hl1_2
        (u := 409) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro m hm_odd hcard hge29 hle73 _ _ heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm_odd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hm0)
    have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
    omega
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 3 := by rw [Finset.length_sort, hcard]
  have hnd : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 29 ≤ x ∧ x % 2 = 1 ∧ x ∣ m := fun x hx => by
    have hx' : x ∈ m.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
    have hpx := Nat.prime_of_mem_primeFactors hx'
    have hdx := Nat.dvd_of_mem_primeFactors hx'
    have h29x : 29 ≤ x := hge29 x hpx hdx
    have hxo : x % 2 = 1 := by
      rcases hpx.eq_two_or_odd with rfl | ho
      · omega
      · exact ho
    exact ⟨hpx, h29x, hxo, hdx⟩
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;>
    simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  obtain ⟨hp0, h0_29, _, h0d⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, h1d⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, h2d⟩ := hmem p2 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have hpf : m.primeFactors = {p0, p1, p2} := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·)]
    change L.toFinset = _
    rw [hL]; ext x; simp
  have hp0_le73 : p0 ≤ 73 := by
    obtain ⟨q, hqp, hqd, hq73⟩ := hle73
    have hq_mem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hq_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
    rcases hq_mem with rfl | rfl | rfl <;> omega
  set e0 := m.factorization p0
  set e1 := m.factorization p1
  set e2 := m.factorization p2
  have he0 : 1 ≤ e0 := (hp0.dvd_iff_one_le_factorization hm0).mp h0d
  have he1 : 1 ≤ e1 := (hp1.dvd_iff_one_le_factorization hm0).mp h1d
  have he2 : 1 ≤ e2 := (hp2.dvd_iff_one_le_factorization hm0).mp h2d
  have hm_eq : m = p0 ^ e0 * p1 ^ e1 * p2 ^ e2 := by
    have hfac := Nat.prod_factorization_pow_eq_self hm0
    have hprod : m.factorization.prod (fun x k => x ^ k) = p0 ^ e0 * p1 ^ e1 * p2 ^ e2 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne]),
        Finset.prod_insert (by simp [h12.ne]),
        Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hm2 : m ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) := by
    rw [hm_eq]; ring
  have hcop01 : Nat.Coprime (p0 ^ (2 * e0)) (p1 ^ (2 * e1)) :=
    ((Nat.coprime_primes hp0 hp1).mpr h01.ne).pow _ _
  have hcop012 : Nat.Coprime (p0 ^ (2 * e0) * p1 ^ (2 * e1)) (p2 ^ (2 * e2)) :=
    Nat.Coprime.mul_left (((Nat.coprime_primes hp0 hp2).mpr (h01.trans h12).ne).pow _ _)
      (((Nat.coprime_primes hp1 hp2).mpr h12.ne).pow _ _)
  have hsig : sigma 1 (m ^ 2) =
      sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)) := by
    rw [hm2, isMultiplicative_sigma.map_mul_of_coprime hcop012,
      isMultiplicative_sigma.map_mul_of_coprime hcop01]
  have hup : 27 * (p0 - 1) * (p1 - 1) * (p2 - 1) ≤ 26 * p0 * p1 * p2 := by
    have h0 := sigma_prime_pow_mul_sub_lt p0 (2 * e0) hp0
    have h1 := sigma_prime_pow_mul_sub_lt p1 (2 * e1) hp1
    have h2 := sigma_prime_pow_mul_sub_lt p2 (2 * e2) hp2
    have hstrict : sigma 1 (m ^ 2) * ((p0 - 1) * (p1 - 1) * (p2 - 1)) < m ^ 2 * (p0 * p1 * p2) := by
      calc sigma 1 (m ^ 2) * ((p0 - 1) * (p1 - 1) * (p2 - 1))
          = (sigma 1 (p0 ^ (2 * e0)) * (p0 - 1)) * (sigma 1 (p1 ^ (2 * e1)) * (p1 - 1)) *
              (sigma 1 (p2 ^ (2 * e2)) * (p2 - 1)) := by rw [hsig]; ring
        _ < (p0 ^ (2 * e0) * p0) * (p1 ^ (2 * e1) * p1) * (p2 ^ (2 * e2) * p2) :=
            Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h0 h1) h2
        _ = m ^ 2 * (p0 * p1 * p2) := by rw [hm2]; ring
    have hMlt : (p0 - 1) * (p1 - 1) * (p2 - 1) < m ^ 2 := by
      rw [hm2]
      exact Nat.mul_lt_mul''
        (Nat.mul_lt_mul'' (sub_one_lt_pow hp0 (by omega)) (sub_one_lt_pow hp1 (by omega)))
        (sub_one_lt_pow hp2 (by omega))
    have hrat := upper_ratio_of_strict hm0 heq hMlt hstrict
    linarith only [hrat]
  have hd0 : sigma 1 (p0 ^ (2 * e0)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rcases p0_cases hp0 h0_29 hp0_le73 with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p0_29 hm0 hp0 hp1 hp2 h1o h2o h12 he0 he1 he2 hm2 hsig heq hup
  · have he0_2 : 2 ≤ e0 := force_exp_succ hp0 he0 hd0 (not_dvd_sigma_3 hm0 heq)
      (v := 993) (by norm_num) ⟨331, by norm_num⟩
    have he0_3 : 3 ≤ e0 := force_exp_succ hp0 he0_2 hd0 (not_dvd_sigma_5 hm0 heq)
      (v := 954305) (by norm_num) ⟨190861, by norm_num⟩
    have hl0 := prime_pow_sigma_lb hp0 he0_3 (v := 917087137) (by norm_num)
    have hlo := p1_gt_of_lb hm0 hp1 hp2 he1 hm2 hsig heq hl0 (B := 202) (by decide) (by norm_num)
    have hhi := p1_lt_of_ub hp1 hp2 h12 h1o h2o hup (B := 404) (by decide) (by norm_num)
    exact List.not_mem_nil (p1_in_list hm0 hp1 hp2 h2o he1 he2 hm2 hsig heq hup hl0 (by decide) hlo hhi (by decide) hall_31)
  · exact elim_p0_37 hm0 hp0 hp1 hp2 h1o h2o h12 he0 he1 he2 hm2 hsig heq hup
  · exact elim_p0_41 hm0 hp0 hp1 hp2 h1o h2o h12 he0 he1 he2 hm2 hsig heq hup
  · exact elim_p0_43 hm0 hp0 hp1 hp2 h1o h2o h12 he0 he1 he2 hm2 hsig heq hup
  · exact elim_p0_47 hm0 hp0 hp1 hp2 h1o h2o h12 he0 he1 he2 hm2 hsig heq hup
  · have he0_2 : 2 ≤ e0 := force_exp_succ hp0 he0 hd0 (not_dvd_sigma_7 hm0 heq)
      (v := 2863) (by norm_num) ⟨409, by norm_num⟩
    have hl0 := prime_pow_sigma_lb hp0 he0_2 (v := 8042221) (by norm_num)
    have hhi := p1_lt_of_ub hp1 hp2 h12 h1o h2o hup (B := 107) (by decide) (by norm_num)
    exact List.not_mem_nil (p1_in_list hm0 hp1 hp2 h2o he1 he2 hm2 hsig heq hup hl0 (by decide) (by omega) hhi (by decide) hall_53)
  · have hl0 := prime_pow_sigma_lb hp0 he0 (v := 3541) (by norm_num)
    have hhi := p1_lt_of_ub hp1 hp2 h12 h1o h2o hup (B := 97) (by decide) (by norm_num)
    exact List.not_mem_nil (p1_in_list hm0 hp1 hp2 h2o he1 he2 hm2 hsig heq hup hl0 (by decide) (by omega) hhi (by decide) hall_59)
  · have hl0 := prime_pow_sigma_lb hp0 he0 (v := 3783) (by norm_num)
    have hhi := p1_lt_of_ub hp1 hp2 h12 h1o h2o hup (B := 94) (by decide) (by norm_num)
    exact List.not_mem_nil (p1_in_list hm0 hp1 hp2 h2o he1 he2 hm2 hsig heq hup hl0 (by decide) (by omega) hhi (by decide) hall_61)
  · have hl0 := prime_pow_sigma_lb hp0 he0 (v := 4557) (by norm_num)
    have hhi := p1_lt_of_ub hp1 hp2 h12 h1o h2o hup (B := 88) (by decide) (by norm_num)
    exact List.not_mem_nil (p1_in_list hm0 hp1 hp2 h2o he1 he2 hm2 hsig heq hup hl0 (by decide) (by omega) hhi (by decide) hall_67)
  · have hl0 := prime_pow_sigma_lb hp0 he0 (v := 5113) (by norm_num)
    have hhi := p1_lt_of_ub hp1 hp2 h12 h1o h2o hup (B := 85) (by decide) (by norm_num)
    exact List.not_mem_nil (p1_in_list hm0 hp1 hp2 h2o he1 he2 hm2 hsig heq hup hl0 (by decide) (by omega) hhi (by decide) hall_71)
  · have hl0 := prime_pow_sigma_lb hp0 he0 (v := 5403) (by norm_num)
    have hhi := p1_lt_of_ub hp1 hp2 h12 h1o h2o hup (B := 84) (by decide) (by norm_num)
    exact List.not_mem_nil (p1_in_list hm0 hp1 hp2 h2o he1 he2 hm2 hsig heq hup hl0 (by decide) (by omega) hhi (by decide) hall_73)

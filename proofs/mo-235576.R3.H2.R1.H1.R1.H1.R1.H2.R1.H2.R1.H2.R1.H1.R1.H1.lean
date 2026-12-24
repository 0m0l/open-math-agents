import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open ArithmeticFunction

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

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p * p ^ k := by
  rw [mul_comm, mul_sub_one_sigma_prime_pow p k hp, pow_succ']
  exact Nat.sub_le _ _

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

private lemma ub_eq_factor {p e k v : ℕ} (hp : p.Prime) (hek : e = k)
    (hv : (p - 1) * v = p ^ (2 * k + 1) - 1) :
    sigma 1 (p ^ (2 * e)) * p ^ (2 * k) ≤ v * p ^ (2 * e) := by
  rw [hek, sigma_prime_pow_val p (2 * k) v hp hv]

private lemma ub_gen_factor (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (2 * e)) * (p - 1) ≤ p * p ^ (2 * e) :=
  sigma_prime_pow_mul_sub_le p (2 * e) hp

private lemma ub_q_factor {q eq Q : ℕ} (hq : q.Prime) (hQ1 : 1 < Q) (hQq : Q ≤ q) :
    sigma 1 (q ^ (2 * eq)) * (Q - 1) ≤ Q * q ^ (2 * eq) := by
  have hsub : (Q - 1) * q ≤ Q * (q - 1) := by
    zify [le_of_lt hQ1, le_of_lt (lt_of_lt_of_le hQ1 hQq)]; linarith
  have hsig := sigma_prime_pow_mul_sub_le q (2 * eq) hq
  have hqpos : 0 < q - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hQ1 hQq)
  have hmul : sigma 1 (q ^ (2 * eq)) * (Q - 1) * (q - 1) ≤ Q * q ^ (2 * eq) * (q - 1) := by
    calc sigma 1 (q ^ (2 * eq)) * (Q - 1) * (q - 1)
        = (sigma 1 (q ^ (2 * eq)) * (q - 1)) * (Q - 1) := by ring
      _ ≤ (q * q ^ (2 * eq)) * (Q - 1) := Nat.mul_le_mul_right _ hsig
      _ = ((Q - 1) * q) * q ^ (2 * eq) := by ring
      _ ≤ (Q * (q - 1)) * q ^ (2 * eq) := Nat.mul_le_mul_right _ hsub
      _ = Q * q ^ (2 * eq) * (q - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hqpos

private lemma lb_ge_factor {p e k v : ℕ} (hp : p.Prime) (hek : k ≤ e)
    (hv : (p - 1) * v = p ^ (2 * k + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * k) (2 * e) hp (by omega)
  rw [sigma_prime_pow_val p (2 * k) v hp hv] at h
  simpa [mul_comm] using h

private lemma lb_q_factor {q eq Q : ℕ} (hq : q.Prime) (he1 : 1 ≤ eq) (hqQ : q ≤ Q) :
    (Q ^ 2 + Q + 1) * q ^ (2 * eq) ≤ Q ^ 2 * sigma 1 (q ^ (2 * eq)) := by
  have hsig2 : sigma 1 (q ^ 2) = q ^ 2 + q + 1 := by
    apply sigma_prime_pow_val q 2 (q ^ 2 + q + 1) hq
    have hq1 : 1 ≤ q := hq.one_le
    have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ hq.pos
    zify [hq1, hq3]
    ring
  have hm := sigma_prime_pow_mono q 2 (2 * eq) hq (by omega)
  rw [hsig2] at hm
  have hineq : (Q ^ 2 + Q + 1) * q ^ 2 ≤ Q ^ 2 * (q ^ 2 + q + 1) := by
    have a1 : Q * q ^ 2 ≤ Q ^ 2 * q := by
      calc Q * q ^ 2 = (Q * q) * q := by ring
        _ ≤ (Q * Q) * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left Q hqQ)
        _ = Q ^ 2 * q := by ring
    have a2 : q ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hqQ 2
    linarith only [a1, a2]
  have hmul : (Q ^ 2 + Q + 1) * q ^ (2 * eq) * q ^ 2 ≤ Q ^ 2 * sigma 1 (q ^ (2 * eq)) * q ^ 2 := by
    calc (Q ^ 2 + Q + 1) * q ^ (2 * eq) * q ^ 2
        = ((Q ^ 2 + Q + 1) * q ^ 2) * q ^ (2 * eq) := by ring
      _ ≤ (Q ^ 2 * (q ^ 2 + q + 1)) * q ^ (2 * eq) := Nat.mul_le_mul_right _ hineq
      _ = Q ^ 2 * ((q ^ 2 + q + 1) * q ^ (2 * eq)) := by ring
      _ ≤ Q ^ 2 * (sigma 1 (q ^ (2 * eq)) * q ^ 2) := Nat.mul_le_mul_left _ hm
      _ = Q ^ 2 * sigma 1 (q ^ (2 * eq)) * q ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hq.pos 2)

private lemma contradict_of_upper_bound {b M N : ℕ} (hb0 : b ≠ 0)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2 : M < b ^ 2) (hbound : sigma 1 (b ^ 2) * M ≤ b ^ 2 * N)
    (hgap : 2 * N < 3 * M) : False := by
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have h2s : 2 * sigma 1 (b ^ 2) + 1 = 3 * b ^ 2 := by omega
  nlinarith

private lemma contradict_of_lower_bound {b D N : ℕ} (hb0 : b ≠ 0)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hDpos : 0 < D) (hbound : N * b ^ 2 ≤ D * sigma 1 (b ^ 2))
    (hge : 3 * D ≤ 2 * N) : False := by
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have h2s : 2 * sigma 1 (b ^ 2) + 1 = 3 * b ^ 2 := by omega
  nlinarith

private lemma mul_le_mul_7 {a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℕ}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) :
    a0 * a1 * a2 * a3 * a4 * a5 * a6 ≤ b0 * b1 * b2 * b3 * b4 * b5 * b6 := by
  gcongr

private lemma elim_ub_7 {b B0 B1 B2 B3 B4 B5 B6 S0 S1 S2 S3 S4 S5 S6
    M0 M1 M2 M3 M4 M5 M6 N0 N1 N2 N3 N4 N5 N6 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = B0 * B1 * B2 * B3 * B4 * B5 * B6)
    (hsig_prod : sigma 1 (b ^ 2) = S0 * S1 * S2 * S3 * S4 * S5 * S6)
    (h0 : S0 * M0 ≤ N0 * B0) (h1 : S1 * M1 ≤ N1 * B1) (h2 : S2 * M2 ≤ N2 * B2)
    (h3 : S3 * M3 ≤ N3 * B3) (h4 : S4 * M4 ≤ N4 * B4) (h5 : S5 * M5 ≤ N5 * B5)
    (h6 : S6 * M6 ≤ N6 * B6)
    (hM : M0 * M1 * M2 * M3 * M4 * M5 * M6 ≤ 10 ^ 57)
    (hgap : 2 * (N0 * N1 * N2 * N3 * N4 * N5 * N6) < 3 * (M0 * M1 * M2 * M3 * M4 * M5 * M6)) :
    False := by
  have hmul := mul_le_mul_7 h0 h1 h2 h3 h4 h5 h6
  have hbound : sigma 1 (b ^ 2) * (M0 * M1 * M2 * M3 * M4 * M5 * M6) ≤
      b ^ 2 * (N0 * N1 * N2 * N3 * N4 * N5 * N6) := by
    calc sigma 1 (b ^ 2) * (M0 * M1 * M2 * M3 * M4 * M5 * M6)
        = (S0 * M0) * (S1 * M1) * (S2 * M2) * (S3 * M3) * (S4 * M4) * (S5 * M5) * (S6 * M6) := by
          rw [hsig_prod]; ring
      _ ≤ (N0 * B0) * (N1 * B1) * (N2 * B2) * (N3 * B3) * (N4 * B4) * (N5 * B5) * (N6 * B6) := hmul
      _ = b ^ 2 * (N0 * N1 * N2 * N3 * N4 * N5 * N6) := by rw [hb2_prod]; ring
  exact contradict_of_upper_bound hb0 heq (lt_of_le_of_lt hM hb2_ge) hbound hgap

private lemma elim_lb_7 {b B0 B1 B2 B3 B4 B5 B6 S0 S1 S2 S3 S4 S5 S6
    N0 N1 N2 N3 N4 N5 N6 D0 D1 D2 D3 D4 D5 D6 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_prod : b ^ 2 = B0 * B1 * B2 * B3 * B4 * B5 * B6)
    (hsig_prod : sigma 1 (b ^ 2) = S0 * S1 * S2 * S3 * S4 * S5 * S6)
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : N1 * B1 ≤ D1 * S1) (h2 : N2 * B2 ≤ D2 * S2)
    (h3 : N3 * B3 ≤ D3 * S3) (h4 : N4 * B4 ≤ D4 * S4) (h5 : N5 * B5 ≤ D5 * S5)
    (h6 : N6 * B6 ≤ D6 * S6)
    (hDpos : 0 < D0 * D1 * D2 * D3 * D4 * D5 * D6)
    (hge : 3 * (D0 * D1 * D2 * D3 * D4 * D5 * D6) ≤ 2 * (N0 * N1 * N2 * N3 * N4 * N5 * N6)) :
    False := by
  have hmul := mul_le_mul_7 h0 h1 h2 h3 h4 h5 h6
  have hbound : (N0 * N1 * N2 * N3 * N4 * N5 * N6) * b ^ 2 ≤
      (D0 * D1 * D2 * D3 * D4 * D5 * D6) * sigma 1 (b ^ 2) := by
    calc (N0 * N1 * N2 * N3 * N4 * N5 * N6) * b ^ 2
        = (N0 * B0) * (N1 * B1) * (N2 * B2) * (N3 * B3) * (N4 * B4) * (N5 * B5) * (N6 * B6) := by
          rw [hb2_prod]; ring
      _ ≤ (D0 * S0) * (D1 * S1) * (D2 * S2) * (D3 * S3) * (D4 * S4) * (D5 * S5) * (D6 * S6) := hmul
      _ = (D0 * D1 * D2 * D3 * D4 * D5 * D6) * sigma 1 (b ^ 2) := by rw [hsig_prod]; ring
  exact contradict_of_lower_bound hb0 heq hDpos hbound hge

private lemma prime_pow_coprime {p r a c : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    Nat.Coprime (p ^ a) (r ^ c) :=
  ((Nat.coprime_primes hp hr).mpr hne).pow a c

private lemma prime_7 : Nat.Prime 7 := by decide
private lemma prime_13 : Nat.Prime 13 := by decide
private lemma prime_17 : Nat.Prime 17 := by decide
private lemma prime_19 : Nat.Prime 19 := by decide
private lemma prime_23 : Nat.Prime 23 := by decide
private lemma prime_83 : Nat.Prime 83 := by decide

private lemma b_prod_7 {b q : ℕ} (hb0 : b ≠ 0) (hq_gt : 83 < q)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 83, q} : Finset ℕ)) :
    b = 7 ^ b.factorization 7 * 13 ^ b.factorization 13 * 17 ^ b.factorization 17 *
        19 ^ b.factorization 19 * 23 ^ b.factorization 23 * 83 ^ b.factorization 83 *
        q ^ b.factorization q := by
  have hself := Nat.prod_factorization_pow_eq_self hb0
  rw [Finsupp.prod, Nat.support_factorization, hpf] at hself
  rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton] at hself
  simpa [mul_assoc] using hself.symm

private lemma sigma_prod_7 {q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hq : q.Prime) (hq_gt : 83 < q) :
    sigma 1 (7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
        23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq)) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)) := by
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have c6 : Nat.Coprime (7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) *
      19 ^ (2 * e19) * 23 ^ (2 * e23) * 83 ^ (2 * e83)) (q ^ (2 * eq)) := by
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime prime_83 hq (by omega))
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime prime_23 hq (by omega))
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime prime_19 hq (by omega))
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime prime_17 hq (by omega))
    exact Nat.Coprime.mul_left (prime_pow_coprime prime_7 hq (by omega)) (prime_pow_coprime prime_13 hq (by omega))
  have c5 : Nat.Coprime (7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) *
      19 ^ (2 * e19) * 23 ^ (2 * e23)) (83 ^ (2 * e83)) := by
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime prime_23 prime_83 (by decide))
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime prime_19 prime_83 (by decide))
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime prime_17 prime_83 (by decide))
    exact Nat.Coprime.mul_left (prime_pow_coprime prime_7 prime_83 (by decide)) (prime_pow_coprime prime_13 prime_83 (by decide))
  have c4 : Nat.Coprime (7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) *
      19 ^ (2 * e19)) (23 ^ (2 * e23)) := by
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime prime_19 prime_23 (by decide))
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime prime_17 prime_23 (by decide))
    exact Nat.Coprime.mul_left (prime_pow_coprime prime_7 prime_23 (by decide)) (prime_pow_coprime prime_13 prime_23 (by decide))
  have c3 : Nat.Coprime (7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17)) (19 ^ (2 * e19)) := by
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime prime_17 prime_19 (by decide))
    exact Nat.Coprime.mul_left (prime_pow_coprime prime_7 prime_19 (by decide)) (prime_pow_coprime prime_13 prime_19 (by decide))
  have c2 : Nat.Coprime (7 ^ (2 * e7) * 13 ^ (2 * e13)) (17 ^ (2 * e17)) :=
    Nat.Coprime.mul_left (prime_pow_coprime prime_7 prime_17 (by decide)) (prime_pow_coprime prime_13 prime_17 (by decide))
  have c1 : Nat.Coprime (7 ^ (2 * e7)) (13 ^ (2 * e13)) := prime_pow_coprime prime_7 prime_13 (by decide)
  rw [hm.map_mul_of_coprime c6, hm.map_mul_of_coprime c5, hm.map_mul_of_coprime c4,
      hm.map_mul_of_coprime c3, hm.map_mul_of_coprime c2, hm.map_mul_of_coprime c1]

private lemma not_dvd_sigma_3 {b : ℕ} (hb0 : b ≠ 0)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) : ¬ 3 ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  omega

private lemma not_dvd_sigma_of_dvd_b {b p : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hpb : p ∣ b) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) : ¬ p ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  rcases hpb with ⟨m, rfl⟩
  have h3b1 : 1 ≤ 3 * (p * m) ^ 2 := by
    have := Nat.one_le_pow 2 (p * m) (Nat.pos_of_ne_zero hb0); omega
  have h1 : 2 * (p * k) + 1 = 3 * (p * m) ^ 2 := by rw [hk] at heq; omega
  have hp1 : p ∣ 1 := by
    have hmul : p ∣ 3 * (p * m) ^ 2 := ⟨3 * p * m ^ 2, by ring⟩
    have h2 : p ∣ 2 * (p * k) := ⟨2 * k, by ring⟩
    exact (Nat.dvd_add_right h2).mp (h1.symm ▸ hmul)
  exact hp.not_dvd_one hp1

private lemma zmul_step {q a b c : ℕ} (h : (a * b) % q = c) :
    (a : ZMod q) * (b : ZMod q) = (c : ZMod q) := by
  calc ((a : ZMod q) * (b : ZMod q)) = (((a * b : ℕ) : ZMod q)) := by push_cast; rfl
    _ = (((((a * b) % q : ℕ) : ZMod q))) := (ZMod.natCast_mod (a * b) q).symm
    _ = (c : ZMod q) := by rw [h]

private lemma zpow_even {q : ℕ} {x : ZMod q} {n m a b : ℕ}
    (hx : x ^ n = (a : ZMod q)) (hm : m = n + n) (h : (a * a) % q = b) :
    x ^ m = (b : ZMod q) := by
  rw [hm, pow_add, hx]
  exact zmul_step h

private lemma zpow_odd {q : ℕ} {x : ZMod q} {n m a c b : ℕ}
    (hx : x ^ n = (a : ZMod q)) (hx1 : x = (c : ZMod q)) (hm : m = 1 + (n + n))
    (h : (c * ((a * a) % q)) % q = b) :
    x ^ m = (b : ZMod q) := by
  rw [hm, pow_add, pow_one, pow_add, hx, hx1,
    zmul_step (rfl : (a * a) % q = (a * a) % q)]
  exact zmul_step h

private lemma not_dvd_sigma_euler3 {b : ℕ} (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hbad : (3 : ZMod r) ^ ((r - 1) / 2) ≠ 1) : ¬ r ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have : Fact r.Prime := ⟨hr⟩
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have hnat : 3 * b ^ 2 = 1 + r * (2 * k) := by
    rw [hk] at heq; zify [h3b1] at heq ⊢; linarith only [heq]
  have h3b : (3 : ZMod r) * (b : ZMod r) ^ 2 = 1 := by
    have hz := congrArg (Nat.cast : ℕ → ZMod r) hnat
    push_cast at hz
    simpa using hz
  have hbz : (b : ZMod r) ≠ 0 := fun hb => by rw [hb] at h3b; simp at h3b
  have hflt : (b : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hbz
  have hodd_r : r % 2 = 1 := hr.eq_two_or_odd.resolve_left hr2
  have h2k : 2 * ((r - 1) / 2) = r - 1 := by omega
  have hpow := congrArg (fun x : ZMod r => x ^ ((r - 1) / 2)) h3b
  rw [mul_pow, ← pow_mul, h2k, hflt, mul_one, one_pow] at hpow
  exact hbad hpow

private lemma euler_bad_29 : (3 : ZMod 29) ^ ((29 - 1) / 2) ≠ 1 := by
  have : NeZero 29 := ⟨by norm_num⟩
  have h1 : (3 : ZMod 29) ^ 1 = ((3 : ℕ) : ZMod 29) := by simp
  have h2 : (3 : ZMod 29) ^ 3 = ((27 : ℕ) : ZMod 29) :=
    zpow_odd h1 rfl (by norm_num) (by norm_num : (3 * ((3 * 3) % 29)) % 29 = 27)
  have h3 : (3 : ZMod 29) ^ 7 = ((12 : ℕ) : ZMod 29) :=
    zpow_odd h2 rfl (by norm_num) (by norm_num : (3 * ((27 * 27) % 29)) % 29 = 12)
  have h4 : (3 : ZMod 29) ^ 14 = ((28 : ℕ) : ZMod 29) :=
    zpow_even h3 (by norm_num) (by norm_num : (12 * 12) % 29 = 28)
  intro heq
  rw [show (29 - 1) / 2 = 14 by norm_num, h4] at heq
  change ((28 : ℕ) : ZMod 29) = ((1 : ℕ) : ZMod 29) at heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_151 : (3 : ZMod 151) ^ ((151 - 1) / 2) ≠ 1 := by
  have : NeZero 151 := ⟨by norm_num⟩
  have h1 : (3 : ZMod 151) ^ 1 = ((3 : ℕ) : ZMod 151) := by simp
  have h2 : (3 : ZMod 151) ^ 2 = ((9 : ℕ) : ZMod 151) :=
    zpow_even h1 (by norm_num) (by norm_num : (3 * 3) % 151 = 9)
  have h3 : (3 : ZMod 151) ^ 4 = ((81 : ℕ) : ZMod 151) :=
    zpow_even h2 (by norm_num) (by norm_num : (9 * 9) % 151 = 81)
  have h4 : (3 : ZMod 151) ^ 9 = ((53 : ℕ) : ZMod 151) :=
    zpow_odd h3 rfl (by norm_num) (by norm_num : (3 * ((81 * 81) % 151)) % 151 = 53)
  have h5 : (3 : ZMod 151) ^ 18 = ((91 : ℕ) : ZMod 151) :=
    zpow_even h4 (by norm_num) (by norm_num : (53 * 53) % 151 = 91)
  have h6 : (3 : ZMod 151) ^ 37 = ((79 : ℕ) : ZMod 151) :=
    zpow_odd h5 rfl (by norm_num) (by norm_num : (3 * ((91 * 91) % 151)) % 151 = 79)
  have h7 : (3 : ZMod 151) ^ 75 = ((150 : ℕ) : ZMod 151) :=
    zpow_odd h6 rfl (by norm_num) (by norm_num : (3 * ((79 * 79) % 151)) % 151 = 150)
  intro heq
  rw [show (151 - 1) / 2 = 75 by norm_num, h7] at heq
  change ((150 : ℕ) : ZMod 151) = ((1 : ℕ) : ZMod 151) at heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_701 : (3 : ZMod 701) ^ ((701 - 1) / 2) ≠ 1 := by
  have : NeZero 701 := ⟨by norm_num⟩
  have h1 : (3 : ZMod 701) ^ 1 = ((3 : ℕ) : ZMod 701) := by simp
  have h2 : (3 : ZMod 701) ^ 2 = ((9 : ℕ) : ZMod 701) :=
    zpow_even h1 (by norm_num) (by norm_num : (3 * 3) % 701 = 9)
  have h3 : (3 : ZMod 701) ^ 5 = ((243 : ℕ) : ZMod 701) :=
    zpow_odd h2 rfl (by norm_num) (by norm_num : (3 * ((9 * 9) % 701)) % 701 = 243)
  have h4 : (3 : ZMod 701) ^ 10 = ((165 : ℕ) : ZMod 701) :=
    zpow_even h3 (by norm_num) (by norm_num : (243 * 243) % 701 = 165)
  have h5 : (3 : ZMod 701) ^ 21 = ((359 : ℕ) : ZMod 701) :=
    zpow_odd h4 rfl (by norm_num) (by norm_num : (3 * ((165 * 165) % 701)) % 701 = 359)
  have h6 : (3 : ZMod 701) ^ 43 = ((392 : ℕ) : ZMod 701) :=
    zpow_odd h5 rfl (by norm_num) (by norm_num : (3 * ((359 * 359) % 701)) % 701 = 392)
  have h7 : (3 : ZMod 701) ^ 87 = ((435 : ℕ) : ZMod 701) :=
    zpow_odd h6 rfl (by norm_num) (by norm_num : (3 * ((392 * 392) % 701)) % 701 = 435)
  have h8 : (3 : ZMod 701) ^ 175 = ((566 : ℕ) : ZMod 701) :=
    zpow_odd h7 rfl (by norm_num) (by norm_num : (3 * ((435 * 435) % 701)) % 701 = 566)
  have h9 : (3 : ZMod 701) ^ 350 = ((700 : ℕ) : ZMod 701) :=
    zpow_even h8 (by norm_num) (by norm_num : (566 * 566) % 701 = 700)
  intro heq
  rw [show (701 - 1) / 2 = 350 by norm_num, h9] at heq
  change ((700 : ℕ) : ZMod 701) = ((1 : ℕ) : ZMod 701) at heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_1123 : (3 : ZMod 1123) ^ ((1123 - 1) / 2) ≠ 1 := by
  have : NeZero 1123 := ⟨by norm_num⟩
  have h1 : (3 : ZMod 1123) ^ 1 = ((3 : ℕ) : ZMod 1123) := by simp
  have h2 : (3 : ZMod 1123) ^ 2 = ((9 : ℕ) : ZMod 1123) :=
    zpow_even h1 (by norm_num) (by norm_num : (3 * 3) % 1123 = 9)
  have h3 : (3 : ZMod 1123) ^ 4 = ((81 : ℕ) : ZMod 1123) :=
    zpow_even h2 (by norm_num) (by norm_num : (9 * 9) % 1123 = 81)
  have h4 : (3 : ZMod 1123) ^ 8 = ((946 : ℕ) : ZMod 1123) :=
    zpow_even h3 (by norm_num) (by norm_num : (81 * 81) % 1123 = 946)
  have h5 : (3 : ZMod 1123) ^ 17 = ((778 : ℕ) : ZMod 1123) :=
    zpow_odd h4 rfl (by norm_num) (by norm_num : (3 * ((946 * 946) % 1123)) % 1123 = 778)
  have h6 : (3 : ZMod 1123) ^ 35 = ((1084 : ℕ) : ZMod 1123) :=
    zpow_odd h5 rfl (by norm_num) (by norm_num : (3 * ((778 * 778) % 1123)) % 1123 = 1084)
  have h7 : (3 : ZMod 1123) ^ 70 = ((398 : ℕ) : ZMod 1123) :=
    zpow_even h6 (by norm_num) (by norm_num : (1084 * 1084) % 1123 = 398)
  have h8 : (3 : ZMod 1123) ^ 140 = ((61 : ℕ) : ZMod 1123) :=
    zpow_even h7 (by norm_num) (by norm_num : (398 * 398) % 1123 = 61)
  have h9 : (3 : ZMod 1123) ^ 280 = ((352 : ℕ) : ZMod 1123) :=
    zpow_even h8 (by norm_num) (by norm_num : (61 * 61) % 1123 = 352)
  have h10 : (3 : ZMod 1123) ^ 561 = ((1122 : ℕ) : ZMod 1123) :=
    zpow_odd h9 rfl (by norm_num) (by norm_num : (3 * ((352 * 352) % 1123)) % 1123 = 1122)
  intro heq
  rw [show (1123 - 1) / 2 = 561 by norm_num, h10] at heq
  change ((1122 : ℕ) : ZMod 1123) = ((1 : ℕ) : ZMod 1123) at heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_2801 : (3 : ZMod 2801) ^ ((2801 - 1) / 2) ≠ 1 := by
  have : NeZero 2801 := ⟨by norm_num⟩
  have h1 : (3 : ZMod 2801) ^ 1 = ((3 : ℕ) : ZMod 2801) := by simp
  have h2 : (3 : ZMod 2801) ^ 2 = ((9 : ℕ) : ZMod 2801) :=
    zpow_even h1 (by norm_num) (by norm_num : (3 * 3) % 2801 = 9)
  have h3 : (3 : ZMod 2801) ^ 5 = ((243 : ℕ) : ZMod 2801) :=
    zpow_odd h2 rfl (by norm_num) (by norm_num : (3 * ((9 * 9) % 2801)) % 2801 = 243)
  have h4 : (3 : ZMod 2801) ^ 10 = ((228 : ℕ) : ZMod 2801) :=
    zpow_even h3 (by norm_num) (by norm_num : (243 * 243) % 2801 = 228)
  have h5 : (3 : ZMod 2801) ^ 21 = ((1897 : ℕ) : ZMod 2801) :=
    zpow_odd h4 rfl (by norm_num) (by norm_num : (3 * ((228 * 228) % 2801)) % 2801 = 1897)
  have h6 : (3 : ZMod 2801) ^ 43 = ((773 : ℕ) : ZMod 2801) :=
    zpow_odd h5 rfl (by norm_num) (by norm_num : (3 * ((1897 * 1897) % 2801)) % 2801 = 773)
  have h7 : (3 : ZMod 2801) ^ 87 = ((2748 : ℕ) : ZMod 2801) :=
    zpow_odd h6 rfl (by norm_num) (by norm_num : (3 * ((773 * 773) % 2801)) % 2801 = 2748)
  have h8 : (3 : ZMod 2801) ^ 175 = ((24 : ℕ) : ZMod 2801) :=
    zpow_odd h7 rfl (by norm_num) (by norm_num : (3 * ((2748 * 2748) % 2801)) % 2801 = 24)
  have h9 : (3 : ZMod 2801) ^ 350 = ((576 : ℕ) : ZMod 2801) :=
    zpow_even h8 (by norm_num) (by norm_num : (24 * 24) % 2801 = 576)
  have h10 : (3 : ZMod 2801) ^ 700 = ((1258 : ℕ) : ZMod 2801) :=
    zpow_even h9 (by norm_num) (by norm_num : (576 * 576) % 2801 = 1258)
  have h11 : (3 : ZMod 2801) ^ 1400 = ((2800 : ℕ) : ZMod 2801) :=
    zpow_even h10 (by norm_num) (by norm_num : (1258 * 1258) % 2801 = 2800)
  intro heq
  rw [show (2801 - 1) / 2 = 1400 by norm_num, h11] at heq
  change ((2800 : ℕ) : ZMod 2801) = ((1 : ℕ) : ZMod 2801) at heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_30941 : (3 : ZMod 30941) ^ ((30941 - 1) / 2) ≠ 1 := by
  have : NeZero 30941 := ⟨by norm_num⟩
  have h1 : (3 : ZMod 30941) ^ 1 = ((3 : ℕ) : ZMod 30941) := by simp
  have h2 : (3 : ZMod 30941) ^ 3 = ((27 : ℕ) : ZMod 30941) :=
    zpow_odd h1 rfl (by norm_num) (by norm_num : (3 * ((3 * 3) % 30941)) % 30941 = 27)
  have h3 : (3 : ZMod 30941) ^ 7 = ((2187 : ℕ) : ZMod 30941) :=
    zpow_odd h2 rfl (by norm_num) (by norm_num : (3 * ((27 * 27) % 30941)) % 30941 = 2187)
  have h4 : (3 : ZMod 30941) ^ 15 = ((23224 : ℕ) : ZMod 30941) :=
    zpow_odd h3 rfl (by norm_num) (by norm_num : (3 * ((2187 * 2187) % 30941)) % 30941 = 23224)
  have h5 : (3 : ZMod 30941) ^ 30 = ((21605 : ℕ) : ZMod 30941) :=
    zpow_even h4 (by norm_num) (by norm_num : (23224 * 23224) % 30941 = 21605)
  have h6 : (3 : ZMod 30941) ^ 60 = ((99 : ℕ) : ZMod 30941) :=
    zpow_even h5 (by norm_num) (by norm_num : (21605 * 21605) % 30941 = 99)
  have h7 : (3 : ZMod 30941) ^ 120 = ((9801 : ℕ) : ZMod 30941) :=
    zpow_even h6 (by norm_num) (by norm_num : (99 * 99) % 30941 = 9801)
  have h8 : (3 : ZMod 30941) ^ 241 = ((25270 : ℕ) : ZMod 30941) :=
    zpow_odd h7 rfl (by norm_num) (by norm_num : (3 * ((9801 * 9801) % 30941)) % 30941 = 25270)
  have h9 : (3 : ZMod 30941) ^ 483 = ((6685 : ℕ) : ZMod 30941) :=
    zpow_odd h8 rfl (by norm_num) (by norm_num : (3 * ((25270 * 25270) % 30941)) % 30941 = 6685)
  have h10 : (3 : ZMod 30941) ^ 966 = ((10421 : ℕ) : ZMod 30941) :=
    zpow_even h9 (by norm_num) (by norm_num : (6685 * 6685) % 30941 = 10421)
  have h11 : (3 : ZMod 30941) ^ 1933 = ((13934 : ℕ) : ZMod 30941) :=
    zpow_odd h10 rfl (by norm_num) (by norm_num : (3 * ((10421 * 10421) % 30941)) % 30941 = 13934)
  have h12 : (3 : ZMod 30941) ^ 3867 = ((4743 : ℕ) : ZMod 30941) :=
    zpow_odd h11 rfl (by norm_num) (by norm_num : (3 * ((13934 * 13934) % 30941)) % 30941 = 4743)
  have h13 : (3 : ZMod 30941) ^ 7735 = ((5826 : ℕ) : ZMod 30941) :=
    zpow_odd h12 rfl (by norm_num) (by norm_num : (3 * ((4743 * 4743) % 30941)) % 30941 = 5826)
  have h14 : (3 : ZMod 30941) ^ 15470 = ((30940 : ℕ) : ZMod 30941) :=
    zpow_even h13 (by norm_num) (by norm_num : (5826 * 5826) % 30941 = 30940)
  intro heq
  rw [show (30941 - 1) / 2 = 15470 by norm_num, h14] at heq
  change ((30940 : ℕ) : ZMod 30941) = ((1 : ℕ) : ZMod 30941) at heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma not_dvd_of_factor_eq {b S0 S1 S2 S3 S4 S5 S6 p e k v r qf : ℕ}
    (hsig_prod : sigma 1 (b ^ 2) = S0 * S1 * S2 * S3 * S4 * S5 * S6)
    (hp : p.Prime) (hek : e = k) (hv : (p - 1) * v = p ^ (2 * k + 1) - 1)
    (hdiv : v = r * qf)
    (hslot : sigma 1 (p ^ (2 * e)) ∣ S0 * S1 * S2 * S3 * S4 * S5 * S6)
    (hbad : ¬ r ∣ sigma 1 (b ^ 2)) : False := by
  have hval : sigma 1 (p ^ (2 * e)) = v := by
    rw [hek]; exact sigma_prime_pow_val p (2 * k) v hp hv
  have hrd : r ∣ sigma 1 (p ^ (2 * e)) := by rw [hval, hdiv]; exact ⟨qf, rfl⟩
  exact hbad (hsig_prod.symm ▸ dvd_trans hrd hslot)

private lemma b2_gt_1e57 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hq_lo : 131357 ≤ q)
    (hb_prod : b = 7 ^ e7 * 13 ^ e13 * 17 ^ e17 * 19 ^ e19 * 23 ^ e23 * 83 ^ e83 * q ^ eq)
    (he7 : 6 ≤ e7) (he13 : 3 ≤ e13) (he17 : 2 ≤ e17) (he19 : 5 ≤ e19)
    (he23 : 2 ≤ e23) (he83 : 2 ≤ e83) (heq : 1 ≤ eq) : 10 ^ 57 < b ^ 2 := by
  have hq_pow : 131357 ≤ q ^ eq :=
    le_trans (by simpa using hq_lo) (Nat.pow_le_pow_right (by omega) heq)
  have hb_ge : 7 ^ 6 * 13 ^ 3 * 17 ^ 2 * 19 ^ 5 * 23 ^ 2 * 83 ^ 2 * 131357 ≤ b := by
    rw [hb_prod]
    exact mul_le_mul_7
      (Nat.pow_le_pow_right (by decide) he7)
      (Nat.pow_le_pow_right (by decide) he13)
      (Nat.pow_le_pow_right (by decide) he17)
      (Nat.pow_le_pow_right (by decide) he19)
      (Nat.pow_le_pow_right (by decide) he23)
      (Nat.pow_le_pow_right (by decide) he83)
      hq_pow
  have hb_gt : 8 * 10 ^ 28 < b := lt_of_lt_of_le (by norm_num) hb_ge
  calc 10 ^ 57 < (8 * 10 ^ 28) ^ 2 := by norm_num
    _ < b ^ 2 := Nat.pow_lt_pow_left hb_gt (by decide)

private lemma not_prime_of_even_gt2 {q k : ℕ} (hq : q.Prime) (hk : 2 ≤ k) (heq : q = 2 * k) : False := by
  rw [heq] at hq
  exact Nat.not_prime_mul (by decide) (by omega) hq


private lemma lb_7_6 {e7 : ℕ} (h : 6 ≤ e7) :
    16148168401 * 7 ^ (2 * e7) ≤ 13841287201 * sigma 1 (7 ^ (2 * e7)) :=
  lb_ge_factor prime_7 h (by norm_num)

private lemma lb_13_3 {e13 : ℕ} (h : 3 ≤ e13) :
    5229043 * 13 ^ (2 * e13) ≤ 4826809 * sigma 1 (13 ^ (2 * e13)) :=
  lb_ge_factor prime_13 h (by norm_num)

private lemma lb_13_5 {e13 : ℕ} (h : 5 ≤ e13) :
    149346699503 * 13 ^ (2 * e13) ≤ 137858491849 * sigma 1 (13 ^ (2 * e13)) :=
  lb_ge_factor prime_13 h (by norm_num)

private lemma lb_17_2 {e17 : ℕ} (h : 2 ≤ e17) :
    88741 * 17 ^ (2 * e17) ≤ 83521 * sigma 1 (17 ^ (2 * e17)) :=
  lb_ge_factor prime_17 h (by norm_num)

private lemma lb_17_3 {e17 : ℕ} (h : 3 ≤ e17) :
    25646167 * 17 ^ (2 * e17) ≤ 24137569 * sigma 1 (17 ^ (2 * e17)) :=
  lb_ge_factor prime_17 h (by norm_num)

private lemma lb_17_5 {e17 : ℕ} (h : 5 ≤ e17) :
    2141993519227 * 17 ^ (2 * e17) ≤ 2015993900449 * sigma 1 (17 ^ (2 * e17)) :=
  lb_ge_factor prime_17 h (by norm_num)

private lemma lb_19_5 {e19 : ℕ} (h : 5 ≤ e19) :
    6471681049901 * 19 ^ (2 * e19) ≤ 6131066257801 * sigma 1 (19 ^ (2 * e19)) :=
  lb_ge_factor prime_19 h (by norm_num)

private lemma lb_23_2 {e23 : ℕ} (h : 2 ≤ e23) :
    292561 * 23 ^ (2 * e23) ≤ 279841 * sigma 1 (23 ^ (2 * e23)) :=
  lb_ge_factor prime_23 h (by norm_num)

private lemma lb_23_5 {e23 : ℕ} (h : 5 ≤ e23) :
    43309534450633 * 23 ^ (2 * e23) ≤ 41426511213649 * sigma 1 (23 ^ (2 * e23)) :=
  lb_ge_factor prime_23 h (by norm_num)

private lemma lb_83_2 {e83 : ℕ} (h : 2 ≤ e83) :
    48037081 * 83 ^ (2 * e83) ≤ 47458321 * sigma 1 (83 ^ (2 * e83)) :=
  lb_ge_factor prime_83 h (by norm_num)

private lemma lb_83_5 {e83 : ℕ} (h : 5 ≤ e83) :
    15705261201683973613 * 83 ^ (2 * e83) ≤ 15516041187205853449 * sigma 1 (83 ^ (2 * e83)) :=
  lb_ge_factor prime_83 h (by norm_num)

private lemma ub_13_3 {e13 : ℕ} (h : e13 = 3) :
    sigma 1 (13 ^ (2 * e13)) * 4826809 ≤ 5229043 * 13 ^ (2 * e13) :=
  ub_eq_factor prime_13 h (by norm_num)

private lemma ub_17_2 {e17 : ℕ} (h : e17 = 2) :
    sigma 1 (17 ^ (2 * e17)) * 83521 ≤ 88741 * 17 ^ (2 * e17) :=
  ub_eq_factor prime_17 h (by norm_num)

private lemma ub_17_3 {e17 : ℕ} (h : e17 = 3) :
    sigma 1 (17 ^ (2 * e17)) * 24137569 ≤ 25646167 * 17 ^ (2 * e17) :=
  ub_eq_factor prime_17 h (by norm_num)

private lemma ub_23_2 {e23 : ℕ} (h : e23 = 2) :
    sigma 1 (23 ^ (2 * e23)) * 279841 ≤ 292561 * 23 ^ (2 * e23) :=
  ub_eq_factor prime_23 h (by norm_num)

private lemma ub_83_2 {e83 : ℕ} (h : e83 = 2) :
    sigma 1 (83 ^ (2 * e83)) * 47458321 ≤ 48037081 * 83 ^ (2 * e83) :=
  ub_eq_factor prime_83 h (by norm_num)

private lemma leaf_e13_3_e17_2_e23_5_e83_2 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : e13 = 3) (he17 : e17 = 2)
    (he19 : 5 ≤ e19) (he23 : 5 ≤ e23) (he83 : e83 = 2) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 133781
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_3 (by omega)) (lb_17_2 (by omega)) (lb_19_5 he19)
      (lb_23_5 he23) (lb_83_2 (by omega)) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_13_3 he13) (ub_17_2 he17) (ub_gen_factor 19 e19 prime_19)
      (ub_gen_factor 23 e23 prime_23) (ub_83_2 he83) (ub_q_factor hq (by decide) (by omega : 133782 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_3_e17_2_e23_5_e83_5 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : e13 = 3) (he17 : e17 = 2)
    (he19 : 5 ≤ e19) (he23 : 5 ≤ e23) (he83 : 5 ≤ e83) (heq1 : 1 ≤ eq) : False := by
  have hsplit : q ≤ 133785 ∨ q = 133786 ∨ 133787 ≤ q := by omega
  rcases hsplit with hqle | rfl | hqge
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_3 (by omega)) (lb_17_2 (by omega)) (lb_19_5 he19)
      (lb_23_5 he23) (lb_83_5 he83) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact not_prime_of_even_gt2 hq (by norm_num : 2 ≤ 66893) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_13_3 he13) (ub_17_2 he17) (ub_gen_factor 19 e19 prime_19)
      (ub_gen_factor 23 e23 prime_23) (ub_gen_factor 83 e83 prime_83) (ub_q_factor hq (by decide) hqge)
      (by norm_num) (by norm_num)

private lemma leaf_e13_3_e17_3_e23_2_e83_2 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : e13 = 3) (he17 : e17 = 3)
    (he19 : 5 ≤ e19) (he23 : e23 = 2) (he83 : e83 = 2) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 144333
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_3 (by omega)) (lb_17_3 (by omega)) (lb_19_5 he19)
      (lb_23_2 (by omega)) (lb_83_2 (by omega)) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_13_3 he13) (ub_17_3 he17) (ub_gen_factor 19 e19 prime_19)
      (ub_23_2 he23) (ub_83_2 he83) (ub_q_factor hq (by decide) (by omega : 144334 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_3_e17_3_e23_2_e83_5 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : e13 = 3) (he17 : e17 = 3)
    (he19 : 5 ≤ e19) (he23 : e23 = 2) (he83 : 5 ≤ e83) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 144338
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_3 (by omega)) (lb_17_3 (by omega)) (lb_19_5 he19)
      (lb_23_2 (by omega)) (lb_83_5 he83) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_13_3 he13) (ub_17_3 he17) (ub_gen_factor 19 e19 prime_19)
      (ub_23_2 he23) (ub_gen_factor 83 e83 prime_83) (ub_q_factor hq (by decide) (by omega : 144339 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_3_e17_3_e23_5_e83_2 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : e13 = 3) (he17 : e17 = 3)
    (he19 : 5 ≤ e19) (he23 : 5 ≤ e23) (he83 : e83 = 2) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 147644
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_3 (by omega)) (lb_17_3 (by omega)) (lb_19_5 he19)
      (lb_23_5 he23) (lb_83_2 (by omega)) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_13_3 he13) (ub_17_3 he17) (ub_gen_factor 19 e19 prime_19)
      (ub_gen_factor 23 e23 prime_23) (ub_83_2 he83) (ub_q_factor hq (by decide) (by omega : 147645 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_3_e17_3_e23_5_e83_5 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : e13 = 3) (he17 : e17 = 3)
    (he19 : 5 ≤ e19) (he23 : 5 ≤ e23) (he83 : 5 ≤ e83) (heq1 : 1 ≤ eq) : False := by
  have hsplit : q ≤ 147649 ∨ q = 147650 ∨ 147651 ≤ q := by omega
  rcases hsplit with hqle | rfl | hqge
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_3 (by omega)) (lb_17_3 (by omega)) (lb_19_5 he19)
      (lb_23_5 he23) (lb_83_5 he83) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact not_prime_of_even_gt2 hq (by norm_num : 2 ≤ 73825) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_13_3 he13) (ub_17_3 he17) (ub_gen_factor 19 e19 prime_19)
      (ub_gen_factor 23 e23 prime_23) (ub_gen_factor 83 e83 prime_83) (ub_q_factor hq (by decide) hqge)
      (by norm_num) (by norm_num)

private lemma leaf_e13_3_e17_5_e23_2_e83_2 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : e13 = 3) (he17 : 5 ≤ e17)
    (he19 : 5 ≤ e19) (he23 : e23 = 2) (he83 : e83 = 2) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 144384
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_3 (by omega)) (lb_17_5 he17) (lb_19_5 he19)
      (lb_23_2 (by omega)) (lb_83_2 (by omega)) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_13_3 he13) (ub_gen_factor 17 e17 prime_17) (ub_gen_factor 19 e19 prime_19)
      (ub_23_2 he23) (ub_83_2 he83) (ub_q_factor hq (by decide) (by omega : 144385 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_3_e17_5_e23_2_e83_5 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : e13 = 3) (he17 : 5 ≤ e17)
    (he19 : 5 ≤ e19) (he23 : e23 = 2) (he83 : 5 ≤ e83) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 144389
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_3 (by omega)) (lb_17_5 he17) (lb_19_5 he19)
      (lb_23_2 (by omega)) (lb_83_5 he83) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_13_3 he13) (ub_gen_factor 17 e17 prime_17) (ub_gen_factor 19 e19 prime_19)
      (ub_23_2 he23) (ub_gen_factor 83 e83 prime_83) (ub_q_factor hq (by decide) (by omega : 144390 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_3_e17_5_e23_5_e83_2 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : e13 = 3) (he17 : 5 ≤ e17)
    (he19 : 5 ≤ e19) (he23 : 5 ≤ e23) (he83 : e83 = 2) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 147697
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_3 (by omega)) (lb_17_5 he17) (lb_19_5 he19)
      (lb_23_5 he23) (lb_83_2 (by omega)) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_13_3 he13) (ub_gen_factor 17 e17 prime_17) (ub_gen_factor 19 e19 prime_19)
      (ub_gen_factor 23 e23 prime_23) (ub_83_2 he83) (ub_q_factor hq (by decide) (by omega : 147698 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_3_e17_5_e23_5_e83_5 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : e13 = 3) (he17 : 5 ≤ e17)
    (he19 : 5 ≤ e19) (he23 : 5 ≤ e23) (he83 : 5 ≤ e83) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 147703
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_3 (by omega)) (lb_17_5 he17) (lb_19_5 he19)
      (lb_23_5 he23) (lb_83_5 he83) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_13_3 he13) (ub_gen_factor 17 e17 prime_17) (ub_gen_factor 19 e19 prime_19)
      (ub_gen_factor 23 e23 prime_23) (ub_gen_factor 83 e83 prime_83) (ub_q_factor hq (by decide) (by omega : 147704 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_5_e17_2_e23_5_e83_2 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : 5 ≤ e13) (he17 : e17 = 2)
    (he19 : 5 ≤ e19) (he23 : 5 ≤ e23) (he83 : e83 = 2) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 134067
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_5 he13) (lb_17_2 (by omega)) (lb_19_5 he19)
      (lb_23_5 he23) (lb_83_2 (by omega)) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_gen_factor 13 e13 prime_13) (ub_17_2 he17) (ub_gen_factor 19 e19 prime_19)
      (ub_gen_factor 23 e23 prime_23) (ub_83_2 he83) (ub_q_factor hq (by decide) (by omega : 134068 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_5_e17_2_e23_5_e83_5 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : 5 ≤ e13) (he17 : e17 = 2)
    (he19 : 5 ≤ e19) (he23 : 5 ≤ e23) (he83 : 5 ≤ e83) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 134071
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_5 he13) (lb_17_2 (by omega)) (lb_19_5 he19)
      (lb_23_5 he23) (lb_83_5 he83) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_gen_factor 13 e13 prime_13) (ub_17_2 he17) (ub_gen_factor 19 e19 prime_19)
      (ub_gen_factor 23 e23 prime_23) (ub_gen_factor 83 e83 prime_83) (ub_q_factor hq (by decide) (by omega : 134072 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_5_e17_3_e23_2_e83_2 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : 5 ≤ e13) (he17 : e17 = 3)
    (he19 : 5 ≤ e19) (he23 : e23 = 2) (he83 : e83 = 2) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 144666
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_5 he13) (lb_17_3 (by omega)) (lb_19_5 he19)
      (lb_23_2 (by omega)) (lb_83_2 (by omega)) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_gen_factor 13 e13 prime_13) (ub_17_3 he17) (ub_gen_factor 19 e19 prime_19)
      (ub_23_2 he23) (ub_83_2 he83) (ub_q_factor hq (by decide) (by omega : 144667 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_5_e17_3_e23_2_e83_5 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : 5 ≤ e13) (he17 : e17 = 3)
    (he19 : 5 ≤ e19) (he23 : e23 = 2) (he83 : 5 ≤ e83) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 144671
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_5 he13) (lb_17_3 (by omega)) (lb_19_5 he19)
      (lb_23_2 (by omega)) (lb_83_5 he83) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_gen_factor 13 e13 prime_13) (ub_17_3 he17) (ub_gen_factor 19 e19 prime_19)
      (ub_23_2 he23) (ub_gen_factor 83 e83 prime_83) (ub_q_factor hq (by decide) (by omega : 144672 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_5_e17_3_e23_5_e83_2 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : 5 ≤ e13) (he17 : e17 = 3)
    (he19 : 5 ≤ e19) (he23 : 5 ≤ e23) (he83 : e83 = 2) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 147992
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_5 he13) (lb_17_3 (by omega)) (lb_19_5 he19)
      (lb_23_5 he23) (lb_83_2 (by omega)) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_gen_factor 13 e13 prime_13) (ub_17_3 he17) (ub_gen_factor 19 e19 prime_19)
      (ub_gen_factor 23 e23 prime_23) (ub_83_2 he83) (ub_q_factor hq (by decide) (by omega : 147993 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_5_e17_3_e23_5_e83_5 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : 5 ≤ e13) (he17 : e17 = 3)
    (he19 : 5 ≤ e19) (he23 : 5 ≤ e23) (he83 : 5 ≤ e83) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 147998
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_5 he13) (lb_17_3 (by omega)) (lb_19_5 he19)
      (lb_23_5 he23) (lb_83_5 he83) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_gen_factor 13 e13 prime_13) (ub_17_3 he17) (ub_gen_factor 19 e19 prime_19)
      (ub_gen_factor 23 e23 prime_23) (ub_gen_factor 83 e83 prime_83) (ub_q_factor hq (by decide) (by omega : 147999 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_5_e17_5_e23_2_e83_2 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : 5 ≤ e13) (he17 : 5 ≤ e17)
    (he19 : 5 ≤ e19) (he23 : e23 = 2) (he83 : e83 = 2) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 144717
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_5 he13) (lb_17_5 he17) (lb_19_5 he19)
      (lb_23_2 (by omega)) (lb_83_2 (by omega)) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_gen_factor 13 e13 prime_13) (ub_gen_factor 17 e17 prime_17) (ub_gen_factor 19 e19 prime_19)
      (ub_23_2 he23) (ub_83_2 he83) (ub_q_factor hq (by decide) (by omega : 144718 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_5_e17_5_e23_2_e83_5 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : 5 ≤ e13) (he17 : 5 ≤ e17)
    (he19 : 5 ≤ e19) (he23 : e23 = 2) (he83 : 5 ≤ e83) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 144722
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_5 he13) (lb_17_5 he17) (lb_19_5 he19)
      (lb_23_2 (by omega)) (lb_83_5 he83) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_gen_factor 13 e13 prime_13) (ub_gen_factor 17 e17 prime_17) (ub_gen_factor 19 e19 prime_19)
      (ub_23_2 he23) (ub_gen_factor 83 e83 prime_83) (ub_q_factor hq (by decide) (by omega : 144723 ≤ q))
      (by norm_num) (by norm_num)

private lemma leaf_e13_5_e17_5_e23_5_e83_2 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : 5 ≤ e13) (he17 : 5 ≤ e17)
    (he19 : 5 ≤ e19) (he23 : 5 ≤ e23) (he83 : e83 = 2) (heq1 : 1 ≤ eq) : False := by
  have hsplit : q ≤ 148045 ∨ q = 148046 ∨ 148047 ≤ q := by omega
  rcases hsplit with hqle | rfl | hqge
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_5 he13) (lb_17_5 he17) (lb_19_5 he19)
      (lb_23_5 he23) (lb_83_2 (by omega)) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact not_prime_of_even_gt2 hq (by norm_num : 2 ≤ 74023) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_gen_factor 13 e13 prime_13) (ub_gen_factor 17 e17 prime_17) (ub_gen_factor 19 e19 prime_19)
      (ub_gen_factor 23 e23 prime_23) (ub_83_2 he83) (ub_q_factor hq (by decide) hqge)
      (by norm_num) (by norm_num)

private lemma leaf_e13_5_e17_5_e23_5_e83_5 {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2_ge : 10 ^ 57 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)))
    (he7 : 6 ≤ e7) (he13 : 5 ≤ e13) (he17 : 5 ≤ e17)
    (he19 : 5 ≤ e19) (he23 : 5 ≤ e23) (he83 : 5 ≤ e83) (heq1 : 1 ≤ eq) : False := by
  by_cases hqle : q ≤ 148051
  · exact elim_lb_7 hb0 heq hb2_prod hsig_prod
      (lb_7_6 he7) (lb_13_5 he13) (lb_17_5 he17) (lb_19_5 he19)
      (lb_23_5 he23) (lb_83_5 he83) (lb_q_factor hq heq1 hqle)
      (by norm_num) (by norm_num)
  · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
      (ub_gen_factor 7 e7 prime_7) (ub_gen_factor 13 e13 prime_13) (ub_gen_factor 17 e17 prime_17) (ub_gen_factor 19 e19 prime_19)
      (ub_gen_factor 23 e23 prime_23) (ub_gen_factor 83 e83 prime_83) (ub_q_factor hq (by decide) (by omega : 148052 ≤ q))
      (by norm_num) (by norm_num)

private lemma solve_with_exps {b q e7 e13 e17 e19 e23 e83 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (hq_lo : 131357 ≤ q)
    (h7b : 7 ∣ b) (h19b : 19 ∣ b)
    (hb_prod : b = 7 ^ e7 * 13 ^ e13 * 17 ^ e17 * 19 ^ e19 * 23 ^ e23 * 83 ^ e83 * q ^ eq)
    (he7_2 : 2 ≤ e7) (he13_2 : 2 ≤ e13) (he17_2 : 2 ≤ e17)
    (he19_2 : 2 ≤ e19) (he23_2 : 2 ≤ e23) (he83_1 : 1 ≤ e83) (heq_1 : 1 ≤ eq)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) : False := by
  have hb2_prod : b ^ 2 =
      7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      23 ^ (2 * e23) * 83 ^ (2 * e83) * q ^ (2 * eq) := by
    rw [hb_prod]; ring
  have hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) * sigma 1 (83 ^ (2 * e83)) *
      sigma 1 (q ^ (2 * eq)) := by
    rw [hb2_prod]; exact sigma_prod_7 hq (by omega)
  have hns3 : ¬ 3 ∣ sigma 1 (b ^ 2) := not_dvd_sigma_3 hb0 heq
  have hns7 : ¬ 7 ∣ sigma 1 (b ^ 2) := not_dvd_sigma_of_dvd_b hb0 prime_7 h7b heq
  have hns19 : ¬ 19 ∣ sigma 1 (b ^ 2) := not_dvd_sigma_of_dvd_b hb0 prime_19 h19b heq
  have hns29 : ¬ 29 ∣ sigma 1 (b ^ 2) :=
    not_dvd_sigma_euler3 29 (by norm_num) (by decide) hb0 heq euler_bad_29
  have hns151 : ¬ 151 ∣ sigma 1 (b ^ 2) :=
    not_dvd_sigma_euler3 151 (by norm_num) (by decide) hb0 heq euler_bad_151
  have hns701 : ¬ 701 ∣ sigma 1 (b ^ 2) :=
    not_dvd_sigma_euler3 701 (by norm_num) (by decide) hb0 heq euler_bad_701
  have hns1123 : ¬ 1123 ∣ sigma 1 (b ^ 2) :=
    not_dvd_sigma_euler3 1123 (by norm_num) (by decide) hb0 heq euler_bad_1123
  have hns2801 : ¬ 2801 ∣ sigma 1 (b ^ 2) :=
    not_dvd_sigma_euler3 2801 (by norm_num) (by decide) hb0 heq euler_bad_2801
  have hns30941 : ¬ 30941 ∣ sigma 1 (b ^ 2) :=
    not_dvd_sigma_euler3 30941 (by norm_num) (by decide) hb0 heq euler_bad_30941
  have hd7 : sigma 1 (7 ^ (2 * e7)) ∣ sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) *
      sigma 1 (17 ^ (2 * e17)) * sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) *
      sigma 1 (83 ^ (2 * e83)) * sigma 1 (q ^ (2 * eq)) := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _
  have hd13 : sigma 1 (13 ^ (2 * e13)) ∣ sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) *
      sigma 1 (17 ^ (2 * e17)) * sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) *
      sigma 1 (83 ^ (2 * e83)) * sigma 1 (q ^ (2 * eq)) := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
  have hd17 : sigma 1 (17 ^ (2 * e17)) ∣ sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) *
      sigma 1 (17 ^ (2 * e17)) * sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) *
      sigma 1 (83 ^ (2 * e83)) * sigma 1 (q ^ (2 * eq)) := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
  have hd19 : sigma 1 (19 ^ (2 * e19)) ∣ sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) *
      sigma 1 (17 ^ (2 * e17)) * sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) *
      sigma 1 (83 ^ (2 * e83)) * sigma 1 (q ^ (2 * eq)) := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have hd23 : sigma 1 (23 ^ (2 * e23)) ∣ sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) *
      sigma 1 (17 ^ (2 * e17)) * sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) *
      sigma 1 (83 ^ (2 * e83)) * sigma 1 (q ^ (2 * eq)) := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hd83 : sigma 1 (83 ^ (2 * e83)) ∣ sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) *
      sigma 1 (17 ^ (2 * e17)) * sigma 1 (19 ^ (2 * e19)) * sigma 1 (23 ^ (2 * e23)) *
      sigma 1 (83 ^ (2 * e83)) * sigma 1 (q ^ (2 * eq)) := by
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he7_6 : 6 ≤ e7 := by
    by_contra hlt
    have hc : e7 = 2 ∨ e7 = 3 ∨ e7 = 4 ∨ e7 = 5 := by omega
    rcases hc with h | h | h | h
    · exact not_dvd_of_factor_eq hsig_prod prime_7 h (by norm_num : 6 * 2801 = 7 ^ 5 - 1) (by norm_num : 2801 = 2801 * 1) hd7 hns2801
    · exact not_dvd_of_factor_eq hsig_prod prime_7 h (by norm_num : 6 * 137257 = 7 ^ 7 - 1) (by norm_num : 137257 = 29 * 4733) hd7 hns29
    · exact not_dvd_of_factor_eq hsig_prod prime_7 h (by norm_num : 6 * 6725601 = 7 ^ 9 - 1) (by norm_num : 6725601 = 3 * 2241867) hd7 hns3
    · exact not_dvd_of_factor_eq hsig_prod prime_7 h (by norm_num : 6 * 329554457 = 7 ^ 11 - 1) (by norm_num : 329554457 = 1123 * 293459) hd7 hns1123
  have he13_ne2 : e13 ≠ 2 := fun h =>
    not_dvd_of_factor_eq hsig_prod prime_13 h (by norm_num : 12 * 30941 = 13 ^ 5 - 1) (by norm_num : 30941 = 30941 * 1) hd13 hns30941
  have he13_ne4 : e13 ≠ 4 := fun h =>
    not_dvd_of_factor_eq hsig_prod prime_13 h (by norm_num : 12 * 883708281 = 13 ^ 9 - 1) (by norm_num : 883708281 = 3 * 294569427) hd13 hns3
  have he13_3 : 3 ≤ e13 := by omega
  have he17_ne4 : e17 ≠ 4 := fun h =>
    not_dvd_of_factor_eq hsig_prod prime_17 h (by norm_num : 16 * 7411742281 = 17 ^ 9 - 1) (by norm_num : 7411742281 = 19 * 390091699) hd17 hns19
  have he19_5 : 5 ≤ e19 := by
    by_contra hlt
    have hc : e19 = 2 ∨ e19 = 3 ∨ e19 = 4 := by omega
    rcases hc with h | h | h
    · exact not_dvd_of_factor_eq hsig_prod prime_19 h (by norm_num : 18 * 137561 = 19 ^ 5 - 1) (by norm_num : 137561 = 151 * 911) hd19 hns151
    · exact not_dvd_of_factor_eq hsig_prod prime_19 h (by norm_num : 18 * 49659541 = 19 ^ 7 - 1) (by norm_num : 49659541 = 701 * 70841) hd19 hns701
    · exact not_dvd_of_factor_eq hsig_prod prime_19 h (by norm_num : 18 * 17927094321 = 19 ^ 9 - 1) (by norm_num : 17927094321 = 3 * 5975698107) hd19 hns3
  have he23_ne3 : e23 ≠ 3 := fun h =>
    not_dvd_of_factor_eq hsig_prod prime_23 h (by norm_num : 22 * 154764793 = 23 ^ 7 - 1) (by norm_num : 154764793 = 29 * 5336717) hd23 hns29
  have he23_ne4 : e23 ≠ 4 := fun h =>
    not_dvd_of_factor_eq hsig_prod prime_23 h (by norm_num : 22 * 81870575521 = 23 ^ 9 - 1) (by norm_num : 81870575521 = 7 * 11695796503) hd23 hns7
  have he83_ne1 : e83 ≠ 1 := fun h =>
    not_dvd_of_factor_eq hsig_prod prime_83 h (by norm_num : 82 * 6973 = 83 ^ 3 - 1) (by norm_num : 6973 = 19 * 367) hd83 hns19
  have he83_ne3 : e83 ≠ 3 := fun h =>
    not_dvd_of_factor_eq hsig_prod prime_83 h (by norm_num : 82 * 330927451093 = 83 ^ 7 - 1) (by norm_num : 330927451093 = 29 * 11411291417) hd83 hns29
  have he83_ne4 : e83 ≠ 4 := fun h =>
    not_dvd_of_factor_eq hsig_prod prime_83 h (by norm_num : 82 * 2279759210579761 = 83 ^ 9 - 1) (by norm_num : 2279759210579761 = 19 * 119987326872619) hd83 hns19
  have he83_2 : 2 ≤ e83 := by omega
  have hb2_ge : 10 ^ 57 < b ^ 2 :=
    b2_gt_1e57 hq_lo hb_prod he7_6 he13_3 he17_2 he19_5 he23_2 he83_2 heq_1
  have h13_cases : e13 = 3 ∨ 5 ≤ e13 := by omega
  have h17_cases : e17 = 2 ∨ e17 = 3 ∨ 5 ≤ e17 := by omega
  have h23_cases : e23 = 2 ∨ 5 ≤ e23 := by omega
  have h83_cases : e83 = 2 ∨ 5 ≤ e83 := by omega
  rcases h17_cases with he17 | he17 | he17
  · rcases h23_cases with he23 | he23
    · exact elim_ub_7 hb0 heq hb2_ge hb2_prod hsig_prod
        (ub_gen_factor 7 e7 prime_7) (ub_gen_factor 13 e13 prime_13) (ub_17_2 he17)
        (ub_gen_factor 19 e19 prime_19) (ub_23_2 he23) (ub_gen_factor 83 e83 prime_83)
        (ub_q_factor hq (by decide) hq_lo) (by norm_num) (by norm_num)
    · rcases h13_cases with he13 | he13 <;> rcases h83_cases with he83 | he83
      · exact leaf_e13_3_e17_2_e23_5_e83_2 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
      · exact leaf_e13_3_e17_2_e23_5_e83_5 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
      · exact leaf_e13_5_e17_2_e23_5_e83_2 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
      · exact leaf_e13_5_e17_2_e23_5_e83_5 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
  · rcases h13_cases with he13 | he13 <;> rcases h23_cases with he23 | he23 <;> rcases h83_cases with he83 | he83
    · exact leaf_e13_3_e17_3_e23_2_e83_2 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_3_e17_3_e23_2_e83_5 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_3_e17_3_e23_5_e83_2 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_3_e17_3_e23_5_e83_5 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_5_e17_3_e23_2_e83_2 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_5_e17_3_e23_2_e83_5 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_5_e17_3_e23_5_e83_2 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_5_e17_3_e23_5_e83_5 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
  · rcases h13_cases with he13 | he13 <;> rcases h23_cases with he23 | he23 <;> rcases h83_cases with he83 | he83
    · exact leaf_e13_3_e17_5_e23_2_e83_2 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_3_e17_5_e23_2_e83_5 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_3_e17_5_e23_5_e83_2 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_3_e17_5_e23_5_e83_5 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_5_e17_5_e23_2_e83_2 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_5_e17_5_e23_2_e83_5 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_5_e17_5_e23_5_e83_2 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1
    · exact leaf_e13_5_e17_5_e23_5_e83_5 hb0 hq heq hb2_ge hb2_prod hsig_prod he7_6 he13 he17 he19_5 he23 he83 heq_1

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro b q hodd _ _ _ h49 _ h169 h289 h361 h529 hq hq_lo _ hqd hpf _ heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_prod := b_prod_7 hb0 (lt_of_lt_of_le (by decide) hq_lo) hpf
  have h7b : 7 ∣ b := dvd_trans (by decide : 7 ∣ 49) h49
  have h19b : 19 ∣ b := dvd_trans (by decide : 19 ∣ 361) h361
  have h83d : 83 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
  have he7_2 : 2 ≤ b.factorization 7 := (prime_7.pow_dvd_iff_le_factorization hb0).mp (by simpa using h49)
  have he13_2 : 2 ≤ b.factorization 13 := (prime_13.pow_dvd_iff_le_factorization hb0).mp (by simpa using h169)
  have he17_2 : 2 ≤ b.factorization 17 := (prime_17.pow_dvd_iff_le_factorization hb0).mp (by simpa using h289)
  have he19_2 : 2 ≤ b.factorization 19 := (prime_19.pow_dvd_iff_le_factorization hb0).mp (by simpa using h361)
  have he23_2 : 2 ≤ b.factorization 23 := (prime_23.pow_dvd_iff_le_factorization hb0).mp (by simpa using h529)
  have he83_1 : 1 ≤ b.factorization 83 := (prime_83.pow_dvd_iff_le_factorization hb0).mp (by simpa using h83d)
  have heq_1 : 1 ≤ b.factorization q := (hq.pow_dvd_iff_le_factorization hb0).mp (by simpa using hqd)
  exact solve_with_exps hb0 hq hq_lo h7b h19b hb_prod he7_2 he13_2 he17_2 he19_2 he23_2 he83_1 heq_1 heq

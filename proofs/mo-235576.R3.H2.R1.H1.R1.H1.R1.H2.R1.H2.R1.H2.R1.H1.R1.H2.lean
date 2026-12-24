import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step mo-235576.R3.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @jaltez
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

private lemma not_dvd_sigma_5 {b : ℕ} (hb0 : b ≠ 0)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) : ¬ 5 ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have hmod : (3 * (b % 5) ^ 2) % 5 = 1 := by
    have h1 : 3 * b ^ 2 = 10 * k + 1 := by omega
    have h2 : (3 * b ^ 2) % 5 = 1 := by omega
    rw [Nat.mul_mod, Nat.pow_mod] at h2
    simpa [Nat.mul_mod] using h2
  have hlt : b % 5 < 5 := Nat.mod_lt b (by decide)
  have hcases : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] at hmod <;> norm_num at hmod

private lemma euler_bad_151 : (3 : ZMod 151) ^ 75 ≠ 1 := by
  have p2 : (3 : ZMod 151) ^ 2 = 9 := by decide
  have p4 : (3 : ZMod 151) ^ 4 = 81 := by rw [show 4 = 2 + 2 by rfl, pow_add, p2]; decide
  have p8 : (3 : ZMod 151) ^ 8 = 68 := by rw [show 8 = 4 + 4 by rfl, pow_add, p4]; decide
  have p16 : (3 : ZMod 151) ^ 16 = 94 := by rw [show 16 = 8 + 8 by rfl, pow_add, p8]; decide
  have p32 : (3 : ZMod 151) ^ 32 = 78 := by rw [show 32 = 16 + 16 by rfl, pow_add, p16]; decide
  have p64 : (3 : ZMod 151) ^ 64 = 44 := by rw [show 64 = 32 + 32 by rfl, pow_add, p32]; decide
  have hval : (3 : ZMod 151) ^ 75 = 150 := by
    rw [show 75 = 64 + 8 + 2 + 1 by rfl, pow_add, pow_add, pow_add, p64, p8, p2, pow_one]
    decide
  rw [hval]
  decide

private lemma zmod_151_self : (151 : ZMod 151) = 0 := by decide

private lemma not_dvd_sigma_151 {b : ℕ} (hb0 : b ≠ 0)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) : ¬ 151 ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have h151p : Nat.Prime 151 := by decide
  have : Fact (Nat.Prime 151) := ⟨h151p⟩
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have hnat : 3 * b ^ 2 = 1 + 151 * (2 * k) := by omega
  have h3b : (3 : ZMod 151) * (b : ZMod 151) ^ 2 = 1 := by
    have hz := congrArg (Nat.cast : ℕ → ZMod 151) hnat
    push_cast at hz
    rw [zmod_151_self, zero_mul, add_zero] at hz
    exact hz
  have hbz : (b : ZMod 151) ≠ 0 := fun hb => by rw [hb] at h3b; simp at h3b
  have hflt : (b : ZMod 151) ^ 150 = 1 := ZMod.pow_card_sub_one_eq_one hbz
  have hpow := congrArg (fun x : ZMod 151 => x ^ 75) h3b
  rw [mul_pow, ← pow_mul, show 2 * 75 = 150 by rfl, hflt, mul_one, one_pow] at hpow
  exact euler_bad_151 hpow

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
    (hDpos : 0 < D) (hbound : b ^ 2 * N ≤ sigma 1 (b ^ 2) * D)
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

private lemma prime_pow_coprime {p r a c : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    Nat.Coprime (p ^ a) (r ^ c) :=
  ((Nat.coprime_primes hp hr).mpr hne).pow a c

private lemma sigma_prod_7 {q e7 e13 e17 e19 e31 e43 eq : ℕ}
    (hq : q.Prime) (hq_gt : 43 < q) :
    sigma 1 (7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
        31 ^ (2 * e31) * 43 ^ (2 * e43) * q ^ (2 * eq)) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (31 ^ (2 * e31)) * sigma 1 (43 ^ (2 * e43)) *
      sigma 1 (q ^ (2 * eq)) := by
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp31 : Nat.Prime 31 := by decide
  have hp43 : Nat.Prime 43 := by decide
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have c6 : Nat.Coprime (7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) *
      19 ^ (2 * e19) * 31 ^ (2 * e31) * 43 ^ (2 * e43)) (q ^ (2 * eq)) := by
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime hp43 hq (by omega))
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime hp31 hq (by omega))
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime hp19 hq (by omega))
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime hp17 hq (by omega))
    exact Nat.Coprime.mul_left (prime_pow_coprime hp7 hq (by omega)) (prime_pow_coprime hp13 hq (by omega))
  have c5 : Nat.Coprime (7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) *
      19 ^ (2 * e19) * 31 ^ (2 * e31)) (43 ^ (2 * e43)) := by
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime hp31 hp43 (by decide))
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime hp19 hp43 (by decide))
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime hp17 hp43 (by decide))
    exact Nat.Coprime.mul_left (prime_pow_coprime hp7 hp43 (by decide)) (prime_pow_coprime hp13 hp43 (by decide))
  have c4 : Nat.Coprime (7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) *
      19 ^ (2 * e19)) (31 ^ (2 * e31)) := by
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime hp19 hp31 (by decide))
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime hp17 hp31 (by decide))
    exact Nat.Coprime.mul_left (prime_pow_coprime hp7 hp31 (by decide)) (prime_pow_coprime hp13 hp31 (by decide))
  have c3 : Nat.Coprime (7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17)) (19 ^ (2 * e19)) := by
    refine Nat.Coprime.mul_left ?_ (prime_pow_coprime hp17 hp19 (by decide))
    exact Nat.Coprime.mul_left (prime_pow_coprime hp7 hp19 (by decide)) (prime_pow_coprime hp13 hp19 (by decide))
  have c2 : Nat.Coprime (7 ^ (2 * e7) * 13 ^ (2 * e13)) (17 ^ (2 * e17)) :=
    Nat.Coprime.mul_left (prime_pow_coprime hp7 hp17 (by decide)) (prime_pow_coprime hp13 hp17 (by decide))
  have c1 : Nat.Coprime (7 ^ (2 * e7)) (13 ^ (2 * e13)) := prime_pow_coprime hp7 hp13 (by decide)
  rw [hm.map_mul_of_coprime c6, hm.map_mul_of_coprime c5, hm.map_mul_of_coprime c4,
      hm.map_mul_of_coprime c3, hm.map_mul_of_coprime c2, hm.map_mul_of_coprime c1]

private lemma b_prod_7 {b q : ℕ} (hb0 : b ≠ 0) (hq_gt : 43 < q)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, 43, q} : Finset ℕ)) :
    b = 7 ^ b.factorization 7 * 13 ^ b.factorization 13 * 17 ^ b.factorization 17 *
        19 ^ b.factorization 19 * 31 ^ b.factorization 31 * 43 ^ b.factorization 43 *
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

private lemma force_e7_ge {b q e7 e13 e17 e19 e31 e43 eq A v : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (hb2_ge : 10 ^ 24 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      31 ^ (2 * e31) * 43 ^ (2 * e43) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (31 ^ (2 * e31)) * sigma 1 (43 ^ (2 * e43)) *
      sigma 1 (q ^ (2 * eq)))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hv : 6 * v = 7 ^ (2 * A + 1) - 1)
    (hgap : 2 * (v * 13 * 17 * 19 * 31 * 43 * q) < 3 * (7 ^ (2 * A) * 12 * 16 * 18 * 30 * 42 * (q - 1)))
    (hM : 7 ^ (2 * A) * 12 * 16 * 18 * 30 * 42 * (q - 1) ≤ 10 ^ 24) : A + 1 ≤ e7 := by
  by_contra hlt
  have h0 := sigma_prime_pow_mono 7 (2 * e7) (2 * A) (by decide) (by omega)
  rw [sigma_prime_pow_val 7 (2 * A) v (by decide) hv] at h0
  have hmul := mul_le_mul_7 h0
    (sigma_prime_pow_mul_sub_le 13 (2 * e13) (by decide))
    (sigma_prime_pow_mul_sub_le 17 (2 * e17) (by decide))
    (sigma_prime_pow_mul_sub_le 19 (2 * e19) (by decide))
    (sigma_prime_pow_mul_sub_le 31 (2 * e31) (by decide))
    (sigma_prime_pow_mul_sub_le 43 (2 * e43) (by decide))
    (sigma_prime_pow_mul_sub_le q (2 * eq) hq)
  have hbound : sigma 1 (b ^ 2) * (7 ^ (2 * A) * 12 * 16 * 18 * 30 * 42 * (q - 1)) ≤
      b ^ 2 * (v * 13 * 17 * 19 * 31 * 43 * q) := by
    calc sigma 1 (b ^ 2) * (7 ^ (2 * A) * 12 * 16 * 18 * 30 * 42 * (q - 1))
        = (sigma 1 (7 ^ (2 * e7)) * 7 ^ (2 * A)) * (sigma 1 (13 ^ (2 * e13)) * (13 - 1)) *
          (sigma 1 (17 ^ (2 * e17)) * (17 - 1)) * (sigma 1 (19 ^ (2 * e19)) * (19 - 1)) *
          (sigma 1 (31 ^ (2 * e31)) * (31 - 1)) * (sigma 1 (43 ^ (2 * e43)) * (43 - 1)) *
          (sigma 1 (q ^ (2 * eq)) * (q - 1)) := by rw [hsig_prod]; ring
      _ ≤ _ := hmul
      _ = b ^ 2 * (v * 13 * 17 * 19 * 31 * 43 * q) := by rw [hb2_prod]; ring
  exact contradict_of_upper_bound hb0 heq (lt_of_le_of_lt hM hb2_ge) hbound hgap

private lemma force_e13_ge {b q e7 e13 e17 e19 e31 e43 eq A v : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (hb2_ge : 10 ^ 24 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      31 ^ (2 * e31) * 43 ^ (2 * e43) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (31 ^ (2 * e31)) * sigma 1 (43 ^ (2 * e43)) *
      sigma 1 (q ^ (2 * eq)))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hv : 12 * v = 13 ^ (2 * A + 1) - 1)
    (hgap : 2 * (7 * v * 17 * 19 * 31 * 43 * q) < 3 * (6 * 13 ^ (2 * A) * 16 * 18 * 30 * 42 * (q - 1)))
    (hM : 6 * 13 ^ (2 * A) * 16 * 18 * 30 * 42 * (q - 1) ≤ 10 ^ 24) : A + 1 ≤ e13 := by
  by_contra hlt
  have h1 := sigma_prime_pow_mono 13 (2 * e13) (2 * A) (by decide) (by omega)
  rw [sigma_prime_pow_val 13 (2 * A) v (by decide) hv] at h1
  have hmul := mul_le_mul_7
    (sigma_prime_pow_mul_sub_le 7 (2 * e7) (by decide)) h1
    (sigma_prime_pow_mul_sub_le 17 (2 * e17) (by decide))
    (sigma_prime_pow_mul_sub_le 19 (2 * e19) (by decide))
    (sigma_prime_pow_mul_sub_le 31 (2 * e31) (by decide))
    (sigma_prime_pow_mul_sub_le 43 (2 * e43) (by decide))
    (sigma_prime_pow_mul_sub_le q (2 * eq) hq)
  have hbound : sigma 1 (b ^ 2) * (6 * 13 ^ (2 * A) * 16 * 18 * 30 * 42 * (q - 1)) ≤
      b ^ 2 * (7 * v * 17 * 19 * 31 * 43 * q) := by
    calc sigma 1 (b ^ 2) * (6 * 13 ^ (2 * A) * 16 * 18 * 30 * 42 * (q - 1))
        = (sigma 1 (7 ^ (2 * e7)) * (7 - 1)) * (sigma 1 (13 ^ (2 * e13)) * 13 ^ (2 * A)) *
          (sigma 1 (17 ^ (2 * e17)) * (17 - 1)) * (sigma 1 (19 ^ (2 * e19)) * (19 - 1)) *
          (sigma 1 (31 ^ (2 * e31)) * (31 - 1)) * (sigma 1 (43 ^ (2 * e43)) * (43 - 1)) *
          (sigma 1 (q ^ (2 * eq)) * (q - 1)) := by rw [hsig_prod]; ring
      _ ≤ _ := hmul
      _ = b ^ 2 * (7 * v * 17 * 19 * 31 * 43 * q) := by rw [hb2_prod]; ring
  exact contradict_of_upper_bound hb0 heq (lt_of_le_of_lt hM hb2_ge) hbound hgap

private lemma force_e17_ge {b q e7 e13 e17 e19 e31 e43 eq A v : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (hb2_ge : 10 ^ 24 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      31 ^ (2 * e31) * 43 ^ (2 * e43) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (31 ^ (2 * e31)) * sigma 1 (43 ^ (2 * e43)) *
      sigma 1 (q ^ (2 * eq)))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hv : 16 * v = 17 ^ (2 * A + 1) - 1)
    (hgap : 2 * (7 * 13 * v * 19 * 31 * 43 * q) < 3 * (6 * 12 * 17 ^ (2 * A) * 18 * 30 * 42 * (q - 1)))
    (hM : 6 * 12 * 17 ^ (2 * A) * 18 * 30 * 42 * (q - 1) ≤ 10 ^ 24) : A + 1 ≤ e17 := by
  by_contra hlt
  have h2 := sigma_prime_pow_mono 17 (2 * e17) (2 * A) (by decide) (by omega)
  rw [sigma_prime_pow_val 17 (2 * A) v (by decide) hv] at h2
  have hmul := mul_le_mul_7
    (sigma_prime_pow_mul_sub_le 7 (2 * e7) (by decide))
    (sigma_prime_pow_mul_sub_le 13 (2 * e13) (by decide)) h2
    (sigma_prime_pow_mul_sub_le 19 (2 * e19) (by decide))
    (sigma_prime_pow_mul_sub_le 31 (2 * e31) (by decide))
    (sigma_prime_pow_mul_sub_le 43 (2 * e43) (by decide))
    (sigma_prime_pow_mul_sub_le q (2 * eq) hq)
  have hbound : sigma 1 (b ^ 2) * (6 * 12 * 17 ^ (2 * A) * 18 * 30 * 42 * (q - 1)) ≤
      b ^ 2 * (7 * 13 * v * 19 * 31 * 43 * q) := by
    calc sigma 1 (b ^ 2) * (6 * 12 * 17 ^ (2 * A) * 18 * 30 * 42 * (q - 1))
        = (sigma 1 (7 ^ (2 * e7)) * (7 - 1)) * (sigma 1 (13 ^ (2 * e13)) * (13 - 1)) *
          (sigma 1 (17 ^ (2 * e17)) * 17 ^ (2 * A)) * (sigma 1 (19 ^ (2 * e19)) * (19 - 1)) *
          (sigma 1 (31 ^ (2 * e31)) * (31 - 1)) * (sigma 1 (43 ^ (2 * e43)) * (43 - 1)) *
          (sigma 1 (q ^ (2 * eq)) * (q - 1)) := by rw [hsig_prod]; ring
      _ ≤ _ := hmul
      _ = b ^ 2 * (7 * 13 * v * 19 * 31 * 43 * q) := by rw [hb2_prod]; ring
  exact contradict_of_upper_bound hb0 heq (lt_of_le_of_lt hM hb2_ge) hbound hgap

private lemma elim_lb_7 {b q e7 e13 e17 e19 e31 e43 eq
    a7 a13 a17 a19 a31 a43 aq v7 v13 v17 v19 v31 v43 vq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      31 ^ (2 * e31) * 43 ^ (2 * e43) * q ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (31 ^ (2 * e31)) * sigma 1 (43 ^ (2 * e43)) *
      sigma 1 (q ^ (2 * eq)))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (ha7 : a7 ≤ e7) (ha13 : a13 ≤ e13) (ha17 : a17 ≤ e17) (ha19 : a19 ≤ e19)
    (ha31 : a31 ≤ e31) (ha43 : a43 ≤ e43) (haq : aq ≤ eq)
    (hv7 : 6 * v7 = 7 ^ (2 * a7 + 1) - 1)
    (hv13 : 12 * v13 = 13 ^ (2 * a13 + 1) - 1)
    (hv17 : 16 * v17 = 17 ^ (2 * a17 + 1) - 1)
    (hv19 : 18 * v19 = 19 ^ (2 * a19 + 1) - 1)
    (hv31 : 30 * v31 = 31 ^ (2 * a31 + 1) - 1)
    (hv43 : 42 * v43 = 43 ^ (2 * a43 + 1) - 1)
    (hvq : (q - 1) * vq = q ^ (2 * aq + 1) - 1)
    (hge : 3 * (7 ^ (2 * a7) * 13 ^ (2 * a13) * 17 ^ (2 * a17) * 19 ^ (2 * a19) *
         31 ^ (2 * a31) * 43 ^ (2 * a43) * q ^ (2 * aq)) ≤
      2 * (v7 * v13 * v17 * v19 * v31 * v43 * vq)) : False := by
  have m0 := sigma_prime_pow_mono 7 (2 * a7) (2 * e7) (by decide) (by omega)
  have m1 := sigma_prime_pow_mono 13 (2 * a13) (2 * e13) (by decide) (by omega)
  have m2 := sigma_prime_pow_mono 17 (2 * a17) (2 * e17) (by decide) (by omega)
  have m3 := sigma_prime_pow_mono 19 (2 * a19) (2 * e19) (by decide) (by omega)
  have m4 := sigma_prime_pow_mono 31 (2 * a31) (2 * e31) (by decide) (by omega)
  have m5 := sigma_prime_pow_mono 43 (2 * a43) (2 * e43) (by decide) (by omega)
  have m6 := sigma_prime_pow_mono q (2 * aq) (2 * eq) hq (by omega)
  rw [sigma_prime_pow_val 7 (2 * a7) v7 (by decide) hv7] at m0
  rw [sigma_prime_pow_val 13 (2 * a13) v13 (by decide) hv13] at m1
  rw [sigma_prime_pow_val 17 (2 * a17) v17 (by decide) hv17] at m2
  rw [sigma_prime_pow_val 19 (2 * a19) v19 (by decide) hv19] at m3
  rw [sigma_prime_pow_val 31 (2 * a31) v31 (by decide) hv31] at m4
  rw [sigma_prime_pow_val 43 (2 * a43) v43 (by decide) hv43] at m5
  rw [sigma_prime_pow_val q (2 * aq) vq hq hvq] at m6
  have hmul := mul_le_mul_7 m0 m1 m2 m3 m4 m5 m6
  have hbound : b ^ 2 * (v7 * v13 * v17 * v19 * v31 * v43 * vq) ≤
      sigma 1 (b ^ 2) * (7 ^ (2 * a7) * 13 ^ (2 * a13) * 17 ^ (2 * a17) * 19 ^ (2 * a19) *
        31 ^ (2 * a31) * 43 ^ (2 * a43) * q ^ (2 * aq)) := by
    calc b ^ 2 * (v7 * v13 * v17 * v19 * v31 * v43 * vq)
        = (v7 * 7 ^ (2 * e7)) * (v13 * 13 ^ (2 * e13)) * (v17 * 17 ^ (2 * e17)) *
          (v19 * 19 ^ (2 * e19)) * (v31 * 31 ^ (2 * e31)) * (v43 * 43 ^ (2 * e43)) *
          (vq * q ^ (2 * eq)) := by rw [hb2_prod]; ring
      _ ≤ _ := hmul
      _ = sigma 1 (b ^ 2) * (7 ^ (2 * a7) * 13 ^ (2 * a13) * 17 ^ (2 * a17) * 19 ^ (2 * a19) *
          31 ^ (2 * a31) * 43 ^ (2 * a43) * q ^ (2 * aq)) := by rw [hsig_prod]; ring
  have hDpos : 0 < 7 ^ (2 * a7) * 13 ^ (2 * a13) * 17 ^ (2 * a17) * 19 ^ (2 * a19) *
      31 ^ (2 * a31) * 43 ^ (2 * a43) * q ^ (2 * aq) := by
    have hqpos : 0 < q := hq.pos
    positivity
  exact contradict_of_lower_bound hb0 heq hDpos hbound hge

private lemma elim_case_3847 {b e7 e13 e17 e19 e31 e43 eq : ℕ}
    (hb0 : b ≠ 0) (hq : Nat.Prime 3847) (hb2_ge : 10 ^ 24 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      31 ^ (2 * e31) * 43 ^ (2 * e43) * 3847 ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (31 ^ (2 * e31)) * sigma 1 (43 ^ (2 * e43)) *
      sigma 1 (3847 ^ (2 * eq)))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (he19_3 : 3 ≤ e19) (he31_3 : 3 ≤ e31) (he43_2 : 2 ≤ e43) (heq_1 : 1 ≤ eq) : False := by
  have he7_4 : 4 ≤ e7 := force_e7_ge hb0 hq hb2_ge hb2_prod hsig_prod heq (A := 3) (v := 137257)
    (by norm_num) (by norm_num) (by norm_num)
  have he13_3 : 3 ≤ e13 := force_e13_ge hb0 hq hb2_ge hb2_prod hsig_prod heq (A := 2) (v := 30941)
    (by norm_num) (by norm_num) (by norm_num)
  have he17_3 : 3 ≤ e17 := force_e17_ge hb0 hq hb2_ge hb2_prod hsig_prod heq (A := 2) (v := 88741)
    (by norm_num) (by norm_num) (by norm_num)
  exact elim_lb_7 hb0 hq hb2_prod hsig_prod heq
    he7_4 he13_3 he17_3 he19_3 he31_3 he43_2 heq_1
    (v7 := 6725601) (v13 := 5229043) (v17 := 25646167) (v19 := 49659541)
    (v31 := 917087137) (v43 := 3500201) (vq := 14803257)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private lemma elim_case_3851 {b e7 e13 e17 e19 e31 e43 eq : ℕ}
    (hb0 : b ≠ 0) (hq : Nat.Prime 3851) (hb2_ge : 10 ^ 24 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      31 ^ (2 * e31) * 43 ^ (2 * e43) * 3851 ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (31 ^ (2 * e31)) * sigma 1 (43 ^ (2 * e43)) *
      sigma 1 (3851 ^ (2 * eq)))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (he19_3 : 3 ≤ e19) (he31_3 : 3 ≤ e31) (he43_2 : 2 ≤ e43) (heq_1 : 1 ≤ eq) : False := by
  have he7_4 : 4 ≤ e7 := force_e7_ge hb0 hq hb2_ge hb2_prod hsig_prod heq (A := 3) (v := 137257)
    (by norm_num) (by norm_num) (by norm_num)
  have he13_3 : 3 ≤ e13 := force_e13_ge hb0 hq hb2_ge hb2_prod hsig_prod heq (A := 2) (v := 30941)
    (by norm_num) (by norm_num) (by norm_num)
  have he17_3 : 3 ≤ e17 := force_e17_ge hb0 hq hb2_ge hb2_prod hsig_prod heq (A := 2) (v := 88741)
    (by norm_num) (by norm_num) (by norm_num)
  exact elim_lb_7 hb0 hq hb2_prod hsig_prod heq
    he7_4 he13_3 he17_3 he19_3 he31_3 he43_2 heq_1
    (v7 := 6725601) (v13 := 5229043) (v17 := 25646167) (v19 := 49659541)
    (v31 := 917087137) (v43 := 3500201) (vq := 14834053)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private lemma elim_case_3853 {b e7 e13 e17 e19 e31 e43 eq : ℕ}
    (hb0 : b ≠ 0) (hq : Nat.Prime 3853) (hb2_ge : 10 ^ 24 < b ^ 2)
    (hb2_prod : b ^ 2 = 7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      31 ^ (2 * e31) * 43 ^ (2 * e43) * 3853 ^ (2 * eq))
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (31 ^ (2 * e31)) * sigma 1 (43 ^ (2 * e43)) *
      sigma 1 (3853 ^ (2 * eq)))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (he19_3 : 3 ≤ e19) (he31_3 : 3 ≤ e31) (he43_2 : 2 ≤ e43) (heq_1 : 1 ≤ eq) : False := by
  have he7_5 : 5 ≤ e7 := force_e7_ge hb0 hq hb2_ge hb2_prod hsig_prod heq (A := 4) (v := 6725601)
    (by norm_num) (by norm_num) (by norm_num)
  have he13_4 : 4 ≤ e13 := force_e13_ge hb0 hq hb2_ge hb2_prod hsig_prod heq (A := 3) (v := 5229043)
    (by norm_num) (by norm_num) (by norm_num)
  have he17_3 : 3 ≤ e17 := force_e17_ge hb0 hq hb2_ge hb2_prod hsig_prod heq (A := 2) (v := 88741)
    (by norm_num) (by norm_num) (by norm_num)
  exact elim_lb_7 hb0 hq hb2_prod hsig_prod heq
    he7_5 he13_4 he17_3 he19_3 he31_3 he43_2 heq_1
    (v7 := 329554457) (v13 := 883708281) (v17 := 25646167) (v19 := 49659541)
    (v31 := 917087137) (v43 := 3500201) (vq := 14849463)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private lemma prime_7 : Nat.Prime 7 := by decide
private lemma prime_13 : Nat.Prime 13 := by decide
private lemma prime_17 : Nat.Prime 17 := by decide
private lemma prime_19 : Nat.Prime 19 := by decide
private lemma prime_31 : Nat.Prime 31 := by decide
private lemma prime_43 : Nat.Prime 43 := by decide

private lemma q_cases_3847_3853 {q : ℕ} (hq : q.Prime) (hlo : 3847 ≤ q) (hhi : q ≤ 3853) :
    q = 3847 ∨ q = 3851 ∨ q = 3853 := by
  have h1 : q = 3847 ∨ q = 3848 ∨ q = 3849 ∨ q = 3850 ∨ q = 3851 ∨ q = 3852 ∨ q = 3853 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd (show Nat.Prime (2 * 1924) from hq) (Nat.not_prime_mul (by decide) (by decide))
  · exact absurd (show Nat.Prime (3 * 1283) from hq) (Nat.not_prime_mul (by decide) (by decide))
  · exact absurd (show Nat.Prime (2 * 1925) from hq) (Nat.not_prime_mul (by decide) (by decide))
  · exact Or.inr (Or.inl rfl)
  · exact absurd (show Nat.Prime (2 * 1926) from hq) (Nat.not_prime_mul (by decide) (by decide))
  · exact Or.inr (Or.inr rfl)

private lemma e31_ge_3 {b q e7 e13 e17 e19 e31 e43 eq : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (he31_2 : 2 ≤ e31)
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (31 ^ (2 * e31)) * sigma 1 (43 ^ (2 * e43)) *
      sigma 1 (q ^ (2 * eq))) : 3 ≤ e31 := by
  by_contra hlt
  have he31_eq : e31 = 2 := by omega
  have hs31 : sigma 1 (31 ^ (2 * e31)) = 954305 := by
    rw [he31_eq]; exact sigma_prime_pow_val 31 4 954305 prime_31 (by norm_num)
  have h5d : 5 ∣ sigma 1 (b ^ 2) := by
    rw [hsig_prod, hs31]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨190861, by norm_num⟩ _) _) _
  exact not_dvd_sigma_5 hb0 heq h5d

private lemma e19_ge_3 {b q e7 e13 e17 e19 e31 e43 eq : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (he19_2 : 2 ≤ e19)
    (hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (31 ^ (2 * e31)) * sigma 1 (43 ^ (2 * e43)) *
      sigma 1 (q ^ (2 * eq))) : 3 ≤ e19 := by
  by_contra hlt
  have he19_eq : e19 = 2 := by omega
  have hs19 : sigma 1 (19 ^ (2 * e19)) = 137561 := by
    rw [he19_eq]; exact sigma_prime_pow_val 19 4 137561 prime_19 (by norm_num)
  have h151d : 151 ∣ sigma 1 (b ^ 2) := by
    rw [hsig_prod, hs19]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨911, by norm_num⟩ _) _) _) _
  exact not_dvd_sigma_151 hb0 heq h151d

private lemma b2_gt_1e24 {b q e7 e13 e17 e19 e31 e43 eq : ℕ}
    (hq_pos : 0 < q)
    (hb_prod : b = 7 ^ e7 * 13 ^ e13 * 17 ^ e17 * 19 ^ e19 * 31 ^ e31 * 43 ^ e43 * q ^ eq)
    (he7_2 : 2 ≤ e7) (he13_2 : 2 ≤ e13) (he17_2 : 2 ≤ e17)
    (he19_2 : 2 ≤ e19) (he31_2 : 2 ≤ e31) (he43_2 : 2 ≤ e43) : 10 ^ 24 < b ^ 2 := by
  have hb_ge : 7 ^ 2 * 13 ^ 2 * 17 ^ 2 * 19 ^ 2 * 31 ^ 2 * 43 ^ 2 * 1 ≤ b := by
    rw [hb_prod]
    exact mul_le_mul_7
      (Nat.pow_le_pow_right (by decide) he7_2)
      (Nat.pow_le_pow_right (by decide) he13_2)
      (Nat.pow_le_pow_right (by decide) he17_2)
      (Nat.pow_le_pow_right (by decide) he19_2)
      (Nat.pow_le_pow_right (by decide) he31_2)
      (Nat.pow_le_pow_right (by decide) he43_2)
      (Nat.one_le_pow _ _ hq_pos)
  have hb_gt12 : 10 ^ 12 < b := lt_of_lt_of_le (by norm_num) hb_ge
  calc 10 ^ 24 = (10 ^ 12) ^ 2 := by norm_num
    _ < b ^ 2 := Nat.pow_lt_pow_left hb_gt12 (by decide)

private lemma solve_with_exps {b q e7 e13 e17 e19 e31 e43 eq : ℕ}
    (hb0 : b ≠ 0) (hq : q.Prime) (hq_lo : 3847 ≤ q) (hq_hi : q ≤ 3853)
    (hb_prod : b = 7 ^ e7 * 13 ^ e13 * 17 ^ e17 * 19 ^ e19 * 31 ^ e31 * 43 ^ e43 * q ^ eq)
    (he7_2 : 2 ≤ e7) (he13_2 : 2 ≤ e13) (he17_2 : 2 ≤ e17)
    (he19_2 : 2 ≤ e19) (he31_2 : 2 ≤ e31) (he43_2 : 2 ≤ e43) (heq_1 : 1 ≤ eq)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) : False := by
  have hb2_prod : b ^ 2 =
      7 ^ (2 * e7) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 19 ^ (2 * e19) *
      31 ^ (2 * e31) * 43 ^ (2 * e43) * q ^ (2 * eq) := by
    rw [hb_prod]; ring
  have hsig_prod : sigma 1 (b ^ 2) =
      sigma 1 (7 ^ (2 * e7)) * sigma 1 (13 ^ (2 * e13)) * sigma 1 (17 ^ (2 * e17)) *
      sigma 1 (19 ^ (2 * e19)) * sigma 1 (31 ^ (2 * e31)) * sigma 1 (43 ^ (2 * e43)) *
      sigma 1 (q ^ (2 * eq)) := by
    rw [hb2_prod]; exact sigma_prod_7 hq (by omega)
  have hb2_ge := b2_gt_1e24 hq.pos hb_prod he7_2 he13_2 he17_2 he19_2 he31_2 he43_2
  have he31_3 := e31_ge_3 hb0 heq he31_2 hsig_prod
  have he19_3 := e19_ge_3 hb0 heq he19_2 hsig_prod
  rcases q_cases_3847_3853 hq hq_lo hq_hi with rfl | rfl | rfl
  · exact elim_case_3847 hb0 hq hb2_ge hb2_prod hsig_prod heq he19_3 he31_3 he43_2 heq_1
  · exact elim_case_3851 hb0 hq hb2_ge hb2_prod hsig_prod heq he19_3 he31_3 he43_2 heq_1
  · exact elim_case_3853 hb0 hq hb2_ge hb2_prod hsig_prod heq he19_3 he31_3 he43_2 heq_1

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro b q hodd _ _ _ h49 _ h169 h289 h361 h961 h1849 hq hq_lo hq_hi hqd hpf _ heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_prod := b_prod_7 hb0 (lt_of_lt_of_le (by decide) hq_lo) hpf
  have he7_2 : 2 ≤ b.factorization 7 := (prime_7.pow_dvd_iff_le_factorization hb0).mp (by simpa using h49)
  have he13_2 : 2 ≤ b.factorization 13 := (prime_13.pow_dvd_iff_le_factorization hb0).mp (by simpa using h169)
  have he17_2 : 2 ≤ b.factorization 17 := (prime_17.pow_dvd_iff_le_factorization hb0).mp (by simpa using h289)
  have he19_2 : 2 ≤ b.factorization 19 := (prime_19.pow_dvd_iff_le_factorization hb0).mp (by simpa using h361)
  have he31_2 : 2 ≤ b.factorization 31 := (prime_31.pow_dvd_iff_le_factorization hb0).mp (by simpa using h961)
  have he43_2 : 2 ≤ b.factorization 43 := (prime_43.pow_dvd_iff_le_factorization hb0).mp (by simpa using h1849)
  have heq_1 : 1 ≤ b.factorization q := (hq.pow_dvd_iff_le_factorization hb0).mp (by simpa using hqd)
  exact solve_with_exps hb0 hq hq_lo hq_hi hb_prod he7_2 he13_2 he17_2 he19_2 he31_2 he43_2 heq_1 heq


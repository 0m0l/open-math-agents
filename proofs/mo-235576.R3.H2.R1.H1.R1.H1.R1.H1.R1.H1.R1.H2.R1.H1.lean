import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1`

Eliminates `b.primeFactors = {5, 7, 37, p3}` with `25, 49, 1369 ∣ b` and `877 ≤ p3 ≤ 1291`:
- `25 ∣ b` and `hs31` force `5^3 ∣ b`; Euler `¬ 19531 ∣ σ(b^2)` forces `5^4 ∣ b`.
- `49 ∣ b` and Euler `¬ 2801 ∣ σ(b^2)` force `7^3 ∣ b`.
- `1369 ∣ b` gives `37^2 ∣ b`.
- `p3 ≤ 1291` gives `1667973 * p3^(2e) ≤ 1666681 * σ(p3^(2e))`.
Multiplying gives `σ(b^2)/b^2 ≥ 1.50000187 > 3/2`, contradicting `b^2 - 1 = 2 * (σ(b^2) - b^2)`.
-/

open ArithmeticFunction

private lemma zmod_natCast_mod_h1 (q x : ℕ) : ((x % q : ℕ) : ZMod q) = (x : ZMod q) := by
  conv_rhs => rw [← Nat.div_add_mod x q]
  push_cast
  simp

private lemma zpow_step_h1 {q k m a c : ℕ} (ha : (3 : ZMod q) ^ k = (a : ZMod q))
    (hm : 2 * k = m) (hc : (a * a) % q = c) : (3 : ZMod q) ^ m = (c : ZMod q) := by
  rw [← hm, mul_comm, pow_mul, ha, ← hc, sq]
  exact_mod_cast (zmod_natCast_mod_h1 q (a * a)).symm

private lemma zmul_step_h1 {q a b c : ℕ} (hc : (a * b) % q = c) :
    ((a : ZMod q) * (b : ZMod q)) = (c : ZMod q) := by
  rw [← hc]
  exact_mod_cast (zmod_natCast_mod_h1 q (a * b)).symm

private lemma not_dvd_sigma_euler_h1 {b : ℕ} (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2)
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hbad : (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1) : ¬ q ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have hnat : 3 * b ^ 2 = 1 + q * (2 * k) := by
    rw [hk] at heq; zify [h3b1] at heq ⊢; linarith only [heq]
  have h3b : (3 : ZMod q) * (b : ZMod q) ^ 2 = 1 := by
    have hz := congrArg (Nat.cast : ℕ → ZMod q) hnat
    push_cast at hz
    simpa using hz
  have hbz : (b : ZMod q) ≠ 0 := fun hb => by rw [hb] at h3b; simp at h3b
  have hflt : (b : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hbz
  have hodd_q : q % 2 = 1 := (Fact.out : q.Prime).eq_two_or_odd.resolve_left hq2
  have h2k : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hpow := congrArg (fun x : ZMod q => x ^ ((q - 1) / 2)) h3b
  rw [mul_pow, ← pow_mul, h2k, hflt, mul_one, one_pow] at hpow
  exact hbad hpow

private lemma not_dvd_2801_h1 {b : ℕ} (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ¬ 2801 ∣ sigma 1 (b ^ 2) := by
  have : Fact (Nat.Prime 2801) := ⟨by norm_num⟩
  have p2 : (3 : ZMod 2801) ^ 2 = (9 : ℕ) := by norm_num
  have p4 : (3 : ZMod 2801) ^ 4 = (81 : ℕ) :=
    zpow_step_h1 p2 rfl (by norm_num : (9 * 9) % 2801 = 81)
  have p8 : (3 : ZMod 2801) ^ 8 = (959 : ℕ) :=
    zpow_step_h1 p4 rfl (by norm_num : (81 * 81) % 2801 = 959)
  have p16 : (3 : ZMod 2801) ^ 16 = (953 : ℕ) :=
    zpow_step_h1 p8 rfl (by norm_num : (959 * 959) % 2801 = 953)
  have p32 : (3 : ZMod 2801) ^ 32 = (685 : ℕ) :=
    zpow_step_h1 p16 rfl (by norm_num : (953 * 953) % 2801 = 685)
  have p64 : (3 : ZMod 2801) ^ 64 = (1458 : ℕ) :=
    zpow_step_h1 p32 rfl (by norm_num : (685 * 685) % 2801 = 1458)
  have p128 : (3 : ZMod 2801) ^ 128 = (2606 : ℕ) :=
    zpow_step_h1 p64 rfl (by norm_num : (1458 * 1458) % 2801 = 2606)
  have p256 : (3 : ZMod 2801) ^ 256 = (1612 : ℕ) :=
    zpow_step_h1 p128 rfl (by norm_num : (2606 * 2606) % 2801 = 1612)
  have p512 : (3 : ZMod 2801) ^ 512 = (2017 : ℕ) :=
    zpow_step_h1 p256 rfl (by norm_num : (1612 * 1612) % 2801 = 2017)
  have p1024 : (3 : ZMod 2801) ^ 1024 = (1237 : ℕ) :=
    zpow_step_h1 p512 rfl (by norm_num : (2017 * 2017) % 2801 = 1237)
  have p1400 : (3 : ZMod 2801) ^ ((2801 - 1) / 2) = (2800 : ℕ) := by
    rw [show (2801 - 1) / 2 = 8 + 16 + 32 + 64 + 256 + 1024 by norm_num]
    simp only [pow_add]
    rw [p8, p16, p32, p64, p256, p1024]
    rw [zmul_step_h1 (by norm_num : (959 * 953) % 2801 = 801)]
    rw [zmul_step_h1 (by norm_num : (801 * 685) % 2801 = 2490)]
    rw [zmul_step_h1 (by norm_num : (2490 * 1458) % 2801 = 324)]
    rw [zmul_step_h1 (by norm_num : (324 * 1612) % 2801 = 1302)]
    exact zmul_step_h1 (by norm_num : (1302 * 1237) % 2801 = 2800)
  have hbad : (3 : ZMod 2801) ^ ((2801 - 1) / 2) ≠ 1 := by
    intro h
    rw [p1400] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    norm_num at hv
  exact not_dvd_sigma_euler_h1 2801 (by decide) hb0 heq hbad

private lemma not_dvd_19531_h1 {b : ℕ} (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ¬ 19531 ∣ sigma 1 (b ^ 2) := by
  have : Fact (Nat.Prime 19531) := ⟨by norm_num⟩
  have p1 : (3 : ZMod 19531) ^ 1 = (3 : ℕ) := by norm_num
  have p2 : (3 : ZMod 19531) ^ 2 = (9 : ℕ) := by norm_num
  have p4 : (3 : ZMod 19531) ^ 4 = (81 : ℕ) :=
    zpow_step_h1 p2 rfl (by norm_num : (9 * 9) % 19531 = 81)
  have p8 : (3 : ZMod 19531) ^ 8 = (6561 : ℕ) :=
    zpow_step_h1 p4 rfl (by norm_num : (81 * 81) % 19531 = 6561)
  have p16 : (3 : ZMod 19531) ^ 16 = (397 : ℕ) :=
    zpow_step_h1 p8 rfl (by norm_num : (6561 * 6561) % 19531 = 397)
  have p32 : (3 : ZMod 19531) ^ 32 = (1361 : ℕ) :=
    zpow_step_h1 p16 rfl (by norm_num : (397 * 397) % 19531 = 1361)
  have p64 : (3 : ZMod 19531) ^ 64 = (16407 : ℕ) :=
    zpow_step_h1 p32 rfl (by norm_num : (1361 * 1361) % 19531 = 16407)
  have p128 : (3 : ZMod 19531) ^ 128 = (13407 : ℕ) :=
    zpow_step_h1 p64 rfl (by norm_num : (16407 * 16407) % 19531 = 13407)
  have p256 : (3 : ZMod 19531) ^ 256 = (3856 : ℕ) :=
    zpow_step_h1 p128 rfl (by norm_num : (13407 * 13407) % 19531 = 3856)
  have p512 : (3 : ZMod 19531) ^ 512 = (5645 : ℕ) :=
    zpow_step_h1 p256 rfl (by norm_num : (3856 * 3856) % 19531 = 5645)
  have p1024 : (3 : ZMod 19531) ^ 1024 = (10964 : ℕ) :=
    zpow_step_h1 p512 rfl (by norm_num : (5645 * 5645) % 19531 = 10964)
  have p2048 : (3 : ZMod 19531) ^ 2048 = (15522 : ℕ) :=
    zpow_step_h1 p1024 rfl (by norm_num : (10964 * 10964) % 19531 = 15522)
  have p4096 : (3 : ZMod 19531) ^ 4096 = (17599 : ℕ) :=
    zpow_step_h1 p2048 rfl (by norm_num : (15522 * 15522) % 19531 = 17599)
  have p8192 : (3 : ZMod 19531) ^ 8192 = (2203 : ℕ) :=
    zpow_step_h1 p4096 rfl (by norm_num : (17599 * 17599) % 19531 = 2203)
  have p9765 : (3 : ZMod 19531) ^ ((19531 - 1) / 2) = (19530 : ℕ) := by
    rw [show (19531 - 1) / 2 = 1 + 4 + 32 + 512 + 1024 + 8192 by norm_num]
    simp only [pow_add]
    rw [p1, p4, p32, p512, p1024, p8192]
    rw [zmul_step_h1 (by norm_num : (3 * 81) % 19531 = 243)]
    rw [zmul_step_h1 (by norm_num : (243 * 1361) % 19531 = 18227)]
    rw [zmul_step_h1 (by norm_num : (18227 * 5645) % 19531 = 2107)]
    rw [zmul_step_h1 (by norm_num : (2107 * 10964) % 19531 = 15506)]
    exact zmul_step_h1 (by norm_num : (15506 * 2203) % 19531 = 19530)
  have hbad : (3 : ZMod 19531) ^ ((19531 - 1) / 2) ≠ 1 := by
    intro h
    rw [p9765] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    norm_num at hv
  exact not_dvd_sigma_euler_h1 19531 (by decide) hb0 heq hbad

private lemma dvd_sigma_of_factorization_eq_h1 {b p q k : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hfa : b.factorization p = k) (hq : q ∣ sigma 1 (p ^ (2 * k))) : q ∣ sigma 1 (b ^ 2) := by
  let m := b / p ^ k
  have hbm : b = p ^ k * m := by
    dsimp [m]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd b p)).symm
  have hpnd : ¬ p ∣ m := by simpa [m, hfa] using Nat.not_dvd_ordCompl hp hb0
  have hcop2 : Nat.Coprime (p ^ (2 * k)) (m ^ 2) := by
    convert (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hbsq : b ^ 2 = p ^ (2 * k) * m ^ 2 := by rw [hbm]; ring
  rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  exact dvd_mul_of_dvd_left hq _

private lemma sigma_p2e_lower_h1 {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
    (∑ i ∈ Finset.range (2 * k + 1), p ^ i) * p ^ (2 * e) ≤
      p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  let f : ℕ → ℕ := fun i => p ^ i
  have h2k : 2 * k ≤ 2 * e := by omega
  have hsplit : ∑ i ∈ Finset.range (2 * e + 1), f i =
      (∑ i ∈ Finset.range (2 * e - 2 * k), f i) +
      ∑ j ∈ Finset.range (2 * k + 1), f ((2 * e - 2 * k) + j) := by
    rw [← Finset.sum_range_add f (2 * e - 2 * k) (2 * k + 1),
      show (2 * e - 2 * k) + (2 * k + 1) = 2 * e + 1 by omega]
  change (∑ i ∈ Finset.range (2 * k + 1), f i) * p ^ (2 * e) ≤
    p ^ (2 * k) * ∑ i ∈ Finset.range (2 * e + 1), f i
  rw [hsplit, Finset.sum_mul, mul_add]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp [f]
  have hp1 : p ^ j * p ^ (2 * e) = p ^ (2 * k) * p ^ ((2 * e - 2 * k) + j) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  exact hp1.le

private lemma lo_step_h1 {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma ratio_const_h1 :
    3 * (390625 * 117649 * 1874161 * 1666681) ≤
      2 * (488281 * 137257 * 1926221 * 1667973) := by norm_num

private lemma ratio_915_h1 :
    3 * (625 * 117649 * 1874161 * 837225) ≤
      2 * (781 * 137257 * 1926221 * 838141) := by norm_num

private lemma ratio_917_h1 :
    2 * (781 * 7 * 37 * 917) < 3 * (625 * 6 * 36 * 916) := by norm_num

private lemma geom_sum_step_h1 {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
    rw [pow_succ']
    zify [hp]
    ring

private lemma sigma_p2e_upper_h1 {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_step_h1 hp.one_le (2 * e + 1)
  rw [pow_succ'] at h
  omega

private lemma up_mono_h1 {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]
    linarith
  have hsig := sigma_p2e_upper_h1 (e := e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma up_step_h1 {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

private lemma elim_upper_h1 {b N D : ℕ} (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb1 : 1 ≤ 3 * b ^ 2) (hDb : D < b ^ 2)
    (hU : D * sigma 1 (b ^ 2) ≤ N * b ^ 2) (hND : 2 * N < 3 * D) : False := by
  have h1 : D * (2 * sigma 1 (b ^ 2)) ≤ 2 * N * b ^ 2 := by linarith only [hU]
  have h2 : 2 * N * b ^ 2 + b ^ 2 ≤ 3 * D * b ^ 2 := by
    calc 2 * N * b ^ 2 + b ^ 2 = (2 * N + 1) * b ^ 2 := by ring
      _ ≤ 3 * D * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hND
  have h3 : D * (2 * sigma 1 (b ^ 2)) + D = 3 * D * b ^ 2 := by
    rw [heq]; zify [hb1]; ring
  linarith only [h1, h2, h3, hDb]

private lemma factor_b4_h1 {b p3 : ℕ} (hb0 : b ≠ 0) (hp3 : p3.Prime)
    (h5 : 5 ≠ p3) (h7 : 7 ≠ p3) (h37 : 37 ≠ p3)
    (hpf : b.primeFactors = {5, 7, 37, p3}) :
    b ^ 2 = 5 ^ (2 * b.factorization 5) * 7 ^ (2 * b.factorization 7) *
      37 ^ (2 * b.factorization 37) * p3 ^ (2 * b.factorization p3) ∧
    sigma 1 (b ^ 2) = sigma 1 (5 ^ (2 * b.factorization 5)) *
      sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (37 ^ (2 * b.factorization 37)) *
      sigma 1 (p3 ^ (2 * b.factorization p3)) := by
  have hb_eq : b = 5 ^ b.factorization 5 * 7 ^ b.factorization 7 *
      37 ^ b.factorization 37 * p3 ^ b.factorization p3 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have hm1 : (5 : ℕ) ∉ ({7, 37, p3} : Finset ℕ) := by simp [h5]
    have hm2 : (7 : ℕ) ∉ ({37, p3} : Finset ℕ) := by simp [h7]
    have hm3 : (37 : ℕ) ∉ ({p3} : Finset ℕ) := by simp [h37]
    have hprod : b.factorization.prod (fun x k => x ^ k) =
        5 ^ b.factorization 5 * 7 ^ b.factorization 7 *
        37 ^ b.factorization 37 * p3 ^ b.factorization p3 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert hm1, Finset.prod_insert hm2,
        Finset.prod_insert hm3, Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hbsq : b ^ 2 = 5 ^ (2 * b.factorization 5) * 7 ^ (2 * b.factorization 7) *
      37 ^ (2 * b.factorization 37) * p3 ^ (2 * b.factorization p3) := by
    conv_lhs => rw [hb_eq]
    ring
  have hcop : ∀ {a c : ℕ}, a.Prime → c.Prime → a ≠ c → ∀ x y, Nat.Coprime (a ^ x) (c ^ y) :=
    fun ha hc hne x y => ((Nat.coprime_primes ha hc).mpr hne).pow x y
  have c0 : Nat.Coprime (5 ^ (2 * b.factorization 5)) (7 ^ (2 * b.factorization 7) *
      37 ^ (2 * b.factorization 37) * p3 ^ (2 * b.factorization p3)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop (by decide) (by decide) (by decide) _ _)
      (hcop (by decide) (by decide) (by decide) _ _))
      (hcop (by decide) hp3 h5 _ _)
  have c1 : Nat.Coprime (7 ^ (2 * b.factorization 7))
      (37 ^ (2 * b.factorization 37) * p3 ^ (2 * b.factorization p3)) :=
    Nat.Coprime.mul_right
      (hcop (by decide) (by decide) (by decide) _ _)
      (hcop (by decide) hp3 h7 _ _)
  have c2 : Nat.Coprime (37 ^ (2 * b.factorization 37)) (p3 ^ (2 * b.factorization p3)) :=
    hcop (by decide) hp3 h37 _ _
  refine ⟨hbsq, ?_⟩
  rw [hbsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c0),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime c2]

private lemma elim_final_h1 {b N D : ℕ} (hD : 0 < D) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb1 : 1 ≤ 3 * b ^ 2) (hL : N * b ^ 2 ≤ D * sigma 1 (b ^ 2)) (hND : 3 * D ≤ 2 * N) : False := by
  have hlt : 2 * sigma 1 (b ^ 2) < 3 * b ^ 2 := by zify [hb1] at heq ⊢; linarith only [heq]
  have h1 : 2 * N * b ^ 2 ≤ D * (2 * sigma 1 (b ^ 2)) := by linarith only [hL]
  have h2 : D * (2 * sigma 1 (b ^ 2)) < D * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 3 * D * b ^ 2 ≤ 2 * N * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hND
  linarith only [h1, h2, h3]

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro b hodd _ h25 h49 _ hc4 h37 h1369 hp3 _ _ _ _ _ _ _ hs31 _ _ _ heq_raw
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb2_ge1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
  have hb1 : 1 ≤ 3 * b ^ 2 :=
    le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (pow_pos hb_pos 2))
  have hbsq_le : b ^ 2 ≤ sigma 1 (b ^ 2) := by
    have hmem : b ^ 2 ∈ (b ^ 2).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, pow_ne_zero 2 hb0⟩
    rw [ArithmeticFunction.sigma_apply]
    simp only [pow_one]
    exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hmem
  have heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 := by
    zify [hb2_ge1, hbsq_le, hb1] at heq_raw ⊢
    linarith only [heq_raw]
  rcases hp3 with ⟨p3, hp3_p, hp3_d, hp3_lo, hp3_hi⟩
  have h5_ne : 5 ≠ p3 := by omega
  have h7_ne : 7 ≠ p3 := by omega
  have h37_ne : 37 ≠ p3 := by omega
  have hpf : b.primeFactors = {5, 7, 37, p3} := by
    have h5d : 5 ∣ b := dvd_trans (by decide) h25
    have h7d : 7 ∣ b := dvd_trans (by decide) h49
    have hsub : ({5, 7, 37, p3} : Finset ℕ) ⊆ b.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h5d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h7d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h37, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp3_p, hp3_d, hb0⟩
    have hm1 : (5 : ℕ) ∉ ({7, 37, p3} : Finset ℕ) := by simp [h5_ne]
    have hm2 : (7 : ℕ) ∉ ({37, p3} : Finset ℕ) := by simp [h7_ne]
    have hm3 : (37 : ℕ) ∉ ({p3} : Finset ℕ) := by simp [h37_ne]
    have hcard : ({5, 7, 37, p3} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
        Finset.card_insert_of_notMem hm3, Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc4, hcard])).symm
  have hs2801 : ¬ 2801 ∣ sigma 1 (b ^ 2) := not_dvd_2801_h1 hb0 heq
  have hs19531 : ¬ 19531 ∣ sigma 1 (b ^ 2) := not_dvd_19531_h1 hb0 heq
  have he7_2 : 2 ≤ b.factorization 7 := by
    rw [show (49 : ℕ) = 7 ^ 2 by norm_num] at h49
    exact ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hb0).mp h49
  have he7_3 : 3 ≤ b.factorization 7 := by
    by_contra hlt
    have heq2 : b.factorization 7 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7_2
    have hd : 2801 ∣ sigma 1 (7 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    exact hs2801 (dvd_sigma_of_factorization_eq_h1 hb0 (by decide) heq2 hd)
  have he37_2 : 2 ≤ b.factorization 37 := by
    rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at h1369
    exact ((by decide : Nat.Prime 37).pow_dvd_iff_le_factorization hb0).mp h1369
  have hep3_1 : 1 ≤ b.factorization p3 := (hp3_p.dvd_iff_one_le_factorization hb0).mp hp3_d
  have hl1 : 137257 * 7 ^ (2 * b.factorization 7) ≤ 117649 * sigma 1 (7 ^ (2 * b.factorization 7)) := by
    have h := sigma_p2e_lower_h1 (by decide : Nat.Prime 7) he7_3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl2 : 1926221 * 37 ^ (2 * b.factorization 37) ≤
      1874161 * sigma 1 (37 ^ (2 * b.factorization 37)) := by
    have h := sigma_p2e_lower_h1 (by decide : Nat.Prime 37) he37_2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  obtain ⟨hbsq, hs0⟩ := factor_b4_h1 hb0 hp3_p h5_ne h7_ne h37_ne hpf
  have he5_2 : 2 ≤ b.factorization 5 := by
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num] at h25
    exact ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hb0).mp h25
  have he5_3 : 3 ≤ b.factorization 5 := by
    by_contra hlt
    have heq2 : b.factorization 5 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5_2
    by_cases h915 : p3 ≤ 915
    · have hl5_2 : 781 * 5 ^ (2 * b.factorization 5) ≤ 625 * sigma 1 (5 ^ (2 * b.factorization 5)) := by
        rw [heq2, sigma_one_apply_prime_pow (by decide : Nat.Prime 5), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      have hl3_s : 838141 * p3 ^ (2 * b.factorization p3) ≤
          837225 * sigma 1 (p3 ^ (2 * b.factorization p3)) := by
        have h := sigma_p2e_lower_h1 hp3_p hep3_1
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
        have hpow : (0 + p3 ^ 0 + p3 ^ 1 + p3 ^ 2) * p3 ^ (2 * b.factorization p3) ≤
            p3 ^ 2 * sigma 1 (p3 ^ (2 * b.factorization p3)) := by simpa using h
        have hineq : 838141 * p3 ^ 2 ≤ 837225 * (0 + p3 ^ 0 + p3 ^ 1 + p3 ^ 2) := by
          have a1 : 915 * p3 ^ 2 ≤ 915 ^ 2 * p3 := by
            calc 915 * p3 ^ 2 = (915 * p3) * p3 := by ring
              _ ≤ (915 * 915) * p3 := Nat.mul_le_mul_right p3 (Nat.mul_le_mul_left 915 h915)
              _ = 915 ^ 2 * p3 := by ring
          have a2 : p3 ^ 2 ≤ 915 ^ 2 := Nat.pow_le_pow_left h915 2
          have a3 : p3 ^ 0 = 1 ∧ p3 ^ 1 = p3 := ⟨pow_zero _, pow_one _⟩
          linarith only [a1, a2, a3]
        have hmul : 838141 * p3 ^ (2 * b.factorization p3) * p3 ^ 2 ≤
            837225 * sigma 1 (p3 ^ (2 * b.factorization p3)) * p3 ^ 2 := by
          calc 838141 * p3 ^ (2 * b.factorization p3) * p3 ^ 2
              = (838141 * p3 ^ 2) * p3 ^ (2 * b.factorization p3) := by ring
            _ ≤ (837225 * (0 + p3 ^ 0 + p3 ^ 1 + p3 ^ 2)) * p3 ^ (2 * b.factorization p3) :=
                Nat.mul_le_mul_right _ hineq
            _ = 837225 * ((0 + p3 ^ 0 + p3 ^ 1 + p3 ^ 2) * p3 ^ (2 * b.factorization p3)) := by ring
            _ ≤ 837225 * (p3 ^ 2 * sigma 1 (p3 ^ (2 * b.factorization p3))) :=
                Nat.mul_le_mul_left _ hpow
            _ = 837225 * sigma 1 (p3 ^ (2 * b.factorization p3)) * p3 ^ 2 := by ring
        exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp3_p.pos 2)
      have hL := lo_step_h1 (lo_step_h1 (lo_step_h1 hl5_2 hl1) hl2) hl3_s
      rw [← hbsq, ← hs0] at hL
      exact elim_final_h1 (by positivity) heq hb1 hL ratio_915_h1
    · by_cases h917 : 917 ≤ p3
      · have hu5_2 : 625 * sigma 1 (5 ^ (2 * b.factorization 5)) ≤ 781 * 5 ^ (2 * b.factorization 5) := by
          rw [heq2, sigma_one_apply_prime_pow (by decide : Nat.Prime 5), Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_zero]
          norm_num
        have hu7 := sigma_p2e_upper_h1 (p := 7) (e := b.factorization 7) (by decide)
        have hu37 := sigma_p2e_upper_h1 (p := 37) (e := b.factorization 37) (by decide)
        have hup3 := up_mono_h1 (e := b.factorization p3) hp3_p (by decide) h917
        have hU := up_step_h1 (up_step_h1 (up_step_h1 hu5_2 hu7) hu37) hup3
        rw [← hbsq, ← hs0] at hU
        have hDb : 625 * 6 * 36 * 916 < b ^ 2 := by
          have ha : 625 ≤ 5 ^ (2 * b.factorization 5) := by rw [heq2]; norm_num
          have hb' : 6 < 7 ^ (2 * b.factorization 7) :=
            lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 6 ≤ 2 * b.factorization 7))
          have hc : 36 ≤ 37 ^ (2 * b.factorization 37) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ 2 * b.factorization 37))
          have hd : 916 ≤ p3 ^ (2 * b.factorization p3) :=
            le_trans (by omega : 916 ≤ p3) (Nat.le_self_pow (by omega : 2 * b.factorization p3 ≠ 0) p3)
          rw [hbsq]
          exact Nat.mul_lt_mul_of_lt_of_le
            (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt ha hb' (by norm_num)) hc (by positivity))
            hd (by positivity)
        exact elim_upper_h1 heq hb1 hDb hU ratio_917_h1
      · have hp916 : p3 = 916 := by omega
        rw [hp916] at hp3_p
        exact absurd hp3_p (by norm_num)
  have he5_4 : 4 ≤ b.factorization 5 := by
    by_contra hlt
    have heq3 : b.factorization 5 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5_3
    have hd : 19531 ∣ sigma 1 (5 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    exact hs19531 (dvd_sigma_of_factorization_eq_h1 hb0 (by decide) heq3 hd)
  have hl0 : 488281 * 5 ^ (2 * b.factorization 5) ≤ 390625 * sigma 1 (5 ^ (2 * b.factorization 5)) := by
    have h := sigma_p2e_lower_h1 (by decide : Nat.Prime 5) he5_4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl3 : 1667973 * p3 ^ (2 * b.factorization p3) ≤
      1666681 * sigma 1 (p3 ^ (2 * b.factorization p3)) := by
    have h := sigma_p2e_lower_h1 hp3_p hep3_1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    have hpow : (0 + p3 ^ 0 + p3 ^ 1 + p3 ^ 2) * p3 ^ (2 * b.factorization p3) ≤
        p3 ^ 2 * sigma 1 (p3 ^ (2 * b.factorization p3)) := by simpa using h
    have hineq : 1667973 * p3 ^ 2 ≤ 1666681 * (0 + p3 ^ 0 + p3 ^ 1 + p3 ^ 2) := by
      have a1 : 1291 * p3 ^ 2 ≤ 1291 ^ 2 * p3 := by
        calc 1291 * p3 ^ 2 = (1291 * p3) * p3 := by ring
          _ ≤ (1291 * 1291) * p3 := Nat.mul_le_mul_right p3 (Nat.mul_le_mul_left 1291 hp3_hi)
          _ = 1291 ^ 2 * p3 := by ring
      have a2 : p3 ^ 2 ≤ 1291 ^ 2 := Nat.pow_le_pow_left hp3_hi 2
      have a3 : p3 ^ 0 = 1 ∧ p3 ^ 1 = p3 := ⟨pow_zero _, pow_one _⟩
      linarith only [a1, a2, a3]
    have hmul : 1667973 * p3 ^ (2 * b.factorization p3) * p3 ^ 2 ≤
        1666681 * sigma 1 (p3 ^ (2 * b.factorization p3)) * p3 ^ 2 := by
      calc 1667973 * p3 ^ (2 * b.factorization p3) * p3 ^ 2
          = (1667973 * p3 ^ 2) * p3 ^ (2 * b.factorization p3) := by ring
        _ ≤ (1666681 * (0 + p3 ^ 0 + p3 ^ 1 + p3 ^ 2)) * p3 ^ (2 * b.factorization p3) :=
            Nat.mul_le_mul_right _ hineq
        _ = 1666681 * ((0 + p3 ^ 0 + p3 ^ 1 + p3 ^ 2) * p3 ^ (2 * b.factorization p3)) := by ring
        _ ≤ 1666681 * (p3 ^ 2 * sigma 1 (p3 ^ (2 * b.factorization p3))) :=
            Nat.mul_le_mul_left _ hpow
        _ = 1666681 * sigma 1 (p3 ^ (2 * b.factorization p3)) * p3 ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp3_p.pos 2)
  have hL := lo_step_h1 (lo_step_h1 (lo_step_h1 hl0 hl1) hl2) hl3
  rw [← hbsq, ← hs0] at hL
  exact elim_final_h1 (by positivity) heq hb1 hL ratio_const_h1

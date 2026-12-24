import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3`

Eliminates all remaining 6-prime-factor cases with `11 ∣ b ∧ 13 ∣ b` (`p3 ∈ {17, 19, 23}`):
Euler criteria mod `2801`, `29`, `43`, `30941` plus `hs5` force `7^4, 11^4, 13^3 ∣ b`.
Monotonicity + exact-exponent upper bounds for `(17, 67, 3343)` and `(19, 47, p5)` close all 29 `p4` cases.
-/

open ArithmeticFunction

private lemma zmod_natCast_mod_h3 (q x : ℕ) : ((x % q : ℕ) : ZMod q) = (x : ZMod q) := by
  conv_rhs => rw [← Nat.div_add_mod x q]
  push_cast
  simp

private lemma zpow_step_h3 {q k m a c : ℕ} (ha : (3 : ZMod q) ^ k = (a : ZMod q))
    (hm : 2 * k = m) (hc : (a * a) % q = c) : (3 : ZMod q) ^ m = (c : ZMod q) := by
  rw [← hm, mul_comm, pow_mul, ha, ← hc, sq]
  exact_mod_cast (zmod_natCast_mod_h3 q (a * a)).symm

private lemma zmul_step_h3 {q a b c : ℕ} (hc : (a * b) % q = c) :
    ((a : ZMod q) * (b : ZMod q)) = (c : ZMod q) := by
  rw [← hc]
  exact_mod_cast (zmod_natCast_mod_h3 q (a * b)).symm

private lemma not_dvd_sigma_euler_h3 {b : ℕ} (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2)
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

private lemma not_dvd_29_h3 {b : ℕ} (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ¬ 29 ∣ sigma 1 (b ^ 2) := by
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have p1 : (3 : ZMod 29) ^ 1 = (3 : ℕ) := by norm_num
  have p2 : (3 : ZMod 29) ^ 2 = (9 : ℕ) := by norm_num
  have p4 : (3 : ZMod 29) ^ 4 = (23 : ℕ) :=
    zpow_step_h3 p2 rfl (by norm_num : (9 * 9) % 29 = 23)
  have p8 : (3 : ZMod 29) ^ 8 = (7 : ℕ) :=
    zpow_step_h3 p4 rfl (by norm_num : (23 * 23) % 29 = 7)
  have p_14 : (3 : ZMod 29) ^ ((29 - 1) / 2) = (28 : ℕ) := by
    rw [show (29 - 1) / 2 = 2 + 4 + 8 by norm_num]
    simp only [pow_add]
    rw [p2, p4, p8]
    rw [zmul_step_h3 (by norm_num : (9 * 23) % 29 = 4)]
    exact zmul_step_h3 (by norm_num : (4 * 7) % 29 = 28)
  have hbad : (3 : ZMod 29) ^ ((29 - 1) / 2) ≠ 1 := by
    intro h
    rw [p_14] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    norm_num at hv
  exact not_dvd_sigma_euler_h3 29 (by decide) hb0 heq hbad

private lemma not_dvd_43_h3 {b : ℕ} (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ¬ 43 ∣ sigma 1 (b ^ 2) := by
  have : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  have p1 : (3 : ZMod 43) ^ 1 = (3 : ℕ) := by norm_num
  have p2 : (3 : ZMod 43) ^ 2 = (9 : ℕ) := by norm_num
  have p4 : (3 : ZMod 43) ^ 4 = (38 : ℕ) :=
    zpow_step_h3 p2 rfl (by norm_num : (9 * 9) % 43 = 38)
  have p8 : (3 : ZMod 43) ^ 8 = (25 : ℕ) :=
    zpow_step_h3 p4 rfl (by norm_num : (38 * 38) % 43 = 25)
  have p16 : (3 : ZMod 43) ^ 16 = (23 : ℕ) :=
    zpow_step_h3 p8 rfl (by norm_num : (25 * 25) % 43 = 23)
  have p_21 : (3 : ZMod 43) ^ ((43 - 1) / 2) = (42 : ℕ) := by
    rw [show (43 - 1) / 2 = 1 + 4 + 16 by norm_num]
    simp only [pow_add]
    rw [p1, p4, p16]
    rw [zmul_step_h3 (by norm_num : (3 * 38) % 43 = 28)]
    exact zmul_step_h3 (by norm_num : (28 * 23) % 43 = 42)
  have hbad : (3 : ZMod 43) ^ ((43 - 1) / 2) ≠ 1 := by
    intro h
    rw [p_21] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    norm_num at hv
  exact not_dvd_sigma_euler_h3 43 (by decide) hb0 heq hbad

private lemma not_dvd_2801_h3 {b : ℕ} (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ¬ 2801 ∣ sigma 1 (b ^ 2) := by
  have : Fact (Nat.Prime 2801) := ⟨by norm_num⟩
  have p1 : (3 : ZMod 2801) ^ 1 = (3 : ℕ) := by norm_num
  have p2 : (3 : ZMod 2801) ^ 2 = (9 : ℕ) := by norm_num
  have p4 : (3 : ZMod 2801) ^ 4 = (81 : ℕ) :=
    zpow_step_h3 p2 rfl (by norm_num : (9 * 9) % 2801 = 81)
  have p8 : (3 : ZMod 2801) ^ 8 = (959 : ℕ) :=
    zpow_step_h3 p4 rfl (by norm_num : (81 * 81) % 2801 = 959)
  have p16 : (3 : ZMod 2801) ^ 16 = (953 : ℕ) :=
    zpow_step_h3 p8 rfl (by norm_num : (959 * 959) % 2801 = 953)
  have p32 : (3 : ZMod 2801) ^ 32 = (685 : ℕ) :=
    zpow_step_h3 p16 rfl (by norm_num : (953 * 953) % 2801 = 685)
  have p64 : (3 : ZMod 2801) ^ 64 = (1458 : ℕ) :=
    zpow_step_h3 p32 rfl (by norm_num : (685 * 685) % 2801 = 1458)
  have p128 : (3 : ZMod 2801) ^ 128 = (2606 : ℕ) :=
    zpow_step_h3 p64 rfl (by norm_num : (1458 * 1458) % 2801 = 2606)
  have p256 : (3 : ZMod 2801) ^ 256 = (1612 : ℕ) :=
    zpow_step_h3 p128 rfl (by norm_num : (2606 * 2606) % 2801 = 1612)
  have p512 : (3 : ZMod 2801) ^ 512 = (2017 : ℕ) :=
    zpow_step_h3 p256 rfl (by norm_num : (1612 * 1612) % 2801 = 2017)
  have p1024 : (3 : ZMod 2801) ^ 1024 = (1237 : ℕ) :=
    zpow_step_h3 p512 rfl (by norm_num : (2017 * 2017) % 2801 = 1237)
  have p_1400 : (3 : ZMod 2801) ^ ((2801 - 1) / 2) = (2800 : ℕ) := by
    rw [show (2801 - 1) / 2 = 8 + 16 + 32 + 64 + 256 + 1024 by norm_num]
    simp only [pow_add]
    rw [p8, p16, p32, p64, p256, p1024]
    rw [zmul_step_h3 (by norm_num : (959 * 953) % 2801 = 801)]
    rw [zmul_step_h3 (by norm_num : (801 * 685) % 2801 = 2490)]
    rw [zmul_step_h3 (by norm_num : (2490 * 1458) % 2801 = 324)]
    rw [zmul_step_h3 (by norm_num : (324 * 1612) % 2801 = 1302)]
    exact zmul_step_h3 (by norm_num : (1302 * 1237) % 2801 = 2800)
  have hbad : (3 : ZMod 2801) ^ ((2801 - 1) / 2) ≠ 1 := by
    intro h
    rw [p_1400] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    norm_num at hv
  exact not_dvd_sigma_euler_h3 2801 (by decide) hb0 heq hbad

private lemma not_dvd_30941_h3 {b : ℕ} (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ¬ 30941 ∣ sigma 1 (b ^ 2) := by
  have : Fact (Nat.Prime 30941) := ⟨by norm_num⟩
  have p1 : (3 : ZMod 30941) ^ 1 = (3 : ℕ) := by norm_num
  have p2 : (3 : ZMod 30941) ^ 2 = (9 : ℕ) := by norm_num
  have p4 : (3 : ZMod 30941) ^ 4 = (81 : ℕ) :=
    zpow_step_h3 p2 rfl (by norm_num : (9 * 9) % 30941 = 81)
  have p8 : (3 : ZMod 30941) ^ 8 = (6561 : ℕ) :=
    zpow_step_h3 p4 rfl (by norm_num : (81 * 81) % 30941 = 6561)
  have p16 : (3 : ZMod 30941) ^ 16 = (7790 : ℕ) :=
    zpow_step_h3 p8 rfl (by norm_num : (6561 * 6561) % 30941 = 7790)
  have p32 : (3 : ZMod 30941) ^ 32 = (8799 : ℕ) :=
    zpow_step_h3 p16 rfl (by norm_num : (7790 * 7790) % 30941 = 8799)
  have p64 : (3 : ZMod 30941) ^ 64 = (8019 : ℕ) :=
    zpow_step_h3 p32 rfl (by norm_num : (8799 * 8799) % 30941 = 8019)
  have p128 : (3 : ZMod 30941) ^ 128 = (8963 : ℕ) :=
    zpow_step_h3 p64 rfl (by norm_num : (8019 * 8019) % 30941 = 8963)
  have p256 : (3 : ZMod 30941) ^ 256 = (12533 : ℕ) :=
    zpow_step_h3 p128 rfl (by norm_num : (8963 * 8963) % 30941 = 12533)
  have p512 : (3 : ZMod 30941) ^ 512 = (19573 : ℕ) :=
    zpow_step_h3 p256 rfl (by norm_num : (12533 * 12533) % 30941 = 19573)
  have p1024 : (3 : ZMod 30941) ^ 1024 = (21808 : ℕ) :=
    zpow_step_h3 p512 rfl (by norm_num : (19573 * 19573) % 30941 = 21808)
  have p2048 : (3 : ZMod 30941) ^ 2048 = (25694 : ℕ) :=
    zpow_step_h3 p1024 rfl (by norm_num : (21808 * 21808) % 30941 = 25694)
  have p4096 : (3 : ZMod 30941) ^ 4096 = (24460 : ℕ) :=
    zpow_step_h3 p2048 rfl (by norm_num : (25694 * 25694) % 30941 = 24460)
  have p8192 : (3 : ZMod 30941) ^ 8192 = (16424 : ℕ) :=
    zpow_step_h3 p4096 rfl (by norm_num : (24460 * 24460) % 30941 = 16424)
  have p_15470 : (3 : ZMod 30941) ^ ((30941 - 1) / 2) = (30940 : ℕ) := by
    rw [show (30941 - 1) / 2 = 2 + 4 + 8 + 32 + 64 + 1024 + 2048 + 4096 + 8192 by norm_num]
    simp only [pow_add]
    rw [p2, p4, p8, p32, p64, p1024, p2048, p4096, p8192]
    rw [zmul_step_h3 (by norm_num : (9 * 81) % 30941 = 729)]
    rw [zmul_step_h3 (by norm_num : (729 * 6561) % 30941 = 18055)]
    rw [zmul_step_h3 (by norm_num : (18055 * 8799) % 30941 = 14851)]
    rw [zmul_step_h3 (by norm_num : (14851 * 8019) % 30941 = 29201)]
    rw [zmul_step_h3 (by norm_num : (29201 * 21808) % 30941 = 18687)]
    rw [zmul_step_h3 (by norm_num : (18687 * 25694) % 30941 = 1340)]
    rw [zmul_step_h3 (by norm_num : (1340 * 24460) % 30941 = 9881)]
    exact zmul_step_h3 (by norm_num : (9881 * 16424) % 30941 = 30940)
  have hbad : (3 : ZMod 30941) ^ ((30941 - 1) / 2) ≠ 1 := by
    intro h
    rw [p_15470] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    norm_num at hv
  exact not_dvd_sigma_euler_h3 30941 (by decide) hb0 heq hbad

private lemma dvd_sigma_of_factorization_eq_h3 {b p q k : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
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

private lemma sigma_p2e_lower_h3 {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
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

private lemma lo_mono_h3 {p e N : ℕ} (hp : p.Prime) (he1 : 1 ≤ e) (hpN : p ≤ N) :
    (N ^ 2 + N + 1) * p ^ (2 * e) ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_p2e_lower_h3 hp he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hpow : (1 + p + p ^ 2) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
    simpa [Nat.zero_add, pow_zero, pow_one, add_assoc] using h
  have hineq : (N ^ 2 + N + 1) * p ^ 2 ≤ N ^ 2 * (1 + p + p ^ 2) := by
    have a1 : N * p ^ 2 ≤ N ^ 2 * p := by
      calc N * p ^ 2 = (N * p) * p := by ring
        _ ≤ (N * N) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left N hpN)
        _ = N ^ 2 * p := by ring
    have a2 : p ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hpN 2
    linarith only [a1, a2]
  have hmul : (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2 ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by
    calc (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2
        = ((N ^ 2 + N + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (N ^ 2 * (1 + p + p ^ 2)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hineq
      _ = N ^ 2 * ((1 + p + p ^ 2) * p ^ (2 * e)) := by ring
      _ ≤ N ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ hpow
      _ = N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma geom_sum_step {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
    rw [pow_succ']
    zify [hp]
    ring

private lemma sigma_p2e_upper_h3 {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_step hp.one_le (2 * e + 1)
  rw [pow_succ'] at h
  omega

private lemma up_mono_h3 {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]
    linarith
  have hsig := sigma_p2e_upper_h3 (e := e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma lo_step_h3 {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma up_step_h3 {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

private lemma factor_b6_h3 {b p3 q4 q5 : ℕ} (hb0 : b ≠ 0)
    (hp3 : p3.Prime) (hq4 : q4.Prime) (hq5 : q5.Prime)
    (h73 : 7 ≠ p3) (h74 : 7 ≠ q4) (h75 : 7 ≠ q5)
    (h113 : 11 ≠ p3) (h114 : 11 ≠ q4) (h115 : 11 ≠ q5)
    (h133 : 13 ≠ p3) (h134 : 13 ≠ q4) (h135 : 13 ≠ q5)
    (h34 : p3 ≠ q4) (h35 : p3 ≠ q5) (h45 : q4 ≠ q5)
    (hpf : b.primeFactors = {7, 11, 13, p3, q4, q5}) :
    b ^ 2 = 7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * p3 ^ (2 * b.factorization p3) *
      q4 ^ (2 * b.factorization q4) * q5 ^ (2 * b.factorization q5) ∧
    sigma 1 (b ^ 2) = sigma 1 (7 ^ (2 * b.factorization 7)) *
      sigma 1 (11 ^ (2 * b.factorization 11)) * sigma 1 (13 ^ (2 * b.factorization 13)) *
      sigma 1 (p3 ^ (2 * b.factorization p3)) * sigma 1 (q4 ^ (2 * b.factorization q4)) *
      sigma 1 (q5 ^ (2 * b.factorization q5)) := by
  have hb_eq : b = 7 ^ b.factorization 7 * 11 ^ b.factorization 11 * 13 ^ b.factorization 13 *
      p3 ^ b.factorization p3 * q4 ^ b.factorization q4 * q5 ^ b.factorization q5 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have hm1 : (7 : ℕ) ∉ ({11, 13, p3, q4, q5} : Finset ℕ) := by simp [h73, h74, h75]
    have hm2 : (11 : ℕ) ∉ ({13, p3, q4, q5} : Finset ℕ) := by simp [h113, h114, h115]
    have hm3 : (13 : ℕ) ∉ ({p3, q4, q5} : Finset ℕ) := by simp [h133, h134, h135]
    have hm4 : p3 ∉ ({q4, q5} : Finset ℕ) := by simp [h34, h35]
    have hm5 : q4 ∉ ({q5} : Finset ℕ) := by simp [h45]
    have hprod : b.factorization.prod (fun x k => x ^ k) =
        7 ^ b.factorization 7 * 11 ^ b.factorization 11 * 13 ^ b.factorization 13 *
        p3 ^ b.factorization p3 * q4 ^ b.factorization q4 * q5 ^ b.factorization q5 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert hm1, Finset.prod_insert hm2, Finset.prod_insert hm3,
        Finset.prod_insert hm4, Finset.prod_insert hm5, Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hbsq : b ^ 2 = 7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * p3 ^ (2 * b.factorization p3) *
      q4 ^ (2 * b.factorization q4) * q5 ^ (2 * b.factorization q5) := by
    conv_lhs => rw [hb_eq]
    ring
  have hcop : ∀ {a c : ℕ}, a.Prime → c.Prime → a ≠ c → ∀ x y, Nat.Coprime (a ^ x) (c ^ y) :=
    fun ha hc hne x y => ((Nat.coprime_primes ha hc).mpr hne).pow x y
  have c0 : Nat.Coprime (7 ^ (2 * b.factorization 7)) (11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * p3 ^ (2 * b.factorization p3) *
      q4 ^ (2 * b.factorization q4) * q5 ^ (2 * b.factorization q5)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop (by decide) (by decide) (by decide) _ _) (hcop (by decide) (by decide) (by decide) _ _))
      (hcop (by decide) hp3 h73 _ _)) (hcop (by decide) hq4 h74 _ _)) (hcop (by decide) hq5 h75 _ _)
  have c1 : Nat.Coprime (11 ^ (2 * b.factorization 11)) (13 ^ (2 * b.factorization 13) *
      p3 ^ (2 * b.factorization p3) * q4 ^ (2 * b.factorization q4) * q5 ^ (2 * b.factorization q5)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop (by decide) (by decide) (by decide) _ _) (hcop (by decide) hp3 h113 _ _))
      (hcop (by decide) hq4 h114 _ _)) (hcop (by decide) hq5 h115 _ _)
  have c2 : Nat.Coprime (13 ^ (2 * b.factorization 13))
      (p3 ^ (2 * b.factorization p3) * q4 ^ (2 * b.factorization q4) * q5 ^ (2 * b.factorization q5)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop (by decide) hp3 h133 _ _) (hcop (by decide) hq4 h134 _ _)) (hcop (by decide) hq5 h135 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * b.factorization p3))
      (q4 ^ (2 * b.factorization q4) * q5 ^ (2 * b.factorization q5)) :=
    Nat.Coprime.mul_right (hcop hp3 hq4 h34 _ _) (hcop hp3 hq5 h35 _ _)
  have c4 : Nat.Coprime (q4 ^ (2 * b.factorization q4)) (q5 ^ (2 * b.factorization q5)) :=
    hcop hq4 hq5 h45 _ _
  refine ⟨hbsq, ?_⟩
  rw [hbsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c0),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime c4]

private lemma elim_lower_h3 {b N D : ℕ} (hD : 0 < D) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb1 : 1 ≤ 3 * b ^ 2) (hL : N * b ^ 2 ≤ D * sigma 1 (b ^ 2)) (hND : 3 * D ≤ 2 * N) : False := by
  have hlt : 2 * sigma 1 (b ^ 2) < 3 * b ^ 2 := by zify [hb1] at heq ⊢; linarith only [heq]
  have h1 : 2 * N * b ^ 2 ≤ D * (2 * sigma 1 (b ^ 2)) := by linarith only [hL]
  have h2 : D * (2 * sigma 1 (b ^ 2)) < D * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 3 * D * b ^ 2 ≤ 2 * N * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_upper_h3 {b N D : ℕ} (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb1 : 1 ≤ 3 * b ^ 2) (hDb : D < b ^ 2)
    (hU : D * sigma 1 (b ^ 2) ≤ N * b ^ 2) (hND : 2 * N < 3 * D) : False := by
  have h1 : D * (2 * sigma 1 (b ^ 2)) ≤ 2 * N * b ^ 2 := by linarith only [hU]
  have h2 : 2 * N * b ^ 2 + b ^ 2 ≤ 3 * D * b ^ 2 := by
    calc 2 * N * b ^ 2 + b ^ 2 = (2 * N + 1) * b ^ 2 := by ring
      _ ≤ 3 * D * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hND
  have h3 : D * (2 * sigma 1 (b ^ 2)) + D = 3 * D * b ^ 2 := by
    rw [heq]; zify [hb1]; ring
  linarith only [h1, h2, h3, hDb]

private lemma r_small_17 : 3 * (5964663053668970579929 * 83521 * 16129 * 4356) ≤
    2 * (8292538154279302491267 * 88741 * 16257 * 4423) := by norm_num
private lemma r_small_19 : 3 * (5964663053668970579929 * 130321 * 6889 * 2116) ≤
    2 * (8292538154279302491267 * 137561 * 6973 * 2163) := by norm_num
private lemma r_small_23 : 3 * (5964663053668970579929 * 279841 * 3721 * 1296) ≤
    2 * (8292538154279302491267 * 292561 * 3783 * 1333) := by norm_num

private lemma r_lo_17_67 : 3 * (5964663053668970579929 * 83521 * 20151121 * 11128896) ≤
    2 * (8292538154279302491267 * 88741 * 20456441 * 11132233) := by norm_num
private lemma r_up_17_67 : 2 * (1001 * 17 * 67 * 3345) <
    3 * (720 * 16 * 66 * 3344)  := by norm_num
private lemma r_lo_17_71 : 3 * (5964663053668970579929 * 83521 * 5041 * 748225) ≤
    2 * (8292538154279302491267 * 88741 * 5113 * 749091) := by norm_num
private lemma r_up_17_71 : 2 * (1001 * 17 * 71 * 869) <
    3 * (720 * 16 * 70 * 868)  := by norm_num
private lemma r_lo_17_73 : 3 * (5964663053668970579929 * 83521 * 28398241 * 419904) ≤
    2 * (8292538154279302491267 * 88741 * 28792661 * 420553) := by norm_num
private lemma r_up_17_73 : 2 * (1001 * 17 * 73 * 649) <
    3 * (720 * 16 * 72 * 648)  := by norm_num
private lemma r_lo_17_79 : 3 * (5964663053668970579929 * 83521 * 38950081 * 148225) ≤
    2 * (8292538154279302491267 * 88741 * 39449441 * 148611) := by norm_num
private lemma r_up_17_79 : 2 * (1001 * 17 * 79 * 386) <
    3 * (720 * 16 * 78 * 385)  := by norm_num
private lemma r_lo_17_83 : 3 * (5964663053668970579929 * 83521 * 47458321 * 96721) ≤
    2 * (8292538154279302491267 * 88741 * 48037081 * 97033) := by norm_num
private lemma r_up_17_83 : 2 * (1001 * 17 * 83 * 312) <
    3 * (720 * 16 * 82 * 311)  := by norm_num
private lemma r_lo_17_89 : 3 * (5964663053668970579929 * 83521 * 7921 * 61504) ≤
    2 * (8292538154279302491267 * 88741 * 8011 * 61753) := by norm_num
private lemma r_up_17_89 : 2 * (1001 * 17 * 89 * 249) <
    3 * (720 * 16 * 88 * 248)  := by norm_num
private lemma r_lo_17_97 : 3 * (5964663053668970579929 * 83521 * 832972004929 * 40401) ≤
    2 * (8292538154279302491267 * 88741 * 841648796647 * 40603) := by norm_num
private lemma r_up_17_97 : 2 * (1001 * 17 * 97 * 202) <
    3 * (720 * 16 * 96 * 201)  := by norm_num
private lemma r_lo_17_101 : 3 * (5964663053668970579929 * 83521 * 10201 * 34596) ≤
    2 * (8292538154279302491267 * 88741 * 10303 * 34783) := by norm_num
private lemma r_up_17_101 : 2 * (1001 * 17 * 101 * 187) <
    3 * (720 * 16 * 100 * 186)  := by norm_num
private lemma r_lo_17_103 : 3 * (5964663053668970579929 * 83521 * 112550881 * 32041) ≤
    2 * (8292538154279302491267 * 88741 * 113654321 * 32221) := by norm_num
private lemma r_up_17_103 : 2 * (1001 * 17 * 103 * 180) <
    3 * (720 * 16 * 102 * 179)  := by norm_num
private lemma r_lo_17_107 : 3 * (5964663053668970579929 * 83521 * 131079601 * 28224) ≤
    2 * (8292538154279302491267 * 88741 * 132316201 * 28393) := by norm_num
private lemma r_up_17_107 : 2 * (1001 * 17 * 107 * 169) <
    3 * (720 * 16 * 106 * 168)  := by norm_num
private lemma r_lo_17_109 : 3 * (5964663053668970579929 * 83521 * 1677100110841 * 26569) ≤
    2 * (8292538154279302491267 * 88741 * 1692628815571 * 26733) := by norm_num
private lemma r_up_17_109 : 2 * (1001 * 17 * 109 * 164) <
    3 * (720 * 16 * 108 * 163)  := by norm_num
private lemma r_lo_17_113 : 3 * (5964663053668970579929 * 83521 * 12769 * 24025) ≤
    2 * (8292538154279302491267 * 88741 * 12883 * 24181) := by norm_num
private lemma r_up_17_113 : 2 * (1001 * 17 * 113 * 156) <
    3 * (720 * 16 * 112 * 155)  := by norm_num
private lemma r_lo_17_127 : 3 * (5964663053668970579929 * 83521 * 260144641 * 18225) ≤
    2 * (8292538154279302491267 * 88741 * 262209281 * 18361) := by norm_num
private lemma r_up_17_127 : 2 * (1001 * 17 * 127 * 136) <
    3 * (720 * 16 * 126 * 135)  := by norm_num
private lemma r_lo_19_47 : 3 * (5964663053668970579929 * 130321 * 2209 * 6305121) ≤
    2 * (8292538154279302491267 * 137561 * 2257 * 6307633) := by norm_num
private lemma r_up_19_47 : 2 * (1001 * 19 * 47 * 2579) <
    3 * (720 * 18 * 46 * 2578)  := by norm_num
private lemma r_lo_19_53 : 3 * (5964663053668970579929 * 130321 * 7890481 * 123201) ≤
    2 * (8292538154279302491267 * 137561 * 8042221 * 123553) := by norm_num
private lemma r_up_19_53 : 2 * (1001 * 19 * 53 * 352) <
    3 * (720 * 18 * 52 * 351)  := by norm_num
private lemma r_lo_19_59 : 3 * (5964663053668970579929 * 130321 * 3481 * 43264) ≤
    2 * (8292538154279302491267 * 137561 * 3541 * 43473) := by norm_num
private lemma r_up_19_59 : 2 * (1001 * 19 * 59 * 209) <
    3 * (720 * 18 * 58 * 208)  := by norm_num
private lemma r_lo_19_61 : 3 * (5964663053668970579929 * 130321 * 51520374361 * 34596) ≤
    2 * (8292538154279302491267 * 137561 * 52379047267 * 34783) := by norm_num
private lemma r_up_19_61 : 2 * (1001 * 19 * 61 * 187) <
    3 * (720 * 18 * 60 * 186)  := by norm_num
private lemma r_lo_19_67 : 3 * (5964663053668970579929 * 130321 * 20151121 * 21316) ≤
    2 * (8292538154279302491267 * 137561 * 20456441 * 21463) := by norm_num
private lemma r_up_19_67 : 2 * (1001 * 19 * 67 * 147) <
    3 * (720 * 18 * 66 * 146)  := by norm_num
private lemma r_lo_19_71 : 3 * (5964663053668970579929 * 130321 * 5041 * 16900) ≤
    2 * (8292538154279302491267 * 137561 * 5113 * 17031) := by norm_num
private lemma r_up_19_71 : 2 * (1001 * 19 * 71 * 131) <
    3 * (720 * 18 * 70 * 130)  := by norm_num
private lemma r_lo_19_73 : 3 * (5964663053668970579929 * 130321 * 28398241 * 15129) ≤
    2 * (8292538154279302491267 * 137561 * 28792661 * 15253) := by norm_num
private lemma r_up_19_73 : 2 * (1001 * 19 * 73 * 124) <
    3 * (720 * 18 * 72 * 123)  := by norm_num
private lemma r_lo_19_79 : 3 * (5964663053668970579929 * 130321 * 38950081 * 11881) ≤
    2 * (8292538154279302491267 * 137561 * 39449441 * 11991) := by norm_num
private lemma r_up_19_79 : 2 * (1001 * 19 * 79 * 110) <
    3 * (720 * 18 * 78 * 109)  := by norm_num
private lemma r_lo_19_83 : 3 * (5964663053668970579929 * 130321 * 47458321 * 10404) ≤
    2 * (8292538154279302491267 * 137561 * 48037081 * 10507) := by norm_num
private lemma r_up_19_83 : 2 * (1001 * 19 * 83 * 103) <
    3 * (720 * 18 * 82 * 102)  := by norm_num
private lemma r_lo_23_37 : 3 * (5964663053668970579929 * 279841 * 1874161 * 59049) ≤
    2 * (8292538154279302491267 * 292561 * 1926221 * 59293) := by norm_num
private lemma r_up_23_37 : 2 * (1001 * 23 * 37 * 244) <
    3 * (720 * 22 * 36 * 243)  := by norm_num
private lemma r_lo_23_41 : 3 * (5964663053668970579929 * 279841 * 1681 * 21316) ≤
    2 * (8292538154279302491267 * 292561 * 1723 * 21463) := by norm_num
private lemma r_up_23_41 : 2 * (1001 * 23 * 41 * 148) <
    3 * (720 * 22 * 40 * 147)  := by norm_num
private lemma r_lo_23_43 : 3 * (5964663053668970579929 * 279841 * 3418801 * 15625) ≤
    2 * (8292538154279302491267 * 292561 * 3500201 * 15751) := by norm_num
private lemma r_up_23_43 : 2 * (1001 * 23 * 43 * 126) <
    3 * (720 * 22 * 42 * 125)  := by norm_num
private lemma r_lo_23_47 : 3 * (5964663053668970579929 * 279841 * 2209 * 10000) ≤
    2 * (8292538154279302491267 * 292561 * 2257 * 10101) := by norm_num
private lemma r_up_23_47 : 2 * (1001 * 23 * 47 * 101) <
    3 * (720 * 22 * 46 * 100)  := by norm_num
private lemma r_lo_23_53 : 3 * (5964663053668970579929 * 279841 * 7890481 * 6400) ≤
    2 * (8292538154279302491267 * 292561 * 8042221 * 6481) := by norm_num
private lemma r_up_23_53 : 2 * (1001 * 23 * 53 * 81) <
    3 * (720 * 22 * 52 * 80)  := by norm_num
private lemma r_lo_23_59 : 3 * (5964663053668970579929 * 279841 * 3481 * 4761) ≤
    2 * (8292538154279302491267 * 292561 * 3541 * 4831) := by norm_num
private lemma r_up_23_59 : 2 * (1001 * 23 * 59 * 70) <
    3 * (720 * 22 * 58 * 69)  := by norm_num
private lemma r_lo_23_61 : 3 * (5964663053668970579929 * 279841 * 51520374361 * 4489) ≤
    2 * (8292538154279302491267 * 292561 * 52379047267 * 4557) := by norm_num
private lemma r_up_23_61 : 2 * (1001 * 23 * 61 * 68) <
    3 * (720 * 22 * 60 * 67)  := by norm_num
private lemma r_17_67_eq2 : 2 * (1001 * 88741 * 67 * 3343) <
    3 * (720 * 83521 * 66 * 3342)  := by norm_num
private lemma r_17_67_ge3 : 3 * (5964663053668970579929 * 24137569 * 20151121 * 11175649) ≤
    2 * (8292538154279302491267 * 25646167 * 20456441 * 11178993) := by norm_num
private lemma r_19_47_eq1 : 2 * (1001 * 19 * 2257 * 2521) <
    3 * (720 * 18 * 2209 * 2520)  := by norm_num
private lemma r_19_47_ge2 : 3 * (5964663053668970579929 * 130321 * 4879681 * 6538249) ≤
    2 * (8292538154279302491267 * 137561 * 4985761 * 6540807) := by norm_num

private lemma close_mono_h3 {b p3 q4 q5 n3 d3 n4 d4 Nlo Mup : ℕ} (hb0 : b ≠ 0)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hb1 : 1 ≤ 3 * b ^ 2)
    (hp3 : p3.Prime) (hq4 : q4.Prime) (hq5 : q5.Prime)
    (h73 : 7 ≠ p3) (h74 : 7 ≠ q4) (h75 : 7 ≠ q5)
    (h113 : 11 ≠ p3) (h114 : 11 ≠ q4) (h115 : 11 ≠ q5)
    (h133 : 13 ≠ p3) (h134 : 13 ≠ q4) (h135 : 13 ≠ q5)
    (h34 : p3 ≠ q4) (h35 : p3 ≠ q5) (h45 : q4 ≠ q5)
    (hpf : b.primeFactors = {7, 11, 13, p3, q4, q5})
    (hd3 : 0 < d3) (hd4 : 0 < d4) (_hp3_1 : 1 < p3) (_hq4_1 : 1 < q4) (hM1 : 1 < Mup)
    (he5 : 1 ≤ b.factorization q5)
    (hl_base : 8292538154279302491267 * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) * 13 ^ (2 * b.factorization 13)) ≤
      5964663053668970579929 * (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) * sigma 1 (13 ^ (2 * b.factorization 13))))
    (hu_base : 720 * (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) * sigma 1 (13 ^ (2 * b.factorization 13))) ≤
      1001 * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) * 13 ^ (2 * b.factorization 13)))
    (hl3 : n3 * p3 ^ (2 * b.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * b.factorization p3)))
    (hl4 : n4 * q4 ^ (2 * b.factorization q4) ≤ d4 * sigma 1 (q4 ^ (2 * b.factorization q4)))
    (hsplit : q5 ≤ Nlo ∨ Mup ≤ q5)
    (hr_lo : 3 * (5964663053668970579929 * d3 * d4 * Nlo ^ 2) ≤ 2 * (8292538154279302491267 * n3 * n4 * (Nlo ^ 2 + Nlo + 1)))
    (hr_up : 2 * (1001 * p3 * q4 * Mup) < 3 * (720 * (p3 - 1) * (q4 - 1) * (Mup - 1))) :
    False := by
  obtain ⟨hbsq, hs0⟩ := factor_b6_h3 hb0 hp3 hq4 hq5 h73 h74 h75 h113 h114 h115 h133 h134 h135 h34 h35 h45 hpf
  rcases hsplit with hlo | hup
  · have hl5 := lo_mono_h3 hq5 he5 hlo
    have hL := lo_step_h3 (lo_step_h3 (lo_step_h3 hl_base hl3) hl4) hl5
    rw [← hbsq, ← hs0] at hL
    have hDpos : 0 < 5964663053668970579929 * d3 * d4 * Nlo ^ 2 := by
      have hNlo : 0 < Nlo := lt_of_lt_of_le hq5.pos hlo
      positivity
    exact elim_lower_h3 hDpos heq hb1 hL hr_lo
  · have hu3 := sigma_p2e_upper_h3 (p := p3) (e := b.factorization p3) hp3
    have hu4 := sigma_p2e_upper_h3 (p := q4) (e := b.factorization q4) hq4
    have hu5 := up_mono_h3 (e := b.factorization q5) hq5 hM1 hup
    have hU := up_step_h3 (up_step_h3 (up_step_h3 hu_base hu3) hu4) hu5
    rw [← hbsq, ← hs0] at hU
    have hmem : ∀ x, x ∈ ({7, 11, 13, p3, q4, q5} : Finset ℕ) → 1 ≤ b.factorization x := fun x hx =>
      ((Nat.prime_of_mem_primeFactors (hpf ▸ hx)).dvd_iff_one_le_factorization hb0).mp
        (Nat.dvd_of_mem_primeFactors (hpf ▸ hx))
    have h7p : 49 ≤ 7 ^ (2 * b.factorization 7) := by
      have := hmem 7 (by simp); exact le_trans (by norm_num : 49 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by linarith only [this]))
    have h11p : 121 ≤ 11 ^ (2 * b.factorization 11) := by
      have := hmem 11 (by simp); exact le_trans (by norm_num : 121 ≤ 11 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by linarith only [this]))
    have h13p : 169 ≤ 13 ^ (2 * b.factorization 13) := by
      have := hmem 13 (by simp); exact le_trans (by norm_num : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by linarith only [this]))
    have hbase : 720 < 7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) * 13 ^ (2 * b.factorization 13) :=
      lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul h7p h11p) h13p)
    have hp3p : p3 - 1 ≤ p3 ^ (2 * b.factorization p3) := by
      have := hmem p3 (by simp); exact le_trans (Nat.sub_le p3 1) (Nat.le_self_pow (by linarith only [this]) p3)
    have hq4p : q4 - 1 ≤ q4 ^ (2 * b.factorization q4) := by
      have := hmem q4 (by simp); exact le_trans (Nat.sub_le q4 1) (Nat.le_self_pow (by linarith only [this]) q4)
    have hq5p : Mup - 1 ≤ q5 ^ (2 * b.factorization q5) :=
      le_trans (Nat.sub_le Mup 1) (le_trans hup (Nat.le_self_pow (by linarith only [he5]) q5))
    have hDb : 720 * (p3 - 1) * (q4 - 1) * (Mup - 1) < b ^ 2 := by
      rw [hbsq]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hbase hp3p (pow_pos hp3.pos _))
          hq4p (pow_pos hq4.pos _))
        hq5p (pow_pos hq5.pos _)
    exact elim_upper_h3 heq hb1 hDb hU hr_up

private lemma primes_67_127 {q : ℕ} (h1 : 67 ≤ q) (h2 : q ≤ 127) (hp : q.Prime) :
    q ∈ ({67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hp (by norm_num)

private lemma primes_47_83 {q : ℕ} (h1 : 47 ≤ q) (h2 : q ≤ 83) (hp : q.Prime) :
    q ∈ ({47, 53, 59, 61, 67, 71, 73, 79, 83} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hp (by norm_num)

private lemma primes_37_61 {q : ℕ} (h1 : 37 ≤ q) (h2 : q ≤ 61) (hp : q.Prime) :
    q ∈ ({37, 41, 43, 47, 53, 59, 61} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hp (by norm_num)

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro b hodd _ _ hc6 h49 h121 h169 hbr _ _ _ _ _ hs3 hs5 hs7 _ hs19 hs31 _ _ _ heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb1 : 1 ≤ 3 * b ^ 2 :=
    le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (pow_pos hb_pos 2))
  have hs29 : ¬ 29 ∣ sigma 1 (b ^ 2) := not_dvd_29_h3 hb0 heq
  have hs43 : ¬ 43 ∣ sigma 1 (b ^ 2) := not_dvd_43_h3 hb0 heq
  have hs2801 : ¬ 2801 ∣ sigma 1 (b ^ 2) := not_dvd_2801_h3 hb0 heq
  have hs30941 : ¬ 30941 ∣ sigma 1 (b ^ 2) := not_dvd_30941_h3 hb0 heq
  have he7_2 : 2 ≤ b.factorization 7 := by
    rw [show (49 : ℕ) = 7 ^ 2 by norm_num] at h49
    exact ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hb0).mp h49
  have he7_3 : 3 ≤ b.factorization 7 := by
    by_contra hlt
    have heq2 : b.factorization 7 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7_2
    have hd : 2801 ∣ sigma 1 (7 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs2801 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heq2 hd)
  have he7_4 : 4 ≤ b.factorization 7 := by
    by_contra hlt
    have heq3 : b.factorization 7 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7_3
    have hd : 29 ∣ sigma 1 (7 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs29 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heq3 hd)
  have he11_2 : 2 ≤ b.factorization 11 := by
    rw [show (121 : ℕ) = 11 ^ 2 by norm_num] at h121
    exact ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hb0).mp h121
  have he11_3 : 3 ≤ b.factorization 11 := by
    by_contra hlt
    have heq2 : b.factorization 11 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he11_2
    have hd : 5 ∣ sigma 1 (11 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs5 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heq2 hd)
  have he11_4 : 4 ≤ b.factorization 11 := by
    by_contra hlt
    have heq3 : b.factorization 11 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he11_3
    have hd : 43 ∣ sigma 1 (11 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs43 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heq3 hd)
  have he13_2 : 2 ≤ b.factorization 13 := by
    rw [show (169 : ℕ) = 13 ^ 2 by norm_num] at h169
    exact ((by decide : Nat.Prime 13).pow_dvd_iff_le_factorization hb0).mp h169
  have he13_3 : 3 ≤ b.factorization 13 := by
    by_contra hlt
    have heq2 : b.factorization 13 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he13_2
    have hd : 30941 ∣ sigma 1 (13 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 13), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs30941 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heq2 hd)
  have hl7 : 6725601 * 7 ^ (2 * b.factorization 7) ≤ 5764801 * sigma 1 (7 ^ (2 * b.factorization 7)) := by
    have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 7) he7_4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl11 : 235794769 * 11 ^ (2 * b.factorization 11) ≤ 214358881 * sigma 1 (11 ^ (2 * b.factorization 11)) := by
    have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 11) he11_4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl13 : 5229043 * 13 ^ (2 * b.factorization 13) ≤ 4826809 * sigma 1 (13 ^ (2 * b.factorization 13)) := by
    have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 13) he13_3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl_base := lo_step_h3 (lo_step_h3 hl7 hl11) hl13
  have hu_base := up_step_h3 (up_step_h3 (sigma_p2e_upper_h3 (p := 7) (e := b.factorization 7) (by decide))
    (sigma_p2e_upper_h3 (p := 11) (e := b.factorization 11) (by decide))) (sigma_p2e_upper_h3 (p := 13) (e := b.factorization 13) (by decide))
  have h7d : 7 ∣ b := dvd_trans (by decide) h49
  have h11d : 11 ∣ b := dvd_trans (by decide) h121
  have h13d : 13 ∣ b := dvd_trans (by decide) h169
  have hf_ge1 : ∀ {p : ℕ}, p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hm)
  rcases hbr with ⟨hp3d, hp3sq, ⟨p4, hp4_p, hp4_d, hp4_lo, hp4_hi⟩⟩ | ⟨hp3d, hp3sq, _, ⟨p4, hp4_p, hp4_d, hp4_lo, hp4_hi⟩⟩ | ⟨hp3d, hp3sq, _, _, ⟨p4, hp4_p, hp4_d, hp4_lo, hp4_hi⟩⟩
  · have he3_2 : 2 ≤ b.factorization 17 := by
      rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hp3sq
      exact ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization hb0).mp hp3sq
    have hl3 : 88741 * 17 ^ (2 * b.factorization 17) ≤ 83521 * sigma 1 (17 ^ (2 * b.factorization 17)) := by
      have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 17) he3_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hsub5 : ({7, 11, 13, 17, p4} : Finset ℕ) ⊆ b.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h7d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h11d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h13d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨by decide, hp3d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩
    have h7p4 : 7 ≠ p4 := by linarith only [hp4_lo]
    have h11p4 : 11 ≠ p4 := by linarith only [hp4_lo]
    have h13p4 : 13 ≠ p4 := by linarith only [hp4_lo]
    have hp3p4 : 17 ≠ p4 := by linarith only [hp4_lo]
    have hcard5 : ({7, 11, 13, 17, p4} : Finset ℕ).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h7p4]), Finset.card_insert_of_notMem (by simp [h11p4]),
        Finset.card_insert_of_notMem (by simp [h13p4]), Finset.card_insert_of_notMem (by simp [hp3p4]), Finset.card_singleton]
    obtain ⟨p5, hp5_mem, hp5_not⟩ : ∃ p5 ∈ b.primeFactors, p5 ∉ ({7, 11, 13, 17, p4} : Finset ℕ) := by
      by_contra hnone; push Not at hnone
      have hle : b.primeFactors.card ≤ ({7, 11, 13, 17, p4} : Finset ℕ).card := Finset.card_le_card hnone
      linarith only [hle, hc6, hcard5]
    have hp5_p : p5.Prime := Nat.prime_of_mem_primeFactors hp5_mem
    have hp5_d : p5 ∣ b := Nat.dvd_of_mem_primeFactors hp5_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp5_not
    rcases hp5_not with ⟨h7p5, h11p5, h13p5, hp3p5, hp4p5⟩
    replace h7p5 : 7 ≠ p5 := Ne.symm h7p5
    replace h11p5 : 11 ≠ p5 := Ne.symm h11p5
    replace h13p5 : 13 ≠ p5 := Ne.symm h13p5
    replace hp3p5 : 17 ≠ p5 := Ne.symm hp3p5
    replace hp4p5 : p4 ≠ p5 := Ne.symm hp4p5
    have hpf : b.primeFactors = {7, 11, 13, 17, p4, p5} := by
      have hsub6 : ({7, 11, 13, 17, p4, p5} : Finset ℕ) ⊆ b.primeFactors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | hrest
        · exact Nat.mem_primeFactors.mpr ⟨by decide, h7d, hb0⟩
        · rcases hrest with rfl | rfl | rfl | rfl | rfl
          · exact Nat.mem_primeFactors.mpr ⟨by decide, h11d, hb0⟩
          · exact Nat.mem_primeFactors.mpr ⟨by decide, h13d, hb0⟩
          · exact Nat.mem_primeFactors.mpr ⟨by decide, hp3d, hb0⟩
          · exact Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩
          · exact hp5_mem
      have hc : ({7, 11, 13, 17, p4, p5} : Finset ℕ).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [h7p4, h7p5]), Finset.card_insert_of_notMem (by simp [h11p4, h11p5]),
          Finset.card_insert_of_notMem (by simp [h13p4, h13p5]), Finset.card_insert_of_notMem (by simp [hp3p4, hp3p5]),
          Finset.card_insert_of_notMem (by simp [hp4p5]), Finset.card_singleton]
      exact (Finset.eq_of_subset_of_card_le hsub6 (by rw [hc6, hc])).symm
    by_cases hp5_small : p5 ≤ 66
    · have hep4 : 1 ≤ b.factorization p4 := hf_ge1 hp4_p (Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩)
      have hep5 : 1 ≤ b.factorization p5 := hf_ge1 hp5_p hp5_mem
      have hl4s := lo_mono_h3 hp4_p hep4 hp4_hi
      have hl5s := lo_mono_h3 hp5_p hep5 hp5_small
      obtain ⟨hbsq, hs0⟩ := factor_b6_h3 hb0 (by decide) hp4_p hp5_p (by decide) h7p4 h7p5
        (by decide) h11p4 h11p5 (by decide) h13p4 h13p5 hp3p4 hp3p5 hp4p5 hpf
      have hL := lo_step_h3 (lo_step_h3 (lo_step_h3 hl_base hl3) hl4s) hl5s
      rw [← hbsq, ← hs0] at hL
      exact elim_lower_h3 (by positivity) heq hb1 hL r_small_17
    · push Not at hp5_small
      have hswap : ∃ q4 q5, q4.Prime ∧ q5.Prime ∧ 67 ≤ q4 ∧ q4 ≤ 127 ∧ q4 < q5 ∧
          7 ≠ q4 ∧ 7 ≠ q5 ∧ 11 ≠ q4 ∧ 11 ≠ q5 ∧ 13 ≠ q4 ∧ 13 ≠ q5 ∧ 17 ≠ q4 ∧ 17 ≠ q5 ∧
          q4 ∈ b.primeFactors ∧ q5 ∈ b.primeFactors ∧ b.primeFactors = {7, 11, 13, 17, q4, q5} := by
        rcases lt_or_gt_of_ne hp4p5 with hlt | hgt
        · exact ⟨p4, p5, hp4_p, hp5_p, hp4_lo, hp4_hi, hlt, h7p4, h7p5, h11p4, h11p5, h13p4, h13p5, hp3p4, hp3p5,
            Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩, hp5_mem, hpf⟩
        · have hpf' : b.primeFactors = {7, 11, 13, 17, p5, p4} := by rw [hpf, Finset.pair_comm p4 p5]
          exact ⟨p5, p4, hp5_p, hp4_p, hp5_small, le_trans (le_of_lt hgt) hp4_hi, hgt, h7p5, h7p4, h11p5, h11p4, h13p5, h13p4, hp3p5, hp3p4,
            hp5_mem, Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩, hpf'⟩
      rcases hswap with ⟨q4, q5, hq4_p, hq5_p, hq4_lo, hq4_hi, hq45, h7q4, h7q5, h11q4, h11q5, h13q4, h13q5, h3q4, h3q5, hq4m, hq5m, hpfq⟩
      have hq4_list : q4 ∈ ({67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) :=
        primes_67_127 hq4_lo hq4_hi hq4_p
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq4_list
      have he5 : 1 ≤ b.factorization q5 := hf_ge1 hq5_p hq5m
      rcases hq4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have he4_1 : 1 ≤ b.factorization 67 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 67 := by
          by_contra hlt
          have heqk : b.factorization 67 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (67 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 67), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 20456441 * 67 ^ (2 * b.factorization 67) ≤ 20151121 * sigma 1 (67 ^ (2 * b.factorization 67)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 67) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have htri : q5 ≤ 3336 ∨ 3345 ≤ q5 ∨ q5 = 3343 := by
          by_cases h1 : q5 ≤ 3336
          · exact Or.inl h1
          · by_cases h2 : 3345 ≤ q5
            · exact Or.inr (Or.inl h2)
            · push Not at h1 h2
              have : q5 = 3343 := by
                interval_cases q5 <;> first | rfl | exact absurd hq5_p (by norm_num)
              exact Or.inr (Or.inr this)
        rcases htri with hlo | hup | rfl
        · exact close_mono_h3 (Nlo := 3336) (Mup := 3345) hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
            (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
            hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
            (Or.inl hlo) r_lo_17_67 r_up_17_67
        · exact close_mono_h3 (Nlo := 3336) (Mup := 3345) hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
            (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
            hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
            (Or.inr hup) r_lo_17_67 r_up_17_67
        · obtain ⟨hbsq, hs0⟩ := factor_b6_h3 hb0 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpfq
          by_cases h17_3 : 3 ≤ b.factorization 17
          · have hl3' : 25646167 * 17 ^ (2 * b.factorization 17) ≤ 24137569 * sigma 1 (17 ^ (2 * b.factorization 17)) := by
              have h := sigma_p2e_lower_h3 (by norm_num : Nat.Prime 17) h17_3
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h; norm_num at h ⊢; exact h
            have hl5' := lo_mono_h3 (by norm_num : Nat.Prime 3343) he5 (le_refl 3343)
            have hL := lo_step_h3 (lo_step_h3 (lo_step_h3 hl_base hl3') hl4) hl5'
            rw [← hbsq, ← hs0] at hL
            exact elim_lower_h3 (by positivity) heq hb1 hL r_17_67_ge3
          · have he17_eq : b.factorization 17 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h17_3)) he3_2
            have hu3' : 83521 * sigma 1 (17 ^ (2 * b.factorization 17)) ≤ 88741 * 17 ^ (2 * b.factorization 17) := by
              rw [he17_eq, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
            have hu4' := sigma_p2e_upper_h3 (p := 67) (e := b.factorization 67) (by norm_num)
            have hu5' := sigma_p2e_upper_h3 (p := 3343) (e := b.factorization 3343) (by norm_num)
            have hU := up_step_h3 (up_step_h3 (up_step_h3 hu_base hu3') hu4') hu5'
            rw [← hbsq, ← hs0] at hU
            have h7p : 49 ≤ 7 ^ (2 * b.factorization 7) :=
              le_trans (by norm_num : 49 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by linarith only [he7_4]))
            have h11p : 121 ≤ 11 ^ (2 * b.factorization 11) :=
              le_trans (by norm_num : 121 ≤ 11 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by linarith only [he11_4]))
            have h13p : 169 ≤ 13 ^ (2 * b.factorization 13) :=
              le_trans (by norm_num : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by linarith only [he13_3]))
            have hbase : 720 < 7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) * 13 ^ (2 * b.factorization 13) :=
              lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul h7p h11p) h13p)
            have h17p : 83521 ≤ 17 ^ (2 * b.factorization 17) := by rw [he17_eq]; norm_num
            have h67p : 66 ≤ 67 ^ (2 * b.factorization 67) :=
              le_trans (by norm_num : 66 ≤ 67) (Nat.le_self_pow (by have := hf_ge1 (by norm_num : Nat.Prime 67) (by rw [hpfq]; simp); linarith only [this]) 67)
            have h3343p : 3342 ≤ 3343 ^ (2 * b.factorization 3343) :=
              le_trans (by norm_num : 3342 ≤ 3343) (Nat.le_self_pow (by linarith only [he5]) 3343)
            have hDb : 720 * 83521 * 66 * 3342 < b ^ 2 := by
              rw [hbsq]
              exact Nat.mul_lt_mul_of_lt_of_le
                (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hbase h17p (by positivity))
                  h67p (by positivity))
                h3343p (by positivity)
            exact elim_upper_h3 heq hb1 hDb hU r_17_67_eq2
      · have he4_1 : 1 ≤ b.factorization 71 := hf_ge1 (by decide) hq4m
        have hl4 : 5113 * 71 ^ (2 * b.factorization 71) ≤ 5041 * sigma 1 (71 ^ (2 * b.factorization 71)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 71) he4_1
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 865 ∨ 869 ≤ q5 := by
          by_contra hnot; push Not at hnot
          rcases hnot with ⟨h1, h2⟩
          interval_cases q5 <;> exact absurd hq5_p (by norm_num)
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_17_71 r_up_17_71
      · have he4_1 : 1 ≤ b.factorization 73 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 73 := by
          by_contra hlt
          have heqk : b.factorization 73 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (73 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 73), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 28792661 * 73 ^ (2 * b.factorization 73) ≤ 28398241 * sigma 1 (73 ^ (2 * b.factorization 73)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 73) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 648 ∨ 649 ≤ q5 := le_or_gt q5 648
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_17_73 r_up_17_73
      · have he4_1 : 1 ≤ b.factorization 79 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 79 := by
          by_contra hlt
          have heqk : b.factorization 79 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (79 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 79), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 39449441 * 79 ^ (2 * b.factorization 79) ≤ 38950081 * sigma 1 (79 ^ (2 * b.factorization 79)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 79) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 385 ∨ 386 ≤ q5 := le_or_gt q5 385
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_17_79 r_up_17_79
      · have he4_1 : 1 ≤ b.factorization 83 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 83 := by
          by_contra hlt
          have heqk : b.factorization 83 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 19 ∣ sigma 1 (83 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 83), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs19 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 48037081 * 83 ^ (2 * b.factorization 83) ≤ 47458321 * sigma 1 (83 ^ (2 * b.factorization 83)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 83) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 311 ∨ 312 ≤ q5 := le_or_gt q5 311
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_17_83 r_up_17_83
      · have he4_1 : 1 ≤ b.factorization 89 := hf_ge1 (by decide) hq4m
        have hl4 : 8011 * 89 ^ (2 * b.factorization 89) ≤ 7921 * sigma 1 (89 ^ (2 * b.factorization 89)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 89) he4_1
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 248 ∨ 249 ≤ q5 := le_or_gt q5 248
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_17_89 r_up_17_89
      · have he4_1 : 1 ≤ b.factorization 97 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 97 := by
          by_contra hlt
          have heqk : b.factorization 97 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (97 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have he4_3 : 3 ≤ b.factorization 97 := by
          by_contra hlt
          have heqk : b.factorization 97 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_2
          have hd : 31 ∣ sigma 1 (97 ^ (2 * 2)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs31 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 841648796647 * 97 ^ (2 * b.factorization 97) ≤ 832972004929 * sigma 1 (97 ^ (2 * b.factorization 97)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 97) he4_3
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 201 ∨ 202 ≤ q5 := le_or_gt q5 201
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_17_97 r_up_17_97
      · have he4_1 : 1 ≤ b.factorization 101 := hf_ge1 (by decide) hq4m
        have hl4 : 10303 * 101 ^ (2 * b.factorization 101) ≤ 10201 * sigma 1 (101 ^ (2 * b.factorization 101)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 101) he4_1
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 186 ∨ 187 ≤ q5 := le_or_gt q5 186
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_17_101 r_up_17_101
      · have he4_1 : 1 ≤ b.factorization 103 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 103 := by
          by_contra hlt
          have heqk : b.factorization 103 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (103 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 103), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 113654321 * 103 ^ (2 * b.factorization 103) ≤ 112550881 * sigma 1 (103 ^ (2 * b.factorization 103)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 103) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 179 ∨ 180 ≤ q5 := le_or_gt q5 179
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_17_103 r_up_17_103
      · have he4_1 : 1 ≤ b.factorization 107 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 107 := by
          by_contra hlt
          have heqk : b.factorization 107 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 7 ∣ sigma 1 (107 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs7 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 132316201 * 107 ^ (2 * b.factorization 107) ≤ 131079601 * sigma 1 (107 ^ (2 * b.factorization 107)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 107) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 168 ∨ 169 ≤ q5 := le_or_gt q5 168
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_17_107 r_up_17_107
      · have he4_1 : 1 ≤ b.factorization 109 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 109 := by
          by_contra hlt
          have heqk : b.factorization 109 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (109 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have he4_3 : 3 ≤ b.factorization 109 := by
          by_contra hlt
          have heqk : b.factorization 109 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_2
          have hd : 31 ∣ sigma 1 (109 ^ (2 * 2)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs31 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 1692628815571 * 109 ^ (2 * b.factorization 109) ≤ 1677100110841 * sigma 1 (109 ^ (2 * b.factorization 109)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 109) he4_3
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 163 ∨ 164 ≤ q5 := le_or_gt q5 163
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_17_109 r_up_17_109
      · have he4_1 : 1 ≤ b.factorization 113 := hf_ge1 (by decide) hq4m
        have hl4 : 12883 * 113 ^ (2 * b.factorization 113) ≤ 12769 * sigma 1 (113 ^ (2 * b.factorization 113)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 113) he4_1
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 155 ∨ 156 ≤ q5 := le_or_gt q5 155
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_17_113 r_up_17_113
      · have he4_1 : 1 ≤ b.factorization 127 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 127 := by
          by_contra hlt
          have heqk : b.factorization 127 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (127 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 127), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 262209281 * 127 ^ (2 * b.factorization 127) ≤ 260144641 * sigma 1 (127 ^ (2 * b.factorization 127)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 127) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 135 ∨ 136 ≤ q5 := le_or_gt q5 135
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_17_127 r_up_17_127
  · have he3_2 : 2 ≤ b.factorization 19 := by
      rw [show (361 : ℕ) = 19 ^ 2 by norm_num] at hp3sq
      exact ((by decide : Nat.Prime 19).pow_dvd_iff_le_factorization hb0).mp hp3sq
    have hl3 : 137561 * 19 ^ (2 * b.factorization 19) ≤ 130321 * sigma 1 (19 ^ (2 * b.factorization 19)) := by
      have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 19) he3_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hsub5 : ({7, 11, 13, 19, p4} : Finset ℕ) ⊆ b.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h7d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h11d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h13d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨by decide, hp3d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩
    have h7p4 : 7 ≠ p4 := by linarith only [hp4_lo]
    have h11p4 : 11 ≠ p4 := by linarith only [hp4_lo]
    have h13p4 : 13 ≠ p4 := by linarith only [hp4_lo]
    have hp3p4 : 19 ≠ p4 := by linarith only [hp4_lo]
    have hcard5 : ({7, 11, 13, 19, p4} : Finset ℕ).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h7p4]), Finset.card_insert_of_notMem (by simp [h11p4]),
        Finset.card_insert_of_notMem (by simp [h13p4]), Finset.card_insert_of_notMem (by simp [hp3p4]), Finset.card_singleton]
    obtain ⟨p5, hp5_mem, hp5_not⟩ : ∃ p5 ∈ b.primeFactors, p5 ∉ ({7, 11, 13, 19, p4} : Finset ℕ) := by
      by_contra hnone; push Not at hnone
      have hle : b.primeFactors.card ≤ ({7, 11, 13, 19, p4} : Finset ℕ).card := Finset.card_le_card hnone
      linarith only [hle, hc6, hcard5]
    have hp5_p : p5.Prime := Nat.prime_of_mem_primeFactors hp5_mem
    have hp5_d : p5 ∣ b := Nat.dvd_of_mem_primeFactors hp5_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp5_not
    rcases hp5_not with ⟨h7p5, h11p5, h13p5, hp3p5, hp4p5⟩
    replace h7p5 : 7 ≠ p5 := Ne.symm h7p5
    replace h11p5 : 11 ≠ p5 := Ne.symm h11p5
    replace h13p5 : 13 ≠ p5 := Ne.symm h13p5
    replace hp3p5 : 19 ≠ p5 := Ne.symm hp3p5
    replace hp4p5 : p4 ≠ p5 := Ne.symm hp4p5
    have hpf : b.primeFactors = {7, 11, 13, 19, p4, p5} := by
      have hsub6 : ({7, 11, 13, 19, p4, p5} : Finset ℕ) ⊆ b.primeFactors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | hrest
        · exact Nat.mem_primeFactors.mpr ⟨by decide, h7d, hb0⟩
        · rcases hrest with rfl | rfl | rfl | rfl | rfl
          · exact Nat.mem_primeFactors.mpr ⟨by decide, h11d, hb0⟩
          · exact Nat.mem_primeFactors.mpr ⟨by decide, h13d, hb0⟩
          · exact Nat.mem_primeFactors.mpr ⟨by decide, hp3d, hb0⟩
          · exact Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩
          · exact hp5_mem
      have hc : ({7, 11, 13, 19, p4, p5} : Finset ℕ).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [h7p4, h7p5]), Finset.card_insert_of_notMem (by simp [h11p4, h11p5]),
          Finset.card_insert_of_notMem (by simp [h13p4, h13p5]), Finset.card_insert_of_notMem (by simp [hp3p4, hp3p5]),
          Finset.card_insert_of_notMem (by simp [hp4p5]), Finset.card_singleton]
      exact (Finset.eq_of_subset_of_card_le hsub6 (by rw [hc6, hc])).symm
    by_cases hp5_small : p5 ≤ 46
    · have hep4 : 1 ≤ b.factorization p4 := hf_ge1 hp4_p (Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩)
      have hep5 : 1 ≤ b.factorization p5 := hf_ge1 hp5_p hp5_mem
      have hl4s := lo_mono_h3 hp4_p hep4 hp4_hi
      have hl5s := lo_mono_h3 hp5_p hep5 hp5_small
      obtain ⟨hbsq, hs0⟩ := factor_b6_h3 hb0 (by decide) hp4_p hp5_p (by decide) h7p4 h7p5
        (by decide) h11p4 h11p5 (by decide) h13p4 h13p5 hp3p4 hp3p5 hp4p5 hpf
      have hL := lo_step_h3 (lo_step_h3 (lo_step_h3 hl_base hl3) hl4s) hl5s
      rw [← hbsq, ← hs0] at hL
      exact elim_lower_h3 (by positivity) heq hb1 hL r_small_19
    · push Not at hp5_small
      have hswap : ∃ q4 q5, q4.Prime ∧ q5.Prime ∧ 47 ≤ q4 ∧ q4 ≤ 83 ∧ q4 < q5 ∧
          7 ≠ q4 ∧ 7 ≠ q5 ∧ 11 ≠ q4 ∧ 11 ≠ q5 ∧ 13 ≠ q4 ∧ 13 ≠ q5 ∧ 19 ≠ q4 ∧ 19 ≠ q5 ∧
          q4 ∈ b.primeFactors ∧ q5 ∈ b.primeFactors ∧ b.primeFactors = {7, 11, 13, 19, q4, q5} := by
        rcases lt_or_gt_of_ne hp4p5 with hlt | hgt
        · exact ⟨p4, p5, hp4_p, hp5_p, hp4_lo, hp4_hi, hlt, h7p4, h7p5, h11p4, h11p5, h13p4, h13p5, hp3p4, hp3p5,
            Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩, hp5_mem, hpf⟩
        · have hpf' : b.primeFactors = {7, 11, 13, 19, p5, p4} := by rw [hpf, Finset.pair_comm p4 p5]
          exact ⟨p5, p4, hp5_p, hp4_p, hp5_small, le_trans (le_of_lt hgt) hp4_hi, hgt, h7p5, h7p4, h11p5, h11p4, h13p5, h13p4, hp3p5, hp3p4,
            hp5_mem, Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩, hpf'⟩
      rcases hswap with ⟨q4, q5, hq4_p, hq5_p, hq4_lo, hq4_hi, hq45, h7q4, h7q5, h11q4, h11q5, h13q4, h13q5, h3q4, h3q5, hq4m, hq5m, hpfq⟩
      have hq4_list : q4 ∈ ({47, 53, 59, 61, 67, 71, 73, 79, 83} : Finset ℕ) :=
        primes_47_83 hq4_lo hq4_hi hq4_p
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq4_list
      have he5 : 1 ≤ b.factorization q5 := hf_ge1 hq5_p hq5m
      rcases hq4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have he4_1 : 1 ≤ b.factorization 47 := hf_ge1 (by decide) hq4m
        have hl4 : 2257 * 47 ^ (2 * b.factorization 47) ≤ 2209 * sigma 1 (47 ^ (2 * b.factorization 47)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 47) he4_1
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have htri : q5 ≤ 2511 ∨ 2579 ≤ q5 ∨ (2521 ≤ q5 ∧ q5 ≤ 2557) := by
          by_cases h1 : q5 ≤ 2511
          · exact Or.inl h1
          · by_cases h2 : 2579 ≤ q5
            · exact Or.inr (Or.inl h2)
            · push Not at h1 h2
              have hq5_lo : 2521 ≤ q5 := by
                by_contra hlt; push Not at hlt
                interval_cases q5 <;> exact absurd hq5_p (by norm_num)
              have hq5_hi : q5 ≤ 2557 := by
                by_contra hlt; push Not at hlt
                interval_cases q5 <;> exact absurd hq5_p (by norm_num)
              exact Or.inr (Or.inr ⟨hq5_lo, hq5_hi⟩)
        rcases htri with hlo | hup | ⟨hmid_lo, hmid_hi⟩
        · exact close_mono_h3 (Nlo := 2511) (Mup := 2579) hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
            (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
            hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
            (Or.inl hlo) r_lo_19_47 r_up_19_47
        · exact close_mono_h3 (Nlo := 2511) (Mup := 2579) hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
            (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
            hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
            (Or.inr hup) r_lo_19_47 r_up_19_47
        · obtain ⟨hbsq, hs0⟩ := factor_b6_h3 hb0 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
            (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45) hpfq
          by_cases h47_2 : 2 ≤ b.factorization 47
          · have hl4' : 4985761 * 47 ^ (2 * b.factorization 47) ≤ 4879681 * sigma 1 (47 ^ (2 * b.factorization 47)) := by
              have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 47) h47_2
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h; norm_num at h ⊢; exact h
            have hl5' := lo_mono_h3 hq5_p he5 hmid_hi
            have hL := lo_step_h3 (lo_step_h3 (lo_step_h3 hl_base hl3) hl4') hl5'
            rw [← hbsq, ← hs0] at hL
            exact elim_lower_h3 (by positivity) heq hb1 hL r_19_47_ge2
          · have he47_eq : b.factorization 47 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h47_2)) he4_1
            have hu3' := sigma_p2e_upper_h3 (p := 19) (e := b.factorization 19) (by norm_num)
            have hu4' : 2209 * sigma 1 (47 ^ (2 * b.factorization 47)) ≤ 2257 * 47 ^ (2 * b.factorization 47) := by
              rw [he47_eq, sigma_one_apply_prime_pow (by decide : Nat.Prime 47), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
            have hu5' := up_mono_h3 (e := b.factorization q5) hq5_p (by decide) hmid_lo
            have hU := up_step_h3 (up_step_h3 (up_step_h3 hu_base hu3') hu4') hu5'
            rw [← hbsq, ← hs0] at hU
            have h7p : 49 ≤ 7 ^ (2 * b.factorization 7) :=
              le_trans (by norm_num : 49 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by linarith only [he7_4]))
            have h11p : 121 ≤ 11 ^ (2 * b.factorization 11) :=
              le_trans (by norm_num : 121 ≤ 11 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by linarith only [he11_4]))
            have h13p : 169 ≤ 13 ^ (2 * b.factorization 13) :=
              le_trans (by norm_num : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by linarith only [he13_3]))
            have hbase : 720 < 7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) * 13 ^ (2 * b.factorization 13) :=
              lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul h7p h11p) h13p)
            have h19p : 18 ≤ 19 ^ (2 * b.factorization 19) :=
              le_trans (by norm_num : 18 ≤ 19) (Nat.le_self_pow (by have := hf_ge1 (by norm_num : Nat.Prime 19) (by rw [hpfq]; simp); linarith only [this]) 19)
            have h47p : 2209 ≤ 47 ^ (2 * b.factorization 47) := by rw [he47_eq]; norm_num
            have hq5p : 2520 ≤ q5 ^ (2 * b.factorization q5) :=
              le_trans (by linarith only [hmid_lo] : 2520 ≤ q5) (Nat.le_self_pow (by linarith only [he5]) q5)
            have hDb : 720 * 18 * 2209 * 2520 < b ^ 2 := by
              rw [hbsq]
              exact Nat.mul_lt_mul_of_lt_of_le
                (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hbase h19p (by positivity))
                  h47p (by positivity))
                hq5p (pow_pos hq5_p.pos _)
            exact elim_upper_h3 heq hb1 hDb hU r_19_47_eq1
      · have he4_1 : 1 ≤ b.factorization 53 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 53 := by
          by_contra hlt
          have heqk : b.factorization 53 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 7 ∣ sigma 1 (53 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 53), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs7 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 8042221 * 53 ^ (2 * b.factorization 53) ≤ 7890481 * sigma 1 (53 ^ (2 * b.factorization 53)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 53) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 351 ∨ 352 ≤ q5 := le_or_gt q5 351
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_19_53 r_up_19_53
      · have he4_1 : 1 ≤ b.factorization 59 := hf_ge1 (by decide) hq4m
        have hl4 : 3541 * 59 ^ (2 * b.factorization 59) ≤ 3481 * sigma 1 (59 ^ (2 * b.factorization 59)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 59) he4_1
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 208 ∨ 209 ≤ q5 := le_or_gt q5 208
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_19_59 r_up_19_59
      · have he4_1 : 1 ≤ b.factorization 61 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 61 := by
          by_contra hlt
          have heqk : b.factorization 61 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (61 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 61), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have he4_3 : 3 ≤ b.factorization 61 := by
          by_contra hlt
          have heqk : b.factorization 61 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_2
          have hd : 5 ∣ sigma 1 (61 ^ (2 * 2)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 61), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs5 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 52379047267 * 61 ^ (2 * b.factorization 61) ≤ 51520374361 * sigma 1 (61 ^ (2 * b.factorization 61)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 61) he4_3
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 186 ∨ 187 ≤ q5 := le_or_gt q5 186
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_19_61 r_up_19_61
      · have he4_1 : 1 ≤ b.factorization 67 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 67 := by
          by_contra hlt
          have heqk : b.factorization 67 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (67 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 67), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 20456441 * 67 ^ (2 * b.factorization 67) ≤ 20151121 * sigma 1 (67 ^ (2 * b.factorization 67)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 67) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 146 ∨ 147 ≤ q5 := le_or_gt q5 146
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_19_67 r_up_19_67
      · have he4_1 : 1 ≤ b.factorization 71 := hf_ge1 (by decide) hq4m
        have hl4 : 5113 * 71 ^ (2 * b.factorization 71) ≤ 5041 * sigma 1 (71 ^ (2 * b.factorization 71)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 71) he4_1
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 130 ∨ 131 ≤ q5 := le_or_gt q5 130
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_19_71 r_up_19_71
      · have he4_1 : 1 ≤ b.factorization 73 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 73 := by
          by_contra hlt
          have heqk : b.factorization 73 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (73 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 73), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 28792661 * 73 ^ (2 * b.factorization 73) ≤ 28398241 * sigma 1 (73 ^ (2 * b.factorization 73)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 73) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 123 ∨ 124 ≤ q5 := le_or_gt q5 123
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_19_73 r_up_19_73
      · have he4_1 : 1 ≤ b.factorization 79 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 79 := by
          by_contra hlt
          have heqk : b.factorization 79 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (79 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 79), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 39449441 * 79 ^ (2 * b.factorization 79) ≤ 38950081 * sigma 1 (79 ^ (2 * b.factorization 79)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 79) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 109 ∨ 110 ≤ q5 := le_or_gt q5 109
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_19_79 r_up_19_79
      · have he4_1 : 1 ≤ b.factorization 83 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 83 := by
          by_contra hlt
          have heqk : b.factorization 83 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 19 ∣ sigma 1 (83 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 83), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs19 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 48037081 * 83 ^ (2 * b.factorization 83) ≤ 47458321 * sigma 1 (83 ^ (2 * b.factorization 83)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 83) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 102 ∨ 103 ≤ q5 := le_or_gt q5 102
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_19_83 r_up_19_83
  · have he3_2 : 2 ≤ b.factorization 23 := by
      rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hp3sq
      exact ((by decide : Nat.Prime 23).pow_dvd_iff_le_factorization hb0).mp hp3sq
    have hl3 : 292561 * 23 ^ (2 * b.factorization 23) ≤ 279841 * sigma 1 (23 ^ (2 * b.factorization 23)) := by
      have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 23) he3_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hsub5 : ({7, 11, 13, 23, p4} : Finset ℕ) ⊆ b.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h7d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h11d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h13d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨by decide, hp3d, hb0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩
    have h7p4 : 7 ≠ p4 := by linarith only [hp4_lo]
    have h11p4 : 11 ≠ p4 := by linarith only [hp4_lo]
    have h13p4 : 13 ≠ p4 := by linarith only [hp4_lo]
    have hp3p4 : 23 ≠ p4 := by linarith only [hp4_lo]
    have hcard5 : ({7, 11, 13, 23, p4} : Finset ℕ).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h7p4]), Finset.card_insert_of_notMem (by simp [h11p4]),
        Finset.card_insert_of_notMem (by simp [h13p4]), Finset.card_insert_of_notMem (by simp [hp3p4]), Finset.card_singleton]
    obtain ⟨p5, hp5_mem, hp5_not⟩ : ∃ p5 ∈ b.primeFactors, p5 ∉ ({7, 11, 13, 23, p4} : Finset ℕ) := by
      by_contra hnone; push Not at hnone
      have hle : b.primeFactors.card ≤ ({7, 11, 13, 23, p4} : Finset ℕ).card := Finset.card_le_card hnone
      linarith only [hle, hc6, hcard5]
    have hp5_p : p5.Prime := Nat.prime_of_mem_primeFactors hp5_mem
    have hp5_d : p5 ∣ b := Nat.dvd_of_mem_primeFactors hp5_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp5_not
    rcases hp5_not with ⟨h7p5, h11p5, h13p5, hp3p5, hp4p5⟩
    replace h7p5 : 7 ≠ p5 := Ne.symm h7p5
    replace h11p5 : 11 ≠ p5 := Ne.symm h11p5
    replace h13p5 : 13 ≠ p5 := Ne.symm h13p5
    replace hp3p5 : 23 ≠ p5 := Ne.symm hp3p5
    replace hp4p5 : p4 ≠ p5 := Ne.symm hp4p5
    have hpf : b.primeFactors = {7, 11, 13, 23, p4, p5} := by
      have hsub6 : ({7, 11, 13, 23, p4, p5} : Finset ℕ) ⊆ b.primeFactors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | hrest
        · exact Nat.mem_primeFactors.mpr ⟨by decide, h7d, hb0⟩
        · rcases hrest with rfl | rfl | rfl | rfl | rfl
          · exact Nat.mem_primeFactors.mpr ⟨by decide, h11d, hb0⟩
          · exact Nat.mem_primeFactors.mpr ⟨by decide, h13d, hb0⟩
          · exact Nat.mem_primeFactors.mpr ⟨by decide, hp3d, hb0⟩
          · exact Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩
          · exact hp5_mem
      have hc : ({7, 11, 13, 23, p4, p5} : Finset ℕ).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [h7p4, h7p5]), Finset.card_insert_of_notMem (by simp [h11p4, h11p5]),
          Finset.card_insert_of_notMem (by simp [h13p4, h13p5]), Finset.card_insert_of_notMem (by simp [hp3p4, hp3p5]),
          Finset.card_insert_of_notMem (by simp [hp4p5]), Finset.card_singleton]
      exact (Finset.eq_of_subset_of_card_le hsub6 (by rw [hc6, hc])).symm
    by_cases hp5_small : p5 ≤ 36
    · have hep4 : 1 ≤ b.factorization p4 := hf_ge1 hp4_p (Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩)
      have hep5 : 1 ≤ b.factorization p5 := hf_ge1 hp5_p hp5_mem
      have hl4s := lo_mono_h3 hp4_p hep4 hp4_hi
      have hl5s := lo_mono_h3 hp5_p hep5 hp5_small
      obtain ⟨hbsq, hs0⟩ := factor_b6_h3 hb0 (by decide) hp4_p hp5_p (by decide) h7p4 h7p5
        (by decide) h11p4 h11p5 (by decide) h13p4 h13p5 hp3p4 hp3p5 hp4p5 hpf
      have hL := lo_step_h3 (lo_step_h3 (lo_step_h3 hl_base hl3) hl4s) hl5s
      rw [← hbsq, ← hs0] at hL
      exact elim_lower_h3 (by positivity) heq hb1 hL r_small_23
    · push Not at hp5_small
      have hswap : ∃ q4 q5, q4.Prime ∧ q5.Prime ∧ 37 ≤ q4 ∧ q4 ≤ 61 ∧ q4 < q5 ∧
          7 ≠ q4 ∧ 7 ≠ q5 ∧ 11 ≠ q4 ∧ 11 ≠ q5 ∧ 13 ≠ q4 ∧ 13 ≠ q5 ∧ 23 ≠ q4 ∧ 23 ≠ q5 ∧
          q4 ∈ b.primeFactors ∧ q5 ∈ b.primeFactors ∧ b.primeFactors = {7, 11, 13, 23, q4, q5} := by
        rcases lt_or_gt_of_ne hp4p5 with hlt | hgt
        · exact ⟨p4, p5, hp4_p, hp5_p, hp4_lo, hp4_hi, hlt, h7p4, h7p5, h11p4, h11p5, h13p4, h13p5, hp3p4, hp3p5,
            Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩, hp5_mem, hpf⟩
        · have hpf' : b.primeFactors = {7, 11, 13, 23, p5, p4} := by rw [hpf, Finset.pair_comm p4 p5]
          exact ⟨p5, p4, hp5_p, hp4_p, hp5_small, le_trans (le_of_lt hgt) hp4_hi, hgt, h7p5, h7p4, h11p5, h11p4, h13p5, h13p4, hp3p5, hp3p4,
            hp5_mem, Nat.mem_primeFactors.mpr ⟨hp4_p, hp4_d, hb0⟩, hpf'⟩
      rcases hswap with ⟨q4, q5, hq4_p, hq5_p, hq4_lo, hq4_hi, hq45, h7q4, h7q5, h11q4, h11q5, h13q4, h13q5, h3q4, h3q5, hq4m, hq5m, hpfq⟩
      have hq4_list : q4 ∈ ({37, 41, 43, 47, 53, 59, 61} : Finset ℕ) :=
        primes_37_61 hq4_lo hq4_hi hq4_p
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq4_list
      have he5 : 1 ≤ b.factorization q5 := hf_ge1 hq5_p hq5m
      rcases hq4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have he4_1 : 1 ≤ b.factorization 37 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 37 := by
          by_contra hlt
          have heqk : b.factorization 37 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (37 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 37), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 1926221 * 37 ^ (2 * b.factorization 37) ≤ 1874161 * sigma 1 (37 ^ (2 * b.factorization 37)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 37) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 243 ∨ 244 ≤ q5 := le_or_gt q5 243
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_23_37 r_up_23_37
      · have he4_1 : 1 ≤ b.factorization 41 := hf_ge1 (by decide) hq4m
        have hl4 : 1723 * 41 ^ (2 * b.factorization 41) ≤ 1681 * sigma 1 (41 ^ (2 * b.factorization 41)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 41) he4_1
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 146 ∨ 148 ≤ q5 := by
          by_contra hnot; push Not at hnot
          rcases hnot with ⟨h1, h2⟩
          interval_cases q5 <;> exact absurd hq5_p (by norm_num)
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_23_41 r_up_23_41
      · have he4_1 : 1 ≤ b.factorization 43 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 43 := by
          by_contra hlt
          have heqk : b.factorization 43 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (43 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 43), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 3500201 * 43 ^ (2 * b.factorization 43) ≤ 3418801 * sigma 1 (43 ^ (2 * b.factorization 43)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 43) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 125 ∨ 126 ≤ q5 := le_or_gt q5 125
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_23_43 r_up_23_43
      · have he4_1 : 1 ≤ b.factorization 47 := hf_ge1 (by decide) hq4m
        have hl4 : 2257 * 47 ^ (2 * b.factorization 47) ≤ 2209 * sigma 1 (47 ^ (2 * b.factorization 47)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 47) he4_1
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 100 ∨ 101 ≤ q5 := le_or_gt q5 100
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_23_47 r_up_23_47
      · have he4_1 : 1 ≤ b.factorization 53 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 53 := by
          by_contra hlt
          have heqk : b.factorization 53 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 7 ∣ sigma 1 (53 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 53), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs7 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 8042221 * 53 ^ (2 * b.factorization 53) ≤ 7890481 * sigma 1 (53 ^ (2 * b.factorization 53)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 53) he4_2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 80 ∨ 81 ≤ q5 := le_or_gt q5 80
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_23_53 r_up_23_53
      · have he4_1 : 1 ≤ b.factorization 59 := hf_ge1 (by decide) hq4m
        have hl4 : 3541 * 59 ^ (2 * b.factorization 59) ≤ 3481 * sigma 1 (59 ^ (2 * b.factorization 59)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 59) he4_1
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 69 ∨ 70 ≤ q5 := le_or_gt q5 69
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_23_59 r_up_23_59
      · have he4_1 : 1 ≤ b.factorization 61 := hf_ge1 (by decide) hq4m
        have he4_2 : 2 ≤ b.factorization 61 := by
          by_contra hlt
          have heqk : b.factorization 61 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
          have hd : 3 ∣ sigma 1 (61 ^ (2 * 1)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 61), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs3 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have he4_3 : 3 ≤ b.factorization 61 := by
          by_contra hlt
          have heqk : b.factorization 61 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_2
          have hd : 5 ∣ sigma 1 (61 ^ (2 * 2)) := by
            rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 61), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          exact hs5 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heqk hd)
        have hl4 : 52379047267 * 61 ^ (2 * b.factorization 61) ≤ 51520374361 * sigma 1 (61 ^ (2 * b.factorization 61)) := by
          have h := sigma_p2e_lower_h3 (by decide : Nat.Prime 61) he4_3
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hsplit : q5 ≤ 67 ∨ 68 ≤ q5 := le_or_gt q5 67
        exact close_mono_h3 hb0 heq hb1 (by decide) (by decide) hq5_p (by decide) (by decide) h7q5
          (by decide) (by decide) h11q5 (by decide) (by decide) h13q5 (by decide) h3q5 (Nat.ne_of_lt hq45)
          hpfq (by positivity) (by positivity) (by decide) (by decide) (by decide) he5 hl_base hu_base hl3 hl4
          hsplit r_lo_23_61 r_up_23_61

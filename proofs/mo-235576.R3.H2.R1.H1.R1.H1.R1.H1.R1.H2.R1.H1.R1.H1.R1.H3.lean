import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3`

Eliminates all four `b.primeFactors` sets with `125, 169, 361 ∣ b`:
- `{5, 13, 19, 23, 251}` -> `(5^3, 13^2, 19^2, 23^2, 251^1)` (`23^2` from `hsq_uni`)
- `{5, 13, 19, 23, 257}` -> `(5^3, 13^2, 19^2, 23^2, 257^1)`
- `{5, 13, 19, 23, 263}` -> `(5^3, 13^2, 19^2, 23^2, 263^2)` (`263^2` via `hs7`)
- `{5, 13, 19, 41, 43}`  -> `(5^4, 13^2, 19^2, 41^3, 43^2)` (`5^4` via Euler `¬ 19531 ∣ σ(b^2)`,
  `41^3` via `hs1723, hs5`, `43^2` from `hsq_uni`)
All give `σ(b^2)/b^2 > 3/2`, contradicting `b^2 - 1 = 2 * (σ(b^2) - b^2)`.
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

private lemma not_dvd_19531_h3 {b : ℕ} (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ¬ 19531 ∣ sigma 1 (b ^ 2) := by
  have : Fact (Nat.Prime 19531) := ⟨by norm_num⟩
  have p1 : (3 : ZMod 19531) ^ 1 = (3 : ℕ) := by norm_num
  have p2 : (3 : ZMod 19531) ^ 2 = (9 : ℕ) := by norm_num
  have p4 : (3 : ZMod 19531) ^ 4 = (81 : ℕ) :=
    zpow_step_h3 p2 rfl (by norm_num : (9 * 9) % 19531 = 81)
  have p8 : (3 : ZMod 19531) ^ 8 = (6561 : ℕ) :=
    zpow_step_h3 p4 rfl (by norm_num : (81 * 81) % 19531 = 6561)
  have p16 : (3 : ZMod 19531) ^ 16 = (397 : ℕ) :=
    zpow_step_h3 p8 rfl (by norm_num : (6561 * 6561) % 19531 = 397)
  have p32 : (3 : ZMod 19531) ^ 32 = (1361 : ℕ) :=
    zpow_step_h3 p16 rfl (by norm_num : (397 * 397) % 19531 = 1361)
  have p64 : (3 : ZMod 19531) ^ 64 = (16407 : ℕ) :=
    zpow_step_h3 p32 rfl (by norm_num : (1361 * 1361) % 19531 = 16407)
  have p128 : (3 : ZMod 19531) ^ 128 = (13407 : ℕ) :=
    zpow_step_h3 p64 rfl (by norm_num : (16407 * 16407) % 19531 = 13407)
  have p256 : (3 : ZMod 19531) ^ 256 = (3856 : ℕ) :=
    zpow_step_h3 p128 rfl (by norm_num : (13407 * 13407) % 19531 = 3856)
  have p512 : (3 : ZMod 19531) ^ 512 = (5645 : ℕ) :=
    zpow_step_h3 p256 rfl (by norm_num : (3856 * 3856) % 19531 = 5645)
  have p1024 : (3 : ZMod 19531) ^ 1024 = (10964 : ℕ) :=
    zpow_step_h3 p512 rfl (by norm_num : (5645 * 5645) % 19531 = 10964)
  have p2048 : (3 : ZMod 19531) ^ 2048 = (15522 : ℕ) :=
    zpow_step_h3 p1024 rfl (by norm_num : (10964 * 10964) % 19531 = 15522)
  have p4096 : (3 : ZMod 19531) ^ 4096 = (17599 : ℕ) :=
    zpow_step_h3 p2048 rfl (by norm_num : (15522 * 15522) % 19531 = 17599)
  have p8192 : (3 : ZMod 19531) ^ 8192 = (2203 : ℕ) :=
    zpow_step_h3 p4096 rfl (by norm_num : (17599 * 17599) % 19531 = 2203)
  have p9765 : (3 : ZMod 19531) ^ ((19531 - 1) / 2) = (19530 : ℕ) := by
    rw [show (19531 - 1) / 2 = 1 + 4 + 32 + 512 + 1024 + 8192 by norm_num]
    simp only [pow_add]
    rw [p1, p4, p32, p512, p1024, p8192]
    rw [zmul_step_h3 (by norm_num : (3 * 81) % 19531 = 243)]
    rw [zmul_step_h3 (by norm_num : (243 * 1361) % 19531 = 18227)]
    rw [zmul_step_h3 (by norm_num : (18227 * 5645) % 19531 = 2107)]
    rw [zmul_step_h3 (by norm_num : (2107 * 10964) % 19531 = 15506)]
    exact zmul_step_h3 (by norm_num : (15506 * 2203) % 19531 = 19530)
  have hbad : (3 : ZMod 19531) ^ ((19531 - 1) / 2) ≠ 1 := by
    intro h
    rw [p9765] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    norm_num at hv
  exact not_dvd_sigma_euler_h3 19531 (by decide) hb0 heq hbad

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

private lemma lo_step_h3 {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma factor_b5_h3 {b p1 p2 p3 p4 p5 : ℕ} (hb0 : b ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h15 : p1 ≠ p5)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h25 : p2 ≠ p5)
    (h34 : p3 ≠ p4) (h35 : p3 ≠ p5) (h45 : p4 ≠ p5)
    (hpf : b.primeFactors = {p1, p2, p3, p4, p5}) :
    b ^ 2 = p1 ^ (2 * b.factorization p1) * p2 ^ (2 * b.factorization p2) *
      p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4) *
      p5 ^ (2 * b.factorization p5) ∧
    sigma 1 (b ^ 2) = sigma 1 (p1 ^ (2 * b.factorization p1)) *
      sigma 1 (p2 ^ (2 * b.factorization p2)) * sigma 1 (p3 ^ (2 * b.factorization p3)) *
      sigma 1 (p4 ^ (2 * b.factorization p4)) * sigma 1 (p5 ^ (2 * b.factorization p5)) := by
  have hb_eq : b = p1 ^ b.factorization p1 * p2 ^ b.factorization p2 * p3 ^ b.factorization p3 *
      p4 ^ b.factorization p4 * p5 ^ b.factorization p5 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have h1m : p1 ∉ ({p2, p3, p4, p5} : Finset ℕ) := by simp [h12, h13, h14, h15]
    have h2m : p2 ∉ ({p3, p4, p5} : Finset ℕ) := by simp [h23, h24, h25]
    have h3m : p3 ∉ ({p4, p5} : Finset ℕ) := by simp [h34, h35]
    have h4m : p4 ∉ ({p5} : Finset ℕ) := by simp [h45]
    have hprod : b.factorization.prod (fun x k => x ^ k) =
        p1 ^ b.factorization p1 * p2 ^ b.factorization p2 * p3 ^ b.factorization p3 *
        p4 ^ b.factorization p4 * p5 ^ b.factorization p5 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert h1m, Finset.prod_insert h2m,
        Finset.prod_insert h3m, Finset.prod_insert h4m, Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hbsq : b ^ 2 = p1 ^ (2 * b.factorization p1) * p2 ^ (2 * b.factorization p2) *
      p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4) *
      p5 ^ (2 * b.factorization p5) := by
    conv_lhs => rw [hb_eq]
    ring
  have hcop : ∀ {a c : ℕ}, a.Prime → c.Prime → a ≠ c → ∀ x y, Nat.Coprime (a ^ x) (c ^ y) :=
    fun ha hc hne x y => ((Nat.coprime_primes ha hc).mpr hne).pow x y
  have c0 : Nat.Coprime (p1 ^ (2 * b.factorization p1)) (p2 ^ (2 * b.factorization p2) *
      p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4) *
      p5 ^ (2 * b.factorization p5)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _))
      (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _)
  have c1 : Nat.Coprime (p2 ^ (2 * b.factorization p2)) (p3 ^ (2 * b.factorization p3) *
      p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _)
  have c2 : Nat.Coprime (p3 ^ (2 * b.factorization p3))
      (p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5)) :=
    Nat.Coprime.mul_right (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)
  have c3 : Nat.Coprime (p4 ^ (2 * b.factorization p4)) (p5 ^ (2 * b.factorization p5)) :=
    hcop hp4 hp5 h45 _ _
  refine ⟨hbsq, ?_⟩
  rw [hbsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c0),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime c3]

private lemma elim_final_h3 {b N D : ℕ} (hD : 0 < D) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb1 : 1 ≤ 3 * b ^ 2) (hL : N * b ^ 2 ≤ D * sigma 1 (b ^ 2)) (hND : 3 * D ≤ 2 * N) : False := by
  have hlt : 2 * sigma 1 (b ^ 2) < 3 * b ^ 2 := by zify [hb1] at heq ⊢; linarith only [heq]
  have h1 : 2 * N * b ^ 2 ≤ D * (2 * sigma 1 (b ^ 2)) := by linarith only [hL]
  have h2 : D * (2 * sigma 1 (b ^ 2)) < D * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 3 * D * b ^ 2 ≤ 2 * N * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hND
  linarith only [h1, h2, h3]

private lemma ratio_c1_h3 :
    3 * (15625 * 28561 * 130321 * 279841 * 63001) ≤
      2 * (19531 * 30941 * 137561 * 292561 * 63253) := by norm_num

private lemma ratio_c2_h3 :
    3 * (15625 * 28561 * 130321 * 279841 * 66049) ≤
      2 * (19531 * 30941 * 137561 * 292561 * 66307) := by norm_num

private lemma ratio_c3_h3 :
    3 * (15625 * 28561 * 130321 * 279841 * 4784350561) ≤
      2 * (19531 * 30941 * 137561 * 292561 * 4802611441) := by norm_num

private lemma ratio_c4_h3 :
    3 * (390625 * 28561 * 130321 * 4750104241 * 3418801) ≤
      2 * (488281 * 30941 * 137561 * 4868856847 * 3500201) := by norm_num

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro b hodd _ h125 _ _ h169 h361 hpf hsq_uni _ _ _ hs5 hs7 _ _ _ _ hs1723 heq_raw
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
  have hf_ge1 : ∀ {p : ℕ}, p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he5_3 : 3 ≤ b.factorization 5 := by
    rw [show (125 : ℕ) = 5 ^ 3 by norm_num] at h125
    exact ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hb0).mp h125
  have he13_2 : 2 ≤ b.factorization 13 := by
    rw [show (169 : ℕ) = 13 ^ 2 by norm_num] at h169
    exact ((by decide : Nat.Prime 13).pow_dvd_iff_le_factorization hb0).mp h169
  have he19_2 : 2 ≤ b.factorization 19 := by
    rw [show (361 : ℕ) = 19 ^ 2 by norm_num] at h361
    exact ((by decide : Nat.Prime 19).pow_dvd_iff_le_factorization hb0).mp h361
  have hl5_3 : 19531 * 5 ^ (2 * b.factorization 5) ≤ 15625 * sigma 1 (5 ^ (2 * b.factorization 5)) := by
    have h := sigma_p2e_lower_h3 (by norm_num : Nat.Prime 5) he5_3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl13 : 30941 * 13 ^ (2 * b.factorization 13) ≤ 28561 * sigma 1 (13 ^ (2 * b.factorization 13)) := by
    have h := sigma_p2e_lower_h3 (by norm_num : Nat.Prime 13) he13_2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl19 : 137561 * 19 ^ (2 * b.factorization 19) ≤ 130321 * sigma 1 (19 ^ (2 * b.factorization 19)) := by
    have h := sigma_p2e_lower_h3 (by norm_num : Nat.Prime 19) he19_2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  rcases hpf with hpf | hpf | hpf | hpf
  · have h23_dvd : 23 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
    have h23sq : 23 ^ 2 ∣ b := hsq_uni 23 (by norm_num) h23_dvd (by norm_num)
    have he23_2 : 2 ≤ b.factorization 23 := ((by norm_num : Nat.Prime 23).pow_dvd_iff_le_factorization hb0).mp h23sq
    have he251_1 : 1 ≤ b.factorization 251 := hf_ge1 (by norm_num) (by rw [hpf]; simp)
    have hl3 : 292561 * 23 ^ (2 * b.factorization 23) ≤ 279841 * sigma 1 (23 ^ (2 * b.factorization 23)) := by
      have h := sigma_p2e_lower_h3 (by norm_num : Nat.Prime 23) he23_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl4 : 63253 * 251 ^ (2 * b.factorization 251) ≤ 63001 * sigma 1 (251 ^ (2 * b.factorization 251)) := by
      have h := sigma_p2e_lower_h3 (by norm_num : Nat.Prime 251) he251_1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    obtain ⟨hbsq, hs0⟩ := factor_b5_h3 hb0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpf
    have hL := lo_step_h3 (lo_step_h3 (lo_step_h3 (lo_step_h3 hl5_3 hl13) hl19) hl3) hl4
    rw [← hbsq, ← hs0] at hL
    exact elim_final_h3 (by positivity) heq hb1 hL ratio_c1_h3
  · have h23_dvd : 23 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
    have h23sq : 23 ^ 2 ∣ b := hsq_uni 23 (by norm_num) h23_dvd (by norm_num)
    have he23_2 : 2 ≤ b.factorization 23 := ((by norm_num : Nat.Prime 23).pow_dvd_iff_le_factorization hb0).mp h23sq
    have he257_1 : 1 ≤ b.factorization 257 := hf_ge1 (by norm_num) (by rw [hpf]; simp)
    have hl3 : 292561 * 23 ^ (2 * b.factorization 23) ≤ 279841 * sigma 1 (23 ^ (2 * b.factorization 23)) := by
      have h := sigma_p2e_lower_h3 (by norm_num : Nat.Prime 23) he23_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl4 : 66307 * 257 ^ (2 * b.factorization 257) ≤ 66049 * sigma 1 (257 ^ (2 * b.factorization 257)) := by
      have h := sigma_p2e_lower_h3 (by norm_num : Nat.Prime 257) he257_1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    obtain ⟨hbsq, hs0⟩ := factor_b5_h3 hb0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpf
    have hL := lo_step_h3 (lo_step_h3 (lo_step_h3 (lo_step_h3 hl5_3 hl13) hl19) hl3) hl4
    rw [← hbsq, ← hs0] at hL
    exact elim_final_h3 (by positivity) heq hb1 hL ratio_c2_h3
  · have h23_dvd : 23 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
    have h23sq : 23 ^ 2 ∣ b := hsq_uni 23 (by norm_num) h23_dvd (by norm_num)
    have he23_2 : 2 ≤ b.factorization 23 := ((by norm_num : Nat.Prime 23).pow_dvd_iff_le_factorization hb0).mp h23sq
    have he263_1 : 1 ≤ b.factorization 263 := hf_ge1 (by norm_num) (by rw [hpf]; simp)
    have he263_2 : 2 ≤ b.factorization 263 := by
      by_contra hlt
      have heq1 : b.factorization 263 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he263_1
      have hd : 7 ∣ sigma 1 (263 ^ (2 * 1)) := by
        rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 263), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs7 (dvd_sigma_of_factorization_eq_h3 hb0 (by norm_num) heq1 hd)
    have hl3 : 292561 * 23 ^ (2 * b.factorization 23) ≤ 279841 * sigma 1 (23 ^ (2 * b.factorization 23)) := by
      have h := sigma_p2e_lower_h3 (by norm_num : Nat.Prime 23) he23_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl4 : 4802611441 * 263 ^ (2 * b.factorization 263) ≤
        4784350561 * sigma 1 (263 ^ (2 * b.factorization 263)) := by
      have h := sigma_p2e_lower_h3 (by norm_num : Nat.Prime 263) he263_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    obtain ⟨hbsq, hs0⟩ := factor_b5_h3 hb0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpf
    have hL := lo_step_h3 (lo_step_h3 (lo_step_h3 (lo_step_h3 hl5_3 hl13) hl19) hl3) hl4
    rw [← hbsq, ← hs0] at hL
    exact elim_final_h3 (by positivity) heq hb1 hL ratio_c3_h3
  · have hs19531 : ¬ 19531 ∣ sigma 1 (b ^ 2) := not_dvd_19531_h3 hb0 heq
    have he5_4 : 4 ≤ b.factorization 5 := by
      by_contra hlt
      have heq3 : b.factorization 5 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5_3
      have hd : 19531 ∣ sigma 1 (5 ^ (2 * 3)) := by
        rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs19531 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heq3 hd)
    have he41_1 : 1 ≤ b.factorization 41 := hf_ge1 (by norm_num) (by rw [hpf]; simp)
    have he41_2 : 2 ≤ b.factorization 41 := by
      by_contra hlt
      have heq1 : b.factorization 41 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he41_1
      have hd : 1723 ∣ sigma 1 (41 ^ (2 * 1)) := by
        rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 41), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs1723 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heq1 hd)
    have he41_3 : 3 ≤ b.factorization 41 := by
      by_contra hlt
      have heq2 : b.factorization 41 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he41_2
      have hd : 5 ∣ sigma 1 (41 ^ (2 * 2)) := by
        rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 41), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs5 (dvd_sigma_of_factorization_eq_h3 hb0 (by decide) heq2 hd)
    have h43_dvd : 43 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
    have h43sq : 43 ^ 2 ∣ b := hsq_uni 43 (by norm_num) h43_dvd (by norm_num)
    have he43_2 : 2 ≤ b.factorization 43 := ((by norm_num : Nat.Prime 43).pow_dvd_iff_le_factorization hb0).mp h43sq
    have hl5_4 : 488281 * 5 ^ (2 * b.factorization 5) ≤ 390625 * sigma 1 (5 ^ (2 * b.factorization 5)) := by
      have h := sigma_p2e_lower_h3 (by norm_num : Nat.Prime 5) he5_4
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl3 : 4868856847 * 41 ^ (2 * b.factorization 41) ≤
        4750104241 * sigma 1 (41 ^ (2 * b.factorization 41)) := by
      have h := sigma_p2e_lower_h3 (by norm_num : Nat.Prime 41) he41_3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl4 : 3500201 * 43 ^ (2 * b.factorization 43) ≤ 3418801 * sigma 1 (43 ^ (2 * b.factorization 43)) := by
      have h := sigma_p2e_lower_h3 (by norm_num : Nat.Prime 43) he43_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    obtain ⟨hbsq, hs0⟩ := factor_b5_h3 hb0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpf
    have hL := lo_step_h3 (lo_step_h3 (lo_step_h3 (lo_step_h3 hl5_4 hl13) hl19) hl3) hl4
    rw [← hbsq, ← hs0] at hL
    exact elim_final_h3 (by positivity) heq hb1 hL ratio_c4_h3

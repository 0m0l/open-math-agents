import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2`

Eliminates `b.primeFactors = {7, 11, 17, 23, 37, 43}` with `49, 121, 289, 529 ∣ b`:
proves `¬ 29 ∣ σ(b^2)` and `¬ 2801 ∣ σ(b^2)` (Euler criterion) to force `7^4 ∣ b`, uses
`¬ 5 ∣ σ(b^2)` to force `11^3 ∣ b`, and uses `¬ 3 ∣ σ(b^2)` to force `37^2 ∣ b` and `43^2 ∣ b`.
Multiplying the lower bounds for `7^4, 11^3, 17^2, 23^2, 37^2, 43^2` gives
`σ(b^2)/b^2 ≥ 1.50000098 > 3/2`, contradicting `2 * σ(b^2) = 3 * b^2 - 1`.
-/

open ArithmeticFunction

private lemma zmod_natCast_mod_h2 (q x : ℕ) : ((x % q : ℕ) : ZMod q) = (x : ZMod q) := by
  conv_rhs => rw [← Nat.div_add_mod x q]
  push_cast
  simp

private lemma zpow_step_h2 {q k m a c : ℕ} (ha : (3 : ZMod q) ^ k = (a : ZMod q))
    (hm : 2 * k = m) (hc : (a * a) % q = c) : (3 : ZMod q) ^ m = (c : ZMod q) := by
  rw [← hm, mul_comm, pow_mul, ha, ← hc, sq]
  exact_mod_cast (zmod_natCast_mod_h2 q (a * a)).symm

private lemma zmul_step_h2 {q a b c : ℕ} (hc : (a * b) % q = c) :
    ((a : ZMod q) * (b : ZMod q)) = (c : ZMod q) := by
  rw [← hc]
  exact_mod_cast (zmod_natCast_mod_h2 q (a * b)).symm

private lemma not_dvd_sigma_euler_h2 {b : ℕ} (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2)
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

private lemma not_dvd_29_h2 {b : ℕ} (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ¬ 29 ∣ sigma 1 (b ^ 2) := by
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have p2 : (3 : ZMod 29) ^ 2 = (9 : ℕ) := by norm_num
  have p4 : (3 : ZMod 29) ^ 4 = (23 : ℕ) :=
    zpow_step_h2 p2 rfl (by norm_num : (9 * 9) % 29 = 23)
  have p8 : (3 : ZMod 29) ^ 8 = (7 : ℕ) :=
    zpow_step_h2 p4 rfl (by norm_num : (23 * 23) % 29 = 7)
  have p14 : (3 : ZMod 29) ^ ((29 - 1) / 2) = (28 : ℕ) := by
    rw [show (29 - 1) / 2 = 2 + 4 + 8 by norm_num]
    simp only [pow_add]; rw [p2, p4, p8]
    rw [zmul_step_h2 (by norm_num : (9 * 23) % 29 = 4)]
    exact zmul_step_h2 (by norm_num : (4 * 7) % 29 = 28)
  have hbad : (3 : ZMod 29) ^ ((29 - 1) / 2) ≠ 1 := by
    intro h; rw [p14] at h; have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv; norm_num at hv
  exact not_dvd_sigma_euler_h2 29 (by decide) hb0 heq hbad

private lemma not_dvd_2801_h2 {b : ℕ} (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ¬ 2801 ∣ sigma 1 (b ^ 2) := by
  have : Fact (Nat.Prime 2801) := ⟨by norm_num⟩
  have p2 : (3 : ZMod 2801) ^ 2 = (9 : ℕ) := by norm_num
  have p4 : (3 : ZMod 2801) ^ 4 = (81 : ℕ) :=
    zpow_step_h2 p2 rfl (by norm_num : (9 * 9) % 2801 = 81)
  have p8 : (3 : ZMod 2801) ^ 8 = (959 : ℕ) :=
    zpow_step_h2 p4 rfl (by norm_num : (81 * 81) % 2801 = 959)
  have p16 : (3 : ZMod 2801) ^ 16 = (953 : ℕ) :=
    zpow_step_h2 p8 rfl (by norm_num : (959 * 959) % 2801 = 953)
  have p32 : (3 : ZMod 2801) ^ 32 = (685 : ℕ) :=
    zpow_step_h2 p16 rfl (by norm_num : (953 * 953) % 2801 = 685)
  have p64 : (3 : ZMod 2801) ^ 64 = (1458 : ℕ) :=
    zpow_step_h2 p32 rfl (by norm_num : (685 * 685) % 2801 = 1458)
  have p128 : (3 : ZMod 2801) ^ 128 = (2606 : ℕ) :=
    zpow_step_h2 p64 rfl (by norm_num : (1458 * 1458) % 2801 = 2606)
  have p256 : (3 : ZMod 2801) ^ 256 = (1612 : ℕ) :=
    zpow_step_h2 p128 rfl (by norm_num : (2606 * 2606) % 2801 = 1612)
  have p512 : (3 : ZMod 2801) ^ 512 = (2017 : ℕ) :=
    zpow_step_h2 p256 rfl (by norm_num : (1612 * 1612) % 2801 = 2017)
  have p1024 : (3 : ZMod 2801) ^ 1024 = (1237 : ℕ) :=
    zpow_step_h2 p512 rfl (by norm_num : (2017 * 2017) % 2801 = 1237)
  have p1400 : (3 : ZMod 2801) ^ ((2801 - 1) / 2) = (2800 : ℕ) := by
    rw [show (2801 - 1) / 2 = 8 + 16 + 32 + 64 + 256 + 1024 by norm_num]
    simp only [pow_add]; rw [p8, p16, p32, p64, p256, p1024]
    rw [zmul_step_h2 (by norm_num : (959 * 953) % 2801 = 801)]
    rw [zmul_step_h2 (by norm_num : (801 * 685) % 2801 = 2490)]
    rw [zmul_step_h2 (by norm_num : (2490 * 1458) % 2801 = 324)]
    rw [zmul_step_h2 (by norm_num : (324 * 1612) % 2801 = 1302)]
    exact zmul_step_h2 (by norm_num : (1302 * 1237) % 2801 = 2800)
  have hbad : (3 : ZMod 2801) ^ ((2801 - 1) / 2) ≠ 1 := by
    intro h; rw [p1400] at h; have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv; norm_num at hv
  exact not_dvd_sigma_euler_h2 2801 (by decide) hb0 heq hbad

private lemma dvd_sigma_of_factorization_eq_h2 {b p q k : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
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

private lemma sigma_p2e_lower_h2 {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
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

private lemma lo_step_h2 {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma ratio_const_h2 :
    3 * (5764801 * 1771561 * 83521 * 279841 * 1874161 * 3418801) ≤
      2 * (6725601 * 1948717 * 88741 * 292561 * 1926221 * 3500201) := by norm_num

private lemma factor_b6_h2 {b : ℕ} (hb0 : b ≠ 0) (hpf : b.primeFactors = {7, 11, 17, 23, 37, 43}) :
    b ^ 2 = 7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      17 ^ (2 * b.factorization 17) * 23 ^ (2 * b.factorization 23) *
      37 ^ (2 * b.factorization 37) * 43 ^ (2 * b.factorization 43) ∧
    sigma 1 (b ^ 2) = sigma 1 (7 ^ (2 * b.factorization 7)) *
      sigma 1 (11 ^ (2 * b.factorization 11)) * sigma 1 (17 ^ (2 * b.factorization 17)) *
      sigma 1 (23 ^ (2 * b.factorization 23)) * sigma 1 (37 ^ (2 * b.factorization 37)) *
      sigma 1 (43 ^ (2 * b.factorization 43)) := by
  have hb_eq : b = 7 ^ b.factorization 7 * 11 ^ b.factorization 11 * 17 ^ b.factorization 17 *
      23 ^ b.factorization 23 * 37 ^ b.factorization 37 * 43 ^ b.factorization 43 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have hprod : b.factorization.prod (fun x k => x ^ k) =
        7 ^ b.factorization 7 * 11 ^ b.factorization 11 * 17 ^ b.factorization 17 *
        23 ^ b.factorization 23 * 37 ^ b.factorization 37 * 43 ^ b.factorization 43 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hbsq : b ^ 2 = 7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      17 ^ (2 * b.factorization 17) * 23 ^ (2 * b.factorization 23) *
      37 ^ (2 * b.factorization 37) * 43 ^ (2 * b.factorization 43) := by
    conv_lhs => rw [hb_eq]
    ring
  have hcop : ∀ {a c : ℕ}, a.Prime → c.Prime → a ≠ c → ∀ x y, Nat.Coprime (a ^ x) (c ^ y) :=
    fun ha hc hne x y => ((Nat.coprime_primes ha hc).mpr hne).pow x y
  have c0 : Nat.Coprime (7 ^ (2 * b.factorization 7)) (11 ^ (2 * b.factorization 11) *
      17 ^ (2 * b.factorization 17) * 23 ^ (2 * b.factorization 23) *
      37 ^ (2 * b.factorization 37) * 43 ^ (2 * b.factorization 43)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop (by decide) (by decide) (by decide) _ _) (hcop (by decide) (by decide) (by decide) _ _))
      (hcop (by decide) (by decide) (by decide) _ _)) (hcop (by decide) (by decide) (by decide) _ _))
      (hcop (by decide) (by decide) (by decide) _ _)
  have c1 : Nat.Coprime (11 ^ (2 * b.factorization 11)) (17 ^ (2 * b.factorization 17) *
      23 ^ (2 * b.factorization 23) * 37 ^ (2 * b.factorization 37) *
      43 ^ (2 * b.factorization 43)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop (by decide) (by decide) (by decide) _ _) (hcop (by decide) (by decide) (by decide) _ _))
      (hcop (by decide) (by decide) (by decide) _ _)) (hcop (by decide) (by decide) (by decide) _ _)
  have c2 : Nat.Coprime (17 ^ (2 * b.factorization 17)) (23 ^ (2 * b.factorization 23) *
      37 ^ (2 * b.factorization 37) * 43 ^ (2 * b.factorization 43)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop (by decide) (by decide) (by decide) _ _) (hcop (by decide) (by decide) (by decide) _ _))
      (hcop (by decide) (by decide) (by decide) _ _)
  have c3 : Nat.Coprime (23 ^ (2 * b.factorization 23))
      (37 ^ (2 * b.factorization 37) * 43 ^ (2 * b.factorization 43)) :=
    Nat.Coprime.mul_right
      (hcop (by decide) (by decide) (by decide) _ _) (hcop (by decide) (by decide) (by decide) _ _)
  have c4 : Nat.Coprime (37 ^ (2 * b.factorization 37)) (43 ^ (2 * b.factorization 43)) :=
    hcop (by decide) (by decide) (by decide) _ _
  refine ⟨hbsq, ?_⟩
  rw [hbsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c0),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime c4]

private lemma elim_final_h2 {b N D : ℕ} (hD : 0 < D) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb1 : 1 ≤ 3 * b ^ 2) (hL : N * b ^ 2 ≤ D * sigma 1 (b ^ 2)) (hND : 3 * D ≤ 2 * N) : False := by
  have hlt : 2 * sigma 1 (b ^ 2) < 3 * b ^ 2 := by zify [hb1] at heq ⊢; linarith only [heq]
  have h1 : 2 * N * b ^ 2 ≤ D * (2 * sigma 1 (b ^ 2)) := by linarith only [hL]
  have h2 : D * (2 * sigma 1 (b ^ 2)) < D * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 3 * D * b ^ 2 ≤ 2 * N * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hND
  linarith only [h1, h2, h3]

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro b hodd _ _ h49 h121 h289 h529 hpf hs3 hs5 _ _ _ _ _ _ _ heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hs29 : ¬ 29 ∣ sigma 1 (b ^ 2) := not_dvd_29_h2 hb0 heq
  have hs2801 : ¬ 2801 ∣ sigma 1 (b ^ 2) := not_dvd_2801_h2 hb0 heq
  have hf_ge2 : ∀ {p : ℕ}, p.Prime → p ^ 2 ∣ b → 2 ≤ b.factorization p := fun hp hd =>
    (hp.pow_dvd_iff_le_factorization hb0).mp hd
  have hf_ge1 : ∀ {p : ℕ}, p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun hp hmem =>
    (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hmem)
  have he0_2 : 2 ≤ b.factorization 7 := hf_ge2 (by decide) h49
  have he0_3 : 3 ≤ b.factorization 7 := by
    by_contra hlt
    have he0_eq : b.factorization 7 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he0_2
    have hd : 2801 ∣ sigma 1 (7 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    exact hs2801 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) he0_eq hd)
  have he0_4 : 4 ≤ b.factorization 7 := by
    by_contra hlt
    have he0_eq : b.factorization 7 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he0_3
    have hd : 29 ∣ sigma 1 (7 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    exact hs29 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) he0_eq hd)
  have he1_2 : 2 ≤ b.factorization 11 := hf_ge2 (by decide) h121
  have he1_3 : 3 ≤ b.factorization 11 := by
    by_contra hlt
    have he1_eq : b.factorization 11 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1_2
    have hd : 5 ∣ sigma 1 (11 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    exact hs5 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) he1_eq hd)
  have he2_2 : 2 ≤ b.factorization 17 := hf_ge2 (by decide) h289
  have he3_2 : 2 ≤ b.factorization 23 := hf_ge2 (by decide) h529
  have he4_1 : 1 ≤ b.factorization 37 := hf_ge1 (by decide) (by rw [hpf]; simp)
  have he4_2 : 2 ≤ b.factorization 37 := by
    by_contra hlt
    have he4_eq : b.factorization 37 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4_1
    have hd : 3 ∣ sigma 1 (37 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 37), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    exact hs3 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) he4_eq hd)
  have he5_1 : 1 ≤ b.factorization 43 := hf_ge1 (by decide) (by rw [hpf]; simp)
  have he5_2 : 2 ≤ b.factorization 43 := by
    by_contra hlt
    have he5_eq : b.factorization 43 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5_1
    have hd : 3 ∣ sigma 1 (43 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 43), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    exact hs3 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) he5_eq hd)
  have hl0 : 6725601 * 7 ^ (2 * b.factorization 7) ≤ 5764801 * sigma 1 (7 ^ (2 * b.factorization 7)) := by
    have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 7) he0_4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl1 : 1948717 * 11 ^ (2 * b.factorization 11) ≤ 1771561 * sigma 1 (11 ^ (2 * b.factorization 11)) := by
    have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 11) he1_3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl2 : 88741 * 17 ^ (2 * b.factorization 17) ≤ 83521 * sigma 1 (17 ^ (2 * b.factorization 17)) := by
    have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 17) he2_2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl3 : 292561 * 23 ^ (2 * b.factorization 23) ≤ 279841 * sigma 1 (23 ^ (2 * b.factorization 23)) := by
    have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 23) he3_2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl4 : 1926221 * 37 ^ (2 * b.factorization 37) ≤ 1874161 * sigma 1 (37 ^ (2 * b.factorization 37)) := by
    have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 37) he4_2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl5 : 3500201 * 43 ^ (2 * b.factorization 43) ≤ 3418801 * sigma 1 (43 ^ (2 * b.factorization 43)) := by
    have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 43) he5_2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  obtain ⟨hbsq, hs0⟩ := factor_b6_h2 hb0 hpf
  have hL := lo_step_h2 (lo_step_h2 (lo_step_h2 (lo_step_h2 (lo_step_h2 hl0 hl1) hl2) hl3) hl4) hl5
  rw [← hbsq, ← hs0] at hL
  have hb1 : 1 ≤ 3 * b ^ 2 :=
    le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (pow_pos hb_pos 2))
  exact elim_final_h2 (by positivity) heq hb1 hL ratio_const_h2

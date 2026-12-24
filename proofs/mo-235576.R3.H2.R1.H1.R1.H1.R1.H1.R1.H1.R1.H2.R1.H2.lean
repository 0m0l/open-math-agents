import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2`

Eliminates all 11 surviving 4-prime-factor sets `{5, 7, p2, p3}` (`25, 49 ∣ b`):
`hs31` forces `5^3 ∣ b` and Euler `¬ 2801 ∣ σ(b^2)` forces `7^3 ∣ b`. Then using the given
`1681 / 1849 / 2809 ∣ b`, `hs5`, `hs7`, and `hsq_uni`, every single one of the 11 sets
satisfies `σ(b^2)/b^2 ≥ 1.50007 > 3/2`, contradicting `b^2 - 1 = 2 * (σ(b^2) - b^2)`.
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
    simp only [pow_add]
    rw [p8, p16, p32, p64, p256, p1024]
    rw [zmul_step_h2 (by norm_num : (959 * 953) % 2801 = 801)]
    rw [zmul_step_h2 (by norm_num : (801 * 685) % 2801 = 2490)]
    rw [zmul_step_h2 (by norm_num : (2490 * 1458) % 2801 = 324)]
    rw [zmul_step_h2 (by norm_num : (324 * 1612) % 2801 = 1302)]
    exact zmul_step_h2 (by norm_num : (1302 * 1237) % 2801 = 2800)
  have hbad : (3 : ZMod 2801) ^ ((2801 - 1) / 2) ≠ 1 := by
    intro h
    rw [p1400] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    norm_num at hv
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

private lemma factor_b4_h2 {b p2 p3 : ℕ} (hb0 : b ≠ 0)
    (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h52 : 5 ≠ p2) (h53 : 5 ≠ p3) (h72 : 7 ≠ p2) (h73 : 7 ≠ p3) (h23 : p2 ≠ p3)
    (hpf : b.primeFactors = {5, 7, p2, p3}) :
    b ^ 2 = 5 ^ (2 * b.factorization 5) * 7 ^ (2 * b.factorization 7) *
      p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) ∧
    sigma 1 (b ^ 2) = sigma 1 (5 ^ (2 * b.factorization 5)) *
      sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (p2 ^ (2 * b.factorization p2)) *
      sigma 1 (p3 ^ (2 * b.factorization p3)) := by
  have hb_eq : b = 5 ^ b.factorization 5 * 7 ^ b.factorization 7 *
      p2 ^ b.factorization p2 * p3 ^ b.factorization p3 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have hm1 : (5 : ℕ) ∉ ({7, p2, p3} : Finset ℕ) := by simp [h52, h53]
    have hm2 : (7 : ℕ) ∉ ({p2, p3} : Finset ℕ) := by simp [h72, h73]
    have hm3 : p2 ∉ ({p3} : Finset ℕ) := by simp [h23]
    have hprod : b.factorization.prod (fun x k => x ^ k) =
        5 ^ b.factorization 5 * 7 ^ b.factorization 7 *
        p2 ^ b.factorization p2 * p3 ^ b.factorization p3 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert hm1, Finset.prod_insert hm2,
        Finset.prod_insert hm3, Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hbsq : b ^ 2 = 5 ^ (2 * b.factorization 5) * 7 ^ (2 * b.factorization 7) *
      p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) := by
    conv_lhs => rw [hb_eq]
    ring
  have hcop : ∀ {a c : ℕ}, a.Prime → c.Prime → a ≠ c → ∀ x y, Nat.Coprime (a ^ x) (c ^ y) :=
    fun ha hc hne x y => ((Nat.coprime_primes ha hc).mpr hne).pow x y
  have c0 : Nat.Coprime (5 ^ (2 * b.factorization 5)) (7 ^ (2 * b.factorization 7) *
      p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop (by decide) (by decide) (by decide) _ _)
      (hcop (by decide) hp2 h52 _ _))
      (hcop (by decide) hp3 h53 _ _)
  have c1 : Nat.Coprime (7 ^ (2 * b.factorization 7))
      (p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3)) :=
    Nat.Coprime.mul_right
      (hcop (by decide) hp2 h72 _ _)
      (hcop (by decide) hp3 h73 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * b.factorization p2)) (p3 ^ (2 * b.factorization p3)) :=
    hcop hp2 hp3 h23 _ _
  refine ⟨hbsq, ?_⟩
  rw [hbsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c0),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime c2]

private lemma elim_final_h2 {b N D : ℕ} (hD : 0 < D) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb1 : 1 ≤ 3 * b ^ 2) (hL : N * b ^ 2 ≤ D * sigma 1 (b ^ 2)) (hND : 3 * D ≤ 2 * N) : False := by
  have hlt : 2 * sigma 1 (b ^ 2) < 3 * b ^ 2 := by zify [hb1] at heq ⊢; linarith only [heq]
  have h1 : 2 * N * b ^ 2 ≤ D * (2 * sigma 1 (b ^ 2)) := by linarith only [hL]
  have h2 : D * (2 * sigma 1 (b ^ 2)) < D * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 3 * D * b ^ 2 ≤ 2 * N * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hND
  linarith only [h1, h2, h3]

private lemma geom_sum_step_h2 {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
    rw [pow_succ']
    zify [hp]
    ring

private lemma sigma_p2e_upper_h2 {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_step_h2 hp.one_le (2 * e + 1)
  rw [pow_succ'] at h
  omega

private lemma up_step_h2 {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

private lemma elim_upper_h2 {b N D : ℕ} (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb1 : 1 ≤ 3 * b ^ 2) (hDb : D < b ^ 2)
    (hU : D * sigma 1 (b ^ 2) ≤ N * b ^ 2) (hND : 2 * N < 3 * D) : False := by
  have h1 : D * (2 * sigma 1 (b ^ 2)) ≤ 2 * N * b ^ 2 := by linarith only [hU]
  have h2 : 2 * N * b ^ 2 + b ^ 2 ≤ 3 * D * b ^ 2 := by
    calc 2 * N * b ^ 2 + b ^ 2 = (2 * N + 1) * b ^ 2 := by ring
      _ ≤ 3 * D * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hND
  have h3 : D * (2 * sigma 1 (b ^ 2)) + D = 3 * D * b ^ 2 := by
    rw [heq]; zify [hb1]; ring
  linarith only [h1, h2, h3, hDb]

private lemma not_e5_2_h2 {b p2 p3 : ℕ} (hb0 : b ≠ 0)
    (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h52 : 5 ≠ p2) (h53 : 5 ≠ p3) (h72 : 7 ≠ p2) (h73 : 7 ≠ p3) (h23 : p2 ≠ p3)
    (_hp2_1 : 1 < p2) (_hp3_1 : 1 < p3)
    (hpf : b.primeFactors = {5, 7, p2, p3})
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hb1 : 1 ≤ 3 * b ^ 2)
    (he5_2 : 2 ≤ b.factorization 5)
    (hrU : 2 * (781 * 7 * p2 * p3) < 3 * (625 * 6 * (p2 - 1) * (p3 - 1))) :
    3 ≤ b.factorization 5 := by
  by_contra hlt
  have heq2 : b.factorization 5 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5_2
  have hu5 : 625 * sigma 1 (5 ^ (2 * b.factorization 5)) ≤ 781 * 5 ^ (2 * b.factorization 5) := by
    rw [heq2, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hu7 := sigma_p2e_upper_h2 (p := 7) (e := b.factorization 7) (by norm_num)
  have hu2 := sigma_p2e_upper_h2 (p := p2) (e := b.factorization p2) hp2
  have hu3 := sigma_p2e_upper_h2 (p := p3) (e := b.factorization p3) hp3
  obtain ⟨hbsq, hs0⟩ := factor_b4_h2 hb0 hp2 hp3 h52 h53 h72 h73 h23 hpf
  have hU := up_step_h2 (up_step_h2 (up_step_h2 hu5 hu7) hu2) hu3
  rw [← hbsq, ← hs0] at hU
  have hf1 : ∀ x, x ∈ ({5, 7, p2, p3} : Finset ℕ) → 1 ≤ b.factorization x := fun x hx =>
    ((Nat.prime_of_mem_primeFactors (hpf ▸ hx)).dvd_iff_one_le_factorization hb0).mp
      (Nat.dvd_of_mem_primeFactors (hpf ▸ hx))
  have h5p : 625 ≤ 5 ^ (2 * b.factorization 5) := by rw [heq2]; norm_num
  have h7p : 6 < 7 ^ (2 * b.factorization 7) := by
    have := hf1 7 (by simp)
    exact lt_of_lt_of_le (by norm_num : 6 < 7) (Nat.le_self_pow (by linarith only [this]) 7)
  have hp2p : p2 - 1 ≤ p2 ^ (2 * b.factorization p2) := by
    have := hf1 p2 (by simp)
    exact le_trans (Nat.sub_le p2 1) (Nat.le_self_pow (by linarith only [this]) p2)
  have hp3p : p3 - 1 ≤ p3 ^ (2 * b.factorization p3) := by
    have := hf1 p3 (by simp)
    exact le_trans (Nat.sub_le p3 1) (Nat.le_self_pow (by linarith only [this]) p3)
  have hDb : 625 * 6 * (p2 - 1) * (p3 - 1) < b ^ 2 := by
    rw [hbsq]
    exact Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt h5p h7p (by positivity)) hp2p (pow_pos hp2.pos _))
      hp3p (pow_pos hp3.pos _)
  exact elim_upper_h2 heq hb1 hDb hU hrU

private lemma finish_h2 {b p2 p3 n2 d2 n3 d3 : ℕ} (hb0 : b ≠ 0)
    (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h52 : 5 ≠ p2) (h53 : 5 ≠ p3) (h72 : 7 ≠ p2) (h73 : 7 ≠ p3) (h23 : p2 ≠ p3)
    (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hpf : b.primeFactors = {5, 7, p2, p3})
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hb1 : 1 ≤ 3 * b ^ 2)
    (he5_3 : 3 ≤ b.factorization 5)
    (hl7 : 137257 * 7 ^ (2 * b.factorization 7) ≤ 117649 * sigma 1 (7 ^ (2 * b.factorization 7)))
    (hl2 : n2 * p2 ^ (2 * b.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * b.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * b.factorization p3)))
    (hND : 3 * ((15625 * 117649) * d2 * d3) ≤ 2 * ((19531 * 137257) * n2 * n3)) : False := by
  have hl5 : 19531 * 5 ^ (2 * b.factorization 5) ≤ 15625 * sigma 1 (5 ^ (2 * b.factorization 5)) := by
    have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 5) he5_3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  obtain ⟨hbsq, hs0⟩ := factor_b4_h2 hb0 hp2 hp3 h52 h53 h72 h73 h23 hpf
  have hL := lo_step_h2 (lo_step_h2 (lo_step_h2 hl5 hl7) hl2) hl3
  rw [← hbsq, ← hs0] at hL
  exact elim_final_h2 (by positivity) heq hb1 hL hND

private lemma ratio_c1 : 3 * ((625 * 117649) * 4750104241 * 4784350561) ≤
    2 * ((781 * 137257) * 4868856847 * 4802611441) := by norm_num
private lemma ratio_u2 : 2 * (781 * 7 * 41 * 269) < 3 * (625 * 6 * 40 * 268) := by norm_num
private lemma ratio_u3 : 2 * (781 * 7 * 41 * 271) < 3 * (625 * 6 * 40 * 270) := by norm_num
private lemma ratio_u4 : 2 * (781 * 7 * 41 * 277) < 3 * (625 * 6 * 40 * 276) := by norm_num
private lemma ratio_u5 : 2 * (781 * 7 * 41 * 281) < 3 * (625 * 6 * 40 * 280) := by norm_num
private lemma ratio_u6 : 2 * (781 * 7 * 41 * 283) < 3 * (625 * 6 * 40 * 282) := by norm_num
private lemma ratio_u7 : 2 * (781 * 7 * 43 * 211) < 3 * (625 * 6 * 42 * 210) := by norm_num
private lemma ratio_u8 : 2 * (781 * 7 * 47 * 149) < 3 * (625 * 6 * 46 * 148) := by norm_num
private lemma ratio_u9 : 2 * (781 * 7 * 53 * 107) < 3 * (625 * 6 * 52 * 106) := by norm_num
private lemma ratio_u10 : 2 * (781 * 7 * 53 * 109) < 3 * (625 * 6 * 52 * 108) := by norm_num
private lemma ratio_u11 : 2 * (781 * 7 * 59 * 89) < 3 * (625 * 6 * 58 * 88) := by norm_num
private lemma ratio_c2 : 3 * ((15625 * 117649) * 4750104241 * 72361) ≤
    2 * ((19531 * 137257) * 4868856847 * 72631) := by norm_num
private lemma ratio_c3 : 3 * ((15625 * 117649) * 4750104241 * 5393580481) ≤
    2 * ((19531 * 137257) * 4868856847 * 5413556705) := by norm_num
private lemma ratio_c4 : 3 * ((15625 * 117649) * 4750104241 * 5887339441) ≤
    2 * ((19531 * 137257) * 4868856847 * 5908670381) := by norm_num
private lemma ratio_c5 : 3 * ((15625 * 117649) * 4750104241 * 78961) ≤
    2 * ((19531 * 137257) * 4868856847 * 79243) := by norm_num
private lemma ratio_c6 : 3 * ((15625 * 117649) * 4750104241 * 6414247921) ≤
    2 * ((19531 * 137257) * 4868856847 * 6436993481) := by norm_num
private lemma ratio_c7 : 3 * ((15625 * 117649) * 3418801 * 1982119441) ≤
    2 * ((19531 * 137257) * 3500201 * 1991558105) := by norm_num
private lemma ratio_c8 : 3 * ((15625 * 117649) * 2209 * 492884401) ≤
    2 * ((19531 * 137257) * 2257 * 496214701) := by norm_num
private lemma ratio_c9 : 3 * ((15625 * 117649) * 7890481 * 131079601) ≤
    2 * ((19531 * 137257) * 8042221 * 132316201) := by norm_num
private lemma ratio_c10 : 3 * ((15625 * 117649) * 7890481 * 141158161) ≤
    2 * ((19531 * 137257) * 8042221 * 142465181) := by norm_num
private lemma ratio_c11 : 3 * ((15625 * 117649) * 3481 * 7921) ≤
    2 * ((19531 * 137257) * 3541 * 8011) := by norm_num

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro b hodd _ h25 h49 _ _ hpf hsq_uni _ _ _ hs5 hs7 _ _ _ _ _ heq_raw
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
  have hs2801 : ¬ 2801 ∣ sigma 1 (b ^ 2) := not_dvd_2801_h2 hb0 heq
  have he5_2 : 2 ≤ b.factorization 5 := by
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num] at h25
    exact ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization hb0).mp h25
  have he7_2 : 2 ≤ b.factorization 7 := by
    rw [show (49 : ℕ) = 7 ^ 2 by norm_num] at h49
    exact ((by norm_num : Nat.Prime 7).pow_dvd_iff_le_factorization hb0).mp h49
  have he7_3 : 3 ≤ b.factorization 7 := by
    by_contra hlt
    have heq2 : b.factorization 7 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7_2
    have hd : 2801 ∣ sigma 1 (7 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    exact hs2801 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) heq2 hd)
  have hl7 : 137257 * 7 ^ (2 * b.factorization 7) ≤ 117649 * sigma 1 (7 ^ (2 * b.factorization 7)) := by
    have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 7) he7_3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have h41_3 : 1681 ∣ b → 4868856847 * 41 ^ (2 * b.factorization 41) ≤
      4750104241 * sigma 1 (41 ^ (2 * b.factorization 41)) := fun h1681 => by
    have he41_2 : 2 ≤ b.factorization 41 := by
      rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at h1681
      exact ((by norm_num : Nat.Prime 41).pow_dvd_iff_le_factorization hb0).mp h1681
    have he41_3 : 3 ≤ b.factorization 41 := by
      by_contra hlt
      have heq2 : b.factorization 41 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he41_2
      have hd : 5 ∣ sigma 1 (41 ^ (2 * 2)) := by
        rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 41), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs5 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) heq2 hd)
    have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 41) he41_3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  rcases hpf with ⟨hpf, h1681⟩ | ⟨hpf, h1681⟩ | ⟨hpf, h1681⟩ | ⟨hpf, h1681⟩ | ⟨hpf, h1681⟩ |
      ⟨hpf, h1681⟩ | ⟨hpf, h1849⟩ | hpf | ⟨hpf, h2809⟩ | ⟨hpf, h2809⟩ | hpf
  · have he3_1 : 1 ≤ b.factorization 263 := hf_ge1 (by norm_num) (by rw [hpf]; simp)
    have he3_2 : 2 ≤ b.factorization 263 := by
      by_contra hlt
      have heq1 : b.factorization 263 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3_1
      have hd : 7 ∣ sigma 1 (263 ^ (2 * 1)) := by
        rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 263), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs7 (dvd_sigma_of_factorization_eq_h2 hb0 (by norm_num) heq1 hd)
    have hl3 : 4802611441 * 263 ^ (2 * b.factorization 263) ≤
        4784350561 * sigma 1 (263 ^ (2 * b.factorization 263)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 263) he3_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl5_2 : 781 * 5 ^ (2 * b.factorization 5) ≤ 625 * sigma 1 (5 ^ (2 * b.factorization 5)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 5) he5_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    obtain ⟨hbsq, hs0⟩ := factor_b4_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) hpf
    have hL := lo_step_h2 (lo_step_h2 (lo_step_h2 hl5_2 hl7) (h41_3 h1681)) hl3
    rw [← hbsq, ← hs0] at hL
    exact elim_final_h2 (by positivity) heq hb1 hL ratio_c1
  · have he3_1 : 1 ≤ b.factorization 269 := hf_ge1 (by norm_num) (by rw [hpf]; simp)
    have hl3 : 72631 * 269 ^ (2 * b.factorization 269) ≤
        72361 * sigma 1 (269 ^ (2 * b.factorization 269)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 269) he3_1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have he5_3 := not_e5_2_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hpf heq hb1 he5_2 ratio_u2
    exact finish_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by positivity) (by positivity) hpf heq hb1 he5_3 hl7 (h41_3 h1681) hl3 ratio_c2
  · have h3_d : 271 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
    have h3_sq : 271 ^ 2 ∣ b := hsq_uni 271 (by norm_num) h3_d (by norm_num)
    have he3_2 : 2 ≤ b.factorization 271 := ((by norm_num : Nat.Prime 271).pow_dvd_iff_le_factorization hb0).mp h3_sq
    have hl3 : 5413556705 * 271 ^ (2 * b.factorization 271) ≤
        5393580481 * sigma 1 (271 ^ (2 * b.factorization 271)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 271) he3_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have he5_3 := not_e5_2_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hpf heq hb1 he5_2 ratio_u3
    exact finish_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by positivity) (by positivity) hpf heq hb1 he5_3 hl7 (h41_3 h1681) hl3 ratio_c3
  · have h3_d : 277 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
    have h3_sq : 277 ^ 2 ∣ b := hsq_uni 277 (by norm_num) h3_d (by norm_num)
    have he3_2 : 2 ≤ b.factorization 277 := ((by norm_num : Nat.Prime 277).pow_dvd_iff_le_factorization hb0).mp h3_sq
    have hl3 : 5908670381 * 277 ^ (2 * b.factorization 277) ≤
        5887339441 * sigma 1 (277 ^ (2 * b.factorization 277)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 277) he3_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have he5_3 := not_e5_2_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hpf heq hb1 he5_2 ratio_u4
    exact finish_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by positivity) (by positivity) hpf heq hb1 he5_3 hl7 (h41_3 h1681) hl3 ratio_c4
  · have he3_1 : 1 ≤ b.factorization 281 := hf_ge1 (by norm_num) (by rw [hpf]; simp)
    have hl3 : 79243 * 281 ^ (2 * b.factorization 281) ≤
        78961 * sigma 1 (281 ^ (2 * b.factorization 281)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 281) he3_1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have he5_3 := not_e5_2_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hpf heq hb1 he5_2 ratio_u5
    exact finish_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by positivity) (by positivity) hpf heq hb1 he5_3 hl7 (h41_3 h1681) hl3 ratio_c5
  · have h3_d : 283 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
    have h3_sq : 283 ^ 2 ∣ b := hsq_uni 283 (by norm_num) h3_d (by norm_num)
    have he3_2 : 2 ≤ b.factorization 283 := ((by norm_num : Nat.Prime 283).pow_dvd_iff_le_factorization hb0).mp h3_sq
    have hl3 : 6436993481 * 283 ^ (2 * b.factorization 283) ≤
        6414247921 * sigma 1 (283 ^ (2 * b.factorization 283)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 283) he3_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have he5_3 := not_e5_2_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hpf heq hb1 he5_2 ratio_u6
    exact finish_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by positivity) (by positivity) hpf heq hb1 he5_3 hl7 (h41_3 h1681) hl3 ratio_c6
  · have he2_2 : 2 ≤ b.factorization 43 := by
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at h1849
      exact ((by norm_num : Nat.Prime 43).pow_dvd_iff_le_factorization hb0).mp h1849
    have h3_d : 211 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
    have h3_sq : 211 ^ 2 ∣ b := hsq_uni 211 (by norm_num) h3_d (by norm_num)
    have he3_2 : 2 ≤ b.factorization 211 := ((by norm_num : Nat.Prime 211).pow_dvd_iff_le_factorization hb0).mp h3_sq
    have hl2 : 3500201 * 43 ^ (2 * b.factorization 43) ≤
        3418801 * sigma 1 (43 ^ (2 * b.factorization 43)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 43) he2_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl3 : 1991558105 * 211 ^ (2 * b.factorization 211) ≤
        1982119441 * sigma 1 (211 ^ (2 * b.factorization 211)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 211) he3_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have he5_3 := not_e5_2_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hpf heq hb1 he5_2 ratio_u7
    exact finish_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by positivity) (by positivity) hpf heq hb1 he5_3 hl7 hl2 hl3 ratio_c7
  · have he2_1 : 1 ≤ b.factorization 47 := hf_ge1 (by norm_num) (by rw [hpf]; simp)
    have he3_1 : 1 ≤ b.factorization 149 := hf_ge1 (by norm_num) (by rw [hpf]; simp)
    have he3_2 : 2 ≤ b.factorization 149 := by
      by_contra hlt
      have heq1 : b.factorization 149 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3_1
      have hd : 7 ∣ sigma 1 (149 ^ (2 * 1)) := by
        rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 149), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs7 (dvd_sigma_of_factorization_eq_h2 hb0 (by norm_num) heq1 hd)
    have hl2 : 2257 * 47 ^ (2 * b.factorization 47) ≤
        2209 * sigma 1 (47 ^ (2 * b.factorization 47)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 47) he2_1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl3 : 496214701 * 149 ^ (2 * b.factorization 149) ≤
        492884401 * sigma 1 (149 ^ (2 * b.factorization 149)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 149) he3_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have he5_3 := not_e5_2_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hpf heq hb1 he5_2 ratio_u8
    exact finish_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by positivity) (by positivity) hpf heq hb1 he5_3 hl7 hl2 hl3 ratio_c8
  · have he2_2 : 2 ≤ b.factorization 53 := by
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at h2809
      exact ((by norm_num : Nat.Prime 53).pow_dvd_iff_le_factorization hb0).mp h2809
    have he3_1 : 1 ≤ b.factorization 107 := hf_ge1 (by norm_num) (by rw [hpf]; simp)
    have he3_2 : 2 ≤ b.factorization 107 := by
      by_contra hlt
      have heq1 : b.factorization 107 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3_1
      have hd : 7 ∣ sigma 1 (107 ^ (2 * 1)) := by
        rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs7 (dvd_sigma_of_factorization_eq_h2 hb0 (by norm_num) heq1 hd)
    have hl2 : 8042221 * 53 ^ (2 * b.factorization 53) ≤
        7890481 * sigma 1 (53 ^ (2 * b.factorization 53)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 53) he2_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl3 : 132316201 * 107 ^ (2 * b.factorization 107) ≤
        131079601 * sigma 1 (107 ^ (2 * b.factorization 107)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 107) he3_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have he5_3 := not_e5_2_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hpf heq hb1 he5_2 ratio_u9
    exact finish_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by positivity) (by positivity) hpf heq hb1 he5_3 hl7 hl2 hl3 ratio_c9
  · have he2_2 : 2 ≤ b.factorization 53 := by
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at h2809
      exact ((by norm_num : Nat.Prime 53).pow_dvd_iff_le_factorization hb0).mp h2809
    have h3_d : 109 ∣ b := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
    have h3_sq : 109 ^ 2 ∣ b := hsq_uni 109 (by norm_num) h3_d (by norm_num)
    have he3_2 : 2 ≤ b.factorization 109 := ((by norm_num : Nat.Prime 109).pow_dvd_iff_le_factorization hb0).mp h3_sq
    have hl2 : 8042221 * 53 ^ (2 * b.factorization 53) ≤
        7890481 * sigma 1 (53 ^ (2 * b.factorization 53)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 53) he2_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl3 : 142465181 * 109 ^ (2 * b.factorization 109) ≤
        141158161 * sigma 1 (109 ^ (2 * b.factorization 109)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 109) he3_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have he5_3 := not_e5_2_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hpf heq hb1 he5_2 ratio_u10
    exact finish_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by positivity) (by positivity) hpf heq hb1 he5_3 hl7 hl2 hl3 ratio_c10
  · have he2_1 : 1 ≤ b.factorization 59 := hf_ge1 (by norm_num) (by rw [hpf]; simp)
    have he3_1 : 1 ≤ b.factorization 89 := hf_ge1 (by norm_num) (by rw [hpf]; simp)
    have hl2 : 3541 * 59 ^ (2 * b.factorization 59) ≤
        3481 * sigma 1 (59 ^ (2 * b.factorization 59)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 59) he2_1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl3 : 8011 * 89 ^ (2 * b.factorization 89) ≤
        7921 * sigma 1 (89 ^ (2 * b.factorization 89)) := by
      have h := sigma_p2e_lower_h2 (by norm_num : Nat.Prime 89) he3_1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have he5_3 := not_e5_2_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hpf heq hb1 he5_2 ratio_u11
    exact finish_h2 hb0 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by positivity) (by positivity) hpf heq hb1 he5_3 hl7 hl2 hl3 ratio_c11

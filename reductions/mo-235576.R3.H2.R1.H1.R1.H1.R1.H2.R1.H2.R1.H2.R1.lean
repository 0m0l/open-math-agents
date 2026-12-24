import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Seven-prime-factor cofactors (`¬ 3 ∣ b`, `¬ 5 ∣ b`, `7 ∣ b`): eliminating `¬ 11 ∣ b ∧ ¬ 13 ∣ b` and narrowing small primes

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2`:
For odd `b` with `¬ 3 ∣ b`, `¬ 5 ∣ b`, `49 ∣ b`, `ω(b) = 7`, and `2 * σ(b^2) = 3 * b^2 - 1`:
1. Proves `¬ 1723 ∣ σ(b^2)` and forces square divisors for `p ∈ {37, 41, 43, 53}` (`37^2 ∣ b`,
   `41^2 ∣ b`, `43^2 ∣ b`, `53^2 ∣ b`).
2. Completely eliminates the case `¬ 11 ∣ b ∧ ¬ 13 ∣ b` (where `17 ∣ b ∧ 19 ∣ b` held): upper
   ratios force `p ∈ {7, 17, 19, 23, 29, 31}` plus `p6 ∈ {37, 41}`, whose forced squares give
   `σ(b^2)/b^2 > 3/2`.
3. Splits the remaining cases cleanly on `(11 ∣ b, 13 ∣ b)`:
   - `H1`: `¬ 11 ∣ b ∧ 13 ∣ b`, proving `17 ∣ b ∨ (19 ∣ b ∧ 23 ∣ b)` (eliminating `19 ∧ ¬ 23`).
   - `H2`: `11 ∣ b ∧ ¬ 13 ∣ b`, proving `17 ∣ b ∨ 19 ∣ b` (completely eliminating `23` and above).
   - `H3`: `11 ∣ b ∧ 13 ∣ b`, proving `17 ∣ b ∨ 19 ∣ b ∨ 23 ∣ b ∨ 29 ∣ b ∨ 31 ∣ b ∨ 37 ∣ b ∨ 41 ∣ b ∨ 43 ∣ b`.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma prime_pow_sigma_lt {p e : ℕ} (hp : p.Prime) (_he : 1 ≤ e) :
    (p - 1) * sigma 1 (p ^ (2 * e)) < p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have hge : 1 ≤ p := hp.one_le
  have hsum : (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) = p ^ (2 * e + 1) - 1 := by
    induction (2 * e + 1) with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hge
      have hk2 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p hge
      zify [hge, hk1, hk2]
      rw [pow_succ]
      ring
  rw [hsum, pow_succ']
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
    have hn_eq : n = p ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
    have hpnd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
    have hm0 : m ≠ 0 := fun hm0 => by rw [hm0, mul_zero] at hn_eq; exact hn0 hn_eq
    have _hm_lt : m < n := by
      dsimp [m]
      exact Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p))
    by_cases hm1 : m = 1
    · have hnp : n = p ^ a := by rw [hn_eq, hm1, mul_one]
      have hpf : n.primeFactors = {p} := by
        rw [hnp]; exact Nat.primeFactors_prime_pow (by omega) hp
      rw [hpf, Finset.prod_singleton, Finset.prod_singleton, hnp, ← pow_mul, mul_comm a 2]
      exact prime_pow_sigma_lt hp ha1
    · have hm_gt1 : 1 < m := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩
      have ih := prod_primeFactors_sigma_lt m hm_gt1
      have hcop_sq : Nat.Coprime (p ^ (2 * a)) (m ^ 2) := by
        convert (Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpnd_m)).pow 2 2 using 1
        ring
      have hp_not_m : p ∉ m.primeFactors := fun hmem => hpnd_m (Nat.dvd_of_mem_primeFactors hmem)
      have hpf : n.primeFactors = insert p m.primeFactors := by
        rw [hn_eq, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm0,
          Nat.primeFactors_prime_pow (by omega) hp]
        ext q; simp
      have hnsq : n ^ 2 = p ^ (2 * a) * m ^ 2 := by rw [hn_eq]; ring
      have h2_pos : 0 < (∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2) := by
        refine Nat.mul_pos ?_ (lt_of_lt_of_le (pow_pos (Nat.pos_of_ne_zero hm0) 2)
          (self_le_sigma_one (pow_ne_zero 2 hm0)))
        exact Finset.prod_pos fun q hq => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt
      have hmul := Nat.mul_lt_mul_of_pos_right (prime_pow_sigma_lt hp ha1) h2_pos
      have hmul2 := Nat.mul_lt_mul_of_pos_left ih (Nat.mul_pos hp.pos (pow_pos hp.pos (2 * a)))
      rw [hpf, Finset.prod_insert hp_not_m, Finset.prod_insert hp_not_m, hnsq,
        isMultiplicative_sigma.map_mul_of_coprime hcop_sq]
      calc ((p - 1) * ∏ q ∈ m.primeFactors, (q - 1)) * (sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2))
          = ((p - 1) * sigma 1 (p ^ (2 * a))) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) := by
            ring
        _ < (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) := hmul
        _ < (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, q) * m ^ 2) := hmul2
        _ = (p * ∏ q ∈ m.primeFactors, q) * (p ^ (2 * a) * m ^ 2) := by ring

private lemma zmod_natCast_mod_1723 (q x : ℕ) : ((x % q : ℕ) : ZMod q) = (x : ZMod q) := by
  conv_rhs => rw [← Nat.div_add_mod x q]
  push_cast
  simp

private lemma zpow_step_1723 {q k m a c : ℕ} (ha : (3 : ZMod q) ^ k = (a : ZMod q))
    (hm : 2 * k = m) (hc : (a * a) % q = c) : (3 : ZMod q) ^ m = (c : ZMod q) := by
  rw [← hm, mul_comm, pow_mul, ha, ← hc, sq]
  exact_mod_cast (zmod_natCast_mod_1723 q (a * a)).symm

private lemma zmul_step_1723 {q a b c : ℕ} (hc : (a * b) % q = c) :
    ((a : ZMod q) * (b : ZMod q)) = (c : ZMod q) := by
  rw [← hc]
  exact_mod_cast (zmod_natCast_mod_1723 q (a * b)).symm

private lemma not_dvd_sigma_euler_1723 {b : ℕ} (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2)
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

private lemma not_dvd_1723 {b : ℕ} (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ¬ 1723 ∣ sigma 1 (b ^ 2) := by
  have : Fact (Nat.Prime 1723) := ⟨by norm_num⟩
  have p1 : (3 : ZMod 1723) ^ 1 = (3 : ℕ) := by norm_num
  have p2 : (3 : ZMod 1723) ^ 2 = (9 : ℕ) := by norm_num
  have p4 : (3 : ZMod 1723) ^ 4 = (81 : ℕ) :=
    zpow_step_1723 p2 rfl (by norm_num : (9 * 9) % 1723 = 81)
  have p8 : (3 : ZMod 1723) ^ 8 = (1392 : ℕ) :=
    zpow_step_1723 p4 rfl (by norm_num : (81 * 81) % 1723 = 1392)
  have p16 : (3 : ZMod 1723) ^ 16 = (1012 : ℕ) :=
    zpow_step_1723 p8 rfl (by norm_num : (1392 * 1392) % 1723 = 1012)
  have p32 : (3 : ZMod 1723) ^ 32 = (682 : ℕ) :=
    zpow_step_1723 p16 rfl (by norm_num : (1012 * 1012) % 1723 = 682)
  have p64 : (3 : ZMod 1723) ^ 64 = (1637 : ℕ) :=
    zpow_step_1723 p32 rfl (by norm_num : (682 * 682) % 1723 = 1637)
  have p128 : (3 : ZMod 1723) ^ 128 = (504 : ℕ) :=
    zpow_step_1723 p64 rfl (by norm_num : (1637 * 1637) % 1723 = 504)
  have p256 : (3 : ZMod 1723) ^ 256 = (735 : ℕ) :=
    zpow_step_1723 p128 rfl (by norm_num : (504 * 504) % 1723 = 735)
  have p512 : (3 : ZMod 1723) ^ 512 = (926 : ℕ) :=
    zpow_step_1723 p256 rfl (by norm_num : (735 * 735) % 1723 = 926)
  have p861 : (3 : ZMod 1723) ^ ((1723 - 1) / 2) = (1722 : ℕ) := by
    rw [show (1723 - 1) / 2 = 1 + 4 + 8 + 16 + 64 + 256 + 512 by norm_num]
    simp only [pow_add]
    rw [p1, p4, p8, p16, p64, p256, p512]
    rw [zmul_step_1723 (by norm_num : (3 * 81) % 1723 = 243)]
    rw [zmul_step_1723 (by norm_num : (243 * 1392) % 1723 = 548)]
    rw [zmul_step_1723 (by norm_num : (548 * 1012) % 1723 = 1493)]
    rw [zmul_step_1723 (by norm_num : (1493 * 1637) % 1723 = 827)]
    rw [zmul_step_1723 (by norm_num : (827 * 735) % 1723 = 1349)]
    exact zmul_step_1723 (by norm_num : (1349 * 926) % 1723 = 1722)
  have hbad : (3 : ZMod 1723) ^ ((1723 - 1) / 2) ≠ 1 := by
    intro h
    rw [p861] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    norm_num at hv
  exact not_dvd_sigma_euler_1723 1723 (by decide) hb0 heq hbad

private lemma dvd_sigma_of_factorization_one {b p q : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hfa : b.factorization p = 1) (hq : q ∣ p ^ 2 + p + 1) : q ∣ sigma 1 (b ^ 2) := by
  let m := b / p ^ 1
  have hbm : b = p ^ 1 * m := by
    dsimp [m]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd b p)).symm
  have hpnd : ¬ p ∣ m := by simpa [m, hfa] using Nat.not_dvd_ordCompl hp hb0
  have hcop2 : Nat.Coprime (p ^ 2) (m ^ 2) := by
    simpa using (hp.coprime_iff_not_dvd.mpr hpnd).pow 2 2
  have hbsq : b ^ 2 = p ^ 2 * m ^ 2 := by conv_lhs => rw [hbm]; ring
  have hp2 : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop2, hp2]
  exact dvd_mul_of_dvd_left hq _

private lemma sq_dvd_of_prime_dvd {b p q : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hpd : p ∣ b) (hns : ¬ q ∣ sigma 1 (b ^ 2)) (hq : q ∣ p ^ 2 + p + 1) : p ^ 2 ∣ b := by
  have he1 : 1 ≤ b.factorization p := (hp.dvd_iff_one_le_factorization hb0).mp hpd
  have he2 : 2 ≤ b.factorization p := by
    by_contra hlt
    exact hns (dvd_sigma_of_factorization_one hb0 hp (by omega) hq)
  exact dvd_trans (Nat.pow_dvd_pow p he2) (Nat.ordProj_dvd b p)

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
    calc Q = (b.minFac - 1) * ∏ q ∈ b.primeFactors.erase b.minFac, (q - 1) :=
          (Finset.mul_prod_erase b.primeFactors (fun q => q - 1) hmem).symm
      _ ≤ (b.minFac - 1) * ∏ q ∈ b.primeFactors.erase b.minFac, q :=
          Nat.mul_le_mul_left _ hrest_le
      _ < b.minFac * ∏ q ∈ b.primeFactors.erase b.minFac, q :=
          Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hp.pos Nat.one_pos) hrest_pos
      _ = P := Finset.mul_prod_erase b.primeFactors id hmem
  have hQ_lt_b2 : Q < b ^ 2 := lt_of_lt_of_le hQ_lt_P (le_trans hP_le (by nlinarith only [hb_pos]))
  by_contra hbad
  have hge_b : 2 * P * b ^ 2 + b ^ 2 ≤ 3 * Q * b ^ 2 := by
    have hmul := Nat.mul_le_mul_right (b ^ 2) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hbad))
    linarith only [hmul]
  have hge_b2 : 1 ≤ 3 * b ^ 2 :=
    le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (pow_pos hb_pos 2))
  have hdiff : Q * (3 * b ^ 2 - 1) + Q = 3 * Q * b ^ 2 := by zify [hge_b2]; ring
  linarith only [h1, hge_b, hdiff, hQ_lt_b2]

private lemma ratio_step {Q0 P0 Q P a p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hap : a ≤ p)
    (hprev : Q0 * P ≤ P0 * Q) :
    ((a - 1) * Q0) * (p * P) ≤ (a * P0) * ((p - 1) * Q) := by
  have h1 : (a - 1) * p ≤ a * (p - 1) := by zify [ha, hp]; nlinarith
  calc ((a - 1) * Q0) * (p * P)
      = ((a - 1) * p) * (Q0 * P) := by ring
    _ ≤ (a * (p - 1)) * (P0 * Q) := Nat.mul_le_mul h1 hprev
    _ = (a * P0) * ((p - 1) * Q) := by ring

private lemma elim_ratio7 {P Q a0 a1 a2 a3 a4 a5 a6 p0 p1 p2 p3 p4 p5 p6 : ℕ}
    (ha0 : 1 ≤ a0) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (ha6 : 1 ≤ a6)
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (hp3 : 1 ≤ p3) (hp4 : 1 ≤ p4) (hp5 : 1 ≤ p5)
    (hp6 : 1 ≤ p6)
    (hle0 : a0 ≤ p0) (hle1 : a1 ≤ p1) (hle2 : a2 ≤ p2) (hle3 : a3 ≤ p3) (hle4 : a4 ≤ p4)
    (hle5 : a5 ≤ p5) (hle6 : a6 ≤ p6)
    (hP : P = p0 * p1 * p2 * p3 * p4 * p5 * p6)
    (hQ : Q = (p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1))
    (hP_pos : 0 < P) (hup : 3 * Q ≤ 2 * P)
    (hgt : 2 * (a0 * a1 * a2 * a3 * a4 * a5 * a6) <
      3 * ((a0 - 1) * (a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1) * (a5 - 1) * (a6 - 1))) : False := by
  have hr1 := ratio_step ha0 hp0 hle0 (le_rfl : 1 * 1 ≤ 1 * 1)
  have hr2 := ratio_step ha1 hp1 hle1 hr1
  have hr3 := ratio_step ha2 hp2 hle2 hr2
  have hr4 := ratio_step ha3 hp3 hle3 hr3
  have hr5 := ratio_step ha4 hp4 hle4 hr4
  have hr6 := ratio_step ha5 hp5 hle5 hr5
  have hr7 := ratio_step ha6 hp6 hle6 hr6
  have hP_rev : P = p6 * (p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1)))))) := by rw [hP]; ring
  have hQ_rev : Q =
      (p6 - 1) * ((p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))))) := by
    rw [hQ]; ring
  set Q0 := (a0 - 1) * (a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1) * (a5 - 1) * (a6 - 1)
  set P0 := a0 * a1 * a2 * a3 * a4 * a5 * a6
  have hrat : Q0 * P ≤ P0 * Q := by
    have hQ0 : Q0 =
        (a6 - 1) * ((a5 - 1) * ((a4 - 1) * ((a3 - 1) * ((a2 - 1) * ((a1 - 1) * ((a0 - 1) * 1)))))) := by
      dsimp [Q0]; ring
    have hP0 : P0 = a6 * (a5 * (a4 * (a3 * (a2 * (a1 * (a0 * 1)))))) := by dsimp [P0]; ring
    rw [hQ0, hP0, hP_rev, hQ_rev]
    exact hr7
  have h1 : 3 * Q0 * P ≤ 3 * P0 * Q := by
    calc 3 * Q0 * P = 3 * (Q0 * P) := by ring
      _ ≤ 3 * (P0 * Q) := Nat.mul_le_mul_left 3 hrat
      _ = 3 * P0 * Q := by ring
  have h2 : 3 * P0 * Q ≤ 2 * P0 * P := by
    calc 3 * P0 * Q = P0 * (3 * Q) := by ring
      _ ≤ P0 * (2 * P) := Nat.mul_le_mul_left P0 hup
      _ = 2 * P0 * P := by ring
  have h3 : 2 * P0 * P < 3 * Q0 * P := Nat.mul_lt_mul_of_pos_right hgt hP_pos
  exact absurd (lt_of_le_of_lt (le_trans h1 h2) h3) (lt_irrefl _)

private lemma odd_ge_of_gt {a b : ℕ} (hab : a < b) (hao : a % 2 = 1) (hbo : b % 2 = 1) :
    a + 2 ≤ b := by omega

private lemma hodd_of_odd {b p : ℕ} (hodd : Odd b) (_hp : p.Prime) (hd : p ∣ b) : p % 2 = 1 := by
  rcases hodd with ⟨k, hk⟩; by_contra h
  have := Nat.dvd_of_mod_eq_zero (by omega : p % 2 = 0)
  have h2b := dvd_trans this hd; omega

private lemma odd_gap1 {p a : ℕ} (ha : a ≤ p) (hlt : ¬ a + 2 ≤ p) (hp : p.Prime)
    (hcomp : ¬ a.Prime) (ho : p % 2 = 1) (hao : a % 2 = 1) : False := by
  have : p = a := by omega
  exact hcomp (this ▸ hp)

private lemma odd_gap2 {p a : ℕ} (ha : a ≤ p) (hlt : ¬ a + 4 ≤ p) (hp : p.Prime)
    (hc1 : ¬ a.Prime) (hc2 : ¬ (a + 2).Prime) (ho : p % 2 = 1) (hao : a % 2 = 1) : False := by
  have : p = a ∨ p = a + 2 := by omega
  rcases this with rfl | rfl <;> contradiction

private lemma odd_cases2 {p a : ℕ} (ha : a ≤ p) (hlt : ¬ a + 4 ≤ p)
    (ho : p % 2 = 1) (hao : a % 2 = 1) : p = a ∨ p = a + 2 := by omega

private lemma odd_cases4 {p a : ℕ} (ha : a ≤ p) (hlt : ¬ a + 8 ≤ p)
    (ho : p % 2 = 1) (hao : a % 2 = 1) :
    p = a ∨ p = a + 2 ∨ p = a + 4 ∨ p = a + 6 := by omega

private lemma odd_cases5 {p a : ℕ} (ha : a ≤ p) (hlt : ¬ a + 10 ≤ p)
    (ho : p % 2 = 1) (hao : a % 2 = 1) :
    p = a ∨ p = a + 2 ∨ p = a + 4 ∨ p = a + 6 ∨ p = a + 8 := by omega

private lemma odd_gap_15_to_45 {p : ℕ} (h15 : 15 ≤ p) (hlt : ¬ 47 ≤ p) (ho : p % 2 = 1) :
    p = 15 ∨ p = 17 ∨ p = 19 ∨ p = 21 ∨ p = 23 ∨ p = 25 ∨
      p = 27 ∨ p = 29 ∨ p = 31 ∨ p = 33 ∨ p = 35 ∨ p = 37 ∨
      p = 39 ∨ p = 41 ∨ p = 43 ∨ p = 45 := by omega

private lemma prod_toFinset_of_nodup {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℕ) :
    ∏ x ∈ L.toFinset, f x = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simp [hnd.1]
    rw [List.toFinset_cons, Finset.prod_insert ha, ih hnd.2, List.map_cons, List.prod_cons]

private lemma omega7_decompose {b : ℕ} (hb0 : b ≠ 0) (hcard : b.primeFactors.card = 7) :
    ∃ p0 p1 p2 p3 p4 p5 p6 : ℕ,
      p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p0.Prime ∧ p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p0 ∣ b ∧ p1 ∣ b ∧ p2 ∣ b ∧ p3 ∣ b ∧ p4 ∣ b ∧ p5 ∣ b ∧ p6 ∣ b ∧
      b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) ∧
      (∏ p ∈ b.primeFactors, p) = p0 * p1 * p2 * p3 * p4 * p5 * p6 ∧
      (∏ p ∈ b.primeFactors, (p - 1)) =
        (p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) := by
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 7 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have ht : t = [] := by
      rw [hL] at hlen; simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst ht
    rw [hL] at hnd0 hsorted
    have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
      (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
    have h12 : p1 < p2 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
    have h45 : p4 < p5 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p5 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
    have h56 : p5 < p6 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).2).1 p6 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).2).1 (by simp [h]))
    have hmem : ∀ q, q ∈ ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ b.primeFactors := by
      intro q
      have hs : q ∈ b.primeFactors ↔ q ∈ [p0, p1, p2, p3, p4, p5, p6] := by
        rw [← hL, Finset.mem_sort (r := (· ≤ ·))]
      rw [hs]; simp [Finset.mem_insert, eq_comm]
    have hpf_eq : b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
      Finset.ext fun q => (hmem q).symm
    have hpr : ∀ q ∈ ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ b := fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
       Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
    have h0 := hpr p0 (by simp); have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp)
    have h3 := hpr p3 (by simp); have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp)
    have h6 := hpr p6 (by simp)
    have hto : ([p0, p1, p2, p3, p4, p5, p6] : List ℕ).toFinset = b.primeFactors := by
      rw [← hL]; exact b.primeFactors.sort_toFinset (· ≤ ·)
    have hP := prod_toFinset_of_nodup hnd0 id; rw [hto] at hP
    have hQ := prod_toFinset_of_nodup hnd0 (fun q => q - 1); rw [hto] at hQ
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, id_eq] at hP hQ
    refine ⟨p0, p1, p2, p3, p4, p5, p6,
      h01, h12, h23, h34, h45, h56, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1,
      h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq, ?_, ?_⟩
    · rw [hP]; ring
    · rw [hQ]; ring

private lemma sigma_p2e_ge_e1 {p e q : ℕ} (hp : p.Prime) (he1 : 1 ≤ e) (hpq : p ≤ q) :
    (q ^ 2 + q + 1) * p ^ (2 * e) ≤ q ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have hge2 : 2 ≤ 2 * e := by omega
  have hsig : (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
    rw [sigma_one_apply_prime_pow hp]
    have hsub : 2 * e = (2 * e - 2) + 2 := by omega
    let f : ℕ → ℕ := fun i => p ^ i
    have hsplit : ∑ i ∈ Finset.range (2 * e + 1), f i =
        (∑ i ∈ Finset.range (2 * e - 2), f i) +
        (f (2 * e - 2) + f (2 * e - 1) + f (2 * e)) := by
      have h3 : 2 * e + 1 = (2 * e - 2) + 1 + 1 + 1 := by omega
      rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : 2 * e - 2 + 1 = 2 * e - 1 := by omega
      have h2 : 2 * e - 2 + 1 + 1 = 2 * e := by omega
      rw [h1, h2]; ring
    rw [show ∑ i ∈ Finset.range (2 * e + 1), p ^ i = ∑ i ∈ Finset.range (2 * e + 1), f i from rfl,
      hsplit]
    have hge_top : (p ^ 2 + p + 1) * p ^ (2 * e) ≤
        p ^ 2 * (f (2 * e - 2) + f (2 * e - 1) + f (2 * e)) := by
      dsimp [f]
      have hpow0 : p ^ 2 * p ^ (2 * e - 2) = p ^ (2 * e) := by rw [← pow_add]; congr 1; omega
      have hpow1 : p ^ 2 * p ^ (2 * e - 1) = p * p ^ (2 * e) := by
        rw [← pow_add, show 2 + (2 * e - 1) = 1 + 2 * e by omega, pow_add, pow_one]
      nlinarith [hpow0, hpow1]
    exact le_trans hge_top (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have hmono : (q ^ 2 + q + 1) * p ^ 2 ≤ (p ^ 2 + p + 1) * q ^ 2 := by
    have a1 : q * p ^ 2 ≤ p * q ^ 2 := by
      calc q * p ^ 2 = (q * p) * p := by ring
        _ ≤ (q * p) * q := Nat.mul_le_mul_left _ hpq
        _ = p * q ^ 2 := by ring
    have a0 : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hpq 2
    linarith only [a1, a0]
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hmul : (q ^ 2 + q + 1) * p ^ (2 * e) * p ^ 2 ≤
      q ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by
    calc (q ^ 2 + q + 1) * p ^ (2 * e) * p ^ 2
        = ((q ^ 2 + q + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ ((p ^ 2 + p + 1) * q ^ 2) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = q ^ 2 * ((p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ q ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ hsig
      _ = q ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul hp2_pos

private lemma sigma_p2e_ge_e2 {p e q : ℕ} (hp : p.Prime) (he2 : 2 ≤ e) (hpq : p ≤ q) :
    (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * p ^ (2 * e) ≤ q ^ 4 * sigma 1 (p ^ (2 * e)) := by
  have hsig : (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤
      p ^ 4 * sigma 1 (p ^ (2 * e)) := by
    rw [sigma_one_apply_prime_pow hp]
    let f : ℕ → ℕ := fun i => p ^ i
    have hsplit : ∑ i ∈ Finset.range (2 * e + 1), f i =
        (∑ i ∈ Finset.range (2 * e - 4), f i) +
        (f (2 * e - 4) + f (2 * e - 3) + f (2 * e - 2) + f (2 * e - 1) + f (2 * e)) := by
      have h5 : 2 * e + 1 = (2 * e - 4) + 1 + 1 + 1 + 1 + 1 := by omega
      rw [h5, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : 2 * e - 4 + 1 = 2 * e - 3 := by omega
      have h2 : 2 * e - 4 + 1 + 1 = 2 * e - 2 := by omega
      have h3 : 2 * e - 4 + 1 + 1 + 1 = 2 * e - 1 := by omega
      have h4 : 2 * e - 4 + 1 + 1 + 1 + 1 = 2 * e := by omega
      rw [h1, h2, h3, h4]; ring
    rw [show ∑ i ∈ Finset.range (2 * e + 1), p ^ i = ∑ i ∈ Finset.range (2 * e + 1), f i from rfl,
      hsplit]
    have hge_top : (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤
        p ^ 4 * (f (2 * e - 4) + f (2 * e - 3) + f (2 * e - 2) + f (2 * e - 1) + f (2 * e)) := by
      dsimp [f]
      have ha4 : p ^ 4 * p ^ (2 * e - 4) = p ^ (2 * e) := by rw [← pow_add]; congr 1; omega
      have ha3 : p ^ 4 * p ^ (2 * e - 3) = p * p ^ (2 * e) := by
        rw [← pow_add, show 4 + (2 * e - 3) = 1 + 2 * e by omega, pow_add, pow_one]
      have ha2 : p ^ 4 * p ^ (2 * e - 2) = p ^ 2 * p ^ (2 * e) := by
        rw [← pow_add, show 4 + (2 * e - 2) = 2 + 2 * e by omega, pow_add]
      have ha1 : p ^ 4 * p ^ (2 * e - 1) = p ^ 3 * p ^ (2 * e) := by
        rw [← pow_add, show 4 + (2 * e - 1) = 3 + 2 * e by omega, pow_add]
      nlinarith [ha4, ha3, ha2, ha1]
    exact le_trans hge_top (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have hmono : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * p ^ 4 ≤
      (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * q ^ 4 := by
    have a3 : q ^ 3 * p ^ 4 ≤ p ^ 3 * q ^ 4 := by
      calc q ^ 3 * p ^ 4 = (q * p) ^ 3 * p := by ring
        _ ≤ (q * p) ^ 3 * q := Nat.mul_le_mul_left _ hpq
        _ = p ^ 3 * q ^ 4 := by ring
    have a2 : q ^ 2 * p ^ 4 ≤ p ^ 2 * q ^ 4 := by
      have hpq2 : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hpq 2
      calc q ^ 2 * p ^ 4 = (q * p) ^ 2 * p ^ 2 := by ring
        _ ≤ (q * p) ^ 2 * q ^ 2 := Nat.mul_le_mul_left _ hpq2
        _ = p ^ 2 * q ^ 4 := by ring
    have a1 : q * p ^ 4 ≤ p * q ^ 4 := by
      have hpq3 : p ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hpq 3
      calc q * p ^ 4 = (q * p) * p ^ 3 := by ring
        _ ≤ (q * p) * q ^ 3 := Nat.mul_le_mul_left _ hpq3
        _ = p * q ^ 4 := by ring
    have a0 : p ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hpq 4
    linarith only [a3, a2, a1, a0]
  have hp4_pos : 0 < p ^ 4 := pow_pos hp.pos 4
  have hmul : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * p ^ (2 * e) * p ^ 4 ≤
      q ^ 4 * sigma 1 (p ^ (2 * e)) * p ^ 4 := by
    calc (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * p ^ (2 * e) * p ^ 4
        = ((q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * p ^ 4) * p ^ (2 * e) := by ring
      _ ≤ ((p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * q ^ 4) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = q ^ 4 * ((p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ q ^ 4 * (p ^ 4 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ hsig
      _ = q ^ 4 * sigma 1 (p ^ (2 * e)) * p ^ 4 := by ring
  exact Nat.le_of_mul_le_mul_right hmul hp4_pos

private lemma lo_step {N0 D0 B S num den B' S' : ℕ}
    (hprev : N0 * B ≤ D0 * S) (hstep : num * B' ≤ den * S') :
    (num * N0) * (B' * B) ≤ (den * D0) * (S' * S) := by
  calc (num * N0) * (B' * B) = (num * B') * (N0 * B) := by ring
    _ ≤ (den * S') * (D0 * S) := Nat.mul_le_mul hstep hprev
    _ = (den * D0) * (S' * S) := by ring

private lemma factor_b7 {b p0 p1 p2 p3 p4 p5 p6 : ℕ} (hb0 : b ≠ 0)
    (hpf : b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ))
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) :
    b ^ 2 = p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
      p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) *
      p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) *
      p6 ^ (2 * b.factorization p6) ∧
    sigma 1 (b ^ 2) = sigma 1 (p0 ^ (2 * b.factorization p0)) *
      sigma 1 (p1 ^ (2 * b.factorization p1)) * sigma 1 (p2 ^ (2 * b.factorization p2)) *
      sigma 1 (p3 ^ (2 * b.factorization p3)) * sigma 1 (p4 ^ (2 * b.factorization p4)) *
      sigma 1 (p5 ^ (2 * b.factorization p5)) * sigma 1 (p6 ^ (2 * b.factorization p6)) := by
  have hb_prod : b = ∏ p ∈ b.primeFactors, p ^ (b.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hb0).symm
  have h10 : p0 ∉ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
  have h11 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
  have h12' : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
  have h13 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
  have h14 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
  have h15 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
  rw [hpf, Finset.prod_insert h10, Finset.prod_insert h11, Finset.prod_insert h12',
    Finset.prod_insert h13, Finset.prod_insert h14, Finset.prod_insert h15,
    Finset.prod_singleton] at hb_prod
  have hbsq : b ^ 2 = p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
      p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) *
      p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) *
      p6 ^ (2 * b.factorization p6) := by
    conv_lhs => rw [hb_prod]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]; ring
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have hsig : sigma 1 (b ^ 2) = sigma 1 (p0 ^ (2 * b.factorization p0)) *
      sigma 1 (p1 ^ (2 * b.factorization p1)) * sigma 1 (p2 ^ (2 * b.factorization p2)) *
      sigma 1 (p3 ^ (2 * b.factorization p3)) * sigma 1 (p4 ^ (2 * b.factorization p4)) *
      sigma 1 (p5 ^ (2 * b.factorization p5)) * sigma 1 (p6 ^ (2 * b.factorization p6)) := by
    rw [hbsq]
    have hc0 : Nat.Coprime (p0 ^ (2 * b.factorization p0))
        (p1 ^ (2 * b.factorization p1) * p2 ^ (2 * b.factorization p2) *
         p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4) *
         p5 ^ (2 * b.factorization p5) * p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (Nat.Coprime.mul_right
          (hcop hp0 hp1 h01 _ _) (hcop hp0 hp2 (by omega) _ _))
          (hcop hp0 hp3 (by omega) _ _)) (hcop hp0 hp4 (by omega) _ _))
          (hcop hp0 hp5 (by omega) _ _)) (hcop hp0 hp6 (by omega) _ _)
    have hc1 : Nat.Coprime (p1 ^ (2 * b.factorization p1))
        (p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) *
         p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) *
         p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 (by omega) _ _))
        (hcop hp1 hp4 (by omega) _ _)) (hcop hp1 hp5 (by omega) _ _))
        (hcop hp1 hp6 (by omega) _ _)
    have hc2 : Nat.Coprime (p2 ^ (2 * b.factorization p2))
        (p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4) *
         p5 ^ (2 * b.factorization p5) * p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 (by omega) _ _))
        (hcop hp2 hp5 (by omega) _ _)) (hcop hp2 hp6 (by omega) _ _)
    have hc3 : Nat.Coprime (p3 ^ (2 * b.factorization p3))
        (p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) *
         p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 (by omega) _ _))
        (hcop hp3 hp6 (by omega) _ _)
    have hc4 : Nat.Coprime (p4 ^ (2 * b.factorization p4))
        (p5 ^ (2 * b.factorization p5) * p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 (by omega) _ _)
    have hc5 : Nat.Coprime (p5 ^ (2 * b.factorization p5)) (p6 ^ (2 * b.factorization p6)) :=
      hcop hp5 hp6 h56 _ _
    simp only [mul_assoc]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc0),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc1),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc2),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc3),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc4),
      isMultiplicative_sigma.map_mul_of_coprime hc5]
  exact ⟨hbsq, hsig⟩

private lemma elim_final_b7 {b N D : ℕ} (hD : 0 < D) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb1 : 1 ≤ 3 * b ^ 2) (hNB : N * b ^ 2 ≤ D * sigma 1 (b ^ 2)) (hge32 : 3 * D ≤ 2 * N) : False := by
  have hlt_sig : 2 * sigma 1 (b ^ 2) < 3 * b ^ 2 := by
    zify [hb1] at heq ⊢; linarith only [heq]
  have h1 : 2 * N * b ^ 2 ≤ D * (2 * sigma 1 (b ^ 2)) := by linarith only [hNB]
  have h2 : D * (2 * sigma 1 (b ^ 2)) < D * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt_sig hD
  have h3 : 3 * D * b ^ 2 ≤ 2 * N * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hge32
  linarith only [h1, h2, h3]

private lemma rev7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) :
    a0 * a1 * a2 * a3 * a4 * a5 * a6 =
      a6 * (a5 * (a4 * (a3 * (a2 * (a1 * (a0 * 1)))))) := by ring

private lemma elim_lower7_5sq {b p0 p1 p2 p3 p4 p5 p6 q0 q1 q2 q3 q4 q5 q6 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hpf : b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ))
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hpd5 : p5 ∣ b) (hpd6 : p6 ∣ b)
    (hsq0 : p0 ^ 2 ∣ b) (hsq1 : p1 ^ 2 ∣ b) (hsq2 : p2 ^ 2 ∣ b) (hsq3 : p3 ^ 2 ∣ b)
    (hsq4 : p4 ^ 2 ∣ b)
    (hle0 : p0 ≤ q0) (hle1 : p1 ≤ q1) (hle2 : p2 ≤ q2) (hle3 : p3 ≤ q3)
    (hle4 : p4 ≤ q4) (hle5 : p5 ≤ q5) (hle6 : p6 ≤ q6)
    (hge32 : 3 * (q0 ^ 4 * q1 ^ 4 * q2 ^ 4 * q3 ^ 4 * q4 ^ 4 * q5 ^ 2 * q6 ^ 2) ≤
      2 * ((q0 ^ 4 + q0 ^ 3 + q0 ^ 2 + q0 + 1) * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
        (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (q3 ^ 4 + q3 ^ 3 + q3 ^ 2 + q3 + 1) *
        (q4 ^ 4 + q4 ^ 3 + q4 ^ 2 + q4 + 1) * (q5 ^ 2 + q5 + 1) * (q6 ^ 2 + q6 + 1))) :
    False := by
  have hf2 : ∀ {p : ℕ}, p.Prime → p ^ 2 ∣ b → 2 ≤ b.factorization p := fun hp h =>
    (hp.pow_dvd_iff_le_factorization hb0).mp h
  have hf1 : ∀ {p : ℕ}, p.Prime → p ∣ b → 1 ≤ b.factorization p := fun hp h =>
    (hp.dvd_iff_one_le_factorization hb0).mp h
  obtain ⟨hb2, hsig⟩ := factor_b7 hb0 hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
  have hs0 := sigma_p2e_ge_e2 hp0 (hf2 hp0 hsq0) hle0
  have hs1 := sigma_p2e_ge_e2 hp1 (hf2 hp1 hsq1) hle1
  have hs2 := sigma_p2e_ge_e2 hp2 (hf2 hp2 hsq2) hle2
  have hs3 := sigma_p2e_ge_e2 hp3 (hf2 hp3 hsq3) hle3
  have hs4 := sigma_p2e_ge_e2 hp4 (hf2 hp4 hsq4) hle4
  have hs5 := sigma_p2e_ge_e1 hp5 (hf1 hp5 hpd5) hle5
  have hs6 := sigma_p2e_ge_e1 hp6 (hf1 hp6 hpd6) hle6
  have hL0 := lo_step (le_rfl : 1 * 1 ≤ 1 * 1) hs0
  have hL1 := lo_step hL0 hs1
  have hL2 := lo_step hL1 hs2
  have hL3 := lo_step hL2 hs3
  have hL4 := lo_step hL3 hs4
  have hL5 := lo_step hL4 hs5
  have hL6 := lo_step hL5 hs6
  set N := (q0 ^ 4 + q0 ^ 3 + q0 ^ 2 + q0 + 1) * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
    (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (q3 ^ 4 + q3 ^ 3 + q3 ^ 2 + q3 + 1) *
    (q4 ^ 4 + q4 ^ 3 + q4 ^ 2 + q4 + 1) * (q5 ^ 2 + q5 + 1) * (q6 ^ 2 + q6 + 1)
  set D := q0 ^ 4 * q1 ^ 4 * q2 ^ 4 * q3 ^ 4 * q4 ^ 4 * q5 ^ 2 * q6 ^ 2
  have hNB : N * b ^ 2 ≤ D * sigma 1 (b ^ 2) := by
    have hN : N = (q6 ^ 2 + q6 + 1) * ((q5 ^ 2 + q5 + 1) * ((q4 ^ 4 + q4 ^ 3 + q4 ^ 2 + q4 + 1) *
        ((q3 ^ 4 + q3 ^ 3 + q3 ^ 2 + q3 + 1) * ((q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
        ((q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * ((q0 ^ 4 + q0 ^ 3 + q0 ^ 2 + q0 + 1) * 1)))))) :=
      rev7 _ _ _ _ _ _ _
    have hD : D = q6 ^ 2 * (q5 ^ 2 * (q4 ^ 4 * (q3 ^ 4 * (q2 ^ 4 * (q1 ^ 4 * (q0 ^ 4 * 1)))))) :=
      rev7 _ _ _ _ _ _ _
    have hB : b ^ 2 = p6 ^ (2 * b.factorization p6) * (p5 ^ (2 * b.factorization p5) *
        (p4 ^ (2 * b.factorization p4) * (p3 ^ (2 * b.factorization p3) *
        (p2 ^ (2 * b.factorization p2) * (p1 ^ (2 * b.factorization p1) *
        (p0 ^ (2 * b.factorization p0) * 1)))))) := hb2.trans (rev7 _ _ _ _ _ _ _)
    have hS : sigma 1 (b ^ 2) = sigma 1 (p6 ^ (2 * b.factorization p6)) *
        (sigma 1 (p5 ^ (2 * b.factorization p5)) * (sigma 1 (p4 ^ (2 * b.factorization p4)) *
        (sigma 1 (p3 ^ (2 * b.factorization p3)) * (sigma 1 (p2 ^ (2 * b.factorization p2)) *
        (sigma 1 (p1 ^ (2 * b.factorization p1)) * (sigma 1 (p0 ^ (2 * b.factorization p0)) * 1)))))) :=
      hsig.trans (rev7 _ _ _ _ _ _ _)
    rw [hN, hD, hS, hB]; exact hL6
  have hD_pos : 0 < D := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (pow_pos (lt_of_lt_of_le hp0.pos hle0) 4) (pow_pos (lt_of_lt_of_le hp1.pos hle1) 4))
    (pow_pos (lt_of_lt_of_le hp2.pos hle2) 4)) (pow_pos (lt_of_lt_of_le hp3.pos hle3) 4))
    (pow_pos (lt_of_lt_of_le hp4.pos hle4) 4)) (pow_pos (lt_of_lt_of_le hp5.pos hle5) 2))
    (pow_pos (lt_of_lt_of_le hp6.pos hle6) 2)
  have hb1 : 1 ≤ 3 * b ^ 2 :=
    le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (pow_pos (Nat.pos_of_ne_zero hb0) 2))
  exact elim_final_b7 hD_pos heq hb1 hNB hge32

private lemma elim_lower7_6sq {b p0 p1 p2 p3 p4 p5 p6 q0 q1 q2 q3 q4 q5 q6 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hpf : b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ))
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hpd6 : p6 ∣ b)
    (hsq0 : p0 ^ 2 ∣ b) (hsq1 : p1 ^ 2 ∣ b) (hsq2 : p2 ^ 2 ∣ b) (hsq3 : p3 ^ 2 ∣ b)
    (hsq4 : p4 ^ 2 ∣ b) (hsq5 : p5 ^ 2 ∣ b)
    (hle0 : p0 ≤ q0) (hle1 : p1 ≤ q1) (hle2 : p2 ≤ q2) (hle3 : p3 ≤ q3)
    (hle4 : p4 ≤ q4) (hle5 : p5 ≤ q5) (hle6 : p6 ≤ q6)
    (hge32 : 3 * (q0 ^ 4 * q1 ^ 4 * q2 ^ 4 * q3 ^ 4 * q4 ^ 4 * q5 ^ 4 * q6 ^ 2) ≤
      2 * ((q0 ^ 4 + q0 ^ 3 + q0 ^ 2 + q0 + 1) * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
        (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (q3 ^ 4 + q3 ^ 3 + q3 ^ 2 + q3 + 1) *
        (q4 ^ 4 + q4 ^ 3 + q4 ^ 2 + q4 + 1) * (q5 ^ 4 + q5 ^ 3 + q5 ^ 2 + q5 + 1) *
        (q6 ^ 2 + q6 + 1))) :
    False := by
  have hf2 : ∀ {p : ℕ}, p.Prime → p ^ 2 ∣ b → 2 ≤ b.factorization p := fun hp h =>
    (hp.pow_dvd_iff_le_factorization hb0).mp h
  have hf1 : ∀ {p : ℕ}, p.Prime → p ∣ b → 1 ≤ b.factorization p := fun hp h =>
    (hp.dvd_iff_one_le_factorization hb0).mp h
  obtain ⟨hb2, hsig⟩ := factor_b7 hb0 hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
  have hL0 := lo_step (le_rfl : 1 * 1 ≤ 1 * 1) (sigma_p2e_ge_e2 hp0 (hf2 hp0 hsq0) hle0)
  have hL1 := lo_step hL0 (sigma_p2e_ge_e2 hp1 (hf2 hp1 hsq1) hle1)
  have hL2 := lo_step hL1 (sigma_p2e_ge_e2 hp2 (hf2 hp2 hsq2) hle2)
  have hL3 := lo_step hL2 (sigma_p2e_ge_e2 hp3 (hf2 hp3 hsq3) hle3)
  have hL4 := lo_step hL3 (sigma_p2e_ge_e2 hp4 (hf2 hp4 hsq4) hle4)
  have hL5 := lo_step hL4 (sigma_p2e_ge_e2 hp5 (hf2 hp5 hsq5) hle5)
  have hL6 := lo_step hL5 (sigma_p2e_ge_e1 hp6 (hf1 hp6 hpd6) hle6)
  set N := (q0 ^ 4 + q0 ^ 3 + q0 ^ 2 + q0 + 1) * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
    (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (q3 ^ 4 + q3 ^ 3 + q3 ^ 2 + q3 + 1) *
    (q4 ^ 4 + q4 ^ 3 + q4 ^ 2 + q4 + 1) * (q5 ^ 4 + q5 ^ 3 + q5 ^ 2 + q5 + 1) *
    (q6 ^ 2 + q6 + 1)
  set D := q0 ^ 4 * q1 ^ 4 * q2 ^ 4 * q3 ^ 4 * q4 ^ 4 * q5 ^ 4 * q6 ^ 2
  have hNB : N * b ^ 2 ≤ D * sigma 1 (b ^ 2) := by
    have hN : N = (q6 ^ 2 + q6 + 1) * ((q5 ^ 4 + q5 ^ 3 + q5 ^ 2 + q5 + 1) *
        ((q4 ^ 4 + q4 ^ 3 + q4 ^ 2 + q4 + 1) * ((q3 ^ 4 + q3 ^ 3 + q3 ^ 2 + q3 + 1) *
        ((q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * ((q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
        ((q0 ^ 4 + q0 ^ 3 + q0 ^ 2 + q0 + 1) * 1)))))) := rev7 _ _ _ _ _ _ _
    have hD : D = q6 ^ 2 * (q5 ^ 4 * (q4 ^ 4 * (q3 ^ 4 * (q2 ^ 4 * (q1 ^ 4 * (q0 ^ 4 * 1)))))) :=
      rev7 _ _ _ _ _ _ _
    have hB : b ^ 2 = p6 ^ (2 * b.factorization p6) * (p5 ^ (2 * b.factorization p5) *
        (p4 ^ (2 * b.factorization p4) * (p3 ^ (2 * b.factorization p3) *
        (p2 ^ (2 * b.factorization p2) * (p1 ^ (2 * b.factorization p1) *
        (p0 ^ (2 * b.factorization p0) * 1)))))) := hb2.trans (rev7 _ _ _ _ _ _ _)
    have hS : sigma 1 (b ^ 2) = sigma 1 (p6 ^ (2 * b.factorization p6)) *
        (sigma 1 (p5 ^ (2 * b.factorization p5)) * (sigma 1 (p4 ^ (2 * b.factorization p4)) *
        (sigma 1 (p3 ^ (2 * b.factorization p3)) * (sigma 1 (p2 ^ (2 * b.factorization p2)) *
        (sigma 1 (p1 ^ (2 * b.factorization p1)) * (sigma 1 (p0 ^ (2 * b.factorization p0)) * 1)))))) :=
      hsig.trans (rev7 _ _ _ _ _ _ _)
    rw [hN, hD, hS, hB]; exact hL6
  have hD_pos : 0 < D := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (pow_pos (lt_of_lt_of_le hp0.pos hle0) 4) (pow_pos (lt_of_lt_of_le hp1.pos hle1) 4))
    (pow_pos (lt_of_lt_of_le hp2.pos hle2) 4)) (pow_pos (lt_of_lt_of_le hp3.pos hle3) 4))
    (pow_pos (lt_of_lt_of_le hp4.pos hle4) 4)) (pow_pos (lt_of_lt_of_le hp5.pos hle5) 4))
    (pow_pos (lt_of_lt_of_le hp6.pos hle6) 2)
  have hb1 : 1 ≤ 3 * b ^ 2 :=
    le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (pow_pos (Nat.pos_of_ne_zero hb0) 2))
  exact elim_final_b7 hD_pos heq hb1 hNB hge32

private lemma elim_lower7_7sq {b p0 p1 p2 p3 p4 p5 p6 q0 q1 q2 q3 q4 q5 q6 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hpf : b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ))
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hsq0 : p0 ^ 2 ∣ b) (hsq1 : p1 ^ 2 ∣ b) (hsq2 : p2 ^ 2 ∣ b) (hsq3 : p3 ^ 2 ∣ b)
    (hsq4 : p4 ^ 2 ∣ b) (hsq5 : p5 ^ 2 ∣ b) (hsq6 : p6 ^ 2 ∣ b)
    (hle0 : p0 ≤ q0) (hle1 : p1 ≤ q1) (hle2 : p2 ≤ q2) (hle3 : p3 ≤ q3)
    (hle4 : p4 ≤ q4) (hle5 : p5 ≤ q5) (hle6 : p6 ≤ q6)
    (hge32 : 3 * (q0 ^ 4 * q1 ^ 4 * q2 ^ 4 * q3 ^ 4 * q4 ^ 4 * q5 ^ 4 * q6 ^ 4) ≤
      2 * ((q0 ^ 4 + q0 ^ 3 + q0 ^ 2 + q0 + 1) * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
        (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (q3 ^ 4 + q3 ^ 3 + q3 ^ 2 + q3 + 1) *
        (q4 ^ 4 + q4 ^ 3 + q4 ^ 2 + q4 + 1) * (q5 ^ 4 + q5 ^ 3 + q5 ^ 2 + q5 + 1) *
        (q6 ^ 4 + q6 ^ 3 + q6 ^ 2 + q6 + 1))) :
    False := by
  have hf2 : ∀ {p : ℕ}, p.Prime → p ^ 2 ∣ b → 2 ≤ b.factorization p := fun hp h =>
    (hp.pow_dvd_iff_le_factorization hb0).mp h
  obtain ⟨hb2, hsig⟩ := factor_b7 hb0 hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
  have hL0 := lo_step (le_rfl : 1 * 1 ≤ 1 * 1) (sigma_p2e_ge_e2 hp0 (hf2 hp0 hsq0) hle0)
  have hL1 := lo_step hL0 (sigma_p2e_ge_e2 hp1 (hf2 hp1 hsq1) hle1)
  have hL2 := lo_step hL1 (sigma_p2e_ge_e2 hp2 (hf2 hp2 hsq2) hle2)
  have hL3 := lo_step hL2 (sigma_p2e_ge_e2 hp3 (hf2 hp3 hsq3) hle3)
  have hL4 := lo_step hL3 (sigma_p2e_ge_e2 hp4 (hf2 hp4 hsq4) hle4)
  have hL5 := lo_step hL4 (sigma_p2e_ge_e2 hp5 (hf2 hp5 hsq5) hle5)
  have hL6 := lo_step hL5 (sigma_p2e_ge_e2 hp6 (hf2 hp6 hsq6) hle6)
  set N := (q0 ^ 4 + q0 ^ 3 + q0 ^ 2 + q0 + 1) * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
    (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (q3 ^ 4 + q3 ^ 3 + q3 ^ 2 + q3 + 1) *
    (q4 ^ 4 + q4 ^ 3 + q4 ^ 2 + q4 + 1) * (q5 ^ 4 + q5 ^ 3 + q5 ^ 2 + q5 + 1) *
    (q6 ^ 4 + q6 ^ 3 + q6 ^ 2 + q6 + 1)
  set D := q0 ^ 4 * q1 ^ 4 * q2 ^ 4 * q3 ^ 4 * q4 ^ 4 * q5 ^ 4 * q6 ^ 4
  have hNB : N * b ^ 2 ≤ D * sigma 1 (b ^ 2) := by
    have hN : N = (q6 ^ 4 + q6 ^ 3 + q6 ^ 2 + q6 + 1) * ((q5 ^ 4 + q5 ^ 3 + q5 ^ 2 + q5 + 1) *
        ((q4 ^ 4 + q4 ^ 3 + q4 ^ 2 + q4 + 1) * ((q3 ^ 4 + q3 ^ 3 + q3 ^ 2 + q3 + 1) *
        ((q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * ((q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
        ((q0 ^ 4 + q0 ^ 3 + q0 ^ 2 + q0 + 1) * 1)))))) := rev7 _ _ _ _ _ _ _
    have hD : D = q6 ^ 4 * (q5 ^ 4 * (q4 ^ 4 * (q3 ^ 4 * (q2 ^ 4 * (q1 ^ 4 * (q0 ^ 4 * 1)))))) :=
      rev7 _ _ _ _ _ _ _
    have hB : b ^ 2 = p6 ^ (2 * b.factorization p6) * (p5 ^ (2 * b.factorization p5) *
        (p4 ^ (2 * b.factorization p4) * (p3 ^ (2 * b.factorization p3) *
        (p2 ^ (2 * b.factorization p2) * (p1 ^ (2 * b.factorization p1) *
        (p0 ^ (2 * b.factorization p0) * 1)))))) := hb2.trans (rev7 _ _ _ _ _ _ _)
    have hS : sigma 1 (b ^ 2) = sigma 1 (p6 ^ (2 * b.factorization p6)) *
        (sigma 1 (p5 ^ (2 * b.factorization p5)) * (sigma 1 (p4 ^ (2 * b.factorization p4)) *
        (sigma 1 (p3 ^ (2 * b.factorization p3)) * (sigma 1 (p2 ^ (2 * b.factorization p2)) *
        (sigma 1 (p1 ^ (2 * b.factorization p1)) * (sigma 1 (p0 ^ (2 * b.factorization p0)) * 1)))))) :=
      hsig.trans (rev7 _ _ _ _ _ _ _)
    rw [hN, hD, hS, hB]; exact hL6
  have hD_pos : 0 < D := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (pow_pos (lt_of_lt_of_le hp0.pos hle0) 4) (pow_pos (lt_of_lt_of_le hp1.pos hle1) 4))
    (pow_pos (lt_of_lt_of_le hp2.pos hle2) 4)) (pow_pos (lt_of_lt_of_le hp3.pos hle3) 4))
    (pow_pos (lt_of_lt_of_le hp4.pos hle4) 4)) (pow_pos (lt_of_lt_of_le hp5.pos hle5) 4))
    (pow_pos (lt_of_lt_of_le hp6.pos hle6) 4)
  have hb1 : 1 ≤ 3 * b ^ 2 :=
    le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (pow_pos (Nat.pos_of_ne_zero hb0) 2))
  exact elim_final_b7 hD_pos heq hb1 hNB hge32

private lemma p0_eq_seven {b p0 p1 p2 p3 p4 p5 p6 : ℕ}
    (hodd : Odd b) (hb3 : ¬ 3 ∣ b) (hb5 : ¬ 5 ∣ b) (h49 : 49 ∣ b)
    (hpf : b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ))
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6) (hp0 : p0.Prime) (h0d : p0 ∣ b) :
    p0 = 7 := by
  have h7d : 7 ∣ b := dvd_trans (by decide : 7 ∣ 49) h49
  have h7mem : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7d, fun h => by
    rw [h] at hodd; simp at hodd⟩
  rw [hpf] at h7mem
  have hp0_le7 : p0 ≤ 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h7mem
    rcases h7mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact le_rfl | linarith only [h01, h12, h23, h34, h45, h56]
  have h0o : p0 % 2 = 1 := hodd_of_odd hodd hp0 h0d
  have hp0_ne3 : p0 ≠ 3 := by rintro rfl; exact hb3 h0d
  have hp0_ne5 : p0 ≠ 5 := by rintro rfl; exact hb5 h0d
  have hp0_ge2 : 2 ≤ p0 := hp0.two_le
  omega

private lemma elim_not11_not13 {b : ℕ} (hb0 : b ≠ 0) (hodd : Odd b) (hb3 : ¬ 3 ∣ b)
    (hb5 : ¬ 5 ∣ b) (h49 : 49 ∣ b) (hc7 : b.primeFactors.card = 7)
    (hn11 : ¬ 11 ∣ b) (hn13 : ¬ 13 ∣ b) (h17 : 17 ∣ b) (h19 : 19 ∣ b)
    (h289 : 289 ∣ b) (h361 : 361 ∣ b)
    (h529 : 23 ∣ b → 529 ∣ b) (h841 : 29 ∣ b → 841 ∣ b) (h961 : 31 ∣ b → 961 ∣ b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) : False := by
  have hb1 : 1 < b := lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) h49)
  have hup := upper_prod_ratio hb1 heq
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, h01, h12, h23, h34, h45, h56,
    hp0, hp1, hp2, hp3, hp4, hp5, hp6, h0d, h1d, h2d, h3d, h4d, h5d, h6d, hpf, hP, hQ⟩ :=
    omega7_decompose hb0 hc7
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p := by
    rw [hP]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hp0.pos hp1.pos) hp2.pos)
      hp3.pos) hp4.pos) hp5.pos) hp6.pos
  have hp0_eq : p0 = 7 := p0_eq_seven hodd hb3 hb5 h49 hpf h01 h12 h23 h34 h45 h56 hp0 h0d
  have h1o := hodd_of_odd hodd hp1 h1d; have h2o := hodd_of_odd hodd hp2 h2d
  have h3o := hodd_of_odd hodd hp3 h3d; have h4o := hodd_of_odd hodd hp4 h4d
  have h5o := hodd_of_odd hodd hp5 h5d; have h6o := hodd_of_odd hodd hp6 h6d
  have hmem_of : ∀ {q : ℕ}, q ∣ b → q.Prime → q ∈ ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    fun hd hq => hpf ▸ Nat.mem_primeFactors.mpr ⟨hq, hd, hb0⟩
  have h17m := hmem_of h17 (by decide)
  have h19m := hmem_of h19 (by decide)
  have hp1_ne11 : p1 ≠ 11 := by rintro rfl; exact hn11 h1d
  have hp1_ne13 : p1 ≠ 13 := by rintro rfl; exact hn13 h1d
  have hp1_ne15 : p1 ≠ 15 := by rintro rfl; norm_num at hp1
  have h1_17 : 17 ≤ p1 := by
    have h9 : 9 ≤ p1 := odd_ge_of_gt (hp0_eq ▸ h01) (by decide) h1o
    by_contra hlt
    rcases odd_cases4 h9 hlt h1o (by decide) with rfl | h' | h' | h'
    · norm_num at hp1
    · exact hp1_ne11 h'
    · exact hp1_ne13 h'
    · exact hp1_ne15 h'
  have hp1_eq : p1 = 17 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h17m
    rcases h17m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | linarith only [hp0_eq, h1_17, h01, h12, h23, h34, h45, h56]
  have h2_19 : 19 ≤ p2 := odd_ge_of_gt (hp1_eq ▸ h12) (by decide) h2o
  have hp2_eq : p2 = 19 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h19m
    rcases h19m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | linarith only [h2_19, hp0_eq, hp1_eq, h01, h12, h23, h34, h45, h56]
  have h3_23 : 23 ≤ p3 := by
    have h21 : 21 ≤ p3 := odd_ge_of_gt (hp2_eq ▸ h23) (by decide) h3o
    by_contra hlt; exact odd_gap1 h21 hlt hp3 (by norm_num) h3o (by decide)
  by_cases hp3_eq : p3 = 23
  · have h4_29 : 29 ≤ p4 := by
      have h25 : 25 ≤ p4 := odd_ge_of_gt (hp3_eq ▸ h34) (by decide) h4o
      by_contra hlt; exact odd_gap2 h25 hlt hp4 (by norm_num) (by norm_num) h4o (by decide)
    by_cases hp4_eq : p4 = 29
    · have h5_31 : 31 ≤ p5 := odd_ge_of_gt (hp4_eq ▸ h45) (by decide) h5o
      by_cases hp5_eq : p5 = 31
      · have h6_37 : 37 ≤ p6 := by
          have h33 : 33 ≤ p6 := odd_ge_of_gt (hp5_eq ▸ h56) (by decide) h6o
          by_contra hlt; exact odd_gap2 h33 hlt hp6 (by norm_num) (by norm_num) h6o (by decide)
        by_cases h6_41 : p6 ≤ 41
        · exact elim_lower7_6sq hb0 heq hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
            h6d (by rw [hp0_eq]; exact h49) (by rw [hp1_eq]; exact h289)
            (by rw [hp2_eq]; exact h361) (by rw [hp3_eq]; exact h529 (hp3_eq ▸ h3d))
            (by rw [hp4_eq]; exact h841 (hp4_eq ▸ h4d)) (by rw [hp5_eq]; exact h961 (hp5_eq ▸ h5d))
            hp0_eq.le hp1_eq.le hp2_eq.le hp3_eq.le hp4_eq.le hp5_eq.le h6_41 (by norm_num)
        · have h6_43 : 43 ≤ p6 := odd_ge_of_gt (by linarith only [h6_41]) (by decide) h6o
          exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le hp4.one_lt.le
            hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge hp4_eq.ge
            hp5_eq.ge h6_43 hP hQ hP_pos hup (by norm_num)
      · have h5_37 : 37 ≤ p5 := by
          have h33 : 33 ≤ p5 := odd_ge_of_gt (lt_of_le_of_ne h5_31 (Ne.symm hp5_eq)) (by decide) h5o
          by_contra hlt; exact odd_gap2 h33 hlt hp5 (by norm_num) (by norm_num) h5o (by decide)
        have h6_41 : 41 ≤ p6 := by
          have h39 : 39 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_37 h56) (by decide) h6o
          by_contra hlt; exact odd_gap1 h39 hlt hp6 (by norm_num) h6o (by decide)
        exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le hp4.one_lt.le
          hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge hp4_eq.ge
          h5_37 h6_41 hP hQ hP_pos hup (by norm_num)
    · have h4_31 : 31 ≤ p4 := odd_ge_of_gt (lt_of_le_of_ne h4_29 (Ne.symm hp4_eq)) (by decide) h4o
      have h5_37 : 37 ≤ p5 := by
        have h33 : 33 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_31 h45) (by decide) h5o
        by_contra hlt; exact odd_gap2 h33 hlt hp5 (by norm_num) (by norm_num) h5o (by decide)
      have h6_41 : 41 ≤ p6 := by
        have h39 : 39 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_37 h56) (by decide) h6o
        by_contra hlt; exact odd_gap1 h39 hlt hp6 (by norm_num) h6o (by decide)
      exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le hp4.one_lt.le
        hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge h4_31 h5_37 h6_41
        hP hQ hP_pos hup (by norm_num)
  · have h3_29 : 29 ≤ p3 := by
      have h25 : 25 ≤ p3 := odd_ge_of_gt (lt_of_le_of_ne h3_23 (Ne.symm hp3_eq)) (by decide) h3o
      by_contra hlt; exact odd_gap2 h25 hlt hp3 (by norm_num) (by norm_num) h3o (by decide)
    have h4_31 : 31 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_29 h34) (by decide) h4o
    have h5_37 : 37 ≤ p5 := by
      have h33 : 33 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_31 h45) (by decide) h5o
      by_contra hlt; exact odd_gap2 h33 hlt hp5 (by norm_num) (by norm_num) h5o (by decide)
    have h6_41 : 41 ≤ p6 := by
      have h39 : 39 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_37 h56) (by decide) h6o
      by_contra hlt; exact odd_gap1 h39 hlt hp6 (by norm_num) h6o (by decide)
    exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le hp4.one_lt.le
      hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge h3_29 h4_31 h5_37 h6_41
      hP hQ hP_pos hup (by norm_num)

private lemma not11_13_small_primes {b : ℕ} (hb0 : b ≠ 0) (hodd : Odd b) (hb3 : ¬ 3 ∣ b)
    (hb5 : ¬ 5 ∣ b) (h49 : 49 ∣ b) (hc7 : b.primeFactors.card = 7)
    (hn11 : ¬ 11 ∣ b) (h13 : 13 ∣ b)
    (h169 : 169 ∣ b)
    (h361 : 19 ∣ b → 361 ∣ b) (h841 : 29 ∣ b → 841 ∣ b) (h961 : 31 ∣ b → 961 ∣ b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    17 ∣ b ∨ (19 ∣ b ∧ 23 ∣ b) := by
  by_contra hnot
  have hn17 : ¬ 17 ∣ b := fun h => hnot (Or.inl h)
  have hb1 : 1 < b := lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) h49)
  have hup := upper_prod_ratio hb1 heq
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, h01, h12, h23, h34, h45, h56,
    hp0, hp1, hp2, hp3, hp4, hp5, hp6, h0d, h1d, h2d, h3d, h4d, h5d, h6d, hpf, hP, hQ⟩ :=
    omega7_decompose hb0 hc7
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p := by
    rw [hP]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hp0.pos hp1.pos) hp2.pos)
      hp3.pos) hp4.pos) hp5.pos) hp6.pos
  have hp0_eq : p0 = 7 := p0_eq_seven hodd hb3 hb5 h49 hpf h01 h12 h23 h34 h45 h56 hp0 h0d
  have h1o := hodd_of_odd hodd hp1 h1d; have h2o := hodd_of_odd hodd hp2 h2d
  have h3o := hodd_of_odd hodd hp3 h3d; have h4o := hodd_of_odd hodd hp4 h4d
  have h5o := hodd_of_odd hodd hp5 h5d; have h6o := hodd_of_odd hodd hp6 h6d
  have h13m : 13 ∈ ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    hpf ▸ Nat.mem_primeFactors.mpr ⟨by decide, h13, hb0⟩
  have hp1_ne11 : p1 ≠ 11 := by rintro rfl; exact hn11 h1d
  have h1_13 : 13 ≤ p1 := by
    have h9 : 9 ≤ p1 := odd_ge_of_gt (hp0_eq ▸ h01) (by decide) h1o
    by_contra hlt
    rcases odd_cases2 h9 hlt h1o (by decide) with rfl | h11'
    · norm_num at hp1
    · exact hp1_ne11 h11'
  have hp1_eq : p1 = 13 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h13m
    rcases h13m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | linarith only [hp0_eq, h1_13, h01, h12, h23, h34, h45, h56]
  have h2_19 : 19 ≤ p2 := by
    have h15 : 15 ≤ p2 := odd_ge_of_gt (hp1_eq ▸ h12) (by decide) h2o
    have hp2_ne15 : p2 ≠ 15 := by rintro rfl; norm_num at hp2
    have hp2_ne17 : p2 ≠ 17 := by rintro rfl; exact hn17 h2d
    by_contra hlt
    rcases odd_cases2 h15 hlt h2o (by decide) with h15' | h17'
    · exact hp2_ne15 h15'
    · exact hp2_ne17 h17'
  by_cases hp2_eq : p2 = 19
  · have h19 : 19 ∣ b := hp2_eq ▸ h2d
    have hn23 : ¬ 23 ∣ b := fun h23 => hnot (Or.inr ⟨h19, h23⟩)
    have hp3_ne21 : p3 ≠ 21 := by rintro rfl; norm_num at hp3
    have hp3_ne23 : p3 ≠ 23 := by rintro rfl; exact hn23 h3d
    have hp3_ne25 : p3 ≠ 25 := by rintro rfl; norm_num at hp3
    have hp3_ne27 : p3 ≠ 27 := by rintro rfl; norm_num at hp3
    have h3_29 : 29 ≤ p3 := by
      have h21 : 21 ≤ p3 := odd_ge_of_gt (hp2_eq ▸ h23) (by decide) h3o
      by_contra hlt
      rcases odd_cases4 h21 hlt h3o (by decide) with h21' | h23' | h25' | h27'
      · exact hp3_ne21 h21'
      · exact hp3_ne23 h23'
      · exact hp3_ne25 h25'
      · exact hp3_ne27 h27'
    by_cases hp3_eq : p3 = 29
    · have h4_31 : 31 ≤ p4 := odd_ge_of_gt (hp3_eq ▸ h34) (by decide) h4o
      by_cases hp4_eq : p4 = 31
      · have h5_37 : 37 ≤ p5 := by
          have h33 : 33 ≤ p5 := odd_ge_of_gt (hp4_eq ▸ h45) (by decide) h5o
          by_contra hlt; exact odd_gap2 h33 hlt hp5 (by norm_num) (by norm_num) h5o (by decide)
        by_cases hp5_eq : p5 = 37
        · have h6_41 : 41 ≤ p6 := by
            have h39 : 39 ≤ p6 := odd_ge_of_gt (hp5_eq ▸ h56) (by decide) h6o
            by_contra hlt; exact odd_gap1 h39 hlt hp6 (by norm_num) h6o (by decide)
          by_cases h6_43 : p6 ≤ 43
          · exact elim_lower7_5sq hb0 heq hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
              h5d h6d (by rw [hp0_eq]; exact h49) (by rw [hp1_eq]; exact h169)
              (by rw [hp2_eq]; exact h361 h19) (by rw [hp3_eq]; exact h841 (hp3_eq ▸ h3d))
              (by rw [hp4_eq]; exact h961 (hp4_eq ▸ h4d))
              hp0_eq.le hp1_eq.le hp2_eq.le hp3_eq.le hp4_eq.le hp5_eq.le h6_43 (by norm_num)
          · have h6_47 : 47 ≤ p6 := by
              have h45 : 45 ≤ p6 := odd_ge_of_gt (by linarith only [h6_43]) (by decide) h6o
              by_contra hlt; exact odd_gap1 h45 hlt hp6 (by norm_num) h6o (by decide)
            exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le
              hp4.one_lt.le hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge
              hp4_eq.ge hp5_eq.ge h6_47 hP hQ hP_pos hup (by norm_num)
        · have h5_41 : 41 ≤ p5 := by
            have h39 : 39 ≤ p5 := odd_ge_of_gt (lt_of_le_of_ne h5_37 (Ne.symm hp5_eq)) (by decide) h5o
            by_contra hlt; exact odd_gap1 h39 hlt hp5 (by norm_num) h5o (by decide)
          have h6_43 : 43 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_41 h56) (by decide) h6o
          exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le
            hp4.one_lt.le hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge
            hp4_eq.ge h5_41 h6_43 hP hQ hP_pos hup (by norm_num)
      · have h4_37 : 37 ≤ p4 := by
          have h33 : 33 ≤ p4 := odd_ge_of_gt (lt_of_le_of_ne h4_31 (Ne.symm hp4_eq)) (by decide) h4o
          by_contra hlt; exact odd_gap2 h33 hlt hp4 (by norm_num) (by norm_num) h4o (by decide)
        have h5_41 : 41 ≤ p5 := by
          have h39 : 39 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_37 h45) (by decide) h5o
          by_contra hlt; exact odd_gap1 h39 hlt hp5 (by norm_num) h5o (by decide)
        have h6_43 : 43 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_41 h56) (by decide) h6o
        exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le
          hp4.one_lt.le hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge
          h4_37 h5_41 h6_43 hP hQ hP_pos hup (by norm_num)
    · have h3_31 : 31 ≤ p3 := odd_ge_of_gt (lt_of_le_of_ne h3_29 (Ne.symm hp3_eq)) (by decide) h3o
      have h4_37 : 37 ≤ p4 := by
        have h33 : 33 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_31 h34) (by decide) h4o
        by_contra hlt; exact odd_gap2 h33 hlt hp4 (by norm_num) (by norm_num) h4o (by decide)
      have h5_41 : 41 ≤ p5 := by
        have h39 : 39 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_37 h45) (by decide) h5o
        by_contra hlt; exact odd_gap1 h39 hlt hp5 (by norm_num) h5o (by decide)
      have h6_43 : 43 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_41 h56) (by decide) h6o
      exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le
        hp4.one_lt.le hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge h3_31 h4_37
        h5_41 h6_43 hP hQ hP_pos hup (by norm_num)
  · have h2_23 : 23 ≤ p2 := by
      have h21 : 21 ≤ p2 := odd_ge_of_gt (lt_of_le_of_ne h2_19 (Ne.symm hp2_eq)) (by decide) h2o
      by_contra hlt; exact odd_gap1 h21 hlt hp2 (by norm_num) h2o (by decide)
    have h3_29 : 29 ≤ p3 := by
      have h25 : 25 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_23 h23) (by decide) h3o
      by_contra hlt; exact odd_gap2 h25 hlt hp3 (by norm_num) (by norm_num) h3o (by decide)
    have h4_31 : 31 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_29 h34) (by decide) h4o
    have h5_37 : 37 ≤ p5 := by
      have h33 : 33 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_31 h45) (by decide) h5o
      by_contra hlt; exact odd_gap2 h33 hlt hp5 (by norm_num) (by norm_num) h5o (by decide)
    have h6_41 : 41 ≤ p6 := by
      have h39 : 39 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_37 h56) (by decide) h6o
      by_contra hlt; exact odd_gap1 h39 hlt hp6 (by norm_num) h6o (by decide)
    exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le
      hp4.one_lt.le hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge h2_23 h3_29 h4_31 h5_37
      h6_41 hP hQ hP_pos hup (by norm_num)

private lemma eleven_not13_23_tail {b p0 p1 p2 p3 p4 p5 p6 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ b → p % 2 = 1)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (_h0d : p0 ∣ b) (_h1d : p1 ∣ b) (_h2d : p2 ∣ b) (_h3d : p3 ∣ b)
    (_h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ))
    (hP : (∏ p ∈ b.primeFactors, p) = p0 * p1 * p2 * p3 * p4 * p5 * p6)
    (hQ : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (hp0_eq : p0 = 7) (hp1_eq : p1 = 11) (hp2_eq : p2 = 23) (hp3_eq : p3 = 29) (hp4_eq : p4 = 31)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h529 : 529 ∣ b) (h841 : 841 ∣ b) (h961 : 961 ∣ b)
    (h1681 : 41 ∣ b → 1681 ∣ b) (h2809 : 53 ∣ b → 2809 ∣ b) : False := by
  have h5o := hodd_p hp5 h5d; have h6o := hodd_p hp6 h6d
  have h5_37 : 37 ≤ p5 := by
    have h33 : 33 ≤ p5 := odd_ge_of_gt (hp4_eq ▸ h45) (by decide) h5o
    by_contra hlt; exact odd_gap2 h33 hlt hp5 (by norm_num) (by norm_num) h5o (by decide)
  by_cases hp5_eq : p5 = 37
  · have h6_41 : 41 ≤ p6 := by
      have h39 : 39 ≤ p6 := odd_ge_of_gt (hp5_eq ▸ h56) (by decide) h6o
      by_contra hlt; exact odd_gap1 h39 hlt hp6 (by norm_num) h6o (by decide)
    by_cases h6_61 : p6 ≤ 61
    · exact elim_lower7_5sq hb0 heq hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
        h5d h6d (by rw [hp0_eq]; exact h49) (by rw [hp1_eq]; exact h121)
        (by rw [hp2_eq]; exact h529) (by rw [hp3_eq]; exact h841) (by rw [hp4_eq]; exact h961)
        hp0_eq.le hp1_eq.le hp2_eq.le hp3_eq.le hp4_eq.le hp5_eq.le h6_61 (by norm_num)
    · have h6_67 : 67 ≤ p6 := by
        have h63 : 63 ≤ p6 := odd_ge_of_gt (by linarith only [h6_61]) (by decide) h6o
        by_contra hlt; exact odd_gap2 h63 hlt hp6 (by norm_num) (by norm_num) h6o (by decide)
      exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le hp4.one_lt.le
        hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge hp4_eq.ge
        hp5_eq.ge h6_67 hP hQ hP_pos hup (by norm_num)
  · have h5_41 : 41 ≤ p5 := by
      have h39 : 39 ≤ p5 := odd_ge_of_gt (lt_of_le_of_ne h5_37 (Ne.symm hp5_eq)) (by decide) h5o
      by_contra hlt; exact odd_gap1 h39 hlt hp5 (by norm_num) h5o (by decide)
    by_cases hp5_eq : p5 = 41
    · have h6_43 : 43 ≤ p6 := odd_ge_of_gt (hp5_eq ▸ h56) (by decide) h6o
      by_cases h6_47 : p6 ≤ 47
      · exact elim_lower7_5sq hb0 heq hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
          h5d h6d (by rw [hp0_eq]; exact h49) (by rw [hp1_eq]; exact h121)
          (by rw [hp2_eq]; exact h529) (by rw [hp3_eq]; exact h841) (by rw [hp4_eq]; exact h961)
          hp0_eq.le hp1_eq.le hp2_eq.le hp3_eq.le hp4_eq.le hp5_eq.le h6_47 (by norm_num)
      · have h6_53 : 53 ≤ p6 := by
          have h49p : 49 ≤ p6 := odd_ge_of_gt (by linarith only [h6_47]) (by decide) h6o
          by_contra hlt; exact odd_gap2 h49p hlt hp6 (by norm_num) (by norm_num) h6o (by decide)
        by_cases hp6_eq : p6 = 53
        · have h1369_41 : p5 ^ 2 ∣ b := by rw [hp5_eq]; exact h1681 (hp5_eq ▸ h5d)
          have h2809_53 : p6 ^ 2 ∣ b := by rw [hp6_eq]; exact h2809 (hp6_eq ▸ h6d)
          exact elim_lower7_7sq hb0 heq hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
            (by rw [hp0_eq]; exact h49) (by rw [hp1_eq]; exact h121)
            (by rw [hp2_eq]; exact h529) (by rw [hp3_eq]; exact h841)
            (by rw [hp4_eq]; exact h961) h1369_41 h2809_53
            hp0_eq.le hp1_eq.le hp2_eq.le hp3_eq.le hp4_eq.le hp5_eq.le hp6_eq.le
            (by norm_num)
        · have h6_59 : 59 ≤ p6 := by
            have h55 : 55 ≤ p6 := odd_ge_of_gt (lt_of_le_of_ne h6_53 (Ne.symm hp6_eq)) (by decide) h6o
            by_contra hlt; exact odd_gap2 h55 hlt hp6 (by norm_num) (by norm_num) h6o (by decide)
          exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le hp4.one_lt.le
            hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge hp4_eq.ge
            hp5_eq.ge h6_59 hP hQ hP_pos hup (by norm_num)
    · have h5_43 : 43 ≤ p5 := odd_ge_of_gt (lt_of_le_of_ne h5_41 (Ne.symm hp5_eq)) (by decide) h5o
      by_cases hp5_eq : p5 = 43
      · have h6_47 : 47 ≤ p6 := by
          have h45p : 45 ≤ p6 := odd_ge_of_gt (hp5_eq ▸ h56) (by decide) h6o
          by_contra hlt; exact odd_gap1 h45p hlt hp6 (by norm_num) h6o (by decide)
        by_cases hp6_eq : p6 = 47
        · exact elim_lower7_5sq hb0 heq hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
            h5d h6d (by rw [hp0_eq]; exact h49) (by rw [hp1_eq]; exact h121)
            (by rw [hp2_eq]; exact h529) (by rw [hp3_eq]; exact h841) (by rw [hp4_eq]; exact h961)
            hp0_eq.le hp1_eq.le hp2_eq.le hp3_eq.le hp4_eq.le hp5_eq.le hp6_eq.le
            (by norm_num)
        · have h6_53 : 53 ≤ p6 := by
            have h49p : 49 ≤ p6 := odd_ge_of_gt (lt_of_le_of_ne h6_47 (Ne.symm hp6_eq)) (by decide) h6o
            by_contra hlt; exact odd_gap2 h49p hlt hp6 (by norm_num) (by norm_num) h6o (by decide)
          exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le hp4.one_lt.le
            hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge hp4_eq.ge
            hp5_eq.ge h6_53 hP hQ hP_pos hup (by norm_num)
      · have h5_47 : 47 ≤ p5 := by
          have h45p : 45 ≤ p5 := odd_ge_of_gt (lt_of_le_of_ne h5_43 (Ne.symm hp5_eq)) (by decide) h5o
          by_contra hlt; exact odd_gap1 h45p hlt hp5 (by norm_num) h5o (by decide)
        have h6_53 : 53 ≤ p6 := by
          have h49p : 49 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_47 h56) (by decide) h6o
          by_contra hlt; exact odd_gap2 h49p hlt hp6 (by norm_num) (by norm_num) h6o (by decide)
        exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le hp4.one_lt.le
          hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge hp4_eq.ge
          h5_47 h6_53 hP hQ hP_pos hup (by norm_num)

private lemma eleven_not13_small_primes {b : ℕ} (hb0 : b ≠ 0) (hodd : Odd b) (hb3 : ¬ 3 ∣ b)
    (hb5 : ¬ 5 ∣ b) (h49 : 49 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h11 : 11 ∣ b) (hn13 : ¬ 13 ∣ b)
    (h121 : 121 ∣ b)
    (h529 : 23 ∣ b → 529 ∣ b) (h841 : 29 ∣ b → 841 ∣ b) (h961 : 31 ∣ b → 961 ∣ b)
    (h1681 : 41 ∣ b → 1681 ∣ b) (h2809 : 53 ∣ b → 2809 ∣ b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    17 ∣ b ∨ 19 ∣ b := by
  by_contra hnot
  have hn17 : ¬ 17 ∣ b := fun h => hnot (Or.inl h)
  have hn19 : ¬ 19 ∣ b := fun h => hnot (Or.inr h)
  have hb1 : 1 < b := lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) h49)
  have hup := upper_prod_ratio hb1 heq
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, h01, h12, h23, h34, h45, h56,
    hp0, hp1, hp2, hp3, hp4, hp5, hp6, h0d, h1d, h2d, h3d, h4d, h5d, h6d, hpf, hP, hQ⟩ :=
    omega7_decompose hb0 hc7
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p := by
    rw [hP]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hp0.pos hp1.pos) hp2.pos)
      hp3.pos) hp4.pos) hp5.pos) hp6.pos
  have hp0_eq : p0 = 7 := p0_eq_seven hodd hb3 hb5 h49 hpf h01 h12 h23 h34 h45 h56 hp0 h0d
  have h1o := hodd_of_odd hodd hp1 h1d; have h2o := hodd_of_odd hodd hp2 h2d
  have h3o := hodd_of_odd hodd hp3 h3d; have h4o := hodd_of_odd hodd hp4 h4d
  have h5o := hodd_of_odd hodd hp5 h5d; have h6o := hodd_of_odd hodd hp6 h6d
  have h11m : 11 ∈ ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    hpf ▸ Nat.mem_primeFactors.mpr ⟨by decide, h11, hb0⟩
  have h1_11 : 11 ≤ p1 := by
    have h9 : 9 ≤ p1 := odd_ge_of_gt (hp0_eq ▸ h01) (by decide) h1o
    by_contra hlt; exact odd_gap1 h9 hlt hp1 (by norm_num) h1o (by decide)
  have hp1_eq : p1 = 11 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h11m
    rcases h11m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | linarith only [hp0_eq, h1_11, h01, h12, h23, h34, h45, h56]
  have h2_23 : 23 ≤ p2 := by
    have h13 : 13 ≤ p2 := odd_ge_of_gt (hp1_eq ▸ h12) (by decide) h2o
    have hp2_ne13 : p2 ≠ 13 := by rintro rfl; exact hn13 h2d
    have hp2_ne15 : p2 ≠ 15 := by rintro rfl; norm_num at hp2
    have hp2_ne17 : p2 ≠ 17 := by rintro rfl; exact hn17 h2d
    have hp2_ne19 : p2 ≠ 19 := by rintro rfl; exact hn19 h2d
    have hp2_ne21 : p2 ≠ 21 := by rintro rfl; norm_num at hp2
    by_contra hlt
    rcases odd_cases5 h13 hlt h2o (by decide) with h13' | h15' | h17' | h19' | h21'
    · exact hp2_ne13 h13'
    · exact hp2_ne15 h15'
    · exact hp2_ne17 h17'
    · exact hp2_ne19 h19'
    · exact hp2_ne21 h21'
  by_cases hp2_eq : p2 = 23
  · have h3_29 : 29 ≤ p3 := by
      have h25 : 25 ≤ p3 := odd_ge_of_gt (hp2_eq ▸ h23) (by decide) h3o
      by_contra hlt; exact odd_gap2 h25 hlt hp3 (by norm_num) (by norm_num) h3o (by decide)
    by_cases hp3_eq : p3 = 29
    · have h4_31 : 31 ≤ p4 := odd_ge_of_gt (hp3_eq ▸ h34) (by decide) h4o
      by_cases hp4_eq : p4 = 31
      · exact eleven_not13_23_tail hb0 heq (fun hp hd => hodd_of_odd hodd hp hd)
          h01 h12 h23 h34 h45 h56
          hp0 hp1 hp2 hp3 hp4 hp5 hp6 h0d h1d h2d h3d h4d h5d h6d hpf hP hQ hP_pos hup
          hp0_eq hp1_eq hp2_eq hp3_eq hp4_eq h49 h121 (h529 (hp2_eq ▸ h2d))
          (h841 (hp3_eq ▸ h3d)) (h961 (hp4_eq ▸ h4d)) h1681 h2809
      · have h4_37 : 37 ≤ p4 := by
          have h33 : 33 ≤ p4 := odd_ge_of_gt (lt_of_le_of_ne h4_31 (Ne.symm hp4_eq)) (by decide) h4o
          by_contra hlt; exact odd_gap2 h33 hlt hp4 (by norm_num) (by norm_num) h4o (by decide)
        have h5_41 : 41 ≤ p5 := by
          have h39 : 39 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_37 h45) (by decide) h5o
          by_contra hlt; exact odd_gap1 h39 hlt hp5 (by norm_num) h5o (by decide)
        have h6_43 : 43 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_41 h56) (by decide) h6o
        exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le
          hp4.one_lt.le hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge hp3_eq.ge
          h4_37 h5_41 h6_43 hP hQ hP_pos hup (by norm_num)
    · have h3_31 : 31 ≤ p3 := odd_ge_of_gt (lt_of_le_of_ne h3_29 (Ne.symm hp3_eq)) (by decide) h3o
      have h4_37 : 37 ≤ p4 := by
        have h33 : 33 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_31 h34) (by decide) h4o
        by_contra hlt; exact odd_gap2 h33 hlt hp4 (by norm_num) (by norm_num) h4o (by decide)
      have h5_41 : 41 ≤ p5 := by
        have h39 : 39 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_37 h45) (by decide) h5o
        by_contra hlt; exact odd_gap1 h39 hlt hp5 (by norm_num) h5o (by decide)
      have h6_43 : 43 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_41 h56) (by decide) h6o
      exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le
        hp4.one_lt.le hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge h3_31 h4_37
        h5_41 h6_43 hP hQ hP_pos hup (by norm_num)
  · have h2_29 : 29 ≤ p2 := by
      have h25 : 25 ≤ p2 := odd_ge_of_gt (lt_of_le_of_ne h2_23 (Ne.symm hp2_eq)) (by decide) h2o
      by_contra hlt; exact odd_gap2 h25 hlt hp2 (by norm_num) (by norm_num) h2o (by decide)
    have h3_31 : 31 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_29 h23) (by decide) h3o
    have h4_37 : 37 ≤ p4 := by
      have h33 : 33 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_31 h34) (by decide) h4o
      by_contra hlt; exact odd_gap2 h33 hlt hp4 (by norm_num) (by norm_num) h4o (by decide)
    have h5_41 : 41 ≤ p5 := by
      have h39 : 39 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_37 h45) (by decide) h5o
      by_contra hlt; exact odd_gap1 h39 hlt hp5 (by norm_num) h5o (by decide)
    have h6_43 : 43 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_41 h56) (by decide) h6o
    exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le
      hp4.one_lt.le hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge h2_29 h3_31 h4_37
      h5_41 h6_43 hP hQ hP_pos hup (by norm_num)

private lemma both_11_13_small_prime {b : ℕ} (hb0 : b ≠ 0) (hodd : Odd b) (hb3 : ¬ 3 ∣ b)
    (hb5 : ¬ 5 ∣ b) (h49 : 49 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h11 : 11 ∣ b) (h13 : 13 ∣ b) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    17 ∣ b ∨ 19 ∣ b ∨ 23 ∣ b ∨ 29 ∣ b ∨ 31 ∣ b ∨ 37 ∣ b ∨ 41 ∣ b ∨ 43 ∣ b := by
  by_contra hnot
  have hn17 : ¬ 17 ∣ b := fun h => hnot (Or.inl h)
  have hn19 : ¬ 19 ∣ b := fun h => hnot (Or.inr (Or.inl h))
  have hn23 : ¬ 23 ∣ b := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
  have hn29 : ¬ 29 ∣ b := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hn31 : ¬ 31 ∣ b := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hn37 : ¬ 37 ∣ b := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hn41 : ¬ 41 ∣ b := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  have hn43 : ¬ 43 ∣ b := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
  have hb1 : 1 < b := lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) h49)
  have hup := upper_prod_ratio hb1 heq
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, h01, h12, h23, h34, h45, h56,
    hp0, hp1, hp2, hp3, hp4, hp5, hp6, h0d, h1d, h2d, h3d, h4d, h5d, h6d, hpf, hP, hQ⟩ :=
    omega7_decompose hb0 hc7
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p := by
    rw [hP]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hp0.pos hp1.pos) hp2.pos)
      hp3.pos) hp4.pos) hp5.pos) hp6.pos
  have hp0_eq : p0 = 7 := p0_eq_seven hodd hb3 hb5 h49 hpf h01 h12 h23 h34 h45 h56 hp0 h0d
  have h1o := hodd_of_odd hodd hp1 h1d; have h2o := hodd_of_odd hodd hp2 h2d
  have h3o := hodd_of_odd hodd hp3 h3d; have h4o := hodd_of_odd hodd hp4 h4d
  have h5o := hodd_of_odd hodd hp5 h5d; have h6o := hodd_of_odd hodd hp6 h6d
  have hmem_of : ∀ {q : ℕ}, q ∣ b → q.Prime → q ∈ ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    fun hd hq => hpf ▸ Nat.mem_primeFactors.mpr ⟨hq, hd, hb0⟩
  have h11m := hmem_of h11 (by decide)
  have h13m := hmem_of h13 (by decide)
  have hp1_eq : p1 = 11 := by
    have h11' : 11 ≤ p1 := by
      have h9 : 9 ≤ p1 := odd_ge_of_gt (hp0_eq ▸ h01) (by decide) h1o
      by_contra hlt; exact odd_gap1 h9 hlt hp1 (by norm_num) h1o (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h11m
    rcases h11m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | linarith only [hp0_eq, h11', h01, h12, h23, h34, h45, h56]
  have hp2_eq : p2 = 13 := by
    have h13' : 13 ≤ p2 := odd_ge_of_gt (hp1_eq ▸ h12) (by decide) h2o
    simp only [Finset.mem_insert, Finset.mem_singleton] at h13m
    rcases h13m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | linarith only [hp0_eq, hp1_eq, h13', h01, h12, h23, h34, h45, h56]
  have h3_47 : 47 ≤ p3 := by
    have h15 : 15 ≤ p3 := odd_ge_of_gt (hp2_eq ▸ h23) (by decide) h3o
    by_contra hlt
    have hcases := odd_gap_15_to_45 h15 hlt h3o
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · norm_num at hp3
    · exact hn17 h3d
    · exact hn19 h3d
    · norm_num at hp3
    · exact hn23 h3d
    · norm_num at hp3
    · norm_num at hp3
    · exact hn29 h3d
    · exact hn31 h3d
    · norm_num at hp3
    · norm_num at hp3
    · exact hn37 h3d
    · norm_num at hp3
    · exact hn41 h3d
    · exact hn43 h3d
    · norm_num at hp3
  have h4_53 : 53 ≤ p4 := by
    have h49p : 49 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_47 h34) (by decide) h4o
    by_contra hlt; exact odd_gap2 h49p hlt hp4 (by norm_num) (by norm_num) h4o (by decide)
  have h5_59 : 59 ≤ p5 := by
    have h55 : 55 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_53 h45) (by decide) h5o
    by_contra hlt; exact odd_gap2 h55 hlt hp5 (by norm_num) (by norm_num) h5o (by decide)
  have h6_61 : 61 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_59 h56) (by decide) h6o
  exact elim_ratio7 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp0.one_lt.le hp1.one_lt.le hp2.one_lt.le hp3.one_lt.le
    hp4.one_lt.le hp5.one_lt.le hp6.one_lt.le hp0_eq.ge hp1_eq.ge hp2_eq.ge h3_47 h4_53 h5_59
    h6_61 hP hQ hP_pos hup (by norm_num)

/-- Seven-prime-factor cofactors (`¬ 3 ∣ b`, `¬ 5 ∣ b`, `49 ∣ b`), case `¬ 11 ∣ b ∧ 13 ∣ b`:
forces `17 ∣ b ∨ (19 ∣ b ∧ 23 ∣ b)`, square factors up to `53`, and `¬ 1723 ∣ σ(b^2)`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 →
    49 ∣ b → ¬ 11 ∣ b → 13 ∣ b → 169 ∣ b →
    (17 ∣ b ∨ (19 ∣ b ∧ 23 ∣ b)) →
    (17 ∣ b → 289 ∣ b) → (19 ∣ b → 361 ∣ b) → (23 ∣ b → 529 ∣ b) → (29 ∣ b → 841 ∣ b) →
    (31 ∣ b → 961 ∣ b) → (37 ∣ b → 1369 ∣ b) → (41 ∣ b → 1681 ∣ b) → (43 ∣ b → 1849 ∣ b) →
    (53 ∣ b → 2809 ∣ b) →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

/-- Seven-prime-factor cofactors (`¬ 3 ∣ b`, `¬ 5 ∣ b`, `49 ∣ b`), case `11 ∣ b ∧ ¬ 13 ∣ b`:
forces `17 ∣ b ∨ 19 ∣ b`, square factors up to `53`, and `¬ 1723 ∣ σ(b^2)`. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 →
    49 ∣ b → 11 ∣ b → ¬ 13 ∣ b → 121 ∣ b →
    (17 ∣ b ∨ 19 ∣ b) →
    (17 ∣ b → 289 ∣ b) → (19 ∣ b → 361 ∣ b) → (23 ∣ b → 529 ∣ b) → (29 ∣ b → 841 ∣ b) →
    (31 ∣ b → 961 ∣ b) → (37 ∣ b → 1369 ∣ b) → (41 ∣ b → 1681 ∣ b) → (43 ∣ b → 1849 ∣ b) →
    (53 ∣ b → 2809 ∣ b) →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

/-- Seven-prime-factor cofactors (`¬ 3 ∣ b`, `¬ 5 ∣ b`, `49 ∣ b`), case `11 ∣ b ∧ 13 ∣ b`:
forces `∃ p ∈ {17, 19, 23, 29, 31, 37, 41, 43}, p ∣ b`, square factors up to `53`, and
`¬ 1723 ∣ σ(b^2)`. -/
def H3 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 →
    49 ∣ b → 11 ∣ b → 13 ∣ b → 121 ∣ b → 169 ∣ b →
    (17 ∣ b ∨ 19 ∣ b ∨ 23 ∣ b ∨ 29 ∣ b ∨ 31 ∣ b ∨ 37 ∣ b ∨ 41 ∣ b ∨ 43 ∣ b) →
    (17 ∣ b → 289 ∣ b) → (19 ∣ b → 361 ∣ b) → (23 ∣ b → 529 ∣ b) → (29 ∣ b → 841 ∣ b) →
    (31 ∣ b → 961 ∣ b) → (37 ∣ b → 1369 ∣ b) → (41 ∣ b → 1681 ∣ b) → (43 ∣ b → 1849 ∣ b) →
    (53 ∣ b → 2809 ∣ b) →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 b hodd hb3 hb5 hc7 h49 hsmall h11_sq h13_sq h17_sq h19_sq h23_sq h29_sq h31_sq
    hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs4 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hs1723 := not_dvd_1723 hb0 heq
  have h37_sq : 37 ∣ b → 1369 ∣ b := fun h => by
    have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 37) h hs3 ⟨469, by decide⟩
    norm_num at this; exact this
  have h41_sq : 41 ∣ b → 1681 ∣ b := fun h => by
    have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 41) h hs1723 ⟨1, by decide⟩
    norm_num at this; exact this
  have h43_sq : 43 ∣ b → 1849 ∣ b := fun h => by
    have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 43) h hs3 ⟨631, by decide⟩
    norm_num at this; exact this
  have h53_sq : 53 ∣ b → 2809 ∣ b := fun h => by
    have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 53) h hs7 ⟨409, by decide⟩
    norm_num at this; exact this
  by_cases h11 : 11 ∣ b
  · by_cases h13 : 13 ∣ b
    · have hcase := both_11_13_small_prime hb0 hodd hb3 hb5 h49 hc7 h11 h13 heq
      exact h3 b hodd hb3 hb5 hc7 h49 h11 h13 (h11_sq h11) (h13_sq h13) hcase
        h17_sq h19_sq h23_sq h29_sq h31_sq h37_sq h41_sq h43_sq h53_sq
        hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs1723 hs4 heq
    · have hcase := eleven_not13_small_primes hb0 hodd hb3 hb5 h49 hc7 h11 h13 (h11_sq h11)
        h23_sq h29_sq h31_sq h41_sq h53_sq heq
      exact h2 b hodd hb3 hb5 hc7 h49 h11 h13 (h11_sq h11) hcase
        h17_sq h19_sq h23_sq h29_sq h31_sq h37_sq h41_sq h43_sq h53_sq
        hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs1723 hs4 heq
  · by_cases h13 : 13 ∣ b
    · have hcase := not11_13_small_primes hb0 hodd hb3 hb5 h49 hc7 h11 h13 (h13_sq h13)
        h19_sq h29_sq h31_sq heq
      exact h1 b hodd hb3 hb5 hc7 h49 h11 h13 (h13_sq h13) hcase
        h17_sq h19_sq h23_sq h29_sq h31_sq h37_sq h41_sq h43_sq h53_sq
        hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs1723 hs4 heq
    · rcases hsmall with hbad | hbad | ⟨h17, h19⟩
      · exact h11 hbad
      · exact h13 hbad
      · exact elim_not11_not13 hb0 hodd hb3 hb5 h49 hc7 h11 h13 h17 h19
          (h17_sq h17) (h19_sq h19) h23_sq h29_sq h31_sq heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Elimination of `¬ 7, ¬ 11, ¬ 13, ¬ 17 ∣ b` for `ω(b) = 5` and square-factor forcing for `5 ∣ b`, `5 ≤ ω(b)`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1.H2`:
For odd `b` with `¬ 3 ∣ b`, `5 ∣ b`, `5 ≤ b.primeFactors.card`, and
`b ^ 2 - 1 = 2 * (σ(b ^ 2) - b ^ 2)`:
1. Proves modular obstructions `¬ q ∣ σ(b ^ 2)` for `q ∈ {3, 5, 7, 31}` and `¬ p ∣ σ(b ^ 2)`
   for every `p ∣ b`.
2. Forces `25 ∣ b` (`2 ≤ b.factorization 5`), `7 ∣ b → 49 ∣ b` (`2 ≤ b.factorization 7`), and
   `11 ∣ b → 125 ∣ b ∧ 121 ∣ b` (`3 ≤ b.factorization 5` and `2 ≤ b.factorization 11`).
3. For `b.primeFactors.card = 5`:
   - Eliminates `¬ 7 ∣ b ∧ ¬ 11 ∣ b ∧ ¬ 13 ∣ b ∧ ¬ 17 ∣ b` via
     `3 * (4 * 18 * 22 * 28 * 30) = 3991680 > 3928630 = 2 * (5 * 19 * 23 * 29 * 31)`;
   - When `7 ∣ b`, forces a prime factor `p ∈ [11, 103]` via
     `3 * (4 * 6 * 106 * 108 * 112) = 92315904 > 86294410 = 2 * (5 * 7 * 107 * 109 * 113)`.
4. Splits `5 ≤ b.primeFactors.card` into `H1` (`b.primeFactors.card = 5`) and
   `H2` (`6 ≤ b.primeFactors.card`), both carrying the forced divisibility and modular data.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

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
    have hdvd_pa : p ^ a ∣ n := Nat.ordProj_dvd n p
    have hn_eq : n = p ^ a * m := (Nat.mul_div_cancel' hdvd_pa).symm
    have hpnd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
    have hm0 : m ≠ 0 := by
      intro hm0
      rw [hm0, mul_zero] at hn_eq
      exact hn0 hn_eq
    by_cases hm1 : m = 1
    · have hnp : n = p ^ a := by rw [hn_eq, hm1, mul_one]
      have hpf : n.primeFactors = {p} := by
        rw [hnp]
        exact Nat.primeFactors_prime_pow (by omega) hp
      rw [hpf, Finset.prod_singleton, Finset.prod_singleton, hnp, ← pow_mul, mul_comm a 2]
      exact prime_pow_sigma_lt hp ha1
    · have hm_gt1 : 1 < m := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩
      have hm_lt : m < n := by
        have hpa_gt1 : 1 < p ^ a := Nat.one_lt_pow (by omega) hp.one_lt
        rw [hn_eq]
        nlinarith
      have ih := prod_primeFactors_sigma_lt m hm_gt1
      have hcop_pm : Nat.Coprime (p ^ a) m :=
        Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpnd_m)
      have hcop_sq : Nat.Coprime (p ^ (2 * a)) (m ^ 2) := by
        convert hcop_pm.pow 2 2 using 1
        ring
      have hp_not_m : p ∉ m.primeFactors := by
        intro hmem
        exact hpnd_m (Nat.dvd_of_mem_primeFactors hmem)
      have hpf : n.primeFactors = insert p m.primeFactors := by
        rw [hn_eq, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm0,
          Nat.primeFactors_prime_pow (by omega) hp]
        ext q
        simp
      have hnsq : n ^ 2 = p ^ (2 * a) * m ^ 2 := by rw [hn_eq]; ring
      have h1 := prime_pow_sigma_lt hp ha1
      have h2_pos : 0 < (∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2) := by
        refine Nat.mul_pos ?_ (lt_of_lt_of_le (pow_pos (Nat.pos_of_ne_zero hm0) 2)
          (self_le_sigma_one (pow_ne_zero 2 hm0)))
        exact Finset.prod_pos fun q hq => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt
      have hmul := Nat.mul_lt_mul_of_pos_right h1 h2_pos
      have hmul2 := Nat.mul_lt_mul_of_pos_left ih (Nat.mul_pos hp.pos (pow_pos hp.pos (2 * a)))
      rw [hpf, Finset.prod_insert hp_not_m, Finset.prod_insert hp_not_m, hnsq,
        isMultiplicative_sigma.map_mul_of_coprime hcop_sq]
      calc ((p - 1) * ∏ q ∈ m.primeFactors, (q - 1)) * (sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2))
          = ((p - 1) * sigma 1 (p ^ (2 * a))) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) := by
            ring
        _ < (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) := hmul
        _ < (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, q) * m ^ 2) := hmul2
        _ = (p * ∏ q ∈ m.primeFactors, q) * (p ^ (2 * a) * m ^ 2) := by ring

private def checkTree (q : ℕ) : ℕ → ℕ → Bool
  | 0, lo => lo ≥ q || (3 * lo ^ 2) % q != 1
  | d + 1, lo => checkTree q d lo && checkTree q d (lo + 2 ^ d)

private lemma checkTree_sound (q : ℕ) : ∀ d lo : ℕ, checkTree q d lo = true →
    ∀ r : ℕ, lo ≤ r → r < lo + 2 ^ d → r < q → (3 * r ^ 2) % q ≠ 1
  | 0, lo, h, r, h1, h2, hlt => by
    have hr : r = lo := by omega
    subst hr
    simp only [checkTree, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with hge | hne
    · omega
    · exact hne
  | d + 1, lo, h, r, h1, h2, hlt => by
    simp only [checkTree, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    by_cases hmid : r < lo + 2 ^ d
    · exact checkTree_sound q d lo h.1 r h1 hmid hlt
    · exact checkTree_sound q d (lo + 2 ^ d) h.2 r (by omega) (by omega) hlt

private lemma not_dvd_sigma_mod {b : ℕ} (q d : ℕ) (hb0 : b ≠ 0) (hq : 2 ≤ q) (hqd : q ≤ 2 ^ d)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hno : checkTree q d 0 = true) : ¬ q ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0)
    omega
  have h3b : 3 * b ^ 2 = 1 + q * (2 * k) := by
    rw [hk] at heq
    zify [h3b1] at heq ⊢
    linarith only [heq]
  have hmod1 : (3 * b ^ 2) % q = 1 := by
    rw [h3b, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < q)]
  have hdiv : 3 * b ^ 2 =
      3 * (b % q) ^ 2 + q * (3 * q * (b / q) ^ 2 + 6 * (b / q) * (b % q)) := by
    conv_lhs => rw [← Nat.div_add_mod b q]
    ring
  have hmod2 : (3 * b ^ 2) % q = (3 * (b % q) ^ 2) % q := by
    rw [hdiv, Nat.add_mul_mod_self_left]
  have hrm : b % q < q := Nat.mod_lt b (by omega)
  have hbad := checkTree_sound q d 0 hno (b % q) (Nat.zero_le _) (by omega) hrm
  exact hbad (hmod2.symm.trans hmod1)

private lemma dvd_sigma_of_factorization_one {b p q : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hfa : b.factorization p = 1) (hq : q ∣ p ^ 2 + p + 1) : q ∣ sigma 1 (b ^ 2) := by
  let a := b.factorization p
  have ha1 : a = 1 := hfa
  let m := b / p ^ a
  have hbm : b = p ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd b p)).symm
  have hpnd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hb0
  have hcop : Nat.Coprime (p ^ a) m := Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpnd)
  have hcop2 : Nat.Coprime (p ^ (2 * a)) (m ^ 2) := by convert hcop.pow 2 2 using 1; ring
  have hbsq : b ^ 2 = p ^ (2 * a) * m ^ 2 := by
    conv_lhs => rw [hbm]
    ring
  have hsig : sigma 1 (b ^ 2) = sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2) := by
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  have hp2 : sigma 1 (p ^ (2 * a)) = p ^ 2 + p + 1 := by
    rw [ha1, mul_one, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hsig, hp2]
  exact dvd_mul_of_dvd_left hq _

private lemma factor_five_two_dvd_sigma {b : ℕ} (hb0 : b ≠ 0) (hf5 : b.factorization 5 = 2) :
    11 ∣ sigma 1 (b ^ 2) := by
  have hp5 : Nat.Prime 5 := by decide
  let m := b / 5 ^ (b.factorization 5)
  have hbm : b = 5 ^ (b.factorization 5) * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd b 5)).symm
  have h5nd : ¬ 5 ∣ m := Nat.not_dvd_ordCompl hp5 hb0
  have hcop : Nat.Coprime (5 ^ (b.factorization 5)) m :=
    Nat.Coprime.pow_left _ (hp5.coprime_iff_not_dvd.mpr h5nd)
  have hcop2 : Nat.Coprime (5 ^ (2 * b.factorization 5)) (m ^ 2) := by
    convert hcop.pow 2 2 using 1; ring
  have hbsq : b ^ 2 = 5 ^ (2 * b.factorization 5) * m ^ 2 := by
    conv_lhs => rw [hbm]
    ring
  have hsig : sigma 1 (b ^ 2) = sigma 1 (5 ^ (2 * b.factorization 5)) * sigma 1 (m ^ 2) := by
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  have hs5 : sigma 1 (5 ^ (2 * b.factorization 5)) = 781 := by
    rw [hf5, sigma_one_apply_prime_pow hp5]
    norm_num [Finset.sum_range_succ]
  rw [hsig, hs5]
  exact dvd_mul_of_dvd_left ⟨71, by decide⟩ _

private lemma not_dvd_sigma_of_dvd_b {b p : ℕ} (hb0 : b ≠ 0) (hp : 2 ≤ p)
    (hpd : p ∣ b) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) : ¬ p ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have hpb2 : p ∣ 3 * b ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpd (by decide)) 3
  obtain ⟨m, hm⟩ := hpb2
  have hpm1 : 1 ≤ p * m := by rw [← hm]; have : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  rw [hk, hm] at heq
  have hmul : p * (m - 2 * k) = 1 := by
    zify [hpm1] at heq
    have : (p : ℤ) * (↑m - 2 * ↑k) = 1 := by linarith only [heq]
    have hge : 1 ≤ (m : ℤ) - 2 * k := by nlinarith
    zify [show 2 * k ≤ m by omega]
    exact this
  have hle : p ≤ 1 := Nat.le_of_dvd Nat.one_pos ⟨m - 2 * k, hmul.symm⟩
  omega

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
    have hlt1 : b.minFac - 1 < b.minFac := Nat.sub_lt hp.pos Nat.one_pos
    calc Q = (b.minFac - 1) * ∏ q ∈ b.primeFactors.erase b.minFac, (q - 1) :=
          (Finset.mul_prod_erase b.primeFactors (fun q => q - 1) hmem).symm
      _ ≤ (b.minFac - 1) * ∏ q ∈ b.primeFactors.erase b.minFac, q :=
          Nat.mul_le_mul_left _ hrest_le
      _ < b.minFac * ∏ q ∈ b.primeFactors.erase b.minFac, q :=
          Nat.mul_lt_mul_of_pos_right hlt1 hrest_pos
      _ = P := Finset.mul_prod_erase b.primeFactors id hmem
  have hb_le_b2 : b ≤ b ^ 2 := by nlinarith only [hb_pos]
  have hQ_lt_b2 : Q < b ^ 2 := lt_of_lt_of_le hQ_lt_P (le_trans hP_le hb_le_b2)
  by_contra hbad
  have hge : 2 * P + 1 ≤ 3 * Q := Nat.succ_le_of_lt (Nat.lt_of_not_ge hbad)
  have hge_b : 2 * P * b ^ 2 + b ^ 2 ≤ 3 * Q * b ^ 2 := by
    have hmul := Nat.mul_le_mul_right (b ^ 2) hge
    linarith only [hmul]
  have hge_b2 : 1 ≤ 3 * b ^ 2 :=
    le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (pow_pos hb_pos 2))
  have hdiff : Q * (3 * b ^ 2 - 1) + Q = 3 * Q * b ^ 2 := by
    zify [hge_b2]
    ring
  linarith only [h1, hge_b, hdiff, hQ_lt_b2]

private lemma ratio_step {Q0 P0 Q P a p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hap : a ≤ p)
    (hprev : Q0 * P ≤ P0 * Q) :
    ((a - 1) * Q0) * (p * P) ≤ (a * P0) * ((p - 1) * Q) := by
  have h1 : (a - 1) * p ≤ a * (p - 1) := by zify [ha, hp]; nlinarith
  calc ((a - 1) * Q0) * (p * P)
      = ((a - 1) * p) * (Q0 * P) := by ring
    _ ≤ (a * (p - 1)) * (P0 * Q) := Nat.mul_le_mul h1 hprev
    _ = (a * P0) * ((p - 1) * Q) := by ring

private lemma elim_ratio {Q0 P0 Q P : ℕ} (hP : 0 < P)
    (hratio : Q0 * P ≤ P0 * Q) (hup : 3 * Q ≤ 2 * P) (hgt : 2 * P0 < 3 * Q0) : False := by
  have h1 : 3 * Q0 * P ≤ 3 * P0 * Q := by linarith only [hratio]
  have h2 : 3 * P0 * Q ≤ 2 * P0 * P := by
    have := Nat.mul_le_mul_left P0 hup
    linarith only [this]
  have h3 : 2 * P0 * P < 3 * Q0 * P := Nat.mul_lt_mul_of_pos_right hgt hP
  linarith only [h1, h2, h3]

private lemma odd_ge_of_gt {a b : ℕ} (hab : a < b) (hao : a % 2 = 1) (hbo : b % 2 = 1) :
    a + 2 ≤ b := by omega

private lemma absurd_odd_between {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hao : a % 2 = 1) (hbo : b % 2 = 1) (hle : c ≤ a + 2) : False := by omega

private lemma omega5_small_prime {b : ℕ} (hb0 : b ≠ 0) (hodd : Odd b) (hb3 : ¬ 3 ∣ b)
    (hb5 : 5 ∣ b) (hc5 : b.primeFactors.card = 5)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    7 ∣ b ∨ 11 ∣ b ∨ 13 ∣ b ∨ 17 ∣ b := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hn7, hn11, hn13, hn17⟩
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_of_dvd hb_pos hb5)
  have hup := upper_prod_ratio hb_gt1 heq
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 5 := by rw [Finset.length_sort, hc5]
  have hnd : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 5 ≤ x ∧ x % 2 = 1 ∧ x ∣ b := fun x hx => by
    have hx' : x ∈ b.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
    have hpx := Nat.prime_of_mem_primeFactors hx'
    have hdx := Nat.dvd_of_mem_primeFactors hx'
    have hxo : x % 2 = 1 := by
      rcases hpx.eq_two_or_odd with rfl | ho
      · exact absurd hdx (fun h2 => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2))
      · exact ho
    have hx2 : 2 ≤ x := hpx.two_le
    have h5x : 5 ≤ x := by
      by_contra hlt5
      have hx3 : x = 3 := by omega
      rw [hx3] at hdx
      exact hb3 hdx
    exact ⟨hpx, h5x, hxo, hdx⟩
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  obtain ⟨hp0, h0_5, h0o, _⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, h1d⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, _⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, _⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4o, _⟩ := hmem p4 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp hnd).2).2).2).1 (by simp [h]))
  have hpf : b.primeFactors = {p0, p1, p2, p3, p4} := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]; change L.toFinset = _; rw [hL]; ext x; simp
  have h5_mem : 5 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb5, hb0⟩
  have hp0_eq : p0 = 5 := by
    rw [hpf] at h5_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_mem
    rcases h5_mem with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; linarith only [h01, h0_5]
    · exfalso; linarith only [h01, h12, h0_5]
    · exfalso; linarith only [h01, h12, h23, h0_5]
    · exfalso; linarith only [h01, h12, h23, h34, h0_5]
  subst hp0_eq
  have hp1_ne7 : p1 ≠ 7 := by rintro rfl; exact hn7 h1d
  have hp1_ne11 : p1 ≠ 11 := by rintro rfl; exact hn11 h1d
  have hp1_ne13 : p1 ≠ 13 := by rintro rfl; exact hn13 h1d
  have hp1_ne17 : p1 ≠ 17 := by rintro rfl; exact hn17 h1d
  have h1_19 : 19 ≤ p1 := by
    by_contra hlt
    have heq : p1 = 9 ∨ p1 = 15 := by omega
    rcases heq with rfl | rfl <;> norm_num at hp1
  have h2_23 : 23 ≤ p2 := by
    by_contra hlt
    have heq21 : p2 = 21 := by omega
    rw [heq21] at hp2; norm_num at hp2
  have h3_29 : 29 ≤ p3 := by
    by_contra hlt
    have heq : p3 = 25 ∨ p3 = 27 := by omega
    rcases heq with rfl | rfl <;> norm_num at hp3
  have h4_31 : 31 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_29 h34) (by decide) h4o
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ b.primeFactors, p) = 5 * p1 * p2 * p3 * p4 := by
    rw [hpf,
      Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
        (h01.trans (h12.trans (h23.trans h34))).ne]),
      Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
      Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
      Finset.prod_insert (by simp [h34.ne]),
      Finset.prod_singleton]
    ring
  have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
    rw [hpf,
      Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
        (h01.trans (h12.trans (h23.trans h34))).ne]),
      Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
      Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
      Finset.prod_insert (by simp [h34.ne]),
      Finset.prod_singleton]
    ring
  have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
  have hr1 := ratio_step (by decide : 1 ≤ 5) hp0.one_lt.le (by decide) hr0
  have hr2 := ratio_step (by decide : 1 ≤ 19) hp1.one_lt.le h1_19 hr1
  have hr3 := ratio_step (by decide : 1 ≤ 23) hp2.one_lt.le h2_23 hr2
  have hr4 := ratio_step (by decide : 1 ≤ 29) hp3.one_lt.le h3_29 hr3
  have hr5 := ratio_step (by decide : 1 ≤ 31) hp4.one_lt.le h4_31 hr4
  have hrat : (4 * 18 * 22 * 28 * 30) * (∏ p ∈ b.primeFactors, p) ≤
      (5 * 19 * 23 * 29 * 31) * (∏ p ∈ b.primeFactors, (p - 1)) := by
    rw [hP_eq, hQ_eq]; linarith only [hr5]
  exact elim_ratio hP_pos hrat hup (by norm_num)

private lemma omega5_seven_small_p2 {b : ℕ} (hb0 : b ≠ 0) (hodd : Odd b) (hb3 : ¬ 3 ∣ b)
    (hb5 : 5 ∣ b) (hb7 : 7 ∣ b) (hc5 : b.primeFactors.card = 5)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 11 ≤ p ∧ p ≤ 103 := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_of_dvd hb_pos hb5)
  have hup := upper_prod_ratio hb_gt1 heq
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 5 := by rw [Finset.length_sort, hc5]
  have hnd : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 5 ≤ x ∧ x % 2 = 1 ∧ x ∣ b := fun x hx => by
    have hx' : x ∈ b.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
    have hpx := Nat.prime_of_mem_primeFactors hx'
    have hdx := Nat.dvd_of_mem_primeFactors hx'
    have hxo : x % 2 = 1 := by
      rcases hpx.eq_two_or_odd with rfl | ho
      · exact absurd hdx (fun h2 => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2))
      · exact ho
    have hx2 : 2 ≤ x := hpx.two_le
    have h5x : 5 ≤ x := by
      by_contra hlt5
      have hx3 : x = 3 := by omega
      rw [hx3] at hdx
      exact hb3 hdx
    exact ⟨hpx, h5x, hxo, hdx⟩
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  obtain ⟨hp0, h0_5, _, _⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, _⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, h2d⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, _⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4o, _⟩ := hmem p4 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp hnd).2).2).2).1 (by simp [h]))
  have hpf : b.primeFactors = {p0, p1, p2, p3, p4} := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]; change L.toFinset = _; rw [hL]; ext x; simp
  have h5_mem : 5 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb5, hb0⟩
  have hp0_eq : p0 = 5 := by
    rw [hpf] at h5_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_mem
    rcases h5_mem with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; linarith only [h01, h0_5]
    · exfalso; linarith only [h01, h12, h0_5]
    · exfalso; linarith only [h01, h12, h23, h0_5]
    · exfalso; linarith only [h01, h12, h23, h34, h0_5]
  subst hp0_eq
  have h7_mem : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb7, hb0⟩
  have hp1_eq : p1 = 7 := by
    rw [hpf] at h7_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h7_mem
    rcases h7_mem with h | h | h | h | h
    · exact absurd h (by decide)
    · exact h.symm
    · exact False.elim (absurd_odd_between h01 (h ▸ h12) (by decide) h1o (by decide))
    · exact False.elim (absurd_odd_between h01 (lt_trans h12 (h ▸ h23)) (by decide) h1o (by decide))
    · exact False.elim (absurd_odd_between h01 (lt_trans h12 (lt_trans h23 (h ▸ h34))) (by decide) h1o (by decide))
  subst hp1_eq
  have h2_11 : 11 ≤ p2 := by
    by_contra hlt
    have heq9 : p2 = 9 := by omega
    rw [heq9] at hp2; norm_num at hp2
  by_cases hp2_le103 : p2 ≤ 103
  · exact ⟨p2, hp2, h2d, h2_11, hp2_le103⟩
  have h2_107 : 107 ≤ p2 := by
    by_contra hlt
    have heq105 : p2 = 105 := by omega
    rw [heq105] at hp2; norm_num at hp2
  have h3_109 : 109 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_107 h23) (by decide) h3o
  have h4_113 : 113 ≤ p4 := by
    by_contra hlt
    have heq111 : p4 = 111 := by omega
    rw [heq111] at hp4; norm_num at hp4
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ b.primeFactors, p) = 5 * 7 * p2 * p3 * p4 := by
    rw [hpf,
      Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
        (h01.trans (h12.trans (h23.trans h34))).ne]),
      Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
      Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
      Finset.prod_insert (by simp [h34.ne]),
      Finset.prod_singleton]
    ring
  have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      4 * 6 * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
    rw [hpf,
      Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
        (h01.trans (h12.trans (h23.trans h34))).ne]),
      Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
      Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
      Finset.prod_insert (by simp [h34.ne]),
      Finset.prod_singleton]
    ring
  have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
  have hr1 := ratio_step (by decide : 1 ≤ 5) hp0.one_lt.le (by decide) hr0
  have hr2 := ratio_step (by decide : 1 ≤ 7) hp1.one_lt.le (by decide) hr1
  have hr3 := ratio_step (by decide : 1 ≤ 107) hp2.one_lt.le h2_107 hr2
  have hr4 := ratio_step (by decide : 1 ≤ 109) hp3.one_lt.le h3_109 hr3
  have hr5 := ratio_step (by decide : 1 ≤ 113) hp4.one_lt.le h4_113 hr4
  have hrat : (4 * 6 * 106 * 108 * 112) * (∏ p ∈ b.primeFactors, p) ≤
      (5 * 7 * 107 * 109 * 113) * (∏ p ∈ b.primeFactors, (p - 1)) := by
    rw [hP_eq, hQ_eq]; linarith only [hr5]
  exact False.elim (elim_ratio hP_pos hrat hup (by norm_num))

/-- Five-prime-factor cofactors with `25 ∣ b`, `(7 ∣ b ∨ 11 ∣ b ∨ 13 ∣ b ∨ 17 ∣ b)`,
small-prime bounds when `7 ∣ b`, and forced prime-power/modular constraints. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 25 ∣ b → b.primeFactors.card = 5 →
    (7 ∣ b ∨ 11 ∣ b ∨ 13 ∣ b ∨ 17 ∣ b) →
    (7 ∣ b → 49 ∣ b ∧ ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 11 ≤ p ∧ p ≤ 103) →
    (11 ∣ b → 125 ∣ b ∧ 121 ∣ b) →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 31 ∣ sigma 1 (b ^ 2) →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

/-- Six-or-more prime factor cofactors with `25 ∣ b` and forced modular/power constraints. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 25 ∣ b → 6 ≤ b.primeFactors.card →
    (7 ∣ b → 49 ∣ b) →
    (11 ∣ b → 125 ∣ b ∧ 121 ∣ b) →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 31 ∣ sigma 1 (b ^ 2) →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 b hodd h3 h5 hc5 h4 h3dvd heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hb0)
    have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
    omega
  have hs3 := not_dvd_sigma_mod 3 2 hb0 (by decide) (by decide) h2sig (by decide)
  have hs5 := not_dvd_sigma_mod 5 3 hb0 (by decide) (by decide) h2sig (by decide)
  have hs7 := not_dvd_sigma_mod 7 3 hb0 (by decide) (by decide) h2sig (by decide)
  have hs31 := not_dvd_sigma_mod 31 5 hb0 (by decide) (by decide) h2sig (by decide)
  have hp5 : Nat.Prime 5 := by decide
  have he5_1 : 1 ≤ b.factorization 5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5
  have he5_2 : 2 ≤ b.factorization 5 := by
    by_contra hlt
    exact hs31 (dvd_sigma_of_factorization_one hb0 hp5 (by omega) ⟨1, by decide⟩)
  have h25 : 25 ∣ b := dvd_trans (Nat.pow_dvd_pow 5 he5_2) (Nat.ordProj_dvd b 5)
  have h49_of_7 : 7 ∣ b → 49 ∣ b := by
    intro h7
    have hp7 : Nat.Prime 7 := by decide
    have he7_1 : 1 ≤ b.factorization 7 := (hp7.dvd_iff_one_le_factorization hb0).mp h7
    have he7_2 : 2 ≤ b.factorization 7 := by
      by_contra hlt
      exact hs3 (dvd_sigma_of_factorization_one hb0 hp7 (by omega) ⟨19, by decide⟩)
    exact dvd_trans (Nat.pow_dvd_pow 7 he7_2) (Nat.ordProj_dvd b 7)
  have h11_force : 11 ∣ b → 125 ∣ b ∧ 121 ∣ b := by
    intro h11
    have h11_not_sig : ¬ 11 ∣ sigma 1 (b ^ 2) := not_dvd_sigma_of_dvd_b hb0 (by decide) h11 h2sig
    have he5_3 : 3 ≤ b.factorization 5 := by
      by_contra hlt
      have hf5 : b.factorization 5 = 2 := by omega
      exact h11_not_sig (factor_five_two_dvd_sigma hb0 hf5)
    have h125 : 125 ∣ b := dvd_trans (Nat.pow_dvd_pow 5 he5_3) (Nat.ordProj_dvd b 5)
    have hp11 : Nat.Prime 11 := by decide
    have he11_1 : 1 ≤ b.factorization 11 := (hp11.dvd_iff_one_le_factorization hb0).mp h11
    have he11_2 : 2 ≤ b.factorization 11 := by
      by_contra hlt
      exact hs7 (dvd_sigma_of_factorization_one hb0 hp11 (by omega) ⟨19, by decide⟩)
    have h121 : 121 ∣ b := dvd_trans (Nat.pow_dvd_pow 11 he11_2) (Nat.ordProj_dvd b 11)
    exact ⟨h125, h121⟩
  by_cases hc_eq5 : b.primeFactors.card = 5
  · have hor := omega5_small_prime hb0 hodd h3 h5 hc_eq5 h2sig
    have h7_imp : 7 ∣ b → 49 ∣ b ∧ ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 11 ≤ p ∧ p ≤ 103 := fun h7 =>
      ⟨h49_of_7 h7, omega5_seven_small_p2 hb0 hodd h3 h5 h7 hc_eq5 h2sig⟩
    exact h1 b hodd h3 h25 hc_eq5 hor h7_imp h11_force h4 h3dvd hs3 hs5 hs7 hs31 heq
  · exact h2 b hodd h3 h25 (by omega) h49_of_7 h11_force h4 h3dvd hs3 hs5 hs7 hs31 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

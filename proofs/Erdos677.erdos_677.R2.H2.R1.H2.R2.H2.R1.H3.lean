import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R1.H3: hypothesis H3 of reduction Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R1
-- Credit: @Whiteoak789
-- H3 := ∀ m n k : ℕ, 7 ≤ k → m ≥ n + k → 3 * (n + k) ≤ m + k → Finset.lcmInterval m k ≠ Finset.lcmInterval n k

namespace OMA677H3

open Finset Nat
open OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R1

/- ### Part 1: Prime valuation comparison -/

private lemma card_filter_dvd_Ioc (a k d : ℕ) (hd : 0 < d) :
    ((Ioc 0 k).filter (fun i => d ∣ a + i)).card = (a + k) / d - a / d := by
  have hbij : ((Ioc 0 k).filter (fun i => d ∣ a + i)).card = (Ioc (a / d) ((a + k) / d)).card := by
    refine Finset.card_bij (fun i _ => (a + i) / d) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_Ioc] at hi ⊢
      obtain ⟨⟨hi0, hik⟩, q, hq⟩ := hi
      have hdiv : (a + i) / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd]
      rw [hdiv]
      constructor
      · exact Nat.div_lt_of_lt_mul (by nlinarith)
      · exact (Nat.le_div_iff_mul_le hd).mpr (by nlinarith)
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [mem_filter, mem_Ioc] at hi₁ hi₂
      have h1 : d * ((a + i₁) / d) = a + i₁ := Nat.mul_div_cancel' hi₁.2
      have h2 : d * ((a + i₂) / d) = a + i₂ := Nat.mul_div_cancel' hi₂.2
      rw [heq] at h1
      omega
    · intro q hq
      simp only [mem_Ioc] at hq
      have hlo : a < d * q := by
        have := Nat.lt_mul_of_div_lt hq.1 hd; nlinarith
      have hhi : d * q ≤ a + k := by
        have := Nat.mul_le_of_le_div d q (a + k) hq.2; nlinarith
      refine ⟨d * q - a, ?_, ?_⟩
      · simp only [mem_filter, mem_Ioc]
        refine ⟨⟨by omega, by omega⟩, ⟨q, by omega⟩⟩
      · rw [show a + (d * q - a) = d * q by omega, Nat.mul_div_cancel_left _ hd]
  rw [hbij, Nat.card_Ioc]

private lemma div_sub_div_bounds (a k d : ℕ) (hd : 0 < d) :
    k / d ≤ (a + k) / d - a / d ∧ (a + k) / d - a / d ≤ k / d + 1 := by
  have h1 : d * (a / d) ≤ a := Nat.mul_div_le a d
  have h2 : a < d * (a / d + 1) := by
    have := Nat.div_add_mod a d
    have := Nat.mod_lt a hd
    nlinarith
  have h3 : d * (k / d) ≤ k := Nat.mul_div_le k d
  have h4 : k < d * (k / d + 1) := by
    have := Nat.div_add_mod k d
    have := Nat.mod_lt k hd
    nlinarith
  have hle : a / d + k / d ≤ (a + k) / d :=
    (Nat.le_div_iff_mul_le hd).mpr (by nlinarith)
  have hlt : (a + k) / d < a / d + k / d + 2 :=
    Nat.div_lt_of_lt_mul (by nlinarith)
  exact ⟨Nat.le_sub_of_add_le' hle, Nat.sub_le_of_le_add (by omega)⟩

private lemma prod_dvd_prod_mul_lcmInterval {m n k : ℕ} (hk : 1 ≤ k)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    (∏ i ∈ Ioc 0 k, (m + i)) ∣ (∏ i ∈ Ioc 0 k, (n + i)) * Finset.lcmInterval 0 (k - 1) := by
  have hPm_pos : 0 < ∏ i ∈ Ioc 0 k, (m + i) :=
    Finset.prod_pos fun i hi => by simp only [mem_Ioc] at hi; omega
  have hPn_pos : 0 < ∏ i ∈ Ioc 0 k, (n + i) :=
    Finset.prod_pos fun i hi => by simp only [mem_Ioc] at hi; omega
  have hM_pos : 0 < Finset.lcmInterval 0 (k - 1) := lcmInterval_pos 0 (k - 1)
  rw [← Nat.factorization_le_iff_dvd (ne_of_gt hPm_pos) (ne_of_gt (Nat.mul_pos hPn_pos hM_pos))]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (ne_of_gt hPn_pos) (ne_of_gt hM_pos), Finsupp.add_apply]
    set E : ℕ := max (max ((Finset.lcmInterval m k).factorization p)
                          ((Finset.lcmInterval n k).factorization p))
                     ((Finset.lcmInterval 0 (k - 1)).factorization p)
    have hdm := defect_vp_eq_sum_card_sub_one m k p E hp (le_trans (le_max_left _ _) (le_max_left _ _))
    have hdn := defect_vp_eq_sum_card_sub_one n k p E hp (le_trans (le_max_right _ _) (le_max_left _ _))
    have hMfac : (Finset.lcmInterval 0 (k - 1)).factorization p =
        ∑ s ∈ Icc 1 E, (if p ^ s ≤ k - 1 then 1 else 0) := by
      rw [nat_le_eq_sum_ind (x := (Finset.lcmInterval 0 (k - 1)).factorization p) (le_max_right _ _)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
      have hiff : s ≤ (Finset.lcmInterval 0 (k - 1)).factorization p ↔ p ^ s ≤ k - 1 := by
        rw [← hp.pow_dvd_iff_le_factorization (ne_of_gt hM_pos), prime_pow_dvd_lcmInterval_iff hp]
        simp only [show s ≠ 0 by omega, false_or, Nat.zero_add, mem_Ioc]
        constructor
        · rintro ⟨i, ⟨hi0, hik⟩, hd⟩
          exact le_trans (Nat.le_of_dvd hi0 hd) hik
        · intro hle
          exact ⟨p ^ s, ⟨Nat.pow_pos hp.pos, hle⟩, dvd_refl _⟩
      simp only [hiff]
    have hsum_le :
        ∑ s ∈ Icc 1 E, (((Ioc 0 k).filter (fun i => p ^ s ∣ m + i)).card - 1) ≤
        (∑ s ∈ Icc 1 E, (((Ioc 0 k).filter (fun i => p ^ s ∣ n + i)).card - 1)) +
        (Finset.lcmInterval 0 (k - 1)).factorization p := by
      rw [hMfac, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have hpd : 0 < p ^ s := Nat.pow_pos hp.pos
      rw [card_filter_dvd_Ioc m k (p ^ s) hpd, card_filter_dvd_Ioc n k (p ^ s) hpd]
      have hm_b := div_sub_div_bounds m k (p ^ s) hpd
      have hn_b := div_sub_div_bounds n k (p ^ s) hpd
      by_cases hle : p ^ s ≤ k - 1
      · rw [if_pos hle]
        have hkd : 1 ≤ k / p ^ s := Nat.div_pos (by omega) hpd
        omega
      · rw [if_neg hle]
        by_cases hlt : k < p ^ s
        · rw [Nat.div_eq_of_lt hlt] at hm_b; omega
        · have hkeq : k = p ^ s := by omega
          have hcm : (m + k) / p ^ s - m / p ^ s = 1 := by
            rw [hkeq, Nat.add_div_right _ hpd]; omega
          omega
    have hL_le : ∀ a : ℕ, (Finset.lcmInterval a k).factorization p ≤
        (∏ i ∈ Ioc 0 k, (a + i)).factorization p := by
      intro a
      have hd : Finset.lcmInterval a k ∣ ∏ i ∈ Ioc 0 k, (a + i) := by
        refine Finset.lcm_dvd fun x hx => ?_
        simp only [mem_Ioc] at hx
        have hmem : x - a ∈ Ioc 0 k := mem_Ioc.mpr ⟨by omega, by omega⟩
        rw [show x = a + (x - a) by omega]
        exact Finset.dvd_prod_of_mem _ hmem
      have hPa_ne : (∏ i ∈ Ioc 0 k, (a + i)) ≠ 0 :=
        ne_of_gt (Finset.prod_pos fun i hi => by simp only [mem_Ioc] at hi; omega)
      exact (Nat.factorization_le_iff_dvd (ne_of_gt (lcmInterval_pos a k)) hPa_ne).mpr hd p
    have hLm := hL_le m
    have hLn := hL_le n
    have hLeq : (Finset.lcmInterval m k).factorization p = (Finset.lcmInterval n k).factorization p := by
      rw [heq]
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/- ### Part 2: Monotonicity under 3*(n + k) ≤ m + k -/

private lemma three_pow_mul_prod_lt_prod {m n k : ℕ} (hk : 2 ≤ k) (hr3 : 3 * (n + k) ≤ m + k) :
    3 ^ k * (∏ i ∈ Ioc 0 k, (n + i)) < ∏ i ∈ Ioc 0 k, (m + i) := by
  have h1 : 3 ^ k * (∏ i ∈ Ioc 0 k, (n + i)) = ∏ i ∈ Ioc 0 k, (3 * (n + i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ioc, Nat.sub_zero]
  rw [h1]
  refine Finset.prod_lt_prod (fun i hi => by simp only [mem_Ioc] at hi; omega)
    (fun i hi => by simp only [mem_Ioc] at hi; omega)
    ⟨1, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩

/- ### Part 3: Hanson's bound lcm(1, ..., n) ≤ 3^(n + 1) -/

private def lcmUpto : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (lcmUpto n) (n + 1)

private lemma lcmInterval_zero_eq_lcmUpto (n : ℕ) : Finset.lcmInterval 0 n = lcmUpto n := by
  induction n with
  | zero =>
    unfold Finset.lcmInterval lcmUpto
    simp
  | succ n ih =>
    unfold Finset.lcmInterval at ih ⊢
    rw [Nat.zero_add] at ih ⊢
    have hIoc : Ioc 0 (n + 1) = insert (n + 1) (Ioc 0 n) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [hIoc, Finset.lcm_insert, id_eq, ih, lcmUpto]
    rw [Nat.lcm_comm]
    exact Nat.dvd_antisymm
      (_root_.lcm_dvd (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
      (Nat.lcm_dvd (_root_.dvd_lcm_left _ _) (_root_.dvd_lcm_right _ _))

private def checkLcmAux : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, i, cur, pow3 =>
    let cur' := Nat.lcm cur i
    let pow3' := pow3 * 3
    if cur' ≤ pow3' then checkLcmAux fuel (i + 1) cur' pow3' else false

private lemma checkLcmAux_spec : ∀ fuel i : ℕ,
    lcmUpto i ≤ 3 ^ (i + 1) →
    checkLcmAux fuel (i + 1) (lcmUpto i) (3 ^ (i + 1)) = true →
    ∀ j ≤ fuel, lcmUpto (i + j) ≤ 3 ^ (i + j + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hi _ j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hi
  | succ fuel ih =>
    intro i hi h j hj
    cases j with
    | zero => simpa using hi
    | succ j =>
      simp only [checkLcmAux] at h
      have hstep : Nat.lcm (lcmUpto i) (i + 1) ≤ 3 ^ (i + 1) * 3 := by
        by_contra hlt
        simp [hlt] at h
      have hnext : checkLcmAux fuel (i + 1 + 1) (lcmUpto (i + 1)) (3 ^ (i + 1 + 1)) = true := by
        have h' : Nat.lcm (lcmUpto i) (i + 1) ≤ 3 ^ (i + 1) * 3 ∧
            checkLcmAux fuel (i + 1 + 1) (lcmUpto (i + 1)) (3 ^ (i + 1 + 1)) = true := by
          simpa [lcmUpto, pow_succ] using h
        exact h'.2
      have hle' : lcmUpto (i + 1) ≤ 3 ^ (i + 1 + 1) := by
        simpa [lcmUpto, pow_succ] using hstep
      have := ih (i + 1) hle' hnext j (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private lemma checkLcm3500 : checkLcmAux 3500 1 1 3 = true := by decide +kernel

private lemma lcmInterval_zero_le_small {n : ℕ} (hn : n ≤ 3500) :
    Finset.lcmInterval 0 n ≤ 3 ^ (n + 1) := by
  rw [lcmInterval_zero_eq_lcmUpto]
  have h := checkLcmAux_spec 3500 0 (by decide) checkLcm3500 n hn
  simpa using h

/- #### Sylvester sequence for n > 3500 -/

private def syl : ℕ → ℕ
  | 0 => 2
  | n + 1 => syl n * (syl n - 1) + 1

private lemma syl_ge_two (i : ℕ) : 2 ≤ syl i := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp only [syl]
    have hsub : 1 ≤ syl i - 1 := by omega
    have : 2 ≤ syl i * (syl i - 1) := by nlinarith
    omega

private lemma syl_strictMono : StrictMono syl := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  simp only [syl]
  have h2 := syl_ge_two i
  have hsub : 1 ≤ syl i - 1 := by omega
  nlinarith

private lemma syl_ge_add_two (i : ℕ) : i + 2 ≤ syl i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have hlt : syl i < syl (i + 1) := syl_strictMono (Nat.lt_succ_self i)
    omega

private lemma syl_recip_sum (k : ℕ) :
    ∑ i ∈ range k, (1 : ℚ) / (syl i : ℚ) = 1 - 1 / ((syl k - 1 : ℕ) : ℚ) := by
  induction k with
  | zero =>
    simp [syl]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hk2 : 2 ≤ syl k := syl_ge_two k
    have h1 : ((syl k - 1 : ℕ) : ℚ) = (syl k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((syl (k + 1) - 1 : ℕ) : ℚ) = (syl k : ℚ) * ((syl k : ℚ) - 1) := by
      simp only [syl, Nat.add_sub_cancel]
      rw [Nat.cast_mul, h1]
    have hne1 : (syl k : ℚ) ≠ 0 := by exact_mod_cast (show syl k ≠ 0 by omega)
    have hne2 : (syl k : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (syl k : ℚ) := by exact_mod_cast hk2
      linarith
    rw [h1, h2]
    field_simp
    ring

private lemma syl_recip_sum_real (k : ℕ) :
    ∑ i ∈ range k, (1 : ℝ) / (syl i : ℝ) = 1 - 1 / ((syl k - 1 : ℕ) : ℝ) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (syl_recip_sum k)
  push_cast at h
  exact h

private lemma syl_div_sum_lt (k m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ range k, m / syl i < m := by
  have hq : ((∑ i ∈ range k, m / syl i : ℕ) : ℚ) < (m : ℚ) := by
    calc ((∑ i ∈ range k, m / syl i : ℕ) : ℚ)
        = ∑ i ∈ range k, ((m / syl i : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ ∑ i ∈ range k, (m : ℚ) / (syl i : ℚ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hpos : (0 : ℚ) < (syl i : ℚ) := by exact_mod_cast (show 0 < syl i by have := syl_ge_two i; omega)
          rw [le_div_iff₀ hpos]
          exact_mod_cast Nat.div_mul_le_self m (syl i)
      _ = (m : ℚ) * ∑ i ∈ range k, (1 : ℚ) / (syl i : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (m : ℚ) * (1 - 1 / ((syl k - 1 : ℕ) : ℚ)) := by rw [syl_recip_sum]
      _ < (m : ℚ) := by
          have hk2 := syl_ge_two k
          have hpos : (0 : ℚ) < ((syl k - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < syl k - 1 by omega)
          have hfrac : (0 : ℚ) < 1 / ((syl k - 1 : ℕ) : ℚ) := div_pos one_pos hpos
          have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
          nlinarith
  exact_mod_cast hq

private lemma syl_ge_five_bound (j : ℕ) :
    syl (j + 5) ≤ 2 ^ (syl (j + 5) / (100000 * 2 ^ j)) := by
  induction j with
  | zero =>
    have hval : syl 5 = 3263443 := by decide
    rw [hval]
    decide
  | succ j ih =>
    have hge : 3263443 ≤ syl (j + 5) := by
      have h5 : syl 5 = 3263443 := by decide
      rw [← h5]
      exact syl_strictMono.monotone (by omega)
    set x := syl (j + 5)
    have hnext : syl (j + 1 + 5) = x * (x - 1) + 1 := rfl
    rw [hnext]
    set q := x / (100000 * 2 ^ j)
    have hstep : 2 * q ≤ (x * (x - 1) + 1) / (100000 * 2 ^ (j + 1)) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have hqm : q * (100000 * 2 ^ j) ≤ x := Nat.div_mul_le_self x (100000 * 2 ^ j)
      have : 2 * q * (100000 * 2 ^ (j + 1)) = 4 * (q * (100000 * 2 ^ j)) := by ring
      rw [this]
      have hxsub : 4 ≤ x - 1 := by omega
      nlinarith
    calc x * (x - 1) + 1 ≤ x * x := by
          have hx1 : x = (x - 1) + 1 := by omega
          nlinarith
      _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul ih ih
      _ = 2 ^ (2 * q) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ ((x * (x - 1) + 1) / (100000 * 2 ^ (j + 1))) :=
          Nat.pow_le_pow_right (by decide) hstep

private lemma syl_ge_sq_bound (k : ℕ) (hk : 6 ≤ k) :
    20000 * k ^ 2 ≤ syl (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk6 : k = 5
    · subst hk6; decide
    · have hih := ih (by omega)
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub]
      simp only [syl]
      have hge : 3263443 ≤ syl (k - 1) := by
        have h5 : syl 5 = 3263443 := by decide
        rw [← h5]; exact syl_strictMono.monotone (by omega)
      have h4 : 4 ≤ syl (k - 1) - 1 := by omega
      have hmul : 4 * syl (k - 1) ≤ syl (k - 1) * (syl (k - 1) - 1) := by nlinarith
      nlinarith

private lemma base4_bound (n : ℕ) :
    (∏ i ∈ range 4, (syl i : ℝ) ^ (n / syl i)) ≤ (294 / 100 : ℝ) ^ n := by
  have h1806 : (∏ i ∈ range 4, (syl i : ℝ) ^ (n / syl i)) ^ 1806 ≤ ((294 / 100 : ℝ) ^ n) ^ 1806 := by
    have hprod : ∏ i ∈ range 4, (syl i : ℝ) ^ (n / syl i) =
        (2 : ℝ) ^ (n / 2) * (3 : ℝ) ^ (n / 3) * (7 : ℝ) ^ (n / 7) * (43 : ℝ) ^ (n / 43) := by
      simp [Finset.prod_range_succ, syl, mul_assoc]
    rw [hprod]
    have hc0 : 1806 * (n / 2) ≤ 903 * n := by omega
    have hc1 : 1806 * (n / 3) ≤ 602 * n := by omega
    have hc2 : 1806 * (n / 7) ≤ 258 * n := by omega
    have hc3 : 1806 * (n / 43) ≤ 42 * n := by omega
    have hpow :
        ((2 : ℝ) ^ (n / 2) * (3 : ℝ) ^ (n / 3) * (7 : ℝ) ^ (n / 7) * (43 : ℝ) ^ (n / 43)) ^ 1806 ≤
        ((2 : ℝ) ^ 903 * (3 : ℝ) ^ 602 * (7 : ℝ) ^ 258 * (43 : ℝ) ^ 42) ^ n := by
      simp only [mul_pow, ← pow_mul]
      refine mul_le_mul (mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by positivity)) ?_ (by positivity) (by positivity)) ?_ (by positivity) (by positivity)
      · exact pow_le_pow_right₀ (by norm_num) (by omega)
      · exact pow_le_pow_right₀ (by norm_num) (by omega)
      · exact pow_le_pow_right₀ (by norm_num) (by omega)
      · exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hconst : (2 : ℝ) ^ 903 * (3 : ℝ) ^ 602 * (7 : ℝ) ^ 258 * (43 : ℝ) ^ 42 ≤ (294 / 100 : ℝ) ^ 1806 := by
      have hnat : (2 ^ 903 * 3 ^ 602 * 7 ^ 258 * 43 ^ 42) * 100 ^ 1806 ≤ 294 ^ 1806 := by decide +kernel
      have hreal : ((2 : ℝ) ^ 903 * (3 : ℝ) ^ 602 * (7 : ℝ) ^ 258 * (43 : ℝ) ^ 42) * (100 : ℝ) ^ 1806 ≤ (294 : ℝ) ^ 1806 := by
        exact_mod_cast hnat
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact hreal
    calc ((2 : ℝ) ^ (n / 2) * (3 : ℝ) ^ (n / 3) * (7 : ℝ) ^ (n / 7) * (43 : ℝ) ^ (n / 43)) ^ 1806
        ≤ ((2 : ℝ) ^ 903 * (3 : ℝ) ^ 602 * (7 : ℝ) ^ 258 * (43 : ℝ) ^ 42) ^ n := hpow
      _ ≤ ((294 / 100 : ℝ) ^ 1806) ^ n := pow_le_pow_left₀ (by positivity) hconst n
      _ = ((294 / 100 : ℝ) ^ n) ^ 1806 := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact le_of_pow_le_pow_left₀ (by decide : 1806 ≠ 0) (by positivity) h1806

private lemma base_syl4_bound (n : ℕ) :
    (syl 4 : ℝ) ^ (n / syl 4) ≤ (1005 / 1000 : ℝ) ^ n := by
  have hs4 : syl 4 = 1807 := by decide
  rw [hs4]
  have h1807 : ((1807 : ℝ) ^ (n / 1807)) ^ 1807 ≤ ((1005 / 1000 : ℝ) ^ n) ^ 1807 := by
    have hconst : (1807 : ℝ) ≤ (1005 / 1000 : ℝ) ^ 1807 := by
      have h100 : (16 / 10 : ℝ) ≤ (1005 / 1000 : ℝ) ^ 100 := by norm_num
      have h18 : (1807 : ℝ) ≤ (16 / 10 : ℝ) ^ 18 := by norm_num
      have h1800 : (1807 : ℝ) ≤ (1005 / 1000 : ℝ) ^ 1800 := by
        calc (1807 : ℝ) ≤ (16 / 10 : ℝ) ^ 18 := h18
          _ ≤ ((1005 / 1000 : ℝ) ^ 100) ^ 18 := pow_le_pow_left₀ (by norm_num) h100 18
          _ = (1005 / 1000 : ℝ) ^ 1800 := by rw [← pow_mul]
      calc (1807 : ℝ) ≤ (1005 / 1000 : ℝ) ^ 1800 := h1800
        _ ≤ (1005 / 1000 : ℝ) ^ 1807 := pow_le_pow_right₀ (by norm_num) (by decide)
    calc ((1807 : ℝ) ^ (n / 1807)) ^ 1807
        = (1807 : ℝ) ^ ((n / 1807) * 1807) := by rw [← pow_mul]
      _ ≤ (1807 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self n 1807)
      _ ≤ ((1005 / 1000 : ℝ) ^ 1807) ^ n := pow_le_pow_left₀ (by norm_num) hconst n
      _ = ((1005 / 1000 : ℝ) ^ n) ^ 1807 := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact le_of_pow_le_pow_left₀ (by decide : 1807 ≠ 0) (by positivity) h1807

private lemma tail_syl_bound (n k : ℕ) (hk : 5 ≤ k) :
    (∏ i ∈ Ico 5 k, (syl i : ℝ) ^ (n / syl i)) ≤ (10001 / 10000 : ℝ) ^ n := by
  have hnat : (∏ i ∈ Ico 5 k, syl i ^ (n / syl i)) ≤ 2 ^ (n / 50000) := by
    have hstep1 : ∀ i ∈ Ico 5 k, syl i ^ (n / syl i) ≤ 2 ^ (n / (100000 * 2 ^ (i - 5))) := by
      intro i hi
      simp only [mem_Ico] at hi
      have hsub : i - 5 + 5 = i := by omega
      have hb := syl_ge_five_bound (i - 5)
      rw [hsub] at hb
      calc syl i ^ (n / syl i)
          ≤ (2 ^ (syl i / (100000 * 2 ^ (i - 5)))) ^ (n / syl i) := Nat.pow_le_pow_left hb _
        _ = 2 ^ ((syl i / (100000 * 2 ^ (i - 5))) * (n / syl i)) := by rw [← pow_mul]
        _ ≤ 2 ^ (n / (100000 * 2 ^ (i - 5))) := by
            refine Nat.pow_le_pow_right (by decide) ?_
            rw [Nat.le_div_iff_mul_le (by positivity)]
            have h1 : (syl i / (100000 * 2 ^ (i - 5))) * (100000 * 2 ^ (i - 5)) ≤ syl i :=
              Nat.div_mul_le_self _ _
            have h2 : (n / syl i) * syl i ≤ n := Nat.div_mul_le_self _ _
            calc (syl i / (100000 * 2 ^ (i - 5))) * (n / syl i) * (100000 * 2 ^ (i - 5))
                = ((syl i / (100000 * 2 ^ (i - 5))) * (100000 * 2 ^ (i - 5))) * (n / syl i) := by ring
              _ ≤ syl i * (n / syl i) := Nat.mul_le_mul_right _ h1
              _ = (n / syl i) * syl i := mul_comm _ _
              _ ≤ n := h2
    have hprod : (∏ i ∈ Ico 5 k, syl i ^ (n / syl i)) ≤
        2 ^ (∑ i ∈ Ico 5 k, n / (100000 * 2 ^ (i - 5))) := by
      calc (∏ i ∈ Ico 5 k, syl i ^ (n / syl i))
          ≤ ∏ i ∈ Ico 5 k, 2 ^ (n / (100000 * 2 ^ (i - 5))) := Finset.prod_le_prod' hstep1
        _ = 2 ^ (∑ i ∈ Ico 5 k, n / (100000 * 2 ^ (i - 5))) := by rw [Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ i ∈ Ico 5 k, n / (100000 * 2 ^ (i - 5)) ≤ n / 50000 := by
      have hq : ((∑ i ∈ Ico 5 k, n / (100000 * 2 ^ (i - 5)) : ℕ) : ℚ) ≤ (n : ℚ) / 50000 := by
        have hgeom : ∀ m : ℕ, ∑ j ∈ range m, ((1 / 2 : ℚ) ^ j) ≤ 2 := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have hsum_eq : ∑ j ∈ range (m + 1), (1 / 2 : ℚ) ^ j = 2 - (1 / 2 : ℚ) ^ m := by
              clear ih
              induction m with
              | zero => norm_num
              | succ m ih' =>
                rw [Finset.sum_range_succ, ih']
                ring
            rw [hsum_eq]
            have : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ m := by positivity
            linarith
        calc ((∑ i ∈ Ico 5 k, n / (100000 * 2 ^ (i - 5)) : ℕ) : ℚ)
            = ∑ i ∈ Ico 5 k, ((n / (100000 * 2 ^ (i - 5)) : ℕ) : ℚ) := by push_cast; rfl
          _ ≤ ∑ i ∈ Ico 5 k, (n : ℚ) / ((100000 * 2 ^ (i - 5) : ℕ) : ℚ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self n (100000 * 2 ^ (i - 5))
          _ = ((n : ℚ) / 100000) * ∑ j ∈ range (k - 5), (1 / 2 : ℚ) ^ j := by
              have hshift : ∑ i ∈ Ico 5 k, (n : ℚ) / ((100000 * 2 ^ (i - 5) : ℕ) : ℚ) =
                  ∑ j ∈ range (k - 5), (n : ℚ) / ((100000 * 2 ^ j : ℕ) : ℚ) := by
                refine Finset.sum_bij (fun i _ => i - 5) ?_ ?_ ?_ ?_
                · intro i hi; simp only [mem_Ico, mem_range] at hi ⊢; omega
                · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Ico] at hi₁ hi₂; omega
                · intro j hj; simp only [mem_range] at hj
                  exact ⟨j + 5, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro i _; rfl
              rw [hshift, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              push_cast
              rw [div_pow, one_pow]
              ring
          _ ≤ ((n : ℚ) / 100000) * 2 := by
              gcongr; exact hgeom (k - 5)
          _ = (n : ℚ) / 50000 := by ring
      have hmul : (∑ i ∈ Ico 5 k, n / (100000 * 2 ^ (i - 5))) * 50000 ≤ n := by
        have hq' : ((∑ i ∈ Ico 5 k, n / (100000 * 2 ^ (i - 5)) : ℕ) : ℚ) * 50000 ≤ (n : ℚ) := by
          linarith
        exact_mod_cast hq'
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 50000)).mpr hmul
    exact le_trans hprod (Nat.pow_le_pow_right (by decide) hsum)
  have hreal : (∏ i ∈ Ico 5 k, (syl i : ℝ) ^ (n / syl i)) ≤ (2 : ℝ) ^ (n / 50000) := by
    exact_mod_cast hnat
  have h50000 : ((2 : ℝ) ^ (n / 50000)) ^ 50000 ≤ ((10001 / 10000 : ℝ) ^ n) ^ 50000 := by
    have h2le : (2 : ℝ) ≤ (10001 / 10000 : ℝ) ^ 50000 := by
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 10000 by norm_num) 50000
      have hrew : (1 : ℝ) + 1 / 10000 = 10001 / 10000 := by norm_num
      rw [hrew] at hb
      norm_num at hb
      linarith
    calc ((2 : ℝ) ^ (n / 50000)) ^ 50000
        = (2 : ℝ) ^ ((n / 50000) * 50000) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self n 50000)
      _ ≤ ((10001 / 10000 : ℝ) ^ 50000) ^ n := pow_le_pow_left₀ (by norm_num) h2le n
      _ = ((10001 / 10000 : ℝ) ^ n) ^ 50000 := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact le_trans hreal (le_of_pow_le_pow_left₀ (by decide : 50000 ≠ 0) (by positivity) h50000)

private lemma lcmInterval_zero_le_large {n : ℕ} (hn : 3500 < n) :
    Finset.lcmInterval 0 n ≤ 3 ^ (n + 1) := by
  have hex : ∃ k, n < syl k := ⟨n, by have := syl_ge_add_two n; omega⟩
  classical
  set k := Nat.find hex
  have hk_gt : n < syl k := Nat.find_spec hex
  have hk_min : ∀ i < k, syl i ≤ n := fun i hi => le_of_not_gt (Nat.find_min hex hi)
  have hk5 : 5 ≤ k := by
    by_contra hlt
    have hk4 : k ≤ 4 := by omega
    have : syl k ≤ syl 4 := syl_strictMono.monotone hk4
    have h4 : syl 4 = 1807 := by decide
    omega
  set c : ℕ → ℕ := fun i => n / syl i
  have hsum_lt : ∑ i ∈ range k, c i < n := syl_div_sum_lt k n (by omega)
  set r : ℕ := n - ∑ i ∈ range k, c i
  have hr_pos : 1 ≤ r := by omega
  set f : Fin (k + 1) → ℕ := Fin.snoc (fun i : Fin k => c i.1) r
  have hf_sum : ∑ i : Fin (k + 1), f i = n := by
    rw [Fin.sum_univ_castSucc]
    simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.sum_univ_eq_sum_range c k]
    omega
  have hf_prod_fac : ∏ i : Fin (k + 1), Nat.factorial (f i) = (∏ i ∈ range k, Nat.factorial (c i)) * Nat.factorial r := by
    rw [Fin.prod_univ_castSucc]
    simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.prod_univ_eq_prod_range (fun i => Nat.factorial (c i)) k]
  set C : ℕ := Nat.multinomial univ f * Nat.factorial r
  have hC_mul : C * (∏ i ∈ range k, Nat.factorial (c i)) = Nat.factorial n := by
    have hspec := Nat.multinomial_spec univ f
    rw [hf_sum, hf_prod_fac] at hspec
    dsimp only [C]
    linarith
  have hC_pos : 0 < C := by
    by_contra h0
    have hC0 : C = 0 := by omega
    rw [hC0, zero_mul] at hC_mul
    exact Nat.factorial_ne_zero n hC_mul.symm
  -- Step A: Finset.lcmInterval 0 n ∣ C
  have hdvd : Finset.lcmInterval 0 n ∣ C := by
    have hLpos := lcmInterval_pos 0 n
    rw [← Nat.factorization_le_iff_dvd (ne_of_gt hLpos) (ne_of_gt hC_pos)]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      set b : ℕ := n + 1
      have hnb : n < p ^ b := by
        calc n < 2 ^ n := Nat.lt_two_pow_self
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
          _ ≤ p ^ b := Nat.pow_le_pow_left hp.two_le b
      have hfac_eq : ∀ m : ℕ, m ≤ n → (Nat.factorial m).factorization p = ∑ j ∈ Ico 1 b, m / p ^ j := by
        intro m hm
        rw [Nat.factorization_def _ hp]
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · exact padicValNat_factorial (Nat.log_lt_of_lt_pow hm0 (lt_of_le_of_lt hm hnb))
      have hC_fac : C.factorization p + ∑ i ∈ range k, (Nat.factorial (c i)).factorization p = (Nat.factorial n).factorization p := by
        have hprod_ne : (∏ i ∈ range k, Nat.factorial (c i)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (c i)
        have h := congrArg (fun x => x.factorization p) hC_mul
        rw [Nat.factorization_mul (ne_of_gt hC_pos) hprod_ne, Finsupp.add_apply,
            Nat.factorization_prod (fun i _ => Nat.factorial_ne_zero (c i)),
            Finsupp.finsetSum_apply] at h
        exact h
      have hL_fac : (Finset.lcmInterval 0 n).factorization p =
          ∑ j ∈ Ico 1 b, (if p ^ j ≤ n then 1 else 0) := by
        have hLE : (Finset.lcmInterval 0 n).factorization p ≤ n := by
          by_contra hgt
          push Not at hgt
          have hhd : p ^ (n + 1) ∣ Finset.lcmInterval 0 n :=
            (hp.pow_dvd_iff_le_factorization (ne_of_gt hLpos)).mpr (by omega)
          rw [prime_pow_dvd_lcmInterval_iff hp] at hhd
          rcases hhd with h0 | ⟨i, hi, hid⟩
          · omega
          · simp only [mem_Ioc] at hi
            rw [Nat.zero_add] at hid
            have hle_i := Nat.le_of_dvd hi.1 hid
            dsimp only [b] at hnb
            omega
        rw [nat_le_eq_sum_ind hLE]
        have hIcc : Icc 1 n = Ico 1 b := by ext j; simp only [mem_Icc, mem_Ico]; omega
        rw [hIcc]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
        have hiff : j ≤ (Finset.lcmInterval 0 n).factorization p ↔ p ^ j ≤ n := by
          rw [← hp.pow_dvd_iff_le_factorization (ne_of_gt hLpos), prime_pow_dvd_lcmInterval_iff hp]
          simp only [show j ≠ 0 by omega, false_or, Nat.zero_add, mem_Ioc]
          constructor
          · rintro ⟨i, ⟨hi0, hin⟩, hd⟩; exact le_trans (Nat.le_of_dvd hi0 hd) hin
          · intro hle; exact ⟨p ^ j, ⟨Nat.pow_pos hp.pos, hle⟩, dvd_refl _⟩
        simp only [hiff]
      have hsum_ci : ∑ i ∈ range k, (Nat.factorial (c i)).factorization p =
          ∑ j ∈ Ico 1 b, ∑ i ∈ range k, (n / p ^ j) / syl i := by
        have h1 : ∀ i ∈ range k, (Nat.factorial (c i)).factorization p = ∑ j ∈ Ico 1 b, (c i) / p ^ j :=
          fun i _ => hfac_eq (c i) (Nat.div_le_self n (syl i))
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        dsimp only [c]
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
      rw [hfac_eq n (le_refl n), hsum_ci] at hC_fac
      rw [hL_fac]
      have hterm : ∑ j ∈ Ico 1 b, (if p ^ j ≤ n then 1 else 0) +
          ∑ j ∈ Ico 1 b, ∑ i ∈ range k, (n / p ^ j) / syl i ≤
          ∑ j ∈ Ico 1 b, n / p ^ j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hle : p ^ j ≤ n
        · rw [if_pos hle]
          have hm : 1 ≤ n / p ^ j := Nat.div_pos hle (Nat.pow_pos hp.pos)
          have hlt := syl_div_sum_lt k (n / p ^ j) hm
          omega
        · rw [if_neg hle, zero_add]
          have h0 : n / p ^ j = 0 := Nat.div_eq_of_lt (by omega)
          simp [h0]
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hL_le_C : Finset.lcmInterval 0 n ≤ C := Nat.le_of_dvd hC_pos hdvd
  -- Step B: (C : ℝ) ≤ 3 ^ (n + 1)
  have hC_le : (C : ℝ) ≤ (3 : ℝ) ^ (n + 1) := by
    set x : Fin (k + 1) → ℝ :=
      Fin.snoc (fun i : Fin k => (199 / 200 : ℝ) / (syl i.1 : ℝ))
               (1 / 200 + (199 / 200 : ℝ) / ((syl k - 1 : ℕ) : ℝ))
    have hx_pos : ∀ i : Fin (k + 1), 0 < x i := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [x, Fin.snoc_last]
        have hk2 := syl_ge_two k
        have : (0 : ℝ) < ((syl k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < syl k - 1 by omega)
        positivity
      · simp only [x, Fin.snoc_castSucc]
        have : (0 : ℝ) < (syl j.1 : ℝ) := by exact_mod_cast (show 0 < syl j.1 by have := syl_ge_two j.1; omega)
        positivity
    have hx_sum : ∑ i : Fin (k + 1), x i = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp only [x, Fin.snoc_castSucc, Fin.snoc_last]
      rw [Fin.sum_univ_eq_sum_range (fun i => (199 / 200 : ℝ) / (syl i : ℝ)) k]
      have hpull : ∑ i ∈ range k, (199 / 200 : ℝ) / (syl i : ℝ) =
          (199 / 200 : ℝ) * ∑ i ∈ range k, (1 : ℝ) / (syl i : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, syl_recip_sum_real]
      ring
    have hmult_le : (Nat.multinomial univ f : ℝ) * ∏ i : Fin (k + 1), x i ^ f i ≤ 1 := by
      have h1 : (1 : ℝ) = (∑ i : Fin (k + 1), x i) ^ n := by rw [hx_sum, one_pow]
      rw [h1, Finset.sum_pow_eq_sum_piAntidiag]
      have hf_mem : f ∈ (univ : Finset (Fin (k + 1))).piAntidiag n := by
        rw [Finset.mem_piAntidiag]
        exact ⟨hf_sum, fun i _ => mem_univ i⟩
      exact Finset.single_le_sum
        (f := fun g => (Nat.multinomial univ g : ℝ) * ∏ i : Fin (k + 1), x i ^ g i)
        (fun g _ => mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hx_pos i)) _))
        hf_mem
    have hprod_x : ∏ i : Fin (k + 1), x i ^ f i =
        (∏ i ∈ range k, ((199 / 200 : ℝ) / (syl i : ℝ)) ^ (c i)) *
        (1 / 200 + (199 / 200 : ℝ) / ((syl k - 1 : ℕ) : ℝ)) ^ r := by
      rw [Fin.prod_univ_castSucc]
      simp only [x, f, Fin.snoc_castSucc, Fin.snoc_last]
      rw [Fin.prod_univ_eq_prod_range (fun i => ((199 / 200 : ℝ) / (syl i : ℝ)) ^ (c i)) k]
    have hprod_x_ge : (∏ i ∈ range k, ((199 / 200 : ℝ) / (syl i : ℝ)) ^ (c i)) * (1 / 200 : ℝ) ^ r ≤
        ∏ i : Fin (k + 1), x i ^ f i := by
      rw [hprod_x]
      gcongr
      have hk2 := syl_ge_two k
      have : (0 : ℝ) ≤ (199 / 200 : ℝ) / ((syl k - 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) < ((syl k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < syl k - 1 by omega)
        positivity
      linarith
    have hmult_ub : (Nat.multinomial univ f : ℝ) ≤
        (∏ i ∈ range k, ((200 / 199 : ℝ) * (syl i : ℝ)) ^ (c i)) * (200 : ℝ) ^ r := by
      have hpos : 0 < (∏ i ∈ range k, ((199 / 200 : ℝ) / (syl i : ℝ)) ^ (c i)) * (1 / 200 : ℝ) ^ r := by
        refine mul_pos (Finset.prod_pos fun i _ => ?_) (by positivity)
        have : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast (show 0 < syl i by have := syl_ge_two i; omega)
        positivity
      have hle1 : (Nat.multinomial univ f : ℝ) *
          ((∏ i ∈ range k, ((199 / 200 : ℝ) / (syl i : ℝ)) ^ (c i)) * (1 / 200 : ℝ) ^ r) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left hprod_x_ge (Nat.cast_nonneg _)) hmult_le
      have hinv : ((∏ i ∈ range k, ((199 / 200 : ℝ) / (syl i : ℝ)) ^ (c i)) * (1 / 200 : ℝ) ^ r) *
          ((∏ i ∈ range k, ((200 / 199 : ℝ) * (syl i : ℝ)) ^ (c i)) * (200 : ℝ) ^ r) = 1 := by
        have h1 : (∏ i ∈ range k, ((199 / 200 : ℝ) / (syl i : ℝ)) ^ (c i)) *
            (∏ i ∈ range k, ((200 / 199 : ℝ) * (syl i : ℝ)) ^ (c i)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun i _ => ?_
          rw [← mul_pow]
          have hs : (syl i : ℝ) ≠ 0 := by exact_mod_cast (show syl i ≠ 0 by have := syl_ge_two i; omega)
          have : ((199 / 200 : ℝ) / (syl i : ℝ)) * ((200 / 199 : ℝ) * (syl i : ℝ)) = 1 := by
            field_simp
          rw [this, one_pow]
        have h2 : (1 / 200 : ℝ) ^ r * (200 : ℝ) ^ r = 1 := by
          rw [← mul_pow]; norm_num
        calc ((∏ i ∈ range k, ((199 / 200 : ℝ) / (syl i : ℝ)) ^ (c i)) * (1 / 200 : ℝ) ^ r) *
              ((∏ i ∈ range k, ((200 / 199 : ℝ) * (syl i : ℝ)) ^ (c i)) * (200 : ℝ) ^ r)
            = ((∏ i ∈ range k, ((199 / 200 : ℝ) / (syl i : ℝ)) ^ (c i)) *
               (∏ i ∈ range k, ((200 / 199 : ℝ) * (syl i : ℝ)) ^ (c i))) *
              ((1 / 200 : ℝ) ^ r * (200 : ℝ) ^ r) := by ring
          _ = 1 * 1 := by rw [h1, h2]
          _ = 1 := one_mul 1
      have hmul := mul_le_mul_of_nonneg_right hle1
        (show (0 : ℝ) ≤ (∏ i ∈ range k, ((200 / 199 : ℝ) * (syl i : ℝ)) ^ (c i)) * (200 : ℝ) ^ r by positivity)
      rw [mul_assoc, hinv, mul_one, one_mul] at hmul
      exact hmul
    -- Bound r ≤ k
    have hr_le_k : r ≤ k := by
      have hreal : (r : ℝ) < (k : ℝ) + 1 := by
        have hsum_ge : (n : ℝ) - 1 < (∑ i ∈ range k, (c i : ℝ)) + (k : ℝ) := by
          have h1 : ∀ i ∈ range k, (n : ℝ) / (syl i : ℝ) < (c i : ℝ) + 1 := by
            intro i _
            have hspos : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast (show 0 < syl i by have := syl_ge_two i; omega)
            rw [div_lt_iff₀ hspos]
            have hnat : n < (n / syl i + 1) * syl i := by
              have := Nat.div_add_mod n (syl i)
              have := Nat.mod_lt n (show 0 < syl i by have := syl_ge_two i; omega)
              nlinarith
            exact_mod_cast hnat
          have hsum1 : ∑ i ∈ range k, (n : ℝ) / (syl i : ℝ) < ∑ i ∈ range k, ((c i : ℝ) + 1) :=
            Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by omega)⟩ h1
          have hsum2 : ∑ i ∈ range k, ((c i : ℝ) + 1) = (∑ i ∈ range k, (c i : ℝ)) + (k : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          have hsum3 : ∑ i ∈ range k, (n : ℝ) / (syl i : ℝ) =
              (n : ℝ) * (1 - 1 / ((syl k - 1 : ℕ) : ℝ)) := by
            have : ∑ i ∈ range k, (n : ℝ) / (syl i : ℝ) = (n : ℝ) * ∑ i ∈ range k, (1 : ℝ) / (syl i : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [this, syl_recip_sum_real]
          have hfrac : (n : ℝ) / ((syl k - 1 : ℕ) : ℝ) ≤ 1 := by
            have hpos : (0 : ℝ) < ((syl k - 1 : ℕ) : ℝ) := by
              have := syl_ge_two k; exact_mod_cast (show 0 < syl k - 1 by omega)
            rw [div_le_one hpos]
            exact_mod_cast (show n ≤ syl k - 1 by omega)
          have hrew : (n : ℝ) * (1 - 1 / ((syl k - 1 : ℕ) : ℝ)) =
              (n : ℝ) - (n : ℝ) / ((syl k - 1 : ℕ) : ℝ) := by ring
          linarith
        have hr_eq : (r : ℝ) = (n : ℝ) - ∑ i ∈ range k, (c i : ℝ) := by
          have : (r : ℝ) + ∑ i ∈ range k, (c i : ℝ) = (n : ℝ) := by
            exact_mod_cast (show r + ∑ i ∈ range k, c i = n by omega)
          linarith
        linarith
      have : r < k + 1 := by exact_mod_cast hreal
      omega
    -- Bound main product ≤ (297 / 100) ^ n
    have hmain_prod : ∏ i ∈ range k, ((200 / 199 : ℝ) * (syl i : ℝ)) ^ (c i) ≤ (297 / 100 : ℝ) ^ n := by
      have hsplit1 : ∏ i ∈ range k, ((200 / 199 : ℝ) * (syl i : ℝ)) ^ (c i) =
          (∏ i ∈ range k, (200 / 199 : ℝ) ^ (c i)) * (∏ i ∈ range k, (syl i : ℝ) ^ (c i)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => mul_pow _ _ _
      rw [hsplit1]
      have hfactor_eps : ∏ i ∈ range k, (200 / 199 : ℝ) ^ (c i) ≤ (200 / 199 : ℝ) ^ n := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ (by norm_num) (le_of_lt hsum_lt)
      have hsplit_syl : ∏ i ∈ range k, (syl i : ℝ) ^ (c i) =
          (∏ i ∈ range 4, (syl i : ℝ) ^ (c i)) * (syl 4 : ℝ) ^ (c 4) *
          (∏ i ∈ Ico 5 k, (syl i : ℝ) ^ (c i)) := by
        have h1 : range k = range 5 ∪ Ico 5 k := by
          ext i; simp only [mem_range, mem_union, mem_Ico]; omega
        have hdisj : Disjoint (range 5) (Ico 5 k) := by
          rw [Finset.disjoint_left]; intro i hi; simp only [mem_range, mem_Ico] at hi ⊢; omega
        rw [h1, Finset.prod_union hdisj, Finset.prod_range_succ]
      rw [hsplit_syl]
      have hb4 := base4_bound n
      have hbs4 := base_syl4_bound n
      have hbtail := tail_syl_bound n k hk5
      calc (∏ i ∈ range k, (200 / 199 : ℝ) ^ (c i)) *
            ((∏ i ∈ range 4, (syl i : ℝ) ^ (c i)) * (syl 4 : ℝ) ^ (c 4) *
             (∏ i ∈ Ico 5 k, (syl i : ℝ) ^ (c i)))
          ≤ (200 / 199 : ℝ) ^ n * ((294 / 100 : ℝ) ^ n * (1005 / 1000 : ℝ) ^ n * (10001 / 10000 : ℝ) ^ n) := by
            gcongr
        _ = ((200 / 199 : ℝ) * (294 / 100) * (1005 / 1000) * (10001 / 10000)) ^ n := by
            simp only [mul_pow]; ring
        _ ≤ (297 / 100 : ℝ) ^ n := by
            refine pow_le_pow_left₀ (by positivity) (by norm_num) n
    -- Bound (200 : ℝ) ^ r * (r! : ℝ) ≤ 3 * (100 / 99 : ℝ) ^ n
    have hrem_bound : (200 : ℝ) ^ r * (Nat.factorial r : ℝ) ≤ 3 * (100 / 99 : ℝ) ^ n := by
      have hrfac : (Nat.factorial r : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_le hr_le_k
      have h200r : (200 : ℝ) ^ r ≤ (200 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hr_le_k
      by_cases hk5eq : k = 5
      · rw [hk5eq] at hrfac h200r
        have hsmall : (200 : ℝ) ^ 5 * ((Nat.factorial 5) : ℝ) ≤ 3 * (100 / 99 : ℝ) ^ 3500 := by
          have h100' : (27 / 10 : ℝ) ≤ (100 / 99 : ℝ) ^ 100 := by norm_num
          have h3500' : (27 / 10 : ℝ) ^ 35 ≤ (100 / 99 : ℝ) ^ 3500 := by
            calc (27 / 10 : ℝ) ^ 35 ≤ ((100 / 99 : ℝ) ^ 100) ^ 35 := pow_le_pow_left₀ (by norm_num) h100' 35
              _ = (100 / 99 : ℝ) ^ 3500 := by rw [← pow_mul]
          have hnum : (200 : ℝ) ^ 5 * ((Nat.factorial 5) : ℝ) ≤ 3 * (27 / 10 : ℝ) ^ 35 := by
            norm_num [Nat.factorial]
          exact le_trans hnum (mul_le_mul_of_nonneg_left h3500' (by norm_num))
        calc (200 : ℝ) ^ r * (Nat.factorial r : ℝ)
            ≤ (200 : ℝ) ^ 5 * ((Nat.factorial 5) : ℝ) := by gcongr
          _ ≤ 3 * (100 / 99 : ℝ) ^ 3500 := hsmall
          _ ≤ 3 * (100 / 99 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
      · have hk6 : 6 ≤ k := by omega
        have hn_ge : syl (k - 1) ≤ n := hk_min (k - 1) (by omega)
        have hsq := syl_ge_sq_bound k hk6
        have hfac_le : Nat.factorial k ≤ k ^ k := Nat.factorial_le_pow k
        have hnat_ub : 200 ^ k * Nat.factorial k ≤ 2 ^ (n / 100) := by
          have h1 : 200 ^ k * Nat.factorial k ≤ (200 * k) ^ k := by
            rw [mul_pow]; exact Nat.mul_le_mul_left _ hfac_le
          have h2 : 200 * k ≤ 2 ^ (200 * k) := le_of_lt Nat.lt_two_pow_self
          have h3 : (200 * k) ^ k ≤ 2 ^ (200 * k ^ 2) := by
            calc (200 * k) ^ k ≤ (2 ^ (200 * k)) ^ k := Nat.pow_le_pow_left h2 k
              _ = 2 ^ (200 * k * k) := by rw [← pow_mul]
              _ = 2 ^ (200 * k ^ 2) := by ring_nf
          have h4 : 200 * k ^ 2 ≤ n / 100 := by omega
          exact le_trans h1 (le_trans h3 (Nat.pow_le_pow_right (by decide) h4))
        have h100 : (2 : ℝ) ≤ (100 / 99 : ℝ) ^ 100 := by
          have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 99 by norm_num) 100
          have hrew : (1 : ℝ) + 1 / 99 = 100 / 99 := by norm_num
          rw [hrew] at hb
          linarith
        have h2pow : (2 : ℝ) ^ (n / 100) ≤ (100 / 99 : ℝ) ^ n := by
          calc (2 : ℝ) ^ (n / 100)
              ≤ ((100 / 99 : ℝ) ^ 100) ^ (n / 100) := pow_le_pow_left₀ (by norm_num) h100 _
            _ = (100 / 99 : ℝ) ^ (100 * (n / 100)) := by rw [← pow_mul]
            _ ≤ (100 / 99 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le n 100)
        have hcast : (200 : ℝ) ^ k * (Nat.factorial k : ℝ) ≤ (2 : ℝ) ^ (n / 100) := by exact_mod_cast hnat_ub
        calc (200 : ℝ) ^ r * (Nat.factorial r : ℝ)
            ≤ (200 : ℝ) ^ k * (Nat.factorial k : ℝ) := by gcongr
          _ ≤ (2 : ℝ) ^ (n / 100) := hcast
          _ ≤ (100 / 99 : ℝ) ^ n := h2pow
          _ ≤ 3 * (100 / 99 : ℝ) ^ n := by linarith [pow_pos (show (0 : ℝ) < 100 / 99 by norm_num) n]
    calc (C : ℝ)
        = (Nat.multinomial univ f : ℝ) * (Nat.factorial r : ℝ) := by push_cast [C]; rfl
      _ ≤ ((∏ i ∈ range k, ((200 / 199 : ℝ) * (syl i : ℝ)) ^ (c i)) * (200 : ℝ) ^ r) * (Nat.factorial r : ℝ) := by
          gcongr
      _ = (∏ i ∈ range k, ((200 / 199 : ℝ) * (syl i : ℝ)) ^ (c i)) * ((200 : ℝ) ^ r * (Nat.factorial r : ℝ)) := by ring
      _ ≤ (297 / 100 : ℝ) ^ n * (3 * (100 / 99 : ℝ) ^ n) := by gcongr
      _ = 3 * ((297 / 100 : ℝ) * (100 / 99)) ^ n := by rw [mul_pow]; ring
      _ = 3 * (3 : ℝ) ^ n := by norm_num
      _ = (3 : ℝ) ^ (n + 1) := by rw [pow_succ, mul_comm]
  have hC_nat : C ≤ 3 ^ (n + 1) := by exact_mod_cast hC_le
  exact le_trans hL_le_C hC_nat

private lemma lcmInterval_zero_le_three_pow_succ (n : ℕ) :
    Finset.lcmInterval 0 n ≤ 3 ^ (n + 1) := by
  by_cases hn : n ≤ 3500
  · exact lcmInterval_zero_le_small hn
  · exact lcmInterval_zero_le_large (by omega)

end OMA677H3

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R1.H3 := by
  intro m n k hk hmn hr3 heq
  have hdvd := OMA677H3.prod_dvd_prod_mul_lcmInterval (by omega) heq
  have hPn_pos : 0 < ∏ i ∈ Finset.Ioc 0 k, (n + i) :=
    Finset.prod_pos fun i hi => by simp only [Finset.mem_Ioc] at hi; omega
  have hM_pos : 0 < Finset.lcmInterval 0 (k - 1) :=
    OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R1.lcmInterval_pos 0 (k - 1)
  have hle : (∏ i ∈ Finset.Ioc 0 k, (m + i)) ≤
      (∏ i ∈ Finset.Ioc 0 k, (n + i)) * Finset.lcmInterval 0 (k - 1) :=
    Nat.le_of_dvd (Nat.mul_pos hPn_pos hM_pos) hdvd
  have hM_le : Finset.lcmInterval 0 (k - 1) ≤ 3 ^ k := by
    have h := OMA677H3.lcmInterval_zero_le_three_pow_succ (k - 1)
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hlt := OMA677H3.three_pow_mul_prod_lt_prod (by omega) hr3
  have hle2 : (∏ i ∈ Finset.Ioc 0 k, (m + i)) ≤ (∏ i ∈ Finset.Ioc 0 k, (n + i)) * 3 ^ k :=
    le_trans hle (Nat.mul_le_mul_left _ hM_le)
  rw [mul_comm] at hle2
  omega

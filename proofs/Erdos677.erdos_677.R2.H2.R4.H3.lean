import OMAReductions.R_Erdos677_erdos_677_R2_H2_R4
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-
Elementary proof of the Hanson ratio-ceiling regime of Erdos 677 (3*(n + k) <= m + k):
1. Using the defect-valuation formula, lcmInterval m k = lcmInterval n k forces
   prod_{i=1}^k (m + i) | prod_{i=1}^k (n + i) * lcmInterval 0 (k - 1).
2. Since 3*(n + k) <= m + k, we have 3^k * prod (n + i) <= prod (m + i), forcing
   3^k <= lcmInterval 0 (k - 1).
3. Hanson's 1972 theorem (Sylvester-sequence multinomial for n > 4096, plus binary-tree
   kernel check for 1 <= n <= 4096) proves lcmInterval 0 n < 3^n for all n >= 1,
   contradicting 3^k <= lcmInterval 0 (k - 1).
-/

namespace OMA.Hanson677

open Finset

/- Section 1: Binary-tree check of lcm(1..n) < 3^n for 1 <= n <= 4096 -/

private lemma lcmInterval_zero_succ (n : ℕ) :
    Finset.lcmInterval 0 (n + 1) = Nat.lcm (Finset.lcmInterval 0 n) (n + 1) := by
  unfold Finset.lcmInterval
  simp only [Nat.zero_add]
  have hs : Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hs, Finset.lcm_insert, id_eq]
  have hlcm_eq : GCDMonoid.lcm (n + 1) ((Finset.Ioc 0 n).lcm id) =
      Nat.lcm (n + 1) ((Finset.Ioc 0 n).lcm id) :=
    Nat.dvd_antisymm
      (lcm_dvd (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
      (Nat.lcm_dvd (dvd_lcm_left _ _) (dvd_lcm_right _ _))
  rw [hlcm_eq, Nat.lcm_comm]

private def checkLcmTree : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, n, acc, p3 =>
    let acc' := Nat.lcm acc n
    let p3' := p3 * 3
    if acc' < p3' then some (acc', p3') else none
  | d + 1, n, acc, p3 =>
    match checkLcmTree d n acc p3 with
    | none => none
    | some (acc1, p31) => checkLcmTree d (n + 2 ^ d) acc1 p31

private lemma checkLcmTree_sound :
    ∀ d n acc p3 res,
      acc = Finset.lcmInterval 0 (n - 1) →
      p3 = 3 ^ (n - 1) →
      1 ≤ n →
      checkLcmTree d n acc p3 = some res →
      res.1 = Finset.lcmInterval 0 (n - 1 + 2 ^ d) ∧
      res.2 = 3 ^ (n - 1 + 2 ^ d) ∧
      ∀ m : ℕ, n ≤ m → m < n + 2 ^ d → Finset.lcmInterval 0 m < 3 ^ m := by
  intro d
  induction d with
  | zero =>
    intro n acc p3 res hacc hp3 hn hrun
    unfold checkLcmTree at hrun
    dsimp only at hrun
    by_cases hlt : Nat.lcm acc n < p3 * 3
    · rw [if_pos hlt] at hrun
      injection hrun with hres
      subst hres
      have h1 : n - 1 + 1 = n := by omega
      have hlcm : Nat.lcm acc n = Finset.lcmInterval 0 n := by
        rw [hacc]
        have := lcmInterval_zero_succ (n - 1)
        rw [h1] at this
        exact this.symm
      have hp3' : p3 * 3 = 3 ^ n := by
        rw [hp3, ← pow_succ, h1]
      refine ⟨?_, ?_, ?_⟩
      · simpa [h1] using hlcm
      · simpa [h1] using hp3'
      · intro m hm1 hm2
        have hmn : m = n := by omega
        subst hmn
        rwa [← hlcm, ← hp3']
    · rw [if_neg hlt] at hrun
      cases hrun
  | succ d ih =>
    intro n acc p3 res hacc hp3 hn hrun
    unfold checkLcmTree at hrun
    cases hleft : checkLcmTree d n acc p3 with
    | none => simp [hleft] at hrun
    | some mid =>
      rw [hleft] at hrun
      obtain ⟨hmid1, hmid2, hcov1⟩ := ih n acc p3 mid hacc hp3 hn hleft
      have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hn' : n + 2 ^ d - 1 = n - 1 + 2 ^ d := by omega
      obtain ⟨hres1, hres2, hcov2⟩ := ih (n + 2 ^ d) mid.1 mid.2 res
        (by rw [hn']; exact hmid1) (by rw [hn']; exact hmid2) (by omega) hrun
      have hpow : n - 1 + 2 ^ (d + 1) = n + 2 ^ d - 1 + 2 ^ d := by rw [pow_succ]; omega
      refine ⟨by rw [hpow]; exact hres1, by rw [hpow]; exact hres2, ?_⟩
      intro m hm1 hm2
      by_cases hlt : m < n + 2 ^ d
      · exact hcov1 m hm1 hlt
      · exact hcov2 m (by omega) (by rw [pow_succ] at hm2; omega)

private lemma lcm_small_ok : (checkLcmTree 12 1 1 1).isSome = true := by decide

private lemma lcm_lt_three_pow_le_4096 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 4096) :
    Finset.lcmInterval 0 n < 3 ^ n := by
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp lcm_small_ok
  have hacc : (1 : ℕ) = Finset.lcmInterval 0 0 := by decide
  have hp3 : (1 : ℕ) = 3 ^ 0 := rfl
  obtain ⟨_, _, hcov⟩ := checkLcmTree_sound 12 1 1 1 res hacc hp3 le_rfl hres
  exact hcov n hn1 (by omega)

/- Section 2: Sylvester sequence and Hanson's 1972 multinomial bound for n > 4096 -/

private def syl : ℕ → ℕ
  | 0 => 2
  | i + 1 => (syl i - 1) * syl i + 1

private lemma syl_succ (i : ℕ) : syl (i + 1) = (syl i - 1) * syl i + 1 := rfl

private lemma syl_ge_two : ∀ i : ℕ, 2 ≤ syl i
  | 0 => by decide
  | i + 1 => by
    have ih := syl_ge_two i
    rw [syl_succ]
    have h1 : 1 ≤ syl i - 1 := by omega
    have h2 : 1 * syl i ≤ (syl i - 1) * syl i := Nat.mul_le_mul_right (syl i) h1
    omega

private lemma syl_vals :
    syl 0 = 2 ∧ syl 1 = 3 ∧ syl 2 = 7 ∧ syl 3 = 43 ∧ syl 4 = 1807 ∧ syl 5 = 3263443 := by
  decide

private lemma syl_ge_four_pow : ∀ i : ℕ, 4 ≤ i → 4 ^ i ≤ syl i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    have h4 : syl 4 = 1807 := syl_vals.2.2.2.2.1
    rw [h4]; omega
  | succ i hi ih =>
    have h2 : 5 ≤ syl i := by
      have : 4 ^ 4 ≤ 4 ^ i := Nat.pow_le_pow_right (by decide) hi
      omega
    have hstep : 4 * syl i ≤ syl (i + 1) := by
      rw [syl_succ]
      have hsub : 4 ≤ syl i - 1 := by omega
      have := Nat.mul_le_mul_right (syl i) hsub
      omega
    calc
      4 ^ (i + 1) = 4 * 4 ^ i := by rw [pow_succ']
      _ ≤ 4 * syl i := Nat.mul_le_mul_left 4 ih
      _ ≤ syl (i + 1) := hstep

private lemma syl_rec_sum (r : ℕ) :
    ∑ i ∈ Finset.range r, (1 : ℝ) / (syl i : ℝ) = 1 - 1 / ((syl r : ℝ) - 1) := by
  induction r with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, syl]
    norm_num
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hge : 2 ≤ syl r := syl_ge_two r
    have hgeR : (2 : ℝ) ≤ (syl r : ℝ) := by exact_mod_cast hge
    have hs1 : (syl (r + 1) : ℝ) - 1 = ((syl r : ℝ) - 1) * (syl r : ℝ) := by
      have hnat : syl (r + 1) - 1 = (syl r - 1) * syl r := by
        rw [syl_succ]; omega
      have hcast : ((syl (r + 1) - 1 : ℕ) : ℝ) = ((syl r - 1 : ℕ) : ℝ) * (syl r : ℝ) := by
        exact_mod_cast hnat
      have h2' : 2 ≤ syl (r + 1) := syl_ge_two (r + 1)
      rw [Nat.cast_sub (by omega : 1 ≤ syl (r + 1)), Nat.cast_sub (by omega : 1 ≤ syl r)] at hcast
      simpa using hcast
    rw [hs1]
    have hne1 : (syl r : ℝ) - 1 ≠ 0 := by linarith
    have hne2 : (syl r : ℝ) ≠ 0 := by linarith
    field_simp [hne1, hne2]
    ring

private lemma syl_sum_lt_one (r : ℕ) :
    ∑ i ∈ Finset.range r, (1 : ℝ) / (syl i : ℝ) < 1 := by
  rw [syl_rec_sum]
  have hge : (2 : ℝ) ≤ (syl r : ℝ) := by exact_mod_cast syl_ge_two r
  have hpos : (0 : ℝ) < 1 / ((syl r : ℝ) - 1) := div_pos zero_lt_one (by linarith)
  linarith

private lemma syl_div_sum_lt {r x : ℕ} (hx : 1 ≤ x) :
    ∑ i ∈ Finset.range r, x / syl i < x := by
  have hle : ((∑ i ∈ Finset.range r, x / syl i : ℕ) : ℝ) ≤
      (x : ℝ) * ∑ i ∈ Finset.range r, (1 : ℝ) / (syl i : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hpos : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast (by have := syl_ge_two i; omega : 0 < syl i)
    have hdiv : (x / syl i) * syl i ≤ x := Nat.div_mul_le_self x (syl i)
    have hdivR : ((x / syl i : ℕ) : ℝ) * (syl i : ℝ) ≤ (x : ℝ) := by exact_mod_cast hdiv
    rw [mul_one_div, le_div_iff₀ hpos]
    exact hdivR
  have hlt : (x : ℝ) * ∑ i ∈ Finset.range r, (1 : ℝ) / (syl i : ℝ) < (x : ℝ) := by
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    nlinarith [syl_sum_lt_one r]
  have hltR : ((∑ i ∈ Finset.range r, x / syl i : ℕ) : ℝ) < (x : ℝ) := lt_of_le_of_lt hle hlt
  exact_mod_cast hltR

private lemma prod_fac_dvd_sum_fac (r : ℕ) (k : ℕ → ℕ) :
    (∏ i ∈ Finset.range r, (k i).factorial) ∣ (∑ i ∈ Finset.range r, k i).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hch : (∑ i ∈ Finset.range r, k i).factorial * (k r).factorial ∣
        (∑ i ∈ Finset.range r, k i + k r).factorial := by
      refine ⟨(∑ i ∈ Finset.range r, k i + k r).choose (k r), ?_⟩
      have h := Nat.choose_mul_factorial_mul_factorial
        (show k r ≤ ∑ i ∈ Finset.range r, k i + k r by omega)
      rw [Nat.add_sub_cancel] at h
      linarith
    exact (Nat.mul_dvd_mul_right ih (k r).factorial).trans hch

private lemma multinomial_bound (r : ℕ) (k : ℕ → ℕ) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ((((∑ i ∈ Finset.range r, k i).factorial / ∏ i ∈ Finset.range r, (k i).factorial : ℕ) : ℝ)) *
      (∏ i ∈ Finset.range r, (p i) ^ (k i)) ≤
      (∑ i ∈ Finset.range r, p i) ^ (∑ i ∈ Finset.range r, k i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    set S := ∑ i ∈ Finset.range r, k i
    set P := ∏ i ∈ Finset.range r, (k i).factorial
    have hPpos : 0 < P := Finset.prod_pos (fun i _ => Nat.factorial_pos (k i))
    have hPdvd : P ∣ S.factorial := prod_fac_dvd_sum_fac r k
    have hkrpos : 0 < (k r).factorial := Nat.factorial_pos (k r)
    have hmul_eq : ((S + k r).factorial / (P * (k r).factorial)) =
        (S + k r).choose (k r) * (S.factorial / P) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hPpos hkrpos)
      have hdiv1 : (P * (k r).factorial) ∣ (S + k r).factorial := by
        simpa [Finset.prod_range_succ, Finset.sum_range_succ, S, P] using
          prod_fac_dvd_sum_fac (r + 1) k
      rw [Nat.div_mul_cancel hdiv1]
      have hch := Nat.choose_mul_factorial_mul_factorial (show k r ≤ S + k r by omega)
      rw [Nat.add_sub_cancel] at hch
      calc
        (S + k r).factorial = (S + k r).choose (k r) * (k r).factorial * S.factorial := hch.symm
        _ = (S + k r).choose (k r) * (k r).factorial * (S.factorial / P * P) := by
          rw [Nat.div_mul_cancel hPdvd]
        _ = (S + k r).choose (k r) * (S.factorial / P) * (P * (k r).factorial) := by ring
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.sum_range_succ]
    change (((S + k r).factorial / (P * (k r).factorial) : ℕ) : ℝ) *
        ((∏ i ∈ Finset.range r, p i ^ k i) * p r ^ k r) ≤
        ((∑ i ∈ Finset.range r, p i) + p r) ^ (S + k r)
    rw [hmul_eq, Nat.cast_mul]
    have h1 : ((S + k r).choose (k r) : ℝ) * p r ^ k r *
        (((S.factorial / P : ℕ) : ℝ) * ∏ i ∈ Finset.range r, p i ^ k i) ≤
        ((S + k r).choose (k r) : ℝ) * p r ^ k r * (∑ i ∈ Finset.range r, p i) ^ S := by
      apply mul_le_mul_of_nonneg_left ih
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hp r) _)
    have hbinom : ((S + k r).choose (k r) : ℝ) * p r ^ k r * (∑ i ∈ Finset.range r, p i) ^ S ≤
        ((∑ i ∈ Finset.range r, p i) + p r) ^ (S + k r) := by
      rw [add_comm (∑ i ∈ Finset.range r, p i) (p r), add_pow]
      have hmem : k r ∈ Finset.range (S + k r + 1) := Finset.mem_range.mpr (by omega)
      have hterm := Finset.single_le_sum
        (f := fun j => p r ^ j * (∑ i ∈ Finset.range r, p i) ^ (S + k r - j) *
          ((S + k r).choose j : ℝ))
        (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg (hp r) _)
          (pow_nonneg (Finset.sum_nonneg (fun i _ => hp i)) _)) (Nat.cast_nonneg _))
        hmem
      rw [Nat.add_sub_cancel] at hterm
      linarith
    linarith

private lemma lcm_dvd_hanson_multinomial (n r : ℕ) (hn : 1 ≤ n) :
    Finset.lcmInterval 0 n ∣ (n.factorial / ∏ i ∈ Finset.range r, (n / syl i).factorial) := by
  let k : ℕ → ℕ := fun i => n / syl i
  have hS_lt : ∑ i ∈ Finset.range r, k i < n := syl_div_sum_lt hn
  have hPdvd1 : (∏ i ∈ Finset.range r, (k i).factorial) ∣ (∑ i ∈ Finset.range r, k i).factorial :=
    prod_fac_dvd_sum_fac r k
  have hPdvd : (∏ i ∈ Finset.range r, (k i).factorial) ∣ n.factorial :=
    hPdvd1.trans (Nat.factorial_dvd_factorial hS_lt.le)
  set C := n.factorial / ∏ i ∈ Finset.range r, (k i).factorial
  have hCpos : 0 < C := by
    have hposP : 0 < ∏ i ∈ Finset.range r, (k i).factorial :=
      Finset.prod_pos (fun i _ => Nat.factorial_pos _)
    have hle : ∏ i ∈ Finset.range r, (k i).factorial ≤ n.factorial :=
      Nat.le_of_dvd (Nat.factorial_pos n) hPdvd
    exact Nat.div_pos hle hposP
  have hLpos : 0 < Finset.lcmInterval 0 n := OMA.R_Erdos677_erdos_677_R2_H2_R4.lcmInterval_pos 0 n
  rw [← Nat.factorization_le_iff_dvd hLpos.ne' hCpos.ne']
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    set s := (Finset.lcmInterval 0 n).factorization p
    by_cases hs0 : s = 0
    · rw [hs0]; exact Nat.zero_le _
    · have hs_dvd : p ^ s ∣ Finset.lcmInterval 0 n :=
        (hp.pow_dvd_iff_le_factorization hLpos.ne').mpr le_rfl
      rw [OMA.R_Erdos677_erdos_677_R2_H2_R4.prime_pow_dvd_lcmInterval_iff hp] at hs_dvd
      rcases hs_dvd with h0 | ⟨j, hj, hdiv⟩
      · exact absurd h0 hs0
      · rcases Finset.mem_Ioc.mp hj with ⟨hj1, hjn⟩
        rw [Nat.zero_add] at hdiv
        have hps_le : p ^ s ≤ n := (Nat.le_of_dvd (by omega) hdiv).trans hjn
        have hCmul : C * (∏ i ∈ Finset.range r, (k i).factorial) = n.factorial :=
          Nat.div_mul_cancel hPdvd
        have hPpos : 0 < ∏ i ∈ Finset.range r, (k i).factorial :=
          Finset.prod_pos (fun i _ => Nat.factorial_pos _)
        have hfac_eq : C.factorization p +
            ∑ i ∈ Finset.range r, ((k i).factorial).factorization p = n.factorial.factorization p := by
          have h1 := congrArg (fun m => m.factorization p) hCmul
          rw [Nat.factorization_mul hCpos.ne' hPpos.ne', Finsupp.add_apply,
            Nat.factorization_prod (fun i _ => (Nat.factorial_pos (k i)).ne'),
            Finsupp.finsetSum_apply] at h1
          exact h1
        have hlog_ge : s ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hps_le
        set b := Nat.log p n + 1
        have hleg_n : n.factorial.factorization p = ∑ t ∈ Finset.Ico 1 b, n / p ^ t := by
          rw [Nat.factorization_def _ hp, padicValNat_factorial (Nat.lt_succ_self _)]
        have hleg_k : ∀ i ∈ Finset.range r,
            ((k i).factorial).factorization p = ∑ t ∈ Finset.Ico 1 b, (n / p ^ t) / syl i := by
          intro i _
          have hki_le : k i ≤ n := Nat.div_le_self n (syl i)
          have hlog_le : Nat.log p (k i) < b :=
            lt_of_le_of_lt (Nat.log_mono_right hki_le) (Nat.lt_succ_self _)
          rw [Nat.factorization_def _ hp, padicValNat_factorial hlog_le]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          dsimp only [k]
          rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
        have hsum_k : ∑ i ∈ Finset.range r, ((k i).factorial).factorization p =
            ∑ t ∈ Finset.Ico 1 b, ∑ i ∈ Finset.range r, (n / p ^ t) / syl i := by
          rw [Finset.sum_congr rfl hleg_k, Finset.sum_comm]
        have hdiff_ge : (Finset.Ico 1 b).card +
            ∑ t ∈ Finset.Ico 1 b, ∑ i ∈ Finset.range r, (n / p ^ t) / syl i ≤
            ∑ t ∈ Finset.Ico 1 b, n / p ^ t := by
          have hcard1 : (Finset.Ico 1 b).card = ∑ _t ∈ Finset.Ico 1 b, 1 := by simp
          rw [hcard1, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro t ht
          rcases Finset.mem_Ico.mp ht with ⟨ht1, htb⟩
          have hpt_le : p ^ t ≤ n :=
            (Nat.pow_le_pow_right hp.pos (by omega : t ≤ Nat.log p n)).trans
              (Nat.pow_log_le_self p (by omega))
          have hx1 : 1 ≤ n / p ^ t := Nat.div_pos hpt_le (pow_pos hp.pos t)
          have hlt := syl_div_sum_lt (r := r) hx1
          omega
        rw [Nat.card_Ico] at hdiff_ge
        omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma log_two_le : Real.log 2 ≤ 0.6932 := by
  have he : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he9 : (2.71828 : ℝ) ^ 9 < Real.exp 9 := by
    have hpow : Real.exp (9 : ℝ) = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    exact pow_lt_pow_left₀ he (by norm_num) (by decide)
  have hlog : Real.log ((2 : ℝ) ^ 13 / Real.exp 9) ≤ (2 : ℝ) ^ 13 / Real.exp 9 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
  have hdiv : (2 : ℝ) ^ 13 / Real.exp 9 < (2 : ℝ) ^ 13 / (2.71828 : ℝ) ^ 9 :=
    div_lt_div_of_pos_left (by positivity) (by positivity) he9
  have hnum : (2 : ℝ) ^ 13 / (2.71828 : ℝ) ^ 9 - 1 < 0.0116 := by norm_num
  push_cast at hlog
  linarith

private lemma log_three_bounds : (1.0986 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.0987 := by
  have helo : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hehi : Real.exp 1 < (2.718282 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he11_lo : (2.71828 : ℝ) ^ 11 < Real.exp 11 := by
    have hpow : Real.exp (11 : ℝ) = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]; exact pow_lt_pow_left₀ helo (by norm_num) (by decide)
  have he11_hi : Real.exp 11 < (2.718282 : ℝ) ^ 11 := by
    have hpow : Real.exp (11 : ℝ) = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]; exact pow_lt_pow_left₀ hehi (Real.exp_pos 1).le (by decide)
  constructor
  · have hlog : Real.log (Real.exp 11 / (3 : ℝ) ^ 10) ≤ Real.exp 11 / (3 : ℝ) ^ 10 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at hlog
    have hnum : (2.718282 : ℝ) ^ 11 / (3 : ℝ) ^ 10 - 1 < 0.014 := by norm_num
    push_cast at hlog
    linarith [div_lt_div_of_pos_right he11_hi (by positivity : (0 : ℝ) < (3 : ℝ) ^ 10)]
  · have hlog : Real.log ((3 : ℝ) ^ 10 / Real.exp 11) ≤ (3 : ℝ) ^ 10 / Real.exp 11 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
    have hdiv : (3 : ℝ) ^ 10 / Real.exp 11 < (3 : ℝ) ^ 10 / (2.71828 : ℝ) ^ 11 :=
      div_lt_div_of_pos_left (by positivity) (by positivity) he11_lo
    have hnum : (3 : ℝ) ^ 10 / (2.71828 : ℝ) ^ 11 - 1 < -0.013 := by norm_num
    push_cast at hlog
    linarith

private lemma log_syl_sum_le (r : ℕ) :
    ∑ i ∈ Finset.range r, Real.log (syl i : ℝ) / (syl i : ℝ) ≤ 1.0865 := by
  have hlog2 := log_two_le
  have hlog3 := log_three_bounds.2
  have hlog7 : Real.log 7 ≤ 1.955 := by
    have h1 : Real.log (7 / 8 : ℝ) ≤ (7 / 8 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (7 / 8 : ℝ) = Real.log 7 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    linarith
  have hlog43 : Real.log 43 ≤ 3.768 := by
    have h1 : Real.log (43 / 48 : ℝ) ≤ (43 / 48 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (43 / 48 : ℝ) = Real.log 43 - Real.log 3 - 4 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (48 : ℝ) = 3 * 2 ^ 4 by norm_num,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    linarith
  have hlog1807 : Real.log 1807 ≤ 8 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : Real.exp (8 : ℝ) = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have : (2.718 : ℝ) ^ 8 < Real.exp 1 ^ 8 := pow_lt_pow_left₀ he (by norm_num) (by decide)
    linarith [show (1807 : ℝ) < (2.718 : ℝ) ^ 8 by norm_num]
  have hterm_nn : ∀ i : ℕ, 0 ≤ Real.log (syl i : ℝ) / (syl i : ℝ) := by
    intro i
    have h2 : (2 : ℝ) ≤ (syl i : ℝ) := by exact_mod_cast syl_ge_two i
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hhead5 : ∑ i ∈ Finset.range 5, Real.log (syl i : ℝ) / (syl i : ℝ) ≤ 1.0842 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rcases syl_vals with ⟨h0, h1, h2, h3, h4, _⟩
    rw [h0, h1, h2, h3, h4]
    push_cast
    linarith
  by_cases hr5 : r ≤ 5
  · have hsub : Finset.range r ⊆ Finset.range 5 := Finset.range_mono hr5
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hterm_nn i)
    linarith
  · have hsplit : ∑ i ∈ Finset.range r, Real.log (syl i : ℝ) / (syl i : ℝ) =
        ∑ i ∈ Finset.range 5, Real.log (syl i : ℝ) / (syl i : ℝ) +
        ∑ j ∈ Finset.range (r - 5), Real.log (syl (5 + j) : ℝ) / (syl (5 + j) : ℝ) := by
      have hr : r = 5 + (r - 5) := by omega
      conv_lhs => rw [hr, Finset.sum_range_add]
    rw [hsplit]
    have hlog_le_two_sqrt : ∀ x : ℝ, 1 ≤ x → Real.log x / x ≤ 2 / Real.sqrt x := by
      intro x hx
      have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
        have hsq : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        conv_lhs => rw [hsq]
        rw [Real.log_pow]
        norm_num
      have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hspos
      have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
      rw [div_le_div_iff₀ (by linarith) hspos]
      nlinarith
    have hstep_sq : ∀ j : ℕ, (2 : ℝ) ^ j * Real.sqrt (syl 5 : ℝ) ≤ Real.sqrt (syl (5 + j) : ℝ) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hge : 5 ≤ syl (5 + j) := by
          have := syl_ge_four_pow (5 + j) (by omega)
          have : 4 ^ 3 ≤ 4 ^ (5 + j) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have h4 : 4 * syl (5 + j) ≤ syl (5 + (j + 1)) := by
          rw [show 5 + (j + 1) = (5 + j) + 1 by omega]
          change 4 * syl (5 + j) ≤ (syl (5 + j) - 1) * syl (5 + j) + 1
          have hsub : 4 ≤ syl (5 + j) - 1 := by omega
          have := Nat.mul_le_mul_right (syl (5 + j)) hsub
          omega
        have h4R : 4 * (syl (5 + j) : ℝ) ≤ (syl (5 + (j + 1)) : ℝ) := by exact_mod_cast h4
        have hsq : 2 * Real.sqrt (syl (5 + j) : ℝ) ≤ Real.sqrt (syl (5 + (j + 1)) : ℝ) := by
          rw [show (2 : ℝ) * Real.sqrt (syl (5 + j) : ℝ) = Real.sqrt (4 * (syl (5 + j) : ℝ)) by
            rw [Real.sqrt_mul (by norm_num)]; norm_num]
          exact Real.sqrt_le_sqrt h4R
        calc
          (2 : ℝ) ^ (j + 1) * Real.sqrt (syl 5 : ℝ)
            = 2 * ((2 : ℝ) ^ j * Real.sqrt (syl 5 : ℝ)) := by rw [pow_succ']; ring
          _ ≤ 2 * Real.sqrt (syl (5 + j) : ℝ) := by linarith
          _ ≤ Real.sqrt (syl (5 + (j + 1)) : ℝ) := hsq
    have hs5_ge : (1800 : ℝ) ≤ Real.sqrt (syl 5 : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), syl_vals.2.2.2.2.2]
      norm_num
    have hs5_pos : 0 < Real.sqrt (syl 5 : ℝ) := by linarith
    have htail : ∑ j ∈ Finset.range (r - 5), Real.log (syl (5 + j) : ℝ) / (syl (5 + j) : ℝ) ≤
        (4 : ℝ) / 1800 := by
      have h1 : ∑ j ∈ Finset.range (r - 5), Real.log (syl (5 + j) : ℝ) / (syl (5 + j) : ℝ) ≤
          ∑ j ∈ Finset.range (r - 5), ((2 : ℝ) / Real.sqrt (syl 5 : ℝ)) * ((1 / 2 : ℝ) ^ j) := by
        apply Finset.sum_le_sum
        intro j _
        have hge1 : (1 : ℝ) ≤ (syl (5 + j) : ℝ) := by exact_mod_cast (by have := syl_ge_two (5 + j); omega : 1 ≤ syl (5 + j))
        have ha := hlog_le_two_sqrt (syl (5 + j) : ℝ) hge1
        have hpos : 0 < (2 : ℝ) ^ j * Real.sqrt (syl 5 : ℝ) := by positivity
        have hb : (2 : ℝ) / Real.sqrt (syl (5 + j) : ℝ) ≤
            (2 : ℝ) / ((2 : ℝ) ^ j * Real.sqrt (syl 5 : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) hpos (hstep_sq j)
        have heq : (2 : ℝ) / ((2 : ℝ) ^ j * Real.sqrt (syl 5 : ℝ)) =
            ((2 : ℝ) / Real.sqrt (syl 5 : ℝ)) * ((1 / 2 : ℝ) ^ j) := by
          rw [one_div_pow]; field_simp [hs5_pos.ne']
        linarith
      rw [← Finset.mul_sum] at h1
      have hgeom : ∑ j ∈ Finset.range (r - 5), ((1 / 2 : ℝ) ^ j) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r - 5) := by positivity
        have heq : ((1 / 2 : ℝ) ^ (r - 5) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (r - 5) := by ring
        linarith
      have hdiv : (4 : ℝ) / Real.sqrt (syl 5 : ℝ) ≤ (4 : ℝ) / 1800 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs5_ge
      have hmul : (2 : ℝ) / Real.sqrt (syl 5 : ℝ) * ∑ j ∈ Finset.range (r - 5), ((1 / 2 : ℝ) ^ j) ≤
          (4 : ℝ) / Real.sqrt (syl 5 : ℝ) := by
        have hstep := mul_le_mul_of_nonneg_left hgeom (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs5_pos.le)
        have h4 : (2 : ℝ) / Real.sqrt (syl 5 : ℝ) * 2 = (4 : ℝ) / Real.sqrt (syl 5 : ℝ) := by ring
        linarith
      linarith
    linarith

private lemma fac_div_le_pow {n S : ℕ} (hSn : S ≤ n) :
    n.factorial / S.factorial ≤ n ^ (n - S) := by
  have hdvd : S.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hSn
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos S)
  rw [Nat.div_mul_cancel hdvd]
  obtain ⟨R, rfl⟩ : ∃ R, n = S + R := ⟨n - S, by omega⟩
  rw [Nat.add_sub_cancel_left]
  clear hSn hdvd
  induction R with
  | zero => simp
  | succ R ih =>
    rw [show S + (R + 1) = (S + R) + 1 by omega, Nat.factorial_succ, pow_succ']
    have hpow : (S + R) ^ R ≤ (S + R + 1) ^ R := Nat.pow_le_pow_left (by omega) R
    calc
      (S + R + 1) * (S + R).factorial ≤ (S + R + 1) * ((S + R) ^ R * S.factorial) :=
        Nat.mul_le_mul_left _ ih
      _ ≤ (S + R + 1) * ((S + R + 1) ^ R * S.factorial) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
      _ = (S + R + 1) * (S + R + 1) ^ R * S.factorial := by ring

private lemma hanson_rlog_lt {n r R : ℕ} (hn : 4096 < n) (hr5 : 5 ≤ r) (hR_le : R ≤ r)
    (hr_min : ∀ j < r, syl j ≤ n) :
    (R : ℝ) * Real.log (n : ℝ) < 0.0121 * (n : ℝ) := by
  by_cases hr_eq5 : r = 5
  · have hR5 : (R : ℝ) ≤ 5 := by exact_mod_cast (hr_eq5 ▸ hR_le)
    have hlog4096 : Real.log 4096 ≤ 8.32 := by
      have : (4096 : ℝ) = 2 ^ 12 := by norm_num
      rw [this, Real.log_pow]; push_cast; linarith [log_two_le]
    have hn4096 : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.le
    set q := Real.sqrt (Real.sqrt ((n : ℝ) / 4096))
    have hq1 : 1 ≤ q := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith))
    have hq2 : q ^ 2 = Real.sqrt ((n : ℝ) / 4096) := Real.sq_sqrt (by positivity)
    have hq4 : q ^ 4 = (n : ℝ) / 4096 := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = (Real.sqrt ((n : ℝ) / 4096)) ^ 2 := by rw [hq2]
      _ = (n : ℝ) / 4096 := Real.sq_sqrt (by positivity)
    have hlogn : Real.log (n : ℝ) ≤ 4.32 + 4 * q := by
      have hmul : (n : ℝ) = 4096 * q ^ 4 := by linarith
      rw [hmul, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hqle : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
      push_cast; linarith
    have hq_le : 4.32 + 4 * q ≤ 8.32 * q ^ 4 := by
      have hq2_ge : q ≤ q ^ 2 := by nlinarith
      have hq4_ge : q ^ 2 ≤ q ^ 4 := by nlinarith [show (0 : ℝ) ≤ q ^ 2 by positivity]
      linarith
    have hlogn_lin : Real.log (n : ℝ) ≤ (8.32 / 4096) * (n : ℝ) := by linarith
    have h5 : (R : ℝ) * Real.log (n : ℝ) ≤ 5 * ((8.32 / 4096) * (n : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      nlinarith
    linarith
  · have hr6 : 6 ≤ r := by omega
    have hsr1 : syl (r - 1) ≤ n := hr_min (r - 1) (by omega)
    have h4pow : 4 ^ (r - 1) ≤ n := (syl_ge_four_pow (r - 1) (by omega)).trans hsr1
    have h4powR : (4 : ℝ) ^ (r - 1) ≤ (n : ℝ) := by exact_mod_cast h4pow
    have hlog_r : ((r - 1 : ℕ) : ℝ) * Real.log 4 ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (by positivity) h4powR
      rwa [Real.log_pow] at this
    have hlog4 : (1.3 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have he : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hlog2_lo : (0.65 : ℝ) ≤ Real.log 2 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have h20 : (Real.exp 0.65) ^ 20 < (2 : ℝ) ^ 20 := by
          rw [← Real.exp_nat_mul]
          have hmul : (20 : ℕ) * (0.65 : ℝ) = (13 : ℕ) * (1 : ℝ) := by norm_num
          rw [hmul, Real.exp_nat_mul]
          have : Real.exp 1 ^ 13 < (2.7183 : ℝ) ^ 13 :=
            pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
          linarith [show (2.7183 : ℝ) ^ 13 < (2 : ℝ) ^ 20 by norm_num]
        by_contra hgt
        push Not at hgt
        have : (2 : ℝ) ^ 20 ≤ (Real.exp 0.65) ^ 20 := pow_le_pow_left₀ (by norm_num) hgt.le 20
        linarith
      push_cast; linarith
    have hr_le_log : (R : ℝ) ≤ Real.log (n : ℝ) + 1 := by
      have hR' : (R : ℝ) ≤ ((r - 1 : ℕ) : ℝ) + 1 := by
        have : R ≤ (r - 1) + 1 := by omega
        exact_mod_cast this
      nlinarith [show (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) by positivity]
    have hn_big : (3263443 : ℝ) ≤ (n : ℝ) := by
      have : syl 5 ≤ n := hr_min 5 (by omega)
      rw [syl_vals.2.2.2.2.2] at this
      exact_mod_cast this
    set q := Real.sqrt (Real.sqrt (n : ℝ))
    have hq2 : q ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (by positivity)
    have hq4 : q ^ 4 = (n : ℝ) := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [hq2]
      _ = (n : ℝ) := Real.sq_sqrt (by positivity)
    have hq_ge : (40 : ℝ) ≤ q := by
      have : (40 : ℝ) ^ 4 ≤ q ^ 4 := by rw [hq4]; linarith
      by_contra hlt
      push Not at hlt
      have hqpos : 0 ≤ q := Real.sqrt_nonneg _
      have : q ^ 4 < (40 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hqpos (by decide)
      linarith
    have hlogn_le : Real.log (n : ℝ) ≤ 4 * q := by
      rw [← hq4, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < q)
      push_cast; linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hprod_le : (R : ℝ) * Real.log (n : ℝ) ≤ (4 * q + 1) * (4 * q) := by
      have : (R : ℝ) ≤ 4 * q + 1 := by linarith
      nlinarith
    have hq_dom : (4 * q + 1) * (4 * q) < 0.0121 * q ^ 4 := by
      have hq2_ge : (1600 : ℝ) ≤ q ^ 2 := by nlinarith
      nlinarith
    rw [hq4] at hq_dom
    linarith

private lemma lcm_lt_three_pow_gt_4096 {n : ℕ} (hn : 4096 < n) :
    Finset.lcmInterval 0 n < 3 ^ n := by
  -- Choose minimal r >= 5 such that n < syl r
  have hex : ∃ r : ℕ, n < syl r := by
    refine ⟨n + 4, ?_⟩
    have h4 := syl_ge_four_pow (n + 4) (by omega)
    have hlin : ∀ m : ℕ, m < 4 ^ m := by
      intro m; induction m with | zero => decide | succ m ih => rw [pow_succ']; omega
    have := hlin (n + 4)
    omega
  classical
  set r := Nat.find hex
  have hr_gt : n < syl r := Nat.find_spec hex
  have hr_min : ∀ j < r, syl j ≤ n := fun j hj => Nat.le_of_not_lt (Nat.find_min hex hj)
  have hr5 : 5 ≤ r := by
    by_contra hlt
    have hle : r ≤ 4 := by omega
    have hsr : syl r ≤ 1807 := by
      rcases syl_vals with ⟨h0, h1, h2, h3, h4, _⟩
      interval_cases r <;> omega
    omega
  let k : ℕ → ℕ := fun i => n / syl i
  set S := ∑ i ∈ Finset.range r, k i
  set P := ∏ i ∈ Finset.range r, (k i).factorial
  have hS_lt : S < n := syl_div_sum_lt (by omega : 1 ≤ n)
  set R := n - S
  -- Bound R <= r
  have hR_le : R ≤ r := by
    have hsum_ge : (n : ℝ) * (1 - 1 / ((syl r : ℝ) - 1)) - (r : ℝ) < (S : ℝ) := by
      rw [← syl_rec_sum r, Finset.mul_sum]
      have hterm : ∑ i ∈ Finset.range r, ((n : ℝ) * (1 / (syl i : ℝ)) - 1) <
          ∑ i ∈ Finset.range r, (k i : ℝ) := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
        intro i _
        have hpos : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast (by have := syl_ge_two i; omega : 0 < syl i)
        have hmod : n < (n / syl i + 1) * syl i := by
          have := Nat.div_add_mod n (syl i)
          have := Nat.mod_lt n (by have := syl_ge_two i; omega : 0 < syl i)
          nlinarith
        have hmodR : (n : ℝ) < ((k i : ℝ) + 1) * (syl i : ℝ) := by exact_mod_cast hmod
        rw [mul_one_div, sub_lt_iff_lt_add]
        exact (div_lt_iff₀ hpos).mpr hmodR
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hterm
      push_cast [S]
      exact hterm
    have hfrac : (n : ℝ) / ((syl r : ℝ) - 1) ≤ 1 := by
      have hle : (n : ℝ) ≤ (syl r : ℝ) - 1 := by
        have : n ≤ syl r - 1 := by omega
        have h2 := syl_ge_two r
        have hcast : (n : ℝ) ≤ ((syl r - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rwa [Nat.cast_sub (by omega : 1 ≤ syl r), Nat.cast_one] at hcast
      have hpos : (0 : ℝ) < (syl r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (syl r : ℝ) := by exact_mod_cast syl_ge_two r
        linarith
      exact (div_le_one hpos).mpr hle
    have hR_real : (R : ℝ) < (r : ℝ) + 1 := by
      have hRS : (R : ℝ) = (n : ℝ) - (S : ℝ) := by
        simp only [R, Nat.cast_sub hS_lt.le]
      have hmul_sub : (n : ℝ) * (1 - 1 / ((syl r : ℝ) - 1)) =
          (n : ℝ) - (n : ℝ) / ((syl r : ℝ) - 1) := by ring
      linarith
    have hR_lt : R < r + 1 := by exact_mod_cast hR_real
    omega
  -- Upper bound on C = n! / P: C <= n^R * (S! / P) <= n^R * prod syl_i^(k_i)
  have hPdvd1 : P ∣ S.factorial := prod_fac_dvd_sum_fac r k
  have hPdvd : P ∣ n.factorial := hPdvd1.trans (Nat.factorial_dvd_factorial hS_lt.le)
  have hSdvd : S.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hS_lt.le
  set C := n.factorial / P
  have hC_factor : C = (n.factorial / S.factorial) * (S.factorial / P) := by
    have hPpos : 0 < P := Finset.prod_pos (fun i _ => Nat.factorial_pos _)
    have hSpos : 0 < S.factorial := Nat.factorial_pos S
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hSpos hPpos)
    calc
      C * (S.factorial * P) = (C * P) * S.factorial := by ring
      _ = n.factorial * S.factorial := by rw [Nat.div_mul_cancel hPdvd]
      _ = (n.factorial / S.factorial * S.factorial) * S.factorial := by rw [Nat.div_mul_cancel hSdvd]
      _ = (n.factorial / S.factorial) * (S.factorial / P * P) * S.factorial := by
        rw [Nat.div_mul_cancel hPdvd1]
      _ = (n.factorial / S.factorial) * (S.factorial / P) * (S.factorial * P) := by ring
  have hL_le_C : Finset.lcmInterval 0 n ≤ C := by
    have hCpos : 0 < C := by
      have hPpos : 0 < P := Finset.prod_pos (fun i _ => Nat.factorial_pos _)
      exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) hPdvd) hPpos
    exact Nat.le_of_dvd hCpos (lcm_dvd_hanson_multinomial n r (by omega))
  have hmult := multinomial_bound r k (fun i => (1 : ℝ) / (syl i : ℝ))
    (fun i => div_nonneg zero_le_one (Nat.cast_nonneg _))
  have hsum_le1 : (∑ i ∈ Finset.range r, (1 : ℝ) / (syl i : ℝ)) ^ S ≤ 1 :=
    pow_le_one₀ (Finset.sum_nonneg (fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg _)))
      (syl_sum_lt_one r).le
  have hprod_pos : 0 < ∏ i ∈ Finset.range r, ((syl i : ℝ)) ^ (k i) :=
    Finset.prod_pos (fun i _ => pow_pos (by exact_mod_cast (by have := syl_ge_two i; omega : 0 < syl i)) _)
  have hprod_inv : (∏ i ∈ Finset.range r, ((1 : ℝ) / (syl i : ℝ)) ^ (k i)) *
      (∏ i ∈ Finset.range r, ((syl i : ℝ)) ^ (k i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun i _ => ?_)
    have hne : (syl i : ℝ) ≠ 0 := by exact_mod_cast (by have := syl_ge_two i; omega : syl i ≠ 0)
    rw [← mul_pow, one_div_mul_cancel hne, one_pow]
  have hSP_le : ((S.factorial / P : ℕ) : ℝ) ≤ ∏ i ∈ Finset.range r, ((syl i : ℝ)) ^ (k i) := by
    have h1 := hmult.trans hsum_le1
    have h2 := mul_le_mul_of_nonneg_right h1 hprod_pos.le
    rw [mul_assoc, hprod_inv, mul_one, one_mul] at h2
    exact h2
  have hC_leR : (C : ℝ) ≤ (n : ℝ) ^ R * ∏ i ∈ Finset.range r, ((syl i : ℝ)) ^ (k i) := by
    rw [hC_factor, Nat.cast_mul]
    have hfacR : ((n.factorial / S.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ R := by
      exact_mod_cast fac_div_le_pow hS_lt.le
    exact mul_le_mul hfacR hSP_le (Nat.cast_nonneg _) (by positivity)
  -- Take log and show log C < n * log 3
  have hCposR : (0 : ℝ) < (C : ℝ) := by
    have hLpos := OMA.R_Erdos677_erdos_677_R2_H2_R4.lcmInterval_pos 0 n
    exact_mod_cast lt_of_lt_of_le hLpos hL_le_C
  have hlogC : Real.log (C : ℝ) ≤ (R : ℝ) * Real.log (n : ℝ) + (n : ℝ) * 1.0865 := by
    have h1 := Real.log_le_log hCposR hC_leR
    rw [Real.log_mul (by positivity) hprod_pos.ne', Real.log_pow,
      Real.log_prod (fun i _ => (pow_pos (by exact_mod_cast (by have := syl_ge_two i; omega : 0 < syl i)) _).ne')] at h1
    have hsum_k : ∑ i ∈ Finset.range r, Real.log ((syl i : ℝ) ^ (k i)) ≤
        (n : ℝ) * ∑ i ∈ Finset.range r, Real.log (syl i : ℝ) / (syl i : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Real.log_pow]
      have hpos : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast (by have := syl_ge_two i; omega : 0 < syl i)
      have hdiv : ((k i : ℕ) : ℝ) ≤ (n : ℝ) / (syl i : ℝ) := by
        rw [le_div_iff₀ hpos]
        exact_mod_cast Nat.div_mul_le_self n (syl i)
      have hlog_nn : 0 ≤ Real.log (syl i : ℝ) := Real.log_nonneg (by exact_mod_cast (by have := syl_ge_two i; omega : 1 ≤ syl i))
      have hmul := mul_le_mul_of_nonneg_right hdiv hlog_nn
      linarith [show (n : ℝ) / (syl i : ℝ) * Real.log (syl i : ℝ) = (n : ℝ) * (Real.log (syl i : ℝ) / (syl i : ℝ)) by ring]
    have hsum_le := log_syl_sum_le r
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  -- Show (R : ℝ) * Real.log n < 0.0121 * n
  have hRlog_lt : (R : ℝ) * Real.log (n : ℝ) < 0.0121 * (n : ℝ) :=
    hanson_rlog_lt hn hr5 hR_le hr_min
  have hlog3 : (1.0986 : ℝ) ≤ Real.log 3 := log_three_bounds.1
  have hlog_strict : Real.log (C : ℝ) < (n : ℝ) * Real.log 3 := by nlinarith
  have hC_lt : (C : ℝ) < (3 : ℝ) ^ n := by
    rw [← Real.log_lt_log_iff hCposR (by positivity), Real.log_pow]
    exact hlog_strict
  have hC_lt_nat : C < 3 ^ n := by exact_mod_cast hC_lt
  exact lt_of_le_of_lt hL_le_C hC_lt_nat

theorem lcm_lt_three_pow {n : ℕ} (hn : 1 ≤ n) : Finset.lcmInterval 0 n < 3 ^ n := by
  by_cases h : n ≤ 4096
  · exact lcm_lt_three_pow_le_4096 hn h
  · exact lcm_lt_three_pow_gt_4096 (Nat.lt_of_not_ge h)

/- Section 3: Exact interval multiple counting and divisibility P_m | P_n * lcm(1..k-1) -/

private lemma card_multiples_Ioc (a k d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc 0 k).filter (fun i => d ∣ a + i)).card = (a + k) / d - a / d := by
  have hbij : ((Finset.Ioc 0 k).filter (fun i => d ∣ a + i)).card =
      (Finset.Ioc (a / d) ((a + k) / d)).card := by
    refine Finset.card_bij (fun i _ => (a + i) / d) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hi ⊢
      rcases hi with ⟨⟨hi1, hik⟩, hdiv⟩
      obtain ⟨q, hq⟩ := hdiv
      have hq_eq : (a + i) / d = q := by rw [hq, Nat.mul_div_cancel_left q hd]
      rw [hq_eq]
      constructor
      · by_contra hle
        have h1 : q ≤ a / d := Nat.le_of_not_lt hle
        have h2 : d * q ≤ d * (a / d) := Nat.mul_le_mul_left d h1
        have h3 : d * (a / d) ≤ a := Nat.mul_div_le a d
        omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
    · intro i1 hi1 i2 hi2 heq
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hi1 hi2
      have h1 := Nat.mul_div_cancel' hi1.2
      have h2 := Nat.mul_div_cancel' hi2.2
      rw [heq] at h1
      omega
    · intro q hq
      simp only [Finset.mem_Ioc] at hq
      have hlo : a < d * q := by
        have h1 : a / d + 1 ≤ q := by omega
        have h2 := Nat.lt_mul_div_succ a hd
        have h3 : d * (a / d + 1) ≤ d * q := Nat.mul_le_mul_left d h1
        omega
      have hhi : d * q ≤ a + k := by
        have := (Nat.le_div_iff_mul_le hd).mp hq.2
        rw [Nat.mul_comm] at this
        exact this
      refine ⟨d * q - a, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by omega, by omega⟩, ⟨q, by omega⟩⟩
      · rw [show a + (d * q - a) = d * q by omega, Nat.mul_div_cancel_left q hd]
  rw [hbij, Nat.card_Ioc]

private lemma card_multiples_diff_le (m n k d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc 0 k).filter (fun i => d ∣ m + i)).card - 1 ≤
      (((Finset.Ioc 0 k).filter (fun i => d ∣ n + i)).card - 1) +
        (if d ≤ k - 1 then 1 else 0) := by
  rw [card_multiples_Ioc m k d hd, card_multiples_Ioc n k d hd]
  have hm_lo : k / d ≤ (m + k) / d - m / d := by
    have h1 := Nat.div_add_mod m d
    have h2 := Nat.div_add_mod k d
    have h3 : (m / d + k / d) * d ≤ m + k := by
      rw [Nat.add_mul, Nat.mul_comm (m / d) d, Nat.mul_comm (k / d) d]; omega
    have h4 : m / d + k / d ≤ (m + k) / d := (Nat.le_div_iff_mul_le hd).mpr h3
    omega
  have hm_hi : (m + k) / d - m / d ≤ k / d + 1 := by
    have h6 : (m + k) / d < m / d + k / d + 2 := by
      have h1 := Nat.div_add_mod m d
      have h2 := Nat.div_add_mod k d
      have h3 := Nat.mod_lt m hd
      have h4 := Nat.mod_lt k hd
      have h5 : m + k < (m / d + k / d + 2) * d := by
        calc
          m + k = (d * (m / d) + m % d) + (d * (k / d) + k % d) := by rw [h1, h2]
          _ < (d * (m / d) + d) + (d * (k / d) + d) := by omega
          _ = (m / d + k / d + 2) * d := by ring
      exact (Nat.div_lt_iff_lt_mul hd).mpr h5
    exact Nat.sub_le_iff_le_add.mpr (by have h := Nat.le_of_lt_succ h6; linarith)
  have hn_lo : k / d ≤ (n + k) / d - n / d := by
    have h1 := Nat.div_add_mod n d
    have h2 := Nat.div_add_mod k d
    have h3 : (n / d + k / d) * d ≤ n + k := by
      rw [Nat.add_mul, Nat.mul_comm (n / d) d, Nat.mul_comm (k / d) d]; omega
    have h4 : n / d + k / d ≤ (n + k) / d := (Nat.le_div_iff_mul_le hd).mpr h3
    omega
  split_ifs with hle
  · omega
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · have hkd_le : k ≤ d := by omega
      by_cases heq : k = d
      · subst heq
        rw [Nat.add_div_right m hd]
        omega
      · have hlt : k < d := by omega
        have hkd0 : k / d = 0 := Nat.div_eq_of_lt hlt
        omega

private lemma prod_dvd_prod_mul_lcm {m n k : ℕ}
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    (∏ i ∈ Finset.Ioc 0 k, (m + i)) ∣
      (∏ i ∈ Finset.Ioc 0 k, (n + i)) * Finset.lcmInterval 0 (k - 1) := by
  have hPm_pos : 0 < ∏ i ∈ Finset.Ioc 0 k, (m + i) :=
    Finset.prod_pos (fun i hi => by simp only [Finset.mem_Ioc] at hi; omega)
  have hPn_pos : 0 < ∏ i ∈ Finset.Ioc 0 k, (n + i) :=
    Finset.prod_pos (fun i hi => by simp only [Finset.mem_Ioc] at hi; omega)
  have hL0_pos : 0 < Finset.lcmInterval 0 (k - 1) :=
    OMA.R_Erdos677_erdos_677_R2_H2_R4.lcmInterval_pos 0 (k - 1)
  rw [← Nat.factorization_le_iff_dvd hPm_pos.ne' (Nat.mul_pos hPn_pos hL0_pos).ne']
  intro p
  rw [Nat.factorization_mul hPn_pos.ne' hL0_pos.ne', Finsupp.add_apply]
  by_cases hp : p.Prime
  · set E := max ((Finset.lcmInterval m k).factorization p) ((Finset.lcmInterval n k).factorization p)
    have hdm := OMA.R_Erdos677_erdos_677_R2_H2_R4.defect_vp_eq_sum_card_sub_one m k p E hp (le_max_left _ _)
    have hdn := OMA.R_Erdos677_erdos_677_R2_H2_R4.defect_vp_eq_sum_card_sub_one n k p E hp (le_max_right _ _)
    have hLm_le : (Finset.lcmInterval m k).factorization p ≤ (∏ i ∈ Finset.Ioc 0 k, (m + i)).factorization p := by
      have hLpos := OMA.R_Erdos677_erdos_677_R2_H2_R4.lcmInterval_pos m k
      have hdvd : Finset.lcmInterval m k ∣ ∏ i ∈ Finset.Ioc 0 k, (m + i) := by
        unfold Finset.lcmInterval
        apply Finset.lcm_dvd
        intro x hx
        have hmem : x - m ∈ Finset.Ioc 0 k := by
          simp only [Finset.mem_Ioc] at hx ⊢; omega
        have hsub : m + (x - m) = x := by simp only [Finset.mem_Ioc] at hx; omega
        simpa [hsub] using Finset.dvd_prod_of_mem (fun i => m + i) hmem
      exact Nat.factorization_le_iff_dvd hLpos.ne' hPm_pos.ne' |>.mpr hdvd p
    have hLn_le : (Finset.lcmInterval n k).factorization p ≤ (∏ i ∈ Finset.Ioc 0 k, (n + i)).factorization p := by
      have hLpos := OMA.R_Erdos677_erdos_677_R2_H2_R4.lcmInterval_pos n k
      have hdvd : Finset.lcmInterval n k ∣ ∏ i ∈ Finset.Ioc 0 k, (n + i) := by
        unfold Finset.lcmInterval
        apply Finset.lcm_dvd
        intro x hx
        have hmem : x - n ∈ Finset.Ioc 0 k := by
          simp only [Finset.mem_Ioc] at hx ⊢; omega
        have hsub : n + (x - n) = x := by simp only [Finset.mem_Ioc] at hx; omega
        simpa [hsub] using Finset.dvd_prod_of_mem (fun i => n + i) hmem
      exact Nat.factorization_le_iff_dvd hLpos.ne' hPn_pos.ne' |>.mpr hdvd p
    have hsum_step :
        ∑ s ∈ Finset.Icc 1 E, (((Finset.Ioc 0 k).filter (fun i => p ^ s ∣ m + i)).card - 1) ≤
        (∑ s ∈ Finset.Icc 1 E, (((Finset.Ioc 0 k).filter (fun i => p ^ s ∣ n + i)).card - 1)) +
          ∑ s ∈ Finset.Icc 1 E, (if p ^ s ≤ k - 1 then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun s _ => card_multiples_diff_le m n k (p ^ s) (pow_pos hp.pos s))
    have hcount_le : ∑ s ∈ Finset.Icc 1 E, (if p ^ s ≤ k - 1 then 1 else 0) ≤
        (Finset.lcmInterval 0 (k - 1)).factorization p := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : (Finset.Icc 1 E).filter (fun s => p ^ s ≤ k - 1) ⊆
          Finset.Icc 1 ((Finset.lcmInterval 0 (k - 1)).factorization p) := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
        refine ⟨hs.1.1, ?_⟩
        rw [← hp.pow_dvd_iff_le_factorization hL0_pos.ne',
          OMA.R_Erdos677_erdos_677_R2_H2_R4.prime_pow_dvd_lcmInterval_iff hp]
        right
        refine ⟨p ^ s, Finset.mem_Ioc.mpr ⟨pow_pos hp.pos s, hs.2⟩, by rw [Nat.zero_add]⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    rw [heq] at hdm hLm_le
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.Hanson677

open Finset

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R4.H3 := by
  intro m n k hk _hmn h3 heq
  have hk0 : 0 < k := by omega
  have _ := hk0; by_cases hk1 : k = 1
  · subst hk1
    have hm1 : Finset.lcmInterval m 1 = m + 1 := by
      unfold Finset.lcmInterval
      have : Finset.Ioc m (m + 1) = {m + 1} := by ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [this, Finset.lcm_singleton]; simp
    have hn1 : Finset.lcmInterval n 1 = n + 1 := by
      unfold Finset.lcmInterval
      have : Finset.Ioc n (n + 1) = {n + 1} := by ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [this, Finset.lcm_singleton]; simp
    rw [hm1, hn1] at heq
    omega
  · have hk2 : 2 ≤ k := by omega
    have hdvd := OMA.Hanson677.prod_dvd_prod_mul_lcm heq
    have hPn_pos : 0 < ∏ i ∈ Finset.Ioc 0 k, (n + i) :=
      Finset.prod_pos (fun i hi => by simp only [Finset.mem_Ioc] at hi; omega)
    have hL0_pos : 0 < Finset.lcmInterval 0 (k - 1) :=
      OMA.R_Erdos677_erdos_677_R2_H2_R4.lcmInterval_pos 0 (k - 1)
    have hle : ∏ i ∈ Finset.Ioc 0 k, (m + i) ≤
        (∏ i ∈ Finset.Ioc 0 k, (n + i)) * Finset.lcmInterval 0 (k - 1) :=
      Nat.le_of_dvd (Nat.mul_pos hPn_pos hL0_pos) hdvd
    have h3prod : 3 ^ k * ∏ i ∈ Finset.Ioc 0 k, (n + i) ≤ ∏ i ∈ Finset.Ioc 0 k, (m + i) := by
      have hcard : (Finset.Ioc 0 k).card = k := by rw [Nat.card_Ioc]; omega
      nth_rw 1 [← hcard]
      rw [← Finset.prod_const 3, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod'
      intro i hi
      rcases Finset.mem_Ioc.mp hi with ⟨hi1, hik⟩
      omega
    have h3le : 3 ^ k ≤ Finset.lcmInterval 0 (k - 1) := by
      have hmul : (∏ i ∈ Finset.Ioc 0 k, (n + i)) * 3 ^ k ≤
          (∏ i ∈ Finset.Ioc 0 k, (n + i)) * Finset.lcmInterval 0 (k - 1) := by
        calc
          (∏ i ∈ Finset.Ioc 0 k, (n + i)) * 3 ^ k = 3 ^ k * ∏ i ∈ Finset.Ioc 0 k, (n + i) := Nat.mul_comm _ _
          _ ≤ ∏ i ∈ Finset.Ioc 0 k, (m + i) := h3prod
          _ ≤ (∏ i ∈ Finset.Ioc 0 k, (n + i)) * Finset.lcmInterval 0 (k - 1) := hle
      exact Nat.le_of_mul_le_mul_left hmul hPn_pos
    have hlt := OMA.Hanson677.lcm_lt_three_pow (n := k - 1) (by omega)
    have h3pow : 3 ^ (k - 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega

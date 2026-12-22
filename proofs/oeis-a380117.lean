import OMAStatements.S_oeis_a380117

namespace OeisA380117

def expMangoldt (k : ℕ) : ℤ :=
  if IsPrimePow k then (k.minFac : ℤ) else 1

def primeOrZero (k : ℕ) : ℤ :=
  if k.Prime then (k : ℤ) else 0

def a (n : ℕ) : ℤ :=
  (n : ℤ) - ∑ k ∈ Finset.Icc 1 n, (expMangoldt k - primeOrZero k)

def primeCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter Nat.Prime).card

def sumPrimes (n : ℕ) : ℕ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p

def primeSquareRace (n : ℕ) : ℤ :=
  (primeCount n : ℤ) - (sumPrimes (Nat.sqrt n) : ℤ)

def higherPrimePowerBias (n : ℕ) : ℤ :=
  a n - primeSquareRace n

noncomputable def completedXi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

noncomputable def zetaZeroCount (T : ℝ) : ℕ :=
  ∑ᶠ ρ : ℂ,
    if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
      (analyticOrderAt riemannZeta ρ).toNat
    else 0

noncomputable def zetaZeroSup : ℝ :=
  sSup {σ : ℝ | ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.re = σ}

noncomputable def seqMellin (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), (a ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-s - 1)

open MeasureTheory
open MeasureTheory.Measure (prod_restrict)
open intervalIntegral (integral_add_adjacent_intervals integral_congr
  integral_eq_sub_of_hasDerivAt integral_mono_on integral_of_le intervalIntegrable_id)
open Filter (Eventually Tendsto atTop eventually_of_mem univ_mem)
open Metric (ball ball_mem_nhds closedBall isOpen_ball mem_ball mem_closedBall sphere)
open Real (circleAverage cos exp_le_exp exp_one_gt_d9 exp_pos le_log_iff_exp_le log log_div
  log_exp log_le_iff_le_exp log_le_log log_le_sub_one_of_pos log_mul log_nonneg log_pos log_pow
  log_rpow norm_eq_abs norm_of_nonneg pi pi_gt_three pi_lt_four pi_pos rpow_add rpow_def_of_pos
  rpow_le_rpow rpow_le_rpow_of_exponent_le rpow_lt_one_of_one_lt_of_neg rpow_mul rpow_natCast
  rpow_neg rpow_nonneg rpow_one rpow_pos_of_pos rpow_two sin two_pi_pos)
open Complex (Gamma Gamma_add_one Gamma_ne_zero_of_re_pos I I_im I_re I_sq abs_im_le_norm
  abs_re_le_norm conj_I conj_ofReal continuous_conj continuous_ofReal continuous_re cpow_add
  cpow_def_of_ne_zero cpow_neg cpow_one equivRealProdCLM exp_mul_I hasDerivAt_exp imCLM
  normSq_apply norm_I norm_cpow_eq_rpow_re_of_pos norm_exp norm_exp_ofReal_mul_I
  norm_le_abs_re_add_abs_im norm_real ofRealCLM ofRealCLM_apply ofReal_add ofReal_cos ofReal_cpow
  ofReal_div ofReal_eq_zero ofReal_im ofReal_log ofReal_mul ofReal_natCast ofReal_ne_zero
  ofReal_neg ofReal_one ofReal_pow ofReal_re ofReal_sin ofReal_zero one_cpow reCLM re_le_norm
  sq_norm zero_cpow)
open Set (EqOn Finite Ici Iio Ioc Ioc_subset_Icc_self Ioi Ioo Subset indicator indicator_of_mem
  mem_Iio mem_compl_singleton_iff mem_univ uIcc_of_le uIoc_of_le univ)
open Finset (Icc_eq_empty dvd_lcm lcm_dvd mem_Icc mem_coe mem_erase mem_filter mem_image
  mem_insert mem_insert_of_mem mem_sigma mem_singleton mem_union_left mem_union_right mul_sum
  sum_congr sum_const sum_div sum_empty sum_filter sum_insert sum_le_sum
  sum_le_sum_of_subset_of_nonneg sum_mul sum_range_one sum_range_succ sum_sub_distrib sum_union)
open ENNReal (ofReal ofReal_le_ofReal)
open Nat (floor_le le_floor le_sqrt lt_floor_add_one sqrt_le)
open ArithmeticFunction (vonMangoldt)
open Or (inl inr)

private lemma tev (k : ℕ) : (1 : ℤ) - (expMangoldt k - primeOrZero k) = if k.Prime then 1 else if
  IsPrimePow k then 1 - (k.minFac : ℤ) else 0 := by
  unfold expMangoldt primeOrZero; by_cases hp : k.Prime
  · simp only [hp, hp.isPrimePow, ↓reduceIte, hp.minFac_eq]
    ring
  · by_cases qa : IsPrimePow k
    · simp only [hp, qa, ↓reduceIte]
      ring
    · simp only [hp, qa, ↓reduceIte]
      ring

theorem a_step (n : ℕ) :
    a (n + 1) - a n =
      if (n + 1).Prime then 1
      else if IsPrimePow (n + 1) then (1 : ℤ) - ((n + 1).minFac : ℤ)
      else 0 := by
  unfold a; have qa : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [mem_Icc, mem_insert]; omega
  have qb : n + 1 ∉ Finset.Icc 1 n := by simp only [mem_Icc]; omega
  rw [qa, sum_insert qb, Nat.cast_succ, ← tev (n + 1)]; ring

theorem a_eq_primeCount_sub_properPrimePowers (n : ℕ) :
    a n = (primeCount n : ℤ) -
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => IsPrimePow k ∧ ¬ k.Prime),
        ((k.minFac : ℤ) - 1) := by
  induction n with
  | zero =>
    unfold a primeCount; simp
  | succ m ih =>
    have qd := a_step m
    have ha : a (m + 1) = a m + (a (m + 1) - a m) := by ring
    have qb : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [mem_Icc, mem_insert]; omega
    have qa : m + 1 ∉ Finset.Icc 1 m := by simp only [mem_Icc]; omega
    rw [ha, qd, ih]; unfold primeCount; rw [qb, Finset.filter_insert, Finset.filter_insert]
    by_cases hp : (m + 1).Prime
    · simp only [hp, not_true_eq_false, and_false, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun h => qa (mem_filter.mp h).1), Nat.cast_succ]; ring
    · simp only [hp, not_false_eq_true, and_true, ↓reduceIte]
      by_cases qc : IsPrimePow (m + 1)
      · simp only [qc, ↓reduceIte]
        rw [sum_insert (fun h => qa (mem_filter.mp h).1)]; ring
      · simp only [qc, ↓reduceIte]
        ring

private lemma pre (n : ℕ) : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => IsPrimePow k ∧ ¬ k.Prime),
  ((k.minFac : ℤ) - 1) = ∑ pe ∈ (Finset.Icc 2 (Nat.log 2 n)).sigma (fun e => (Finset.Icc 1 n).filter
  (fun p => p.Prime ∧ p ^ e ≤ n)), ((pe.2 : ℤ) - 1) := by
  symm
  refine Finset.sum_bij (fun pe _ => pe.2 ^ pe.1) ?_ ?_ ?_ ?_
  · rintro ⟨e, p⟩ hpe
    simp only [mem_sigma, mem_Icc, mem_filter] at hpe
    rcases hpe with ⟨⟨qg, _⟩, ⟨_, hp, hle⟩⟩
    have qh : e ≠ 0 := by omega
    rw [mem_filter, mem_Icc]; refine ⟨⟨Nat.one_le_pow e p hp.pos, hle⟩, hp.isPrimePow.pow qh, ?_⟩
    exact Nat.Prime.not_prime_pow qg
  · rintro ⟨e₁, p₁⟩ h₁ ⟨e₂, p₂⟩ h₂ heq
    simp only [mem_sigma, mem_Icc, mem_filter] at h₁ h₂
    rcases h₁ with ⟨⟨qk, _⟩, _, hp₁, _⟩
    rcases h₂ with ⟨⟨ql, _⟩, _, hp₂, _⟩
    have qa : (p₁ ^ e₁).minFac = p₁ := hp₁.pow_minFac (by omega)
    have qb : (p₂ ^ e₂).minFac = p₂ := hp₂.pow_minFac (by omega)
    have qc : p₁ = p₂ := by rw [← qa, heq, qb]
    subst qc; have qd : e₁ = e₂ := Nat.pow_right_injective hp₁.two_le heq; subst qd
    rfl
  · intro k hk
    rw [mem_filter, mem_Icc] at hk
    rcases hk with ⟨⟨_, qj⟩, ⟨p, e, hp, he, rfl⟩, hnp⟩
    have qf : p.Prime := hp.nat_prime; have qg : 2 ≤ e := by
      by_contra qo
      have qm : e = 1 := by omega
      rw [qm, pow_one] at hnp; exact hnp qf
    have qn : 2 ^ e ≤ n := le_trans (Nat.pow_le_pow_left qf.two_le e) qj
    have qe : e ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) qn
    have qi : p ≤ n := le_trans (Nat.le_self_pow (by omega) p) qj; refine ⟨⟨e, p⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_Icc, mem_filter]; exact ⟨⟨qg, qe⟩, ⟨qf.pos, qi⟩, qf, qj⟩
  · rintro ⟨e, p⟩ hpe
    simp only [mem_sigma, mem_Icc, mem_filter] at hpe
    rcases hpe with ⟨⟨qg, _⟩, _, hp, _⟩
    have qh : e ≠ 0 := by omega
    rw [hp.pow_minFac qh]

theorem a_eq_primeCount_sub_exponent_sum (n : ℕ) :
    a n = (primeCount n : ℤ) -
      ∑ e ∈ Finset.Icc 2 (Nat.log 2 n),
        ∑ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p ^ e ≤ n), ((p : ℤ) - 1) := by
  rw [a_eq_primeCount_sub_properPrimePowers, pre, Finset.sum_sigma]

private lemma fip (n : ℕ) : (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p ^ 2 ≤ n) = (Finset.Icc 1
  (Nat.sqrt n)).filter Nat.Prime := by
  ext p
  simp only [mem_filter, mem_Icc]; constructor
  · rintro ⟨⟨hp1, _⟩, hp, qa⟩
    exact ⟨⟨hp1, le_sqrt.mpr (by simpa [sq] using qa)⟩, hp⟩
  · rintro ⟨⟨hp1, hps⟩, hp⟩
    have qa : p ^ 2 ≤ n := by simpa [sq] using le_sqrt.mp hps
    exact ⟨⟨hp1, le_trans (Nat.le_self_pow (by norm_num) p) qa⟩, hp, qa⟩

private lemma hie (n : ℕ) : higherPrimePowerBias n = (primeCount (Nat.sqrt n) : ℤ) - ∑ e ∈
  Finset.Icc 3 (Nat.log 2 n), ∑ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p ^ e ≤ n), ((p : ℤ)
  - 1) := by
  unfold higherPrimePowerBias primeSquareRace; rw [a_eq_primeCount_sub_exponent_sum]
  by_cases qf : 2 ≤ Nat.log 2 n
  · have qc : Finset.Icc 2 (Nat.log 2 n) = insert 2 (Finset.Icc 3 (Nat.log 2 n)) := by
      ext e
      simp only [mem_Icc, mem_insert]; omega
    have qe : (2 : ℕ) ∉ Finset.Icc 3 (Nat.log 2 n) := by simp only [mem_Icc]; omega
    rw [qc, sum_insert qe, fip]
    have qh : ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime, ((p : ℤ) - 1) = (sumPrimes
      (Nat.sqrt n) : ℤ) - (primeCount (Nat.sqrt n) : ℤ) := by
      unfold sumPrimes primeCount; rw [sum_sub_distrib, Nat.cast_sum]; simp
    rw [qh]; ring
  · have qa : Finset.Icc 2 (Nat.log 2 n) = ∅ := Icc_eq_empty (by omega)
    have qb : Finset.Icc 3 (Nat.log 2 n) = ∅ := Icc_eq_empty (by omega); have qj : n < 4 := by
      by_contra qk; have : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
      exact qf this
    have qg : Nat.sqrt n ≤ 1 := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by omega))
    have qd : (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p hp qi; have := (mem_Icc.mp hp).2; have := qi.two_le
      omega
    rw [qa, qb]; unfold sumPrimes primeCount; rw [qd]; simp

private lemma prl (n : ℕ) : primeCount n ≤ n := by
  unfold primeCount
  calc ((Finset.Icc 1 n).filter Nat.Prime).card
      ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ ≤ n := by simp

private lemma sui (m : ℕ) : (∑ k ∈ Finset.Icc 1 m, ((k : ℝ) - 1)) ≤ (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ r ih =>
    have qa : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have qb : r + 1 ∉ Finset.Icc 1 r := by simp only [mem_Icc]; omega
    rw [qa, sum_insert qb, Nat.cast_succ]; have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith

private lemma pr1 {n e : ℕ} (_ : 1 ≤ n) (he : 2 ≤ e) : (∑ p ∈ (Finset.Icc 1 n).filter (fun p =>
  p.Prime ∧ p ^ e ≤ n), ((p : ℝ) - 1)) ≤ (n : ℝ) ^ ((2 : ℝ) / (e : ℝ)) := by
  set m := ⌊(n : ℝ) ^ ((1 : ℝ) / (e : ℝ))⌋₊; have qd : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have qa : (0 : ℝ) < (e : ℝ) := by positivity
  have qc : (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p ^ e ≤ n) ⊆ Finset.Icc 1 m := by
    intro p hp; simp only [mem_filter, mem_Icc] at hp ⊢; refine ⟨hp.1.1, le_floor ?_⟩
    have qe : ((p : ℝ) ^ e) ≤ (n : ℝ) := by exact_mod_cast hp.2.2
    have qf : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    calc (p : ℝ) = ((p : ℝ) ^ (e : ℝ)) ^ ((1 : ℝ) / (e : ℝ)) := by
          rw [← rpow_mul qf, mul_one_div_cancel qa.ne', rpow_one]
      _ = ((p : ℝ) ^ e) ^ ((1 : ℝ) / (e : ℝ)) := by rw [rpow_natCast]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / (e : ℝ)) :=
          rpow_le_rpow (by positivity) qe (by positivity)
  have qb : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (e : ℝ)) := floor_le (rpow_nonneg qd _)
  calc (∑ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p ^ e ≤ n), ((p : ℝ) - 1))
      ≤ ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) - 1) := by
        refine sum_le_sum_of_subset_of_nonneg qc fun k hk _ => ?_
        have qg : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
        linarith
    _ ≤ (m : ℝ) ^ 2 := sui m
    _ ≤ ((n : ℝ) ^ ((1 : ℝ) / (e : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) qb 2
    _ = (n : ℝ) ^ ((2 : ℝ) / (e : ℝ)) := by
        rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul qd]; congr 1
        ring

private lemma nal {n : ℕ} (hn : 4 ≤ Nat.log 2 n) : ((Nat.log 2 n - 3 : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ)
  / 2) ≤ 3 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have hn0' : n ≠ 0 := fun h => by subst h; simp at hn
  have qh : 16 ≤ n := le_trans (by norm_num : 16 ≤ 2 ^ 4)
    (le_trans (Nat.pow_le_pow_right (by omega) hn) (Nat.pow_log_le_self 2 hn0'))
  have qc : (0 : ℝ) < (n : ℝ) := by positivity
  have qd : (2 : ℝ) ^ (Nat.log 2 n - 3) ≤ (n : ℝ) / 8 := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 n - 3) * 8 = (2 : ℝ) ^ Nat.log 2 n := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
    have h2 : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    linarith
  have qe : ((Nat.log 2 n - 3 : ℕ) : ℝ) * log 2 ≤ log ((n : ℝ) / 8) := by
    simpa [log_pow] using log_le_log (by positivity) qd
  set x : ℝ := ((n : ℝ) / 8) ^ ((1 : ℝ) / 6)
  have qa : 0 < x := by positivity
  have qf : log ((n : ℝ) / 8) ≤ 6 * (x / Real.exp 1) := by
    have h := log_le_sub_one_of_pos (div_pos qa (exp_pos 1))
    rw [log_div qa.ne' (exp_pos 1).ne', log_exp, log_rpow (by positivity)] at h; linarith
  have qg : x ≤ (n : ℝ) ^ ((1 : ℝ) / 6) / (7 / 5) := by
    rw [le_div_iff₀ (by norm_num)]; have qi : (7 : ℝ) / 5 ≤ (8 : ℝ) ^ ((1 : ℝ) / 6) := by
      calc (7 : ℝ) / 5 = (((7 : ℝ) / 5) ^ 6) ^ ((1 : ℝ) / 6) := by
            rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
        _ ≤ (8 : ℝ) ^ ((1 : ℝ) / 6) :=
            rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    rw [show x = (n : ℝ) ^ ((1 : ℝ) / 6) / (8 : ℝ) ^ ((1 : ℝ) / 6) from
      Real.div_rpow qc.le (by norm_num) _, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left qi (by positivity)
  have qb : ((Nat.log 2 n - 3 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have qk : (69 : ℝ) / 100 < log 2 := lt_of_le_of_lt (by norm_num) Real.log_two_gt_d9
    have ql : (27 : ℝ) / 10 < Real.exp 1 := lt_of_le_of_lt (by norm_num) exp_one_gt_d9
    have qj : x / Real.exp 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 6) * (50 / 189) := by
      rw [div_le_iff₀ (exp_pos 1)]; nlinarith [rpow_nonneg qc.le ((1 : ℝ) / 6)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n - 3), rpow_nonneg qc.le ((1 : ℝ) / 6)]
  calc ((Nat.log 2 n - 3 : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)
      ≤ (3 * (n : ℝ) ^ ((1 : ℝ) / 6)) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right qb (by positivity)
    _ = 3 * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [mul_assoc, ← rpow_add qc]; norm_num

theorem abs_higherPrimePowerBias_le (n : ℕ) (hn : 1 ≤ n) :
    |(higherPrimePowerBias n : ℝ)| ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have qc : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have qa : (higherPrimePowerBias n : ℝ) = (primeCount (Nat.sqrt n) : ℝ) - ∑ e ∈ Finset.Icc 3
    (Nat.log 2 n), ∑ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p ^ e ≤ n), ((p : ℝ) - 1) := by
    rw [hie]; simp only [Int.cast_sub, Int.cast_natCast, Int.cast_sum, Int.cast_one]
  have qf : (0 : ℝ) ≤ (primeCount (Nat.sqrt n) : ℝ) := Nat.cast_nonneg _
  have hA : (primeCount (Nat.sqrt n) : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : (primeCount (Nat.sqrt n) : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast prl (Nat.sqrt n)
    have h2 : (Nat.sqrt n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.nat_sqrt_le_real_sqrt
    have h3 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
      rpow_le_rpow_of_exponent_le qc (by norm_num); linarith
  have qg : (0 : ℝ) ≤ ∑ e ∈ Finset.Icc 3 (Nat.log 2 n), ∑ p ∈ (Finset.Icc 1 n).filter (fun p =>
    p.Prime ∧ p ^ e ≤ n), ((p : ℝ) - 1) := by
    refine Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun p hp => ?_
    have qh : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    linarith
  have hB : (∑ e ∈ Finset.Icc 3 (Nat.log 2 n), ∑ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p ^
    e ≤ n), ((p : ℝ) - 1)) ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    by_cases h3 : 3 ≤ Nat.log 2 n
    · have qd : Finset.Icc 3 (Nat.log 2 n) = insert 3 (Finset.Icc 4 (Nat.log 2 n)) := by
        ext e; simp only [mem_Icc, mem_insert]; omega
      have qb : (3 : ℕ) ∉ Finset.Icc 4 (Nat.log 2 n) := by simp only [mem_Icc]; omega
      rw [qd, sum_insert qb]
      have qi : (∑ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p ^ 3 ≤ n), ((p : ℝ) - 1)) ≤ (n :
        ℝ) ^ ((2 : ℝ) / 3) := by
        simpa using pr1 hn (by norm_num : 2 ≤ 3)
      have qj : (∑ e ∈ Finset.Icc 4 (Nat.log 2 n), ∑ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧
        p ^ e ≤ n), ((p : ℝ) - 1)) ≤ 3 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        by_cases h4 : 4 ≤ Nat.log 2 n
        · calc (∑ e ∈ Finset.Icc 4 (Nat.log 2 n),
              ∑ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p ^ e ≤ n), ((p : ℝ) - 1))
              ≤ ∑ _e ∈ Finset.Icc 4 (Nat.log 2 n), (n : ℝ) ^ ((1 : ℝ) / 2) := by
                refine sum_le_sum fun e he => ?_
                have he4' : 4 ≤ e := (mem_Icc.mp he).1
                have qe : (2 : ℝ) / (e : ℝ) ≤ (1 : ℝ) / 2 := by
                  have he' : (4 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he4'
                  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                exact le_trans (pr1 hn (by omega))
                  (rpow_le_rpow_of_exponent_le qc qe)
            _ = ((Finset.Icc 4 (Nat.log 2 n)).card : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by simp
            _ = ((Nat.log 2 n - 3 : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [Nat.card_Icc, show Nat.log 2 n + 1 - 4 = Nat.log 2 n - 3 by omega]
            _ ≤ 3 * (n : ℝ) ^ ((2 : ℝ) / 3) := nal h4
        · rw [Icc_eq_empty (by omega), sum_empty]; positivity
      linarith
    · rw [Icc_eq_empty (by omega), sum_empty]
      positivity
  rw [qa, abs_le]
  have qk : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  constructor <;> linarith

private lemma meo (z : ℂ) : Measurable (fun t : ℝ => (t : ℂ) ^ z) := by
  have qb : Measurable (fun t : ℝ => if 0 < t then Complex.exp (↑(log t) * z) else (0 : ℂ) ^ z)
    := by
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact Complex.continuous_exp.measurable.comp
      ((continuous_ofReal.measurable.comp Real.measurable_log).mul measurable_const)
  have qc : Measurable (fun t : ℝ => if t < 0 then Complex.exp ((↑(log (-t)) + ↑pi * I) * z) else 0)
    := by
    refine Measurable.ite measurableSet_Iio ?_ measurable_const
    exact Complex.continuous_exp.measurable.comp (((continuous_ofReal.measurable.comp
      (Real.measurable_log.comp measurable_neg)).add measurable_const).mul measurable_const)
  suffices heq : (fun t : ℝ => if t ∈ Iio (0 : ℝ) then (if t < 0 then Complex.exp ((↑(log (-t)) +
    ↑pi * I)
    * z) else 0) else (if 0 < t then Complex.exp (↑(log t) * z) else (0 : ℂ) ^ z)) =
      (fun t : ℝ => (t : ℂ) ^ z) by
    rw [← heq]; exact Measurable.ite measurableSet_Iio qc qb
  ext t
  by_cases qa : t < 0
  · have qd : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr qa.ne
    have qe : (t : ℂ).arg = pi := Complex.arg_ofReal_of_neg qa
    simp only [mem_Iio, qa, ↓reduceIte, cpow_def_of_ne_zero qd, Complex.log,
      norm_real, norm_eq_abs, abs_of_neg qa, qe]
  · simp only [mem_Iio, qa, ↓reduceIte]
    rcases lt_or_eq_of_le (not_lt.mp qa) with hgt | rfl
    · have qd : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr hgt.ne'
      simp [hgt, cpow_def_of_ne_zero qd, ofReal_log hgt.le]
    · simp

private lemma inm {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) : IntervalIntegrable
  (fun x => max (0 : ℝ) (f x)) volume a b := by
  refine ((hf.add hf.norm).div_const 2).congr fun x _ => ?_
  dsimp only [norm_eq_abs]
  rcases le_or_gt 0 (f x) with h | h
  · rw [abs_of_nonneg h, max_eq_right h]; ring
  · rw [abs_of_neg h, max_eq_left h.le]; ring

private lemma ish (α : ℝ) (z₀ : ℂ) : IsPreconnected ({w : ℂ | α < w.re} \ {z₀}) := by
  let S₁ : Set ℂ := {w : ℂ | α < w.re ∧ z₀.im < w.im}
  let S₂ : Set ℂ := {w : ℂ | max α z₀.re < w.re}
  let S₃ : Set ℂ := {w : ℂ | α < w.re ∧ w.im < z₀.im}
  have h1 : IsPreconnected S₁ := ((convex_halfSpace_gt reCLM.isLinear α).inter
    (convex_halfSpace_gt imCLM.isLinear z₀.im)).isPreconnected
  have h2 : IsPreconnected S₂ := (convex_halfSpace_gt reCLM.isLinear (max α z₀.re)).isPreconnected
  have h3 : IsPreconnected S₃ := ((convex_halfSpace_gt reCLM.isLinear α).inter
    (convex_halfSpace_lt imCLM.isLinear z₀.im)).isPreconnected
  let wp : ℂ := ((max α z₀.re + 1 : ℝ) : ℂ) + ((z₀.im + 1 : ℝ) : ℂ) * I
  let wm : ℂ := ((max α z₀.re + 1 : ℝ) : ℂ) + ((z₀.im - 1 : ℝ) : ℂ) * I
  have qc : IsPreconnected (S₁ ∪ S₂) := h1.union wp
    ⟨by simp [wp]; linarith [le_max_left α z₀.re], by simp [wp]⟩
    (show max α z₀.re < wp.re by simp [wp]) h2
  have qa : IsPreconnected ((S₁ ∪ S₂) ∪ S₃) := qc.union wm
    (inr (show max α z₀.re < wm.re by simp [wm]))
    ⟨by simp [wm]; linarith [le_max_left α z₀.re], by simp [wm]⟩ h3
  have qb : (S₁ ∪ S₂) ∪ S₃ ⊆ {w : ℂ | α < w.re} \ {z₀} := by
    rintro w ((⟨ha, hi⟩ | hr) | ⟨ha, hi⟩)
    · exact ⟨ha, fun h => by rw [h] at hi; exact lt_irrefl _ hi⟩
    · have hr' : max α z₀.re < w.re := hr
      refine ⟨lt_of_le_of_lt (le_max_left _ _) hr', fun h => ?_⟩
      rw [h] at hr'; exact not_lt.mpr (le_max_right α z₀.re) hr'
    · exact ⟨ha, fun h => by rw [h] at hi; exact lt_irrefl _ hi⟩
  have qd : {w : ℂ | α < w.re} \ {z₀} ⊆ closure ((S₁ ∪ S₂) ∪ S₃) := by
    rintro w ⟨ha, hwz⟩
    rcases lt_trichotomy w.im z₀.im with hlt | heq | hgt
    · exact subset_closure (inr ⟨ha, hlt⟩)
    · rcases lt_trichotomy w.re z₀.re with hrl | hre | hrg
      · rw [Metric.mem_closure_iff]
        intro ε hε; have ha' : α < w.re := ha
        refine ⟨w + ((ε / 2 : ℝ) : ℂ) * I, inl (inl ⟨by simp [ha'], by simp; linarith⟩), ?_⟩
        rw [dist_eq_norm, show w - (w + ((ε / 2 : ℝ) : ℂ) * I) =
          -(((ε / 2 : ℝ) : ℂ) * I) by ring, norm_neg, norm_mul, norm_I, mul_one,
          norm_real, norm_of_nonneg (by positivity)]; linarith
      · exact False.elim (hwz (Complex.ext hre heq))
      · exact subset_closure (inl (inr (max_lt ha hrg)))
    · exact subset_closure (inl (inl ⟨ha, hgt⟩))
  exact qa.subset_closure qb qd

private lemma aba (n : ℕ) : |(a n : ℝ)| ≤ 6 * (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold a; simp
  · have qb : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have qa : (a n : ℝ) = (primeSquareRace n : ℝ) + (higherPrimePowerBias n : ℝ) := by
      unfold higherPrimePowerBias; simp
    have qc : (primeCount n : ℝ) ≤ (n : ℝ) := by exact_mod_cast prl n
    have qd : (sumPrimes (Nat.sqrt n) : ℝ) ≤ (n : ℝ) := by
      unfold sumPrimes
      have h1 : ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime, p ≤ (Nat.sqrt n) * (Nat.sqrt n)
        := by
        calc ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime, p
            ≤ ∑ _p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime, Nat.sqrt n :=
              sum_le_sum fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).2
          _ = ((Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime).card * Nat.sqrt n := by simp
          _ ≤ Nat.sqrt n * Nat.sqrt n :=
              Nat.mul_le_mul_right _ (prl (Nat.sqrt n))
      exact_mod_cast le_trans h1 (sqrt_le n)
    have qe : |(primeSquareRace n : ℝ)| ≤ (n : ℝ) := by
      unfold primeSquareRace; simp only [Int.cast_sub, Int.cast_natCast]; rw [abs_le]
      have : (0 : ℝ) ≤ (primeCount n : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (sumPrimes (Nat.sqrt n) : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
    have qf : |(higherPrimePowerBias n : ℝ)| ≤ 4 * (n : ℝ) := le_trans (abs_higherPrimePowerBias_le
      n hn) (mul_le_mul_of_nonneg_left (le_trans (rpow_le_rpow_of_exponent_le qb
      (by norm_num : (2 : ℝ) / 3 ≤ 1)) (by rw [rpow_one])) (by norm_num)); rw [qa]
    linarith [abs_add_le (primeSquareRace n : ℝ) (higherPrimePowerBias n : ℝ)]

private lemma eum {s : ℂ} (hs : 1 < s.re) : riemannZeta s = s / (s - 1) - s * ∫ t in Ioi (1 : ℝ),
  ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  have qp : 0 < s.re := by linarith
  have qH : s - 1 ≠ 0 := fun h => by
    have : s.re = 1 := by
      have := congr_arg Complex.re h; simp at this
      linarith
    linarith
  have qa : IntegrableOn (fun t : ℝ => ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1) := by
    have ql : IntegrableOn (fun t : ℝ => t ^ (-s.re)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine ql.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (continuous_ofReal.measurable.comp (measurable_from_nat.comp Nat.measurable_floor)).mul
        ((meo _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have qI : (1 : ℝ) < t := ht
      have qc : 0 < t := by linarith
      rw [norm_mul, norm_real, norm_of_nonneg (Nat.cast_nonneg _), norm_cpow_eq_rpow_re_of_pos qc]
      have qw : (-s - 1).re = -s.re - 1 := by simp
      rw [qw]
      calc (⌊t⌋₊ : ℝ) * t ^ (-s.re - 1)
          ≤ t * t ^ (-s.re - 1) :=
            mul_le_mul_of_nonneg_right (floor_le qc.le) (rpow_nonneg qc.le _)
        _ = t ^ (-s.re) := by
            conv_lhs => arg 1; rw [← rpow_one t]
            rw [← rpow_add qc]; congr 1; ring
  have qg : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1) := by
    have ql : IntegrableOn (fun t : ℝ => t ^ (-s.re)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine ql.mono' ?_ ?_
    · exact (continuous_ofReal.measurable.mul (meo _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have qc : 0 < t := lt_trans one_pos ht
      rw [norm_mul, norm_real, norm_of_nonneg qc.le, norm_cpow_eq_rpow_re_of_pos qc]
      have qw : (-s - 1).re = -s.re - 1 := by simp
      rw [qw]
      conv_lhs => arg 1; rw [← rpow_one t]
      rw [← rpow_add qc]; exact le_of_eq (by congr 1; ring)
  have qm : IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1) := by
    have heq : EqOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (fun t : ℝ => (t :
      ℂ) * (t : ℂ) ^ (-s - 1) - ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1) := by
      intro t ht; have qc : 0 ≤ t := le_trans zero_le_one (Set.mem_Ioi.mp ht).le; dsimp only
      rw [← sub_mul, Int.fract, Int.floor_eq_iff.mpr ⟨by exact_mod_cast floor_le qc,
        by exact_mod_cast lt_floor_add_one t⟩]; push_cast; rfl
    exact (qg.sub qa).congr_fun (fun t ht => (heq ht).symm) measurableSet_Ioi
  have qj : ∫ t in Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-s - 1) = 1 / (s - 1) := by
    have heq : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1)) (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi
      1) := by
      intro t ht; have qc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (lt_trans one_pos ht).ne'; dsimp only
      have h1 := (cpow_add (1 : ℂ) (-s - 1) qc).symm; rw [cpow_one] at h1; rw [h1]; congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
    simp only [ofReal_one, one_cpow, neg_div]
    have qx : -s + 1 = -(s - 1) := by ring
    rw [qx, div_neg, neg_neg]
  have qn : ∀ k : ℕ, ∫ t in Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ)
    ^ (-s - 1) = ((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) ^ (-s) - ((k + 2 : ℕ) : ℂ) ^ (-s)) / s := by
    intro k
    have qB : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have qk : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : k + 1 ≤ k + 2)
    have qo : ∫ t in Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s -
      1) = ((k + 1 : ℕ) : ℂ) * ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-s - 1) := by
      rw [integral_of_le qk, ← integral_Ico_eq_integral_Ioc, ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
      have qC : ⌊t⌋₊ = k + 1 := (Nat.floor_eq_iff (le_trans qB.le ht.1)).mpr
        ⟨ht.1, by have h2 : t < ((k + 2 : ℕ) : ℝ) := ht.2; push_cast at h2 ⊢; linarith⟩
      simp [qC]
    have qq : -s - 1 ≠ -1 := fun h => by
      have : (-s - 1).re = (-1 : ℂ).re := congr_arg Complex.re h; simp at this; linarith
    rw [qo, integral_cpow (inr ⟨qq, by rw [uIcc_of_le qk]; intro h; linarith [h.1]⟩)]
    have qd : s ≠ 0 := fun h => by rw [h] at qp; simp at qp
    have qy : -s - 1 + 1 = -s := by ring
    rw [qy, div_neg, mul_neg, mul_div_assoc]; push_cast; ring
  have qr : HasSum (fun k : ℕ => ∫ t in Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ), ((⌊t⌋₊ : ℝ) :
    ℂ) * (t : ℂ) ^ (-s - 1)) (∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) := by
    have qh : (⋃ k : ℕ, Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)) = Ici (1 : ℝ) := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici]; constructor
      · rintro ⟨k, hk, _⟩
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
        linarith
      · intro ht
        refine ⟨⌊t⌋₊ - 1, ?_, ?_⟩
        · have qA : 1 ≤ ⌊t⌋₊ := le_floor (by exact_mod_cast ht)
          have : ((⌊t⌋₊ - 1 + 1 : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) := by exact_mod_cast Nat.sub_add_cancel qA
          rw [this]; exact floor_le (by linarith)
        · have qA : 1 ≤ ⌊t⌋₊ := le_floor (by exact_mod_cast ht)
          have : ((⌊t⌋₊ - 1 + 2 : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) + 1 := by
            rw [show ⌊t⌋₊ - 1 + 2 = ⌊t⌋₊ + 1 by omega]; push_cast; rfl
          rw [this]; exact lt_floor_add_one t
    have qs : Pairwise (Function.onFun Disjoint fun k : ℕ => Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ)
      : ℝ)) := by
      intro i j qG; rw [Function.onFun, Set.disjoint_left]; intro t hi hj
      rcases lt_or_gt_of_ne qG with hlt | hgt
      · have : ((i + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) :=
        by exact_mod_cast (show i + 2 ≤ j + 1 by omega)
        linarith [hi.2, hj.1]
      · have : ((j + 2 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) :=
        by exact_mod_cast (show j + 2 ≤ i + 1 by omega)
        linarith [hj.2, hi.1]
    have qt : IntegrableOn (fun t : ℝ => ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ici 1) :=
      qa.congr_set_ae Ioi_ae_eq_Ici.symm
    have qD := hasSum_integral_iUnion (fun k => measurableSet_Ico) qs (by rwa [qh])
    rwa [qh, integral_Ici_eq_integral_Ioi] at qD
  have qi : ∀ N : ℕ, s * (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) ^ (-s) - ((k
    + 2 : ℕ) : ℂ) ^ (-s)) / s) = (∑ k ∈ Finset.range N, (1 : ℂ) / ((k + 1 : ℕ) : ℂ) ^ s) - (N : ℂ) *
    ((N + 1 : ℕ) : ℂ) ^ (-s) := by
    have qd : s ≠ 0 := fun h => by rw [h] at qp; simp at qp
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih, sum_range_succ, mul_div_cancel₀ _ qd]
      have qE : ((m + 1 : ℕ) : ℂ) ^ (-s) = 1 / ((m + 1 : ℕ) : ℂ) ^ s := by rw [cpow_neg, one_div]
      rw [qE]; push_cast; rw [show (m : ℂ) + 1 + 1 = (m : ℂ) + 2 by ring1]; ring1
  have qu : Tendsto (fun N : ℕ => (N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have qF : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - s.re)) atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_add_atTop_nat 1))).congr
        fun N => by simp [Function.comp_apply, neg_sub]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) qF
    have qv : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [norm_mul, Complex.norm_natCast, ← ofReal_natCast (N + 1),
      norm_cpow_eq_rpow_re_of_pos qv, Complex.neg_re]
    calc (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re)
        ≤ ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) (by positivity)
      _ = ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
          rw [← Real.rpow_one_add' qv.le (by linarith), sub_eq_add_neg]
  have qe : HasSum (fun k : ℕ => (1 : ℂ) / ((k + 1 : ℕ) : ℂ) ^ s) (riemannZeta s) := by
    have qz : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) :=
      Complex.summable_one_div_nat_cpow.mpr hs; rw [zeta_eq_tsum_one_div_nat_cpow hs]
    have qd : s ≠ 0 := fun h => by rw [h] at qp; simp at qp
    have h0 : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ s = 0 := by rw [Nat.cast_zero, zero_cpow qd, div_zero]
    have h := (hasSum_nat_add_iff' 1).mpr qz.hasSum; rwa [sum_range_one, h0, sub_zero] at h
  have qb : s * ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) = riemannZeta s := by
    have h1 : Tendsto (fun N : ℕ => s * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ)
      ^ (-s) - ((k + 2 : ℕ) : ℂ) ^ (-s)) / s) atTop (nhds (s * ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℝ) : ℂ)
      * (t : ℂ) ^ (-s - 1))) := by
      exact (qr.tendsto_sum_nat.const_mul s).congr fun N => by simp_rw [qn]
    have h2 : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, (1 : ℂ) / ((k + 1 : ℕ) : ℂ) ^ s) - (N :
      ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s)) atTop (nhds (riemannZeta s - 0)) := qe.tendsto_sum_nat.sub qu
    simp_rw [qi] at h1
    simpa using tendsto_nhds_unique h1 h2
  have qf : ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) = (∫ t in Ioi (1 : ℝ),
    (t : ℂ) * (t : ℂ) ^ (-s - 1)) - ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
    rw [← MeasureTheory.integral_sub qg qa]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have qc : 0 ≤ t := le_trans zero_le_one (Set.mem_Ioi.mp ht).le
    rw [← sub_mul, Int.fract, Int.floor_eq_iff.mpr ⟨by exact_mod_cast floor_le qc,
      by exact_mod_cast lt_floor_add_one t⟩]; simp
  rw [qf, qj, mul_sub, qb, mul_one_div]; ring

private lemma eu1 {s : ℂ} (hs : 0 < s.re) (qs : s ≠ 1) : riemannZeta s = s / (s - 1) - s * ∫ t in
  Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w ≠ 1}
  have qc : IsOpen U := (isOpen_lt continuous_const continuous_re).inter isOpen_ne
  have qa : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ (fun z : ℂ => ∫ t in Ioi (1 : ℝ), ((Int.fract t :
    ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) w := by
    intro w hw; set ε := w.re / 2; have hε : 0 < ε := half_pos hw
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w hε) ?_ ?_ (F' := fun z
      t => ((Int.fract t : ℝ) : ℂ) * ((t : ℂ) ^ (-z - 1) * (-Complex.log (t : ℂ)))) ?_ (bound := fun
      t => log t * t ^ (-ε - 1)) ?_ ?_ ?_).2.differentiableAt
    · refine Eventually.of_forall fun z => ?_
      exact ((continuous_ofReal.measurable.comp measurable_fract).mul (meo _)).aestronglyMeasurable
    · refine (integrableOn_Ioi_rpow_of_lt (by linarith : -w.re - 1 < -1) one_pos).mono' ?_ ?_
      · exact ((continuous_ofReal.measurable.comp measurable_fract).mul
          (meo _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have qb : 0 < t := lt_trans one_pos ht
        rw [norm_mul, norm_real, norm_of_nonneg (Int.fract_nonneg t),
          norm_cpow_eq_rpow_re_of_pos qb]
        have qh : (-w - 1).re = -w.re - 1 := by simp
        rw [qh]; exact mul_le_of_le_one_left (rpow_nonneg qb.le _) (Int.fract_lt_one t).le
    · exact ((continuous_ofReal.measurable.comp measurable_fract).mul ((meo _).mul
        (Complex.measurable_log.comp continuous_ofReal.measurable).neg)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have qd : (1 : ℝ) < t := ht; have qb : 0 < t := lt_trans one_pos qd; have qm : ε < z.re := by
        have : |z.re - w.re| < ε := lt_of_le_of_lt (abs_re_le_norm (z - w))
          (by simpa [mem_ball, dist_eq_norm] using hz)
        rw [abs_lt] at this; simp only [ε] at this ⊢; linarith
      rw [norm_mul, norm_mul, norm_neg, norm_real, norm_of_nonneg (Int.fract_nonneg t),
        norm_cpow_eq_rpow_re_of_pos qb, ← ofReal_log qb.le, norm_real, norm_of_nonneg (log_nonneg
        qd.le)]
      have qh : (-z - 1).re = -z.re - 1 := by simp
      rw [qh, mul_comm (t ^ (-z.re - 1)) (log t)]
      calc Int.fract t * (log t * t ^ (-z.re - 1))
          ≤ 1 * (log t * t ^ (-z.re - 1)) :=
            mul_le_mul_of_nonneg_right (Int.fract_lt_one t).le (mul_nonneg (log_nonneg qd.le)
              (by positivity))
        _ = log t * t ^ (-z.re - 1) := one_mul _
        _ ≤ log t * t ^ (-ε - 1) :=
            mul_le_mul_of_nonneg_left
              (rpow_le_rpow_of_exponent_le qd.le (by linarith))
              (log_nonneg qd.le)
    · have qi : IntegrableOn (fun t : ℝ => (2 / ε) * t ^ (-(ε / 2) - 1)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul (2 / ε)
      refine qi.mono' ?_ ?_
      · have hc : ContinuousOn (fun t : ℝ => log t * t ^ (-ε - 1)) (Ioi 1) := fun t (ht : 1 < t) =>
          ((Real.continuousAt_log (lt_trans one_pos ht).ne').mul (continuousAt_id.rpow_const (inl
          (lt_trans one_pos ht).ne'))).continuousWithinAt
        exact hc.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have qd : (1 : ℝ) < t := ht; have qb : 0 < t := lt_trans one_pos qd
        rw [norm_of_nonneg (mul_nonneg (log_nonneg qd.le) (by positivity))]
        have qj : log t ≤ (2 / ε) * t ^ (ε / 2) := by
          have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos qb (ε / 2)); rw [log_rpow qb] at h1
          have h2 : (ε / 2) * log t ≤ t ^ (ε / 2) := by linarith
          calc log t ≤ t ^ (ε / 2) / (ε / 2) := (le_div_iff₀ (half_pos hε)).mpr (by linarith)
            _ = (2 / ε) * t ^ (ε / 2) := by ring
        calc log t * t ^ (-ε - 1)
            ≤ ((2 / ε) * t ^ (ε / 2)) * t ^ (-ε - 1) :=
              mul_le_mul_of_nonneg_right qj (by positivity)
          _ = (2 / ε) * t ^ (-(ε / 2) - 1) := by rw [mul_assoc, ← rpow_add qb]; congr 2; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
      have qb : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (lt_trans one_pos ht).ne'
      have qn : HasDerivAt (fun z : ℂ => -z - 1) (-1) z := (hasDerivAt_id z).neg.sub_const 1
      have qo : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-z - 1)) ((t : ℂ) ^ (-z - 1) * Complex.log (t :
        ℂ) * (-1)) z := qn.const_cpow (inl qb)
      simpa [mul_assoc] using qo.const_mul ((Int.fract t : ℝ) : ℂ)
  have qk : AnalyticOnNhd ℂ riemannZeta U := fun w hw =>
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) w hw.2
  have ql : AnalyticOnNhd ℂ (fun w : ℂ => w / (w - 1) - w * ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) :
    ℂ) * (t : ℂ) ^ (-w - 1)) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) qc
    have qp : w - 1 ≠ 0 := sub_ne_zero.mpr hw.2
    have qe : DifferentiableAt ℂ (fun z : ℂ => z - 1) w := differentiableAt_id.sub_const 1
    exact ((differentiableAt_id.div qe qp).sub (differentiableAt_id.mul (qa w
      hw.1).choose_spec.differentiableAt)).differentiableWithinAt
  have qf : IsPreconnected U := by
    have qg : U = {w : ℂ | 0 < w.re} \ {1} := by ext w; simp [U]
    rw [qg]; exact ish 0 1
  have qq : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have qr : riemannZeta =ᶠ[nhds (2 : ℂ)] (fun w : ℂ => w / (w - 1) - w * ∫ t in Ioi (1 : ℝ),
    ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    exact eum hw
  exact qk.eqOn_of_preconnected_of_eventuallyEq ql qf qq qr ⟨hs, qs⟩

theorem riemannZeta_neg_on_unit_interval (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta (σ : ℂ)).re < 0 ∧ riemannZeta (σ : ℂ) ≠ 0 := by
  have qe : (σ : ℂ) ≠ 1 := by exact_mod_cast h1.ne
  have qf := eu1 (by simpa using h0) qe
  have qa : 0 ≤ (∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re := by
    have heq : (∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re = ∫ t in
      Ioi (1 : ℝ), Int.fract t * t ^ (-σ - 1) := by
      have qb : EqOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) (fun t : ℝ =>
        ((Int.fract t * t ^ (-σ - 1) : ℝ) : ℂ)) (Ioi 1) := by
        intro t ht; have qg : 0 < t := lt_trans one_pos ht; dsimp only
        rw [ofReal_mul, ofReal_cpow qg.le]; push_cast; rfl
      rw [setIntegral_congr_fun measurableSet_Ioi qb]
      exact (congr_arg Complex.re integral_ofReal).trans (ofReal_re _)
    rw [heq]; exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Int.fract_nonneg t) (rpow_nonneg (lt_trans one_pos ht).le _)
  have qc : (riemannZeta (σ : ℂ)).re < 0 := by
    rw [qf]; have qd : ((σ : ℂ) / ((σ : ℂ) - 1)).re = σ / (σ - 1) := by
      norm_cast
    simp only [Complex.sub_re, qd, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have qh : σ / (σ - 1) < 0 := div_neg_of_pos_of_neg h0 (by linarith); nlinarith
  exact ⟨qc, fun hz => by rw [hz, Complex.zero_re] at qc; exact lt_irrefl 0 qc⟩

private lemma nor {s : ℂ} (hs : (1 : ℝ) / 4 ≤ s.re) (qe : (1 : ℝ) / 4 ≤ ‖s - 1‖) : ‖riemannZeta s‖ ≤
  8 * (‖s‖ + 1) := by
  have qa : s ≠ 1 := fun h => by simp [h] at qe; linarith
  rw [eu1 (by linarith) qa]
  have qd : ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ 4 := by
    calc ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
        ≤ ∫ t in Ioi (1 : ℝ), ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-(1 : ℝ) / 4 - 1) := by
          refine setIntegral_mono_on ?_
            (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos) measurableSet_Ioi fun t ht => ?_
          · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(1 : ℝ) / 4 - 1 < -1)
              one_pos).mono' ?_ ?_
            · exact ((continuous_ofReal.measurable.comp measurable_fract).mul
                (meo _)).norm.aestronglyMeasurable
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              have qb : 0 < t := lt_trans one_pos ht
              rw [norm_of_nonneg (norm_nonneg _), norm_mul, norm_real,
                norm_of_nonneg (Int.fract_nonneg t), norm_cpow_eq_rpow_re_of_pos qb]
              have qc : (-s - 1).re = -s.re - 1 := by simp
              rw [qc]
              exact le_trans (mul_le_of_le_one_left (by positivity) (Int.fract_lt_one t).le)
                (rpow_le_rpow_of_exponent_le ht.le (by linarith))
          · have qb : 0 < t := lt_trans one_pos ht
            rw [norm_mul, norm_real, norm_of_nonneg (Int.fract_nonneg t),
              norm_cpow_eq_rpow_re_of_pos qb]
            have qc : (-s - 1).re = -s.re - 1 := by simp
            rw [qc]; exact le_trans (mul_le_of_le_one_left (by positivity) (Int.fract_lt_one t).le)
              (rpow_le_rpow_of_exponent_le ht.le (by linarith))
      _ = 4 := by rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num
  have h1 : ‖s / (s - 1)‖ ≤ 4 * ‖s‖ := by
    rw [norm_div]
    exact (div_le_iff₀ (by linarith : 0 < ‖s - 1‖)).mpr (by nlinarith [norm_nonneg s])
  calc ‖s / (s - 1) -
        s * ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ‖s / (s - 1)‖ +
          ‖s‖ * ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ 4 * ‖s‖ + ‖s‖ * 4 := by nlinarith [norm_nonneg s]
    _ ≤ 8 * (‖s‖ + 1) := by linarith

private lemma no1 {s : ℂ} (hs : 2 ≤ s.re) : (1 : ℝ) / 3 ≤ ‖riemannZeta s‖ := by
  have qg : 1 < s.re := by linarith
  have qc : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) :=
    Complex.summable_one_div_nat_cpow.mpr qg
  have qd : riemannZeta s = 1 + ∑' k : ℕ, (1 : ℂ) / ((k + 2 : ℕ) : ℂ) ^ s := by
    rw [zeta_eq_tsum_one_div_nat_cpow qg, ← qc.sum_add_tsum_nat_add 2, sum_range_succ,
      sum_range_one]
    have qf : s ≠ 0 := fun h => by rw [h] at qg; norm_num at qg
    rw [Nat.cast_zero, zero_cpow qf, div_zero, zero_add, Nat.cast_one, one_cpow, div_one, add_comm]
  have qa : Summable (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have qb : (∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) = pi ^ 2 / 6 - 1 := by
    have h2 := hasSum_zeta_two.tsum_eq
    have qi := (Real.summable_one_div_nat_pow.mpr one_lt_two).sum_add_tsum_nat_add 2
    rw [sum_range_succ, sum_range_one] at qi
    simp only [Nat.cast_zero, Nat.cast_one, one_pow, div_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, zero_add] at qi; linarith
  have qe : ‖∑' k : ℕ, (1 : ℂ) / ((k + 2 : ℕ) : ℂ) ^ s‖ ≤ pi ^ 2 / 6 - 1 := by
    rw [← qb]; refine le_trans (norm_tsum_le_tsum_norm ((summable_nat_add_iff 2).mpr qc).norm) ?_
    refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff 2).mpr qc).norm qa
    have hk : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    have qj : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    rw [norm_div, norm_one, ← ofReal_natCast (k + 2), norm_cpow_eq_rpow_re_of_pos qj]
    exact one_div_le_one_div_of_le (by positivity)
      (by simpa using rpow_le_rpow_of_exponent_le hk hs)
  have qk : pi ^ 2 / 6 - 1 ≤ (2 : ℝ) / 3 := by
    have hp : pi < 315 / 100 := by linarith [Real.pi_lt_d4]
    have ql : 0 < pi := pi_pos; nlinarith
  rw [qd]
  have qh : ‖(1 : ℂ)‖ - ‖∑' k : ℕ, (1 : ℂ) / ((k + 2 : ℕ) : ℂ) ^ s‖ ≤ ‖(1 : ℂ) + ∑' k : ℕ, (1 : ℂ) /
    ((k + 2 : ℕ) : ℂ) ^ s‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (-(∑' k : ℕ, (1 : ℂ) / ((k + 2 : ℕ) : ℂ) ^ s))
  rw [norm_one] at qh; linarith

private lemma coe {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) : completedXi s = (1 / 2 : ℂ) * s * (s - 1)
  * (pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s := by
  have qb : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm; have qc : (pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_pos.ne')]; exact Complex.exp_ne_zero _
  have hg : Gamma (s / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have qa : (pi : ℂ) ^ (-s / 2) * Gamma (s / 2) ≠ 0 := mul_ne_zero qc hg
  rw [riemannZeta_eq_completedRiemannZeta₀ qb]; unfold completedXi; field_simp [qb, hs1', qa]; ring

theorem completedXi_entire_and_symm :
    Differentiable ℂ completedXi ∧
      (∀ s : ℂ, completedXi (1 - s) = completedXi s) ∧
      (∀ s : ℂ, completedXi s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1) := by
  have qf : Differentiable ℂ completedXi := fun s => by
    unfold completedXi; exact (((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
      (differentiable_completedZeta₀ s)).add_const 1).div_const 2
  have qc : ∀ s : ℂ, completedXi (1 - s) = completedXi s := fun s => by
    unfold completedXi; rw [completedRiemannZeta₀_one_sub]; ring
  have qa : ∀ s : ℂ, 1 ≤ s.re → completedXi s ≠ 0 := by
    intro s hs; by_cases qd : s = 1
    · rw [qd]; unfold completedXi; norm_num
    · rw [coe (by linarith) qd]
      have qh : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
      have qi : (pi : ℂ) ^ (-s / 2) ≠ 0 := by
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_pos.ne')]; exact Complex.exp_ne_zero _
      have hg : Gamma (s / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) qh)
        (sub_ne_zero.mpr qd)) qi) hg) (riemannZeta_ne_zero_of_one_le_re hs)
  refine ⟨qf, qc, fun s => ⟨fun hz => ?_, fun ⟨hz, h0, h1⟩ => ?_⟩⟩
  · have qe : s.re < 1 := by
      by_contra qk; exact qa s (le_of_not_gt qk) hz
    have qb : 0 < s.re := by
      by_contra ql
      have qj : 1 ≤ (1 - s).re := by simp; linarith
      exact qa (1 - s) qj (by rw [qc]; exact hz)
    have qd : s ≠ 1 := fun h => by rw [h] at qe; simp at qe
    have qh : s ≠ 0 := fun h => by rw [h] at qb; simp at qb
    rw [coe qb qd] at hz; have qi : (pi : ℂ) ^ (-s / 2) ≠ 0 := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_pos.ne')]; exact Complex.exp_ne_zero _
    have hg : Gamma (s / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    have qg : (1 / 2 : ℂ) * s * (s - 1) * (pi : ℂ) ^ (-s / 2) * Gamma (s / 2) ≠ 0 := mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) qh) (sub_ne_zero.mpr qd)) qi) hg
    exact ⟨(mul_eq_zero.mp hz).resolve_left qg, qb, qe⟩
  · have qd : s ≠ 1 := fun h => by rw [h] at h1; simp at h1
    rw [coe h0 qd, hz, mul_zero]

private lemma cot : completedXi 2 ≠ 0 := by
  intro hz; have h := ((completedXi_entire_and_symm.2.2 2).mp hz).2.2; norm_num at h

private lemma anc {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : analyticOrderAt completedXi ρ =
  analyticOrderAt riemannZeta ρ := by
  have qg : ρ ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have qe : ρ ≠ 1 := fun h => by rw [h] at h1; simp at h1
  let qd : ℂ → ℂ := fun s => (1 / 2 : ℂ) * s * (s - 1) * (pi : ℂ) ^ (-s / 2) * Gamma (s / 2)
  have qi : completedXi =ᶠ[nhds ρ] fun s => qd s * riemannZeta s := by
    filter_upwards [((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).mem_nhds ⟨h0, h1⟩] with s hs
    exact coe hs.1 (fun h => by rw [h] at hs; norm_num at hs)
  have qa : AnalyticAt ℂ qd ρ := by
    refine DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re}) (fun s hs => ?_)
      ((isOpen_lt continuous_const continuous_re).mem_nhds h0)
    have qf : DifferentiableAt ℂ (fun w : ℂ => (pi : ℂ) ^ (-w / 2)) s :=
      ((differentiableAt_id.neg.div_const 2).const_cpow (inl (ofReal_ne_zero.mpr pi_pos.ne')))
    have qh : DifferentiableAt ℂ (fun w : ℂ => Gamma (w / 2)) s :=
      (Complex.differentiableAt_Gamma _ fun m hm => by
        have qj : (s / 2).re = (-(m : ℂ)).re := congr_arg Complex.re hm
        simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at qj
        have ql : 0 < s.re := hs
        have qm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith).comp s (differentiableAt_id.div_const 2)
    exact ((((differentiableAt_id.const_mul _).mul
      (differentiableAt_id.sub_const 1)).mul qf).mul qh).differentiableWithinAt
  have qb : qd ρ ≠ 0 := by
    have qk : (pi : ℂ) ^ (-ρ / 2) ≠ 0 := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_pos.ne')]; exact Complex.exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) qg) (sub_ne_zero.mpr qe))
      qk) (Gamma_ne_zero_of_re_pos (by simp; linarith))
  have qc : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ qe
  rw [analyticOrderAt_congr qi]; change analyticOrderAt (qd * riemannZeta) ρ = _
  rw [analyticOrderAt_mul qa qc, qa.analyticOrderAt_eq_zero.mpr qb, zero_add]

private lemma nog {z : ℂ} (hz : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
  refine setIntegral_mono_on (Complex.GammaIntegral_convergent hz).norm
    (Real.GammaIntegral_convergent hz) measurableSet_Ioi fun t ht => ?_
  have qa : 0 < t := ht
  rw [norm_mul, norm_real, norm_of_nonneg (exp_pos _).le, norm_cpow_eq_rpow_re_of_pos qa]; simp

private lemma reg {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 6) : Real.Gamma x ≤ 120 := by
  have hx : Real.Gamma x ≤ max (Real.Gamma 1) (Real.Gamma 6) :=
    (Real.convexOn_Gamma.le_max_of_mem_Icc (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 6)
    ⟨h1, h2⟩); have qa : Real.Gamma 1 = 1 := Real.Gamma_one; have qb : Real.Gamma 6 = 120 := by
    rw [show (6 : ℝ) = (5 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [qa, qb] at hx; exact le_trans hx (by norm_num)

private lemma nos {w : ℂ} : ‖Complex.sin ((pi : ℂ) * w)‖ ≤ Real.exp (pi * |w.im|) := by
  rw [Complex.sin, show -((pi : ℂ) * w) * I = -((pi : ℂ) * w * I) by ring]
  have h1 : ‖Complex.exp (-((pi : ℂ) * w * I))‖ ≤ Real.exp (pi * |w.im|) := by
    rw [norm_exp]; refine exp_le_exp.mpr ?_
    simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, sub_zero, zero_mul, add_zero, mul_one]; have : w.im ≤ |w.im| := le_abs_self w.im
    nlinarith [pi_pos]
  have h2 : ‖Complex.exp ((pi : ℂ) * w * I)‖ ≤ Real.exp (pi * |w.im|) := by
    rw [norm_exp]; refine exp_le_exp.mpr ?_
    simp only [Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im,
      I_re, I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
    have : -w.im ≤ |w.im| := neg_le_abs w.im; nlinarith [pi_pos]
  calc ‖(Complex.exp (-((pi : ℂ) * w * I)) -
          Complex.exp ((pi : ℂ) * w * I)) * I / 2‖
      ≤ (‖Complex.exp (-((pi : ℂ) * w * I))‖ +
          ‖Complex.exp ((pi : ℂ) * w * I)‖) / 2 := by
        rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
        exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ ≤ Real.exp (pi * |w.im|) := by linarith

private lemma lon : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → -2 * pi * |z.im| - C₀ ≤ log
  ‖Gamma z‖ := by
  let K : Set ℂ := equivRealProdCLM ⁻¹' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
  have qc : IsCompact K := equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod
    isCompact_Icc); have qe : K.Nonempty := ⟨1, by simp [K]⟩
  have qd : ContinuousOn (fun w : ℂ => log ‖Gamma w‖) K := by
    intro w hw; have qx : 1 ≤ w.re := hw.1.1; have qf : DifferentiableAt ℂ Gamma w :=
      Complex.differentiableAt_Gamma w fun m hm => by
        have := congr_arg Complex.re hm; simp at this
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
    exact (qf.continuousAt.norm.log (norm_ne_zero_iff.mpr
      (Gamma_ne_zero_of_re_pos (by linarith)))).continuousWithinAt
  rcases qc.exists_isMinOn qe qd with ⟨w₀, _, qi⟩
  refine ⟨max 4 (-log ‖Gamma w₀‖) + 1, by positivity, fun z h1 h2 => ?_⟩; by_cases qo : |z.im| ≤ 1
  · have qp : log ‖Gamma w₀‖ ≤ log ‖Gamma z‖ := qi ⟨⟨h1, h2⟩, abs_le.mp qo⟩
    have qy : 0 ≤ pi * |z.im| := mul_nonneg pi_pos.le (abs_nonneg _)
    have hm : -log ‖Gamma w₀‖ ≤ max 4 (-log ‖Gamma w₀‖) := le_max_right _ _; linarith
  · have qa : 1 < |z.im| := lt_of_not_ge qo
    have qq : z - 1 ≠ 0 := fun h => by
      have : z.im = 0 := by simpa using congr_arg Complex.im h
      rw [this, abs_zero] at qa; linarith
    have qr : 2 - z ≠ 0 := fun h => by
      have : z.im = 0 := by simpa using congr_arg Complex.im h
      rw [this, abs_zero] at qa; linarith
    have qg : Gamma z * Gamma (2 - z) = (z - 1) * ((pi : ℂ) / Complex.sin ((pi : ℂ) * (z - 1)))
      := by
      have qj : Gamma z = (z - 1) * Gamma (z - 1) := by simpa using Gamma_add_one (z - 1) qq
      have qh := Complex.Gamma_mul_Gamma_one_sub (z - 1)
      rw [show 1 - (z - 1) = 2 - z by ring] at qh; rw [qj, mul_assoc, qh]
    have qz : ‖Gamma (2 - z)‖ ≤ 120 := by
      have qj : Gamma (3 - z) = (2 - z) * Gamma (2 - z) := by
        convert Gamma_add_one (2 - z) qr using 2; ring
      have h3 : ‖Gamma (3 - z)‖ ≤ 120 := le_trans (nog (by simp; linarith)) (reg (by simp; linarith)
        (by simp; linarith))
      have qA : 1 ≤ ‖2 - z‖ := le_trans qa.le (by simpa using abs_im_le_norm (2 - z))
      have : ‖2 - z‖ * ‖Gamma (2 - z)‖ ≤ 120 := by rw [← norm_mul, ← qj]; exact h3
      nlinarith [norm_nonneg (Gamma (2 - z))]
    have qk : ‖Complex.sin ((pi : ℂ) * (z - 1))‖ ≤ Real.exp (pi * |z.im|) := by
      simpa using nos (w := z - 1)
    have qb : 0 < ‖Complex.sin ((pi : ℂ) * (z - 1))‖ := by
      refine norm_pos_iff.mpr fun hs => ?_
      rcases Complex.sin_eq_zero_iff.mp hs with ⟨k, hk⟩
      have qs : z - 1 = (k : ℂ) := mul_left_cancel₀ (ofReal_ne_zero.mpr pi_pos.ne')
        (by linear_combination hk)
      have : z.im = 0 := by simpa using congr_arg Complex.im qs
      rw [this, abs_zero] at qa; linarith
    have qt : 1 ≤ ‖z - 1‖ := le_trans qa.le (by simpa using abs_im_le_norm (z - 1))
    have qu : pi * Real.exp (-pi * |z.im|) ≤ ‖Gamma z‖ * ‖Gamma (2 - z)‖ := by
      rw [← norm_mul, qg, norm_mul, norm_div, norm_real, norm_of_nonneg pi_pos.le]
      have ql : pi * Real.exp (-pi * |z.im|) ≤ pi / ‖Complex.sin ((pi : ℂ) * (z - 1))‖ := by
        rw [le_div_iff₀ qb, mul_assoc]; refine mul_le_of_le_one_right pi_pos.le ?_
        calc Real.exp (-pi * |z.im|) * ‖Complex.sin ((pi : ℂ) * (z - 1))‖
            ≤ Real.exp (-pi * |z.im|) * Real.exp (pi * |z.im|) :=
              mul_le_mul_of_nonneg_left qk (by positivity)
          _ = 1 := by rw [← Real.exp_add]; simp
      calc pi * Real.exp (-pi * |z.im|)
          = 1 * (pi * Real.exp (-pi * |z.im|)) := (one_mul _).symm
        _ ≤ ‖z - 1‖ * (pi / ‖Complex.sin ((pi : ℂ) * (z - 1))‖) :=
            mul_le_mul qt ql (by positivity) (norm_nonneg _)
    have qv : Real.exp (-pi * |z.im|) / 40 ≤ ‖Gamma z‖ := by
      have qB : (3 : ℝ) < pi := pi_gt_three
      nlinarith [norm_nonneg (Gamma z), exp_pos (-pi * |z.im|)]
    have qm := log_le_log (by positivity) qv
    rw [log_div (by positivity) (by norm_num), log_exp] at qm; have qn : log 40 ≤ 4 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have he : (27 : ℝ) / 10 ≤ Real.exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
      have : ((27 : ℝ) / 10) ^ 4 ≤ Real.exp 4 := by
        rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) he 4
      linarith
    have qC : (4 : ℝ) ≤ max 4 (-log ‖Gamma w₀‖) := le_max_left _ _
    have qw : 0 ≤ pi * |z.im| := mul_nonneg pi_pos.le (abs_nonneg _); linarith

private lemma sul (m : ℕ) (x₀ y : ℝ) (qn : 1 ≤ x₀) (hm : 1 ≤ m) : (((m : ℝ) - 1) / 2) * log ((m : ℝ)
  ^ 2 + y ^ 2) - (m : ℝ) ≤ ∑ k ∈ Finset.range m, log (Real.sqrt ((x₀ + (k : ℝ)) ^ 2 + y ^ 2)) := by
  have qd : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have qa : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable (fun t : ℝ => ((1 : ℝ) / 2) * log (t ^ 2 +
    y ^ 2)) volume a b := by
    intro a b ha qu
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [uIcc_of_le qu] at ht
    have hp : t ^ 2 + y ^ 2 ≠ 0 := by nlinarith [ha, ht.1, sq_nonneg y]
    exact continuousWithinAt_const.mul
      ((((continuous_id.pow 2).add continuous_const).continuousAt.log hp).continuousWithinAt)
  have qg : ∫ t in (1 : ℝ)..((m : ℝ)), ((1 : ℝ) / 2) * log (t ^ 2 + y ^ 2) ≤ ∑ k ∈ Finset.range m,
    log (Real.sqrt ((x₀ + (k : ℝ)) ^ 2 + y ^ 2)) := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩; clear hm qd
    induction r with
    | zero =>
      rw [Nat.zero_add, Nat.cast_one, intervalIntegral.integral_same, Finset.range_one,
        Finset.sum_singleton, Nat.cast_zero, add_zero]
      exact log_nonneg (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg y]))
    | succ j ih =>
      have qe : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
      have qh : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j + 1 ≤ j + 1 + 1)
      rw [← integral_add_adjacent_intervals (qa 1 _ le_rfl qe) (qa _ _ qe qh), sum_range_succ]
      refine add_le_add ih ?_
      have qf : ∫ t in ((j + 1 : ℕ) : ℝ)..((j + 1 + 1 : ℕ) : ℝ), ((1 : ℝ) / 2) * log (t ^ 2 + y ^ 2)
        ≤ ∫ _t in ((j + 1 : ℕ) : ℝ)..((j + 1 + 1 : ℕ) : ℝ), ((1 : ℝ) / 2) * log ((x₀ + ((j + 1 : ℕ)
        : ℝ)) ^ 2 + y ^ 2) := by
        refine integral_mono_on qh (qa _ _ qe qh) intervalIntegrable_const fun t ht => ?_
        have qo : t ≤ x₀ + ((j + 1 : ℕ) : ℝ) := by
          have : ((j + 1 + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by norm_cast
          linarith [ht.2]
        exact mul_le_mul_of_nonneg_left (log_le_log (by nlinarith [qe, ht.1, sq_nonneg y])
          (by nlinarith [qe, ht.1])) (by norm_num)
      have qc : ∫ _t in ((j + 1 : ℕ) : ℝ)..((j + 1 + 1 : ℕ) : ℝ), ((1 : ℝ) / 2) * log ((x₀ + ((j + 1
        : ℕ) : ℝ)) ^ 2 + y ^ 2) = log (Real.sqrt ((x₀ + ((j + 1 : ℕ) : ℝ)) ^ 2 + y ^ 2)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have qi : ((j + 1 + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        have qj : 0 < (x₀ + ((j + 1 : ℕ) : ℝ)) ^ 2 + y ^ 2 := by positivity
        rw [qi, one_mul, Real.log_sqrt qj.le]; ring
      exact le_trans qf (le_of_eq qc)
  let F : ℝ → ℝ := fun t => ((1 : ℝ) / 2) * (t * log (t ^ 2 + y ^ 2)) - t
  let f' : ℝ → ℝ := fun t => ((1 : ℝ) / 2) * log (t ^ 2 + y ^ 2) + t ^ 2 / (t ^ 2 + y ^ 2) - 1
  have qk : ∀ t ∈ Set.uIcc (1 : ℝ) (m : ℝ), HasDerivAt F (f' t) t := by
    intro t ht; rw [uIcc_of_le qd] at ht
    have hp : 0 < t ^ 2 + y ^ 2 := by nlinarith [ht.1, sq_nonneg y]
    have qp : HasDerivAt (fun u : ℝ => u ^ 2 + y ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (y ^ 2)
    have qq : HasDerivAt (fun u : ℝ => log (u ^ 2 + y ^ 2)) ((2 * t) / (t ^ 2 + y ^ 2)) t := qp.log
      hp.ne'; have qr := (hasDerivAt_id t).mul qq
    refine ((qr.const_mul ((1 : ℝ) / 2)).sub (hasDerivAt_id t)).congr_deriv ?_
    dsimp only [f', id]; field_simp [hp.ne']
  have qb : IntervalIntegrable f' volume 1 (m : ℝ) := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [uIcc_of_le qd] at ht
    have hp : t ^ 2 + y ^ 2 ≠ 0 := by nlinarith [ht.1, sq_nonneg y]
    have hq : ContinuousAt (fun u : ℝ => u ^ 2 + y ^ 2) t :=
      ((continuous_id.pow 2).add continuous_const).continuousAt
    exact (((continuousAt_const.mul (hq.log hp)).add ((continuous_id.pow 2).continuousAt.div hq
      hp)).sub continuousAt_const).continuousWithinAt
  have qs : ∫ t in (1 : ℝ)..(m : ℝ), f' t = F (m : ℝ) - F 1 := integral_eq_sub_of_hasDerivAt qk qb
  have ql : ∫ t in (1 : ℝ)..(m : ℝ), f' t ≤ ∫ t in (1 : ℝ)..(m : ℝ), ((1 : ℝ) / 2) * log (t ^ 2 + y
    ^ 2) := by
    refine integral_mono_on qd qb (qa 1 _ le_rfl qd) fun t ht => ?_
    have hp : 0 < t ^ 2 + y ^ 2 := by nlinarith [ht.1, sq_nonneg y]
    have qt : t ^ 2 / (t ^ 2 + y ^ 2) ≤ 1 := (div_le_one hp).mpr (by nlinarith [sq_nonneg y])
    simp only [f']; linarith
  have qm : log (1 + y ^ 2) ≤ log ((m : ℝ) ^ 2 + y ^ 2) := log_le_log (by positivity) (by nlinarith)
  have qv : (((m : ℝ) - 1) / 2) * log ((m : ℝ) ^ 2 + y ^ 2) - (m : ℝ) ≤ F (m : ℝ) - F 1 := by
    simp only [F, one_pow, one_mul]; linarith
  linarith

private lemma gan (z₀ : ℂ) (m : ℕ) (qa : 0 < z₀.re) : Gamma (z₀ + (m : ℂ)) = Gamma z₀ * ∏ k ∈
  Finset.range m, (z₀ + (k : ℂ)) := by
  induction m with
  | zero => simp
  | succ j ih =>
    have qb : z₀ + (j : ℂ) ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ qb, ih, Finset.prod_range_succ]; ring

private lemma lo1 : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ z : ℂ, 1 ≤ z.re → (z.re - 3) * log ‖z‖ - C₁ * (‖z‖ + 1) ≤
  log ‖Gamma z‖ := by
  rcases lon with ⟨C₀, qz, qh⟩
  refine ⟨C₀ + 12, by linarith, fun z hz => ?_⟩; set m : ℕ := ⌊z.re - 1⌋₊; set z₀ : ℂ := z - (m : ℂ)
  have qi : 0 ≤ z.re - 1 := by linarith
  have qu : (m : ℝ) ≤ z.re - 1 := floor_le qi
  have qj : z.re - 1 < (m : ℝ) + 1 := lt_floor_add_one (z.re - 1)
  have qb : 1 ≤ z₀.re := by simp [z₀]; linarith
  have qe : z₀.re ≤ 2 := by simp [z₀]; linarith
  have qk : z = z₀ + (m : ℂ) := by simp [z₀]
  have qc := gan z₀ m (by linarith); rw [← qk] at qc
  have qf : Gamma z₀ ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have qd : (∏ k ∈ Finset.range m, (z₀ + (k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => fun h => by
      have := congr_arg Complex.re h; simp at this
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have qa : log ‖Gamma z‖ = log ‖Gamma z₀‖ + ∑ k ∈ Finset.range m, log (Real.sqrt ((z₀.re + (k : ℝ))
    ^ 2 + z.im ^ 2)) := by
    rw [qc, norm_mul, log_mul (norm_ne_zero_iff.mpr qf) (norm_ne_zero_iff.mpr qd), norm_prod,
      Real.log_prod (fun k _ => norm_ne_zero_iff.mpr fun h => by
        have := congr_arg Complex.re h; simp at this
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)]
    congr 1; refine sum_congr rfl fun k _ => ?_
    congr 1
    rw [Complex.norm_def, normSq_apply]
    have qA : (z₀ + (k : ℂ)).im = z.im := by simp [z₀]
    have qB : (z₀ + (k : ℂ)).re = z₀.re + (k : ℝ) := by simp
    rw [qA, qB]; congr 1; ring
  have qv : -2 * pi * |z.im| - C₀ ≤ log ‖Gamma z₀‖ := by simpa [z₀] using qh z₀ qb qe
  have ql : 1 ≤ ‖z‖ := le_trans hz (re_le_norm z); have qs : |z.im| ≤ ‖z‖ := abs_im_le_norm z
  have qt : z.re ≤ ‖z‖ := re_le_norm z; have qC : pi < 4 := pi_lt_four
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have qm : (∑ k ∈ Finset.range m,
        log (Real.sqrt ((z₀.re + (k : ℝ)) ^ 2 + z.im ^ 2))) = 0 := by simp [hm0]
    have qw : z.re ≤ 2 := by simp [hm0] at qj; linarith
    have qD : (z.re - 3) * log ‖z‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (log_nonneg ql); rw [qa, qm, add_zero]
    nlinarith [abs_nonneg z.im]
  · have qE := sul m z₀.re z.im qb hmpos
    have qg : ‖z‖ ^ 2 ≤ 9 * ((m : ℝ) ^ 2 + z.im ^ 2) := by
      have qx : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
      have qp : z.re ≤ 3 * (m : ℝ) := by linarith
      have qF : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [sq_norm, normSq_apply]; ring
      rw [qF]; nlinarith [sq_nonneg z.im]
    have qn : 2 * log ‖z‖ - log 9 ≤ log ((m : ℝ) ^ 2 + z.im ^ 2) := by
      have qx : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
      have h1 := log_le_log (by positivity) qg
      rw [log_pow, log_mul (by norm_num) (by positivity)] at h1
      simp only [Nat.cast_ofNat] at h1; linarith
    have qx : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
    have qy : log 9 ≤ 3 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have he : (27 : ℝ) / 10 ≤ Real.exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
      have : ((27 : ℝ) / 10) ^ 3 ≤ Real.exp 3 := by
        rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) he 3
      linarith
    have qo : ((m : ℝ) - 1) * log ‖z‖ - 3 * (m : ℝ) ≤ (((m : ℝ) - 1) / 2) * log ((m : ℝ) ^ 2 + z.im
      ^ 2) - (m : ℝ) := by
      nlinarith
    have qq : (z.re - 3) * log ‖z‖ ≤ ((m : ℝ) - 1) * log ‖z‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (log_nonneg ql)
    have qr : (m : ℝ) ≤ ‖z‖ := by linarith
    rw [qa]; nlinarith [abs_nonneg z.im]

private lemma lo2 (z : ℂ) (hz : 1 ≤ z.re) : log ‖Gamma z‖ ≤ z.re * log (‖z‖ + 2) + 5 := by
  set m : ℕ := ⌊z.re - 1⌋₊; set z₀ : ℂ := z - (m : ℂ)
  have qj : (m : ℝ) ≤ z.re - 1 := floor_le (by linarith)
  have qk : z.re - 1 < (m : ℝ) + 1 := lt_floor_add_one (z.re - 1)
  have qc : 1 ≤ z₀.re := by simp [z₀]; linarith
  have qg : z₀.re ≤ 2 := by simp [z₀]; linarith
  have qa := gan z₀ m (by linarith); rw [show z₀ + (m : ℂ) = z by simp [z₀]] at qa
  have ql : ‖Gamma z₀‖ ≤ 120 := le_trans (nog (by linarith)) (reg qc (by linarith))
  have qf : ‖∏ k ∈ Finset.range m, (z₀ + (k : ℂ))‖ ≤ (‖z‖ + 2) ^ m := by
    rw [norm_prod]
    calc ∏ k ∈ Finset.range m, ‖z₀ + (k : ℂ)‖
        ≤ ∏ _k ∈ Finset.range m, (‖z‖ + 2) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k hk => ?_
          have qp : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
          have qm : 0 ≤ (z₀ + (k : ℂ)).re := by
            simp; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
          have qh : (z₀ + (k : ℂ)).re ≤ z.re := by simp [z₀]; linarith
          have qd : (z₀ + (k : ℂ)).im = z.im := by simp [z₀]
          have qq : ‖z₀ + (k : ℂ)‖ ≤ ‖z‖ := by
            rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq_norm, sq_norm,
              normSq_apply, normSq_apply, qd]; nlinarith
          linarith
      _ = (‖z‖ + 2) ^ m := by simp
  have qb : 0 < ‖Gamma z‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by linarith))
  have qe : ‖Gamma z‖ ≤ 120 * (‖z‖ + 2) ^ m := by
    rw [qa, norm_mul]; exact mul_le_mul ql qf (norm_nonneg _) (by norm_num)
  have qi := log_le_log qb qe; rw [log_mul (by norm_num) (by positivity), log_pow] at qi
  have qn : log 120 ≤ 5 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have he : (27 : ℝ) / 10 ≤ Real.exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
    have : ((27 : ℝ) / 10) ^ 5 ≤ Real.exp 5 := by
      rw [show Real.exp 5 = Real.exp 1 ^ 5 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (by norm_num) he 5
    linarith
  have qo : (m : ℝ) * log (‖z‖ + 2) ≤ z.re * log (‖z‖ + 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (log_nonneg (by linarith [norm_nonneg z])); linarith

private lemma lo3 : ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ s : ℂ, 2 ≤ s.re → ((s.re / 2) - 3) * log (‖s‖ / 2) - C₂ *
  (‖s‖ + 1) ≤ log ‖completedXi s‖ := by
  rcases lo1 with ⟨C₁, qk, hG⟩
  refine ⟨C₁ + 8, by linarith, fun s hs => ?_⟩
  have qq : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have ql : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
  have qr : 2 ≤ ‖s‖ := le_trans hs (re_le_norm s)
  have qm : 1 ≤ ‖s - 1‖ := le_trans (by simp; linarith : (1 : ℝ) ≤ (s - 1).re) (re_le_norm (s - 1))
  have qb : (1 : ℝ) / 3 ≤ ‖riemannZeta s‖ := no1 hs
  have qa : ‖(pi : ℂ) ^ (-s / 2)‖ = pi ^ (-s.re / 2) := by
    rw [norm_cpow_eq_rpow_re_of_pos pi_pos]; simp [neg_div]
  have qc : (1 : ℝ) / 3 * pi ^ (-s.re / 2) * ‖Gamma (s / 2)‖ ≤ ‖completedXi s‖ := by
    rw [coe (by linarith) ql, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, qa]
    have qn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [qn]
    have h1 : (1 : ℝ) ≤ (1 / 2) * ‖s‖ * ‖s - 1‖ := by nlinarith
    have qo : 0 ≤ pi ^ (-s.re / 2) * ‖Gamma (s / 2)‖ := by positivity
    calc (1 : ℝ) / 3 * pi ^ (-s.re / 2) * ‖Gamma (s / 2)‖
        = (pi ^ (-s.re / 2) * ‖Gamma (s / 2)‖) * (1 / 3) := by ring
      _ ≤ (1 / 2 * ‖s‖ * ‖s - 1‖ * pi ^ (-s.re / 2) * ‖Gamma (s / 2)‖) *
            ‖riemannZeta s‖ := by
          refine mul_le_mul ?_ qb (by norm_num) (by positivity)
          calc pi ^ (-s.re / 2) * ‖Gamma (s / 2)‖
              = 1 * (pi ^ (-s.re / 2) * ‖Gamma (s / 2)‖) := (one_mul _).symm
            _ ≤ (1 / 2 * ‖s‖ * ‖s - 1‖) * (pi ^ (-s.re / 2) * ‖Gamma (s / 2)‖) :=
                mul_le_mul_of_nonneg_right h1 qo
            _ = 1 / 2 * ‖s‖ * ‖s - 1‖ * pi ^ (-s.re / 2) * ‖Gamma (s / 2)‖ := by ring
  have qd : 0 < ‖Gamma (s / 2)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by simp; linarith))
  have qg := log_le_log (by positivity) qc
  rw [log_mul (by positivity) qd.ne', log_mul (by norm_num) (by positivity), log_rpow pi_pos] at qg
  have qp := hG (s / 2) (by simp; linarith)
  have qh : ‖s / 2‖ = ‖s‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
  have qe : (s / 2).re = s.re / 2 := by simp
  rw [qh, qe] at qp; have qj : -log 3 ≤ (2 : ℝ) ∧ log ((1 : ℝ) / 3) ≥ -2 := by
    have hl : log 3 ≤ 2 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have he : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
      have : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
      linarith
    refine ⟨?_, ?_⟩
    · have := log_pos (by norm_num : (1 : ℝ) < 3); linarith
    · rw [one_div, Real.log_inv]; linarith
  have qi : log pi ≤ 2 := by
    rw [log_le_iff_le_exp pi_pos]
    have he : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
    have : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
    linarith [pi_lt_four]
  have qf : s.re ≤ ‖s‖ := re_le_norm s; nlinarith

private lemma lo4 {s : ℂ} (qs : (1 : ℝ) / 2 ≤ s.re) : ‖completedXi s‖ ≤ Real.exp (2 * (‖s‖ + 4) *
  log
  (‖s‖ + 4) + 20) := by
  by_cases qb : ‖s - 1‖ < 1 / 4
  · have qj : ∀ w ∈ sphere (1 : ℂ) (1 / 2), ‖completedXi w‖ ≤ Real.exp 20 := by
      intro w hw
      have qd : ‖w - 1‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have qe : (1 : ℝ) / 2 ≤ w.re := by
        have : |w.re - 1| ≤ 1 / 2 := le_trans (abs_re_le_norm (w - 1)) qd.le
        rw [abs_le] at this; linarith
      have qk : ‖w‖ ≤ 2 := by
        have : ‖w‖ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (w - 1) 1
        rw [norm_one, qd] at this; linarith
      have qt : w ≠ 1 := fun h => by simp [h] at qd
      have qp : w ≠ 0 := fun h => by rw [h] at qe; simp at qe; linarith
      have ql : Gamma (w / 2) = Gamma (w / 2 + 1) / (w / 2) := by
        have h0 : w / 2 ≠ 0 := div_ne_zero qp (by norm_num)
        rw [Gamma_add_one _ h0, mul_div_cancel_left₀ _ h0]
      rw [coe (by linarith) qt, ql]
      have heq : (1 / 2 : ℂ) * w * (w - 1) * (pi : ℂ) ^ (-w / 2) * (Gamma (w / 2 + 1) / (w / 2)) *
        riemannZeta w = (w - 1) * (pi : ℂ) ^ (-w / 2) * Gamma (w / 2 + 1) *
            riemannZeta w := by field_simp [qp]
      rw [heq, norm_mul, norm_mul, norm_mul, qd, norm_cpow_eq_rpow_re_of_pos pi_pos]
      have qf : pi ^ (-w / 2).re ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [pi_gt_three]) (by simp; linarith)
      have qu : ‖Gamma (w / 2 + 1)‖ ≤ 120 := le_trans (nog (by simp; linarith))
          (reg (by simp; linarith) (by
            have qv : |(w - 1).re| ≤ 1 / 2 := le_trans (abs_re_le_norm (w - 1)) (le_of_eq qd)
            have qC : w.re ≤ 3 / 2 :=
              by rw [Complex.sub_re, Complex.one_re, abs_le] at qv; linarith
            have qq : (w / 2 + 1).re = w.re / 2 + 1 := by simp
            linarith))
      have qw : ‖riemannZeta w‖ ≤ 24 := le_trans (nor (by linarith) (by linarith)) (by linarith)
      have qg : (1 : ℝ) / 2 * pi ^ (-w / 2).re * ‖Gamma (w / 2 + 1)‖ * ‖riemannZeta w‖ ≤ 1440 := by
        have h1 : (1 : ℝ) / 2 * pi ^ (-w / 2).re ≤ 1 / 2 := by nlinarith
        have h2 : ‖Gamma (w / 2 + 1)‖ * ‖riemannZeta w‖ ≤ 120 * 24 :=
          mul_le_mul qu qw (norm_nonneg _) (by norm_num)
        nlinarith [rpow_nonneg pi_pos.le (-w / 2).re]
      have qm : (1440 : ℝ) ≤ Real.exp 20 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
        have : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
          rw [show Real.exp 20 = Real.exp 1 ^ 20 by rw [← Real.exp_nat_mul]; norm_num]
          exact pow_le_pow_left₀ (by norm_num) he 20
        linarith
      exact le_trans qg qm
    have qh : ‖completedXi s‖ ≤ Real.exp 20 := Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_closedBall (x := (1 : ℂ)) (r := 1 / 2))
      completedXi_entire_and_symm.1.diffContOnCl
        (fun w hw => qj w (by
          rwa [frontier_closedBall (1 : ℂ) (by norm_num : (1 : ℝ) / 2 ≠ 0)] at hw))
        (subset_closure (show s ∈ closedBall (1 : ℂ) (1 / 2) by
          rw [mem_closedBall, dist_eq_norm]; linarith [qb]))
    refine le_trans qh (exp_le_exp.mpr ?_); have : 0 ≤ 2 * (‖s‖ + 4) * log (‖s‖ + 4) :=
      mul_nonneg (by positivity) (log_nonneg (by linarith [norm_nonneg s]))
    linarith
  · have qa : (1 : ℝ) / 4 ≤ ‖s - 1‖ := le_of_not_gt qb
    have qx : s ≠ 1 := fun h => by simp [h] at qa; linarith
    have qr : s ≠ 0 := fun h => by rw [h] at qs; simp at qs; linarith
    have ql : Gamma (s / 2) = Gamma (s / 2 + 1) / (s / 2) := by
      have h0 : s / 2 ≠ 0 := div_ne_zero qr (by norm_num)
      rw [Gamma_add_one _ h0, mul_div_cancel_left₀ _ h0]
    rw [coe (by linarith) qx, ql]
    have heq : (1 / 2 : ℂ) * s * (s - 1) * (pi : ℂ) ^ (-s / 2) * (Gamma (s / 2 + 1) / (s / 2)) *
      riemannZeta s = (s - 1) * (pi : ℂ) ^ (-s / 2) * Gamma (s / 2 + 1) *
          riemannZeta s := by field_simp [qr]
    rw [heq, norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos pi_pos]
    have qf : pi ^ (-s / 2).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [pi_gt_three]) (by simp; linarith)
    have qc : ‖s - 1‖ ≤ ‖s‖ + 4 := by have := norm_sub_le s 1; rw [norm_one] at this; linarith
    have qy : ‖riemannZeta s‖ ≤ 8 * (‖s‖ + 4) := le_trans (nor (by linarith) qa) (by linarith)
    have qz : ‖Gamma (s / 2 + 1)‖ ≤ Real.exp ((s / 2 + 1).re * log (‖s / 2 + 1‖ + 2) + 5) := by
      rw [← log_le_iff_le_exp (norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by simp; linarith)))]
      exact lo2 (s / 2 + 1) (by simp; linarith)
    have qn : ‖s / 2 + 1‖ + 2 ≤ ‖s‖ + 4 := by
      have h1 : ‖s / 2 + 1‖ ≤ ‖s‖ / 2 + 1 := by
        calc ‖s / 2 + 1‖ ≤ ‖s / 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = ‖s‖ / 2 + 1 := by rw [norm_div, Complex.norm_ofNat, norm_one]
      linarith [norm_nonneg s]
    have qo : (s / 2 + 1).re ≤ ‖s‖ + 4 := by simp; linarith [re_le_norm s, norm_nonneg s]
    have hgs' : ‖Gamma (s / 2 + 1)‖ ≤ Real.exp ((‖s‖ + 4) * log (‖s‖ + 4) + 5) :=
      le_trans qz (exp_le_exp.mpr (by
        have qA : log (‖s / 2 + 1‖ + 2) ≤ log (‖s‖ + 4) := log_le_log (by positivity) qn
        have h1 : (s / 2 + 1).re * log (‖s / 2 + 1‖ + 2) ≤ (s / 2 + 1).re * log (‖s‖ + 4) :=
          mul_le_mul_of_nonneg_left qA (by simp; linarith)
        have h2 : (s / 2 + 1).re * log (‖s‖ + 4) ≤ (‖s‖ + 4) * log (‖s‖ + 4) :=
          mul_le_mul_of_nonneg_right qo (log_nonneg (by linarith [norm_nonneg s]))
        linarith))
    have qi : 8 * (‖s‖ + 4) ^ 2 ≤ Real.exp ((‖s‖ + 4) * log (‖s‖ + 4) + 15) := by
      rw [Real.exp_add, mul_comm (‖s‖ + 4), ← rpow_def_of_pos (by positivity)]
      have qB : (‖s‖ + 4) ^ 2 ≤ (‖s‖ + 4) ^ (‖s‖ + 4) := by
        rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg s])
          (by simp; linarith [norm_nonneg s])
      have h8 : (8 : ℝ) ≤ Real.exp 15 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
        have : (2 : ℝ) ^ 15 ≤ Real.exp 15 := by
          rw [show Real.exp 15 = Real.exp 1 ^ 15 by rw [← Real.exp_nat_mul]; norm_num]
          exact pow_le_pow_left₀ (by norm_num) he 15
        linarith
      calc 8 * (‖s‖ + 4) ^ 2 ≤ Real.exp 15 * (‖s‖ + 4) ^ (‖s‖ + 4) :=
            mul_le_mul h8 qB (by positivity) (by positivity)
        _ = (‖s‖ + 4) ^ (‖s‖ + 4) * Real.exp 15 := mul_comm _ _
    calc ‖s - 1‖ * pi ^ (-s / 2).re * ‖Gamma (s / 2 + 1)‖ * ‖riemannZeta s‖
        ≤ (‖s‖ + 4) * 1 * Real.exp ((‖s‖ + 4) * log (‖s‖ + 4) + 5) *
            (8 * (‖s‖ + 4)) := by
          have h1 : ‖s - 1‖ * pi ^ (-s / 2).re ≤ (‖s‖ + 4) * 1 :=
            mul_le_mul qc qf (by positivity) (by positivity)
          have h2 : ‖s - 1‖ * pi ^ (-s / 2).re * ‖Gamma (s / 2 + 1)‖ ≤
              (‖s‖ + 4) * 1 * Real.exp ((‖s‖ + 4) * log (‖s‖ + 4) + 5) :=
            mul_le_mul h1 hgs' (norm_nonneg _) (by positivity)
          exact mul_le_mul h2 qy (norm_nonneg _) (by positivity)
      _ = (8 * (‖s‖ + 4) ^ 2) * Real.exp ((‖s‖ + 4) * log (‖s‖ + 4) + 5) := by ring
      _ ≤ Real.exp ((‖s‖ + 4) * log (‖s‖ + 4) + 15) *
            Real.exp ((‖s‖ + 4) * log (‖s‖ + 4) + 5) :=
          mul_le_mul_of_nonneg_right qi (by positivity)
      _ = Real.exp (2 * (‖s‖ + 4) * log (‖s‖ + 4) + 20) := by rw [← Real.exp_add]; congr 1; ring

private lemma noc (s : ℂ) : ‖completedXi s‖ ≤ Real.exp (2 * (‖s‖ + 5) * log (‖s‖ + 5) + 20) := by
  by_cases qb : (1 : ℝ) / 2 ≤ s.re
  · refine le_trans (lo4 qb) (exp_le_exp.mpr ?_)
    have hl : log (‖s‖ + 4) ≤ log (‖s‖ + 5) := log_le_log (by positivity) (by linarith)
    have qa : 0 ≤ log (‖s‖ + 5) := log_nonneg (by linarith [norm_nonneg s])
    nlinarith [norm_nonneg s]
  · rw [← completedXi_entire_and_symm.2.1 s]
    refine le_trans (lo4 (by simp; linarith)) (exp_le_exp.mpr ?_)
    have hn : ‖1 - s‖ + 4 ≤ ‖s‖ + 5 := by
      have := norm_sub_le (1 : ℂ) s; rw [norm_one] at this; linarith
    have hl : log (‖1 - s‖ + 4) ≤ log (‖s‖ + 5) := log_le_log (by positivity) hn
    have qa : 0 ≤ log (‖s‖ + 5) := log_nonneg (by linarith [norm_nonneg s])
    nlinarith [norm_nonneg (1 - s)]

private lemma no2 {s : ℂ} (qn : -4 ≤ s.re) (qe : s.re ≤ 8) (qf : 2 ≤ |s.im|) : ‖completedXi s‖ ≤
  2000 * (‖s‖ + 2) ^ 2 := by
  have qc : ∀ w : ℂ, (1 : ℝ) / 2 ≤ w.re → w.re ≤ 8 → 2 ≤ |w.im| → ‖completedXi w‖ ≤ 960 * (‖w‖ + 1)
    ^ 2 := by
    intro w qg qq qh
    have qb : w ≠ 1 := fun h => by rw [h] at qh; simp at qh; linarith
    have qa : w ≠ 0 := fun h => by rw [h] at qg; simp at qg; linarith
    have qi : 1 ≤ ‖w - 1‖ := le_trans (by linarith : (1 : ℝ) ≤ |w.im|)
      (by simpa using abs_im_le_norm (w - 1))
    have qj : Gamma (w / 2) = Gamma (w / 2 + 1) / (w / 2) := by
      have h0 : w / 2 ≠ 0 := div_ne_zero qa (by norm_num)
      rw [Gamma_add_one _ h0, mul_div_cancel_left₀ _ h0]
    rw [coe (by linarith) qb, qj]
    have heq : (1 / 2 : ℂ) * w * (w - 1) * (pi : ℂ) ^ (-w / 2) * (Gamma (w / 2 + 1) / (w / 2)) *
      riemannZeta w = (w - 1) * (pi : ℂ) ^ (-w / 2) * Gamma (w / 2 + 1) *
          riemannZeta w := by field_simp [qa]
    rw [heq, norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos pi_pos]
    have qd : pi ^ (-w / 2).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [pi_gt_three]) (by simp; linarith)
    have qk : ‖Gamma (w / 2 + 1)‖ ≤ 120 := le_trans (nog (by simp; linarith)) (reg
      (by simp; linarith) (by simp; linarith))
    have ql : ‖riemannZeta w‖ ≤ 8 * (‖w‖ + 1) := nor (by linarith) (by linarith)
    have qm : ‖w - 1‖ ≤ ‖w‖ + 1 := by have := norm_sub_le w 1; rw [norm_one] at this; linarith
    have h1 : ‖w - 1‖ * pi ^ (-w / 2).re ≤ ‖w‖ + 1 := by
      calc ‖w - 1‖ * pi ^ (-w / 2).re ≤ (‖w‖ + 1) * 1 :=
            mul_le_mul qm qd (by positivity) (by positivity)
        _ = ‖w‖ + 1 := mul_one _
    have h2 : ‖Gamma (w / 2 + 1)‖ * ‖riemannZeta w‖ ≤ 960 * (‖w‖ + 1) := by
      calc ‖Gamma (w / 2 + 1)‖ * ‖riemannZeta w‖
          ≤ 120 * (8 * (‖w‖ + 1)) := mul_le_mul qk ql (norm_nonneg _) (by norm_num)
        _ = 960 * (‖w‖ + 1) := by ring
    calc ‖w - 1‖ * pi ^ (-w / 2).re * ‖Gamma (w / 2 + 1)‖ * ‖riemannZeta w‖
        = (‖w - 1‖ * pi ^ (-w / 2).re) *
            (‖Gamma (w / 2 + 1)‖ * ‖riemannZeta w‖) := by ring
      _ ≤ (‖w‖ + 1) * (960 * (‖w‖ + 1)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 960 * (‖w‖ + 1) ^ 2 := by ring
  by_cases qo : (1 : ℝ) / 2 ≤ s.re
  · have h := qc s qo qe qf
    nlinarith [norm_nonneg s]
  · rw [← completedXi_entire_and_symm.2.1 s]
    have h := qc (1 - s) (by simp; linarith) (by simp; linarith) (by simpa using qf)
    have hn : ‖1 - s‖ + 1 ≤ ‖s‖ + 2 := by
      have := norm_sub_le (1 : ℂ) s; rw [norm_one] at this; linarith
    have qp : (‖1 - s‖ + 1) ^ 2 ≤ (‖s‖ + 2) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
    nlinarith [norm_nonneg s]

private lemma coc (s : ℂ) : completedXi (starRingEnd ℂ s) = starRingEnd ℂ (completedXi s) := by
  let g : ℂ → ℂ := fun w => starRingEnd ℂ (completedXi (starRingEnd ℂ w))
  have qb : AnalyticOnNhd ℂ g univ := by
    refine DifferentiableOn.analyticOnNhd (fun w _ => ?_) isOpen_univ
    rcases (completedXi_entire_and_symm.1 (starRingEnd ℂ w)).hasDerivAt with hd
    have qf : HasDerivAt g (starRingEnd ℂ (deriv completedXi (starRingEnd ℂ w))) w := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
      have qa : Continuous (starRingEnd ℂ) := continuous_conj
      have qh : Tendsto (starRingEnd ℂ) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhdsWithin (0 : ℂ) {(0 :
        ℂ)}ᶜ) := tendsto_nhdsWithin_iff.mpr
          ⟨(by simpa using qa.tendsto (0 : ℂ) :
              Tendsto (starRingEnd ℂ) (nhds 0) (nhds 0)).mono_left nhdsWithin_le_nhds,
           eventually_of_mem self_mem_nhdsWithin fun t (ht : t ≠ 0) =>
            mem_compl_singleton_iff.mpr ((map_ne_zero (starRingEnd ℂ)).mpr ht)⟩
      have h1 := (qa.tendsto _).comp (hd.comp qh)
      refine h1.congr fun t => ?_
      simp [g, smul_eq_mul, inv_mul_eq_div, map_div₀, map_sub, map_add]
    exact qf.differentiableAt.differentiableWithinAt
  have qc : AnalyticOnNhd ℂ completedXi univ :=
    completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd isOpen_univ
  have qd : ∀ x : ℝ, 1 < x → g (x : ℂ) = completedXi (x : ℂ) := by
    intro x hx
    have qg : (0 : ℝ) < x := by linarith
    have qi : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne'
    simp only [g, conj_ofReal]; rw [coe (by simpa using qg) qi]
    have qj : starRingEnd ℂ (riemannZeta (x : ℂ)) = riemannZeta (x : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hx), Complex.conj_tsum]
      refine tsum_congr fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [zero_cpow (by exact_mod_cast qg.ne' : (x : ℂ) ≠ 0)]
      · rw [map_div₀, map_one, ← ofReal_natCast n, ← ofReal_cpow (Nat.cast_nonneg n), conj_ofReal]
    have qk : starRingEnd ℂ (Gamma ((x : ℂ) / 2)) = Gamma ((x : ℂ) / 2) := by
      have : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.Gamma_ofReal, conj_ofReal]
    have ql : starRingEnd ℂ ((pi : ℂ) ^ (-(x : ℂ) / 2)) = (pi : ℂ) ^ (-(x : ℂ) / 2) := by
      have : -(x : ℂ) / 2 = ((-x / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← ofReal_cpow pi_pos.le, conj_ofReal]
    simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, conj_ofReal, qj, qk, ql]
  have heq : EqOn g completedXi univ := by
    refine qb.eqOn_of_preconnected_of_frequently_eq qc isPreconnected_univ (mem_univ (2 : ℂ)) ?_
    rw [Filter.frequently_iff]; intro U hU
    rcases mem_nhdsWithin.mp hU with ⟨O, hO, qn, qo⟩
    rcases Metric.mem_nhds_iff.mp (hO.mem_nhds qn) with ⟨ε, hε, qe⟩
    set δ := min (ε / 2) (1 / 2); have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have h1 : ((2 + δ : ℝ) : ℂ) ∈ ball (2 : ℂ) ε := by
      rw [mem_ball, dist_eq_norm, show ((2 + δ : ℝ) : ℂ) - 2 = (δ : ℂ) by push_cast; ring,
        norm_real, norm_of_nonneg hδ.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have qm : ((2 + δ : ℝ) : ℂ) ≠ 2 := by exact_mod_cast (by linarith : 2 + δ ≠ 2)
    exact ⟨((2 + δ : ℝ) : ℂ), qo ⟨qe h1, qm⟩, qd (2 + δ) (by linarith)⟩
  have h : g s = completedXi s := heq (mem_univ s); simpa [g] using congr_arg (starRingEnd ℂ) h

private lemma an1 (ρ : ℂ) : analyticOrderAt completedXi (starRingEnd ℂ ρ) = analyticOrderAt
  completedXi ρ := by
  have ql : AnalyticAt ℂ completedXi ρ :=
    (completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd isOpen_univ) ρ (mem_univ _)
  have qd : AnalyticAt ℂ completedXi (starRingEnd ℂ ρ) :=
    (completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd isOpen_univ) _ (mem_univ _)
  have qm : analyticOrderAt completedXi ρ ≠ ⊤ := by
    intro qk; have qe : EqOn completedXi 0 univ :=
      (completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd
      isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ρ)
      (analyticOrderAt_eq_top.mp qk); exact cot (qe (mem_univ 2))
  set n := (analyticOrderAt completedXi ρ).toNat
  have hn : analyticOrderAt completedXi ρ = (n : ℕ∞) := (ENat.natCast_toNat qm).symm
  rcases (ql.analyticOrderAt_eq_natCast.mp hn) with ⟨g, qf, qg, qj⟩
  rw [hn, qd.analyticOrderAt_eq_natCast]
  let gc : ℂ → ℂ := fun z => starRingEnd ℂ (g (starRingEnd ℂ z))
  have qc : AnalyticAt ℂ gc (starRingEnd ℂ ρ) := by
    have qh : ∀ᶠ z in nhds ρ, DifferentiableAt ℂ g z :=
      qf.eventually_analyticAt.mono fun _ h => h.differentiableAt
    rcases Metric.mem_nhds_iff.mp qh with ⟨ε, hε, qa⟩
    refine DifferentiableOn.analyticAt (s := ball (starRingEnd ℂ ρ) ε) (fun w hw => ?_)
      (ball_mem_nhds _ hε); have qn : starRingEnd ℂ w ∈ ball ρ ε := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have : starRingEnd ℂ w - ρ = starRingEnd ℂ (w - starRingEnd ℂ ρ) := by simp
      rwa [this, RingHomIsometric.norm_map]
    have hd := (qa qn).hasDerivAt
    have qi : HasDerivAt gc (starRingEnd ℂ (deriv g (starRingEnd ℂ w))) w := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
      have qb : Continuous (starRingEnd ℂ) := continuous_conj
      have qo : Tendsto (starRingEnd ℂ) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhdsWithin (0 : ℂ) {(0 :
        ℂ)}ᶜ) := tendsto_nhdsWithin_iff.mpr
          ⟨(by simpa using qb.tendsto (0 : ℂ) :
              Tendsto (starRingEnd ℂ) (nhds 0) (nhds 0)).mono_left nhdsWithin_le_nhds,
           eventually_of_mem self_mem_nhdsWithin fun t (ht : t ≠ 0) =>
            mem_compl_singleton_iff.mpr ((map_ne_zero (starRingEnd ℂ)).mpr ht)⟩
      exact ((qb.tendsto _).comp (hd.comp qo)).congr
        fun t => by simp [gc, smul_eq_mul, inv_mul_eq_div, map_div₀, map_sub, map_add]
    exact qi.differentiableAt.differentiableWithinAt
  refine ⟨gc, qc, by simp [gc, qg], ?_⟩
  rcases Metric.mem_nhds_iff.mp qj with ⟨ε, hε, qa⟩
  filter_upwards [ball_mem_nhds (starRingEnd ℂ ρ) hε] with z hz
  have qp : starRingEnd ℂ z ∈ ball ρ ε := by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have : starRingEnd ℂ z - ρ = starRingEnd ℂ (z - starRingEnd ℂ ρ) := by simp
    rwa [this, RingHomIsometric.norm_map]
  have h1 := congr_arg (starRingEnd ℂ) (qa qp); rw [← coc] at h1
  simpa [gc, smul_eq_mul, map_mul, map_pow, map_sub] using h1

private lemma zee (T : ℝ) : ∃ S : Finset ℂ, (∀ ρ ∈ S, completedXi ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 <
  ρ.im ∧ ρ.im ≤ T) ∧ (∀ ρ : ℂ, completedXi ρ = 0 → 0 < ρ.im → ρ.im ≤ T → ρ ∈ S) ∧ zetaZeroCount T =
  ∑ ρ ∈ S, (analyticOrderAt completedXi ρ).toNat := by
  let K : Set ℂ := equivRealProdCLM ⁻¹' (Set.Icc 0 1 ×ˢ Set.Icc 0 (max T 0))
  have hK : IsCompact K := equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod
    isCompact_Icc); have qa : (K ∩ riemannZetaZeros).Finite := hK.inter_riemannZetaZeros_finite
  let S : Finset ℂ := qa.toFinset.filter (fun ρ => 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T)
  refine ⟨S, fun ρ hρ => ?_, fun ρ hz h0 hT => ?_, ?_⟩
  · simp only [S, mem_filter, Finite.mem_toFinset, Set.mem_inter_iff, mem_riemannZetaZeros] at hρ
    exact ⟨(completedXi_entire_and_symm.2.2 ρ).mpr ⟨hρ.1.2, hρ.2.1, hρ.2.2.1⟩,
      hρ.2.1, hρ.2.2.1, hρ.2.2.2.1, hρ.2.2.2.2⟩
  · rcases (completedXi_entire_and_symm.2.2 ρ).mp hz with ⟨qd, qb, qc⟩
    simp only [S, mem_filter, Finite.mem_toFinset, Set.mem_inter_iff, mem_riemannZetaZeros]
    exact ⟨⟨⟨⟨qb.le, qc.le⟩, ⟨h0.le, le_trans hT (le_max_left _ _)⟩⟩, qd⟩, qb, qc, h0, hT⟩
  · unfold zetaZeroCount
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · refine sum_congr rfl fun ρ hρ => ?_
      simp only [S, mem_filter, Finite.mem_toFinset, Set.mem_inter_iff, mem_riemannZetaZeros] at hρ
      rw [if_pos ⟨hρ.1.2, hρ.2.1, hρ.2.2.1, hρ.2.2.2.1, hρ.2.2.2.2⟩, anc hρ.2.1 hρ.2.2.1]
    · intro ρ hρ
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hρ
      rcases hρ.1 with ⟨qd, qb, qc, qe, qf⟩
      exact mem_filter.mpr ⟨qa.mem_toFinset.mpr ⟨⟨⟨qb.le, qc.le⟩, ⟨qe.le, le_trans qf (le_max_left _
        _)⟩⟩, mem_riemannZetaZeros.mpr qd⟩, qb, qc, qe, qf⟩

private lemma zem : Monotone zetaZeroCount := by
  intro T₁ T₂ qc
  rcases zee T₁ with ⟨S₁, qa, _, heq₁⟩
  rcases zee T₂ with ⟨S₂, _, qb, heq₂⟩
  rw [heq₁, heq₂]
  exact sum_le_sum_of_subset_of_nonneg (fun ρ hρ => qb ρ (qa ρ hρ).1 (qa ρ hρ).2.2.2.1 (le_trans (qa
    ρ hρ).2.2.2.2 qc)) (fun _ _ _ => Nat.zero_le _)

private lemma zeu : ∃ C_u : ℝ, 1 ≤ C_u ∧ ∀ T : ℝ, 1 ≤ T → (zetaZeroCount T : ℝ) ≤ C_u * T * log (T +
  2) := by
  have qe : 0 < ‖completedXi 2‖ := norm_pos_iff.mpr cot; have qi : 0 < log 2 := log_pos one_lt_two
  set C₀ : ℝ := max 1 (-log ‖completedXi 2‖); have qm : 1 ≤ C₀ := le_max_left _ _
  refine ⟨(160 + C₀) / log 2 + 1, le_add_of_nonneg_left (div_nonneg (by linarith) qi.le),
    fun T hT => ?_⟩; set r : ℝ := T + 2; set R : ℝ := 2 * r
  have hr : 0 < r := by linarith
  have hR : r < R := by linarith
  set M : ℝ := Real.exp (2 * (R + 7) * log (R + 7) + 20); have qv : 1 ≤ M := Real.one_le_exp (by
    have : 0 ≤ log (R + 7) := log_nonneg (by linarith)
    positivity); have qj : AnalyticOnNhd ℂ completedXi (closedBall (2 : ℂ) |R|) := fun w _ =>
    (completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd isOpen_univ) w (mem_univ _)
  have qn : ∀ z ∈ sphere (2 : ℂ) |R|, ‖completedXi z‖ ≤ M := by
    intro z hz; have qD : ‖z‖ ≤ R + 2 := by
      have h1 : ‖z - 2‖ = R := by
        simpa [Metric.mem_sphere, dist_eq_norm, abs_of_pos (lt_trans hr hR)] using hz
      have h2 : ‖z‖ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := by simpa using norm_add_le (z - 2) 2
      rw [h1, Complex.norm_ofNat] at h2; linarith
    refine le_trans (noc z) (exp_le_exp.mpr ?_)
    have hl : log (‖z‖ + 5) ≤ log (R + 7) := log_le_log (by positivity) (by linarith)
    have qE : 0 ≤ log (R + 7) := log_nonneg (by linarith); nlinarith [norm_nonneg z]
  have qd := qj.sum_divisor_le (r := r) (R := R) (M := M) (by rw [abs_of_pos hr]; exact hr)
    (by rw [abs_of_pos hr, abs_of_pos (lt_trans hr hR)]; exact hR) qv cot qn
  rcases zee T with ⟨S, hS, _, heq⟩
  have qg : (zetaZeroCount T : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor completedXi (closedBall (2 : ℂ) |r|) u : ℤ) : ℝ) := by
    have qa : (Function.support (MeromorphicOn.divisor completedXi (closedBall (2 : ℂ) |r|))).Finite
      := Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall _ _)
    have qo : S ⊆ qa.toFinset := by
      intro ρ hρ
      rcases hS ρ hρ with ⟨hz, qA, qB, qs, qC⟩
      have qh : ρ ∈ closedBall (2 : ℂ) |r| := by
        rw [abs_of_pos hr, mem_closedBall, dist_eq_norm]
        have h1 : ‖ρ - 2‖ ≤ |ρ.re - 2| + |ρ.im| := by simpa using norm_le_abs_re_add_abs_im (ρ - 2)
        rw [abs_of_neg (by linarith), abs_of_pos qs] at h1; linarith
      have qw : closedBall (2 : ℂ) |r| ⊆ closedBall (2 : ℂ) |R| :=
        Metric.closedBall_subset_closedBall (by
          rw [abs_of_pos hr, abs_of_pos (lt_trans hr hR)]; exact hR.le)
      rw [Finite.mem_toFinset, Function.mem_support, (qj.mono qw).meromorphicOn.divisor_apply qh]
      have qf : AnalyticAt ℂ completedXi ρ :=
        (completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd isOpen_univ) ρ (mem_univ _)
      have qp : 0 < (analyticOrderAt completedXi ρ).toNat := by
        have qc : analyticOrderAt completedXi ρ ≠ ⊤ := fun ht => cot
          ((completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd
          isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ
          ρ) (analyticOrderAt_eq_top.mp ht) (mem_univ 2))
        have qq : analyticOrderAt completedXi ρ ≠ 0 := fun h0 => qf.analyticOrderAt_eq_zero.mp h0 hz
        exact Nat.pos_of_ne_zero fun h0 => qq ((ENat.natCast_toNat qc).symm.trans (by simp [h0]))
      rw [qf.meromorphicOrderAt_eq]; have qc : analyticOrderAt completedXi ρ ≠ ⊤ := fun ht => cot
        ((completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd
        isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ρ)
        (analyticOrderAt_eq_top.mp ht) (mem_univ 2))
      rw [← ENat.natCast_toNat qc]; exact Int.natCast_ne_zero.mpr qp.ne'
    rw [heq, finsum_eq_sum_of_support_subset _ (s := qa.toFinset)
      (fun _ h => qa.mem_toFinset.mpr h)]
    have qb : closedBall (2 : ℂ) |r| ⊆ closedBall (2 : ℂ) |R| :=
      Metric.closedBall_subset_closedBall (by
        rw [abs_of_pos hr, abs_of_pos (lt_trans hr hR)]; exact hR.le)
    have qk : (∑ ρ ∈ S, ((analyticOrderAt completedXi ρ).toNat : ℤ)) ≤ ∑ u ∈ qa.toFinset,
      MeromorphicOn.divisor completedXi (closedBall (2 : ℂ) |r|) u := by
      have heq_s : (∑ ρ ∈ S, ((analyticOrderAt completedXi ρ).toNat : ℤ)) = ∑ ρ ∈ S,
        MeromorphicOn.divisor completedXi (closedBall (2 : ℂ) |r|) ρ := by
        refine sum_congr rfl fun ρ hρ => ?_
        rcases hS ρ hρ with ⟨_, qA, qB, qs, qC⟩
        have qh : ρ ∈ closedBall (2 : ℂ) |r| := by
          rw [abs_of_pos hr, mem_closedBall, dist_eq_norm]
          have h1 : ‖ρ - 2‖ ≤ |ρ.re - 2| + |ρ.im| := by
            simpa using norm_le_abs_re_add_abs_im (ρ - 2)
          rw [abs_of_neg (by linarith), abs_of_pos qs] at h1; linarith
        rw [(qj.mono qb).meromorphicOn.divisor_apply qh, (qj ρ (qb qh)).meromorphicOrderAt_eq]
        have qx : analyticOrderAt completedXi ρ ≠ ⊤ := fun ht => cot
          ((completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd
          isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ
          ρ) (analyticOrderAt_eq_top.mp ht) (mem_univ 2))
        rw [← ENat.natCast_toNat qx]; rfl
      rw [heq_s]
      refine sum_le_sum_of_subset_of_nonneg qo fun u _ _ => ?_
      by_cases hu : u ∈ closedBall (2 : ℂ) |r|
      · rw [(qj.mono qb).meromorphicOn.divisor_apply hu, (qj u (qb hu)).meromorphicOrderAt_eq]
        rcases eq_or_ne (analyticOrderAt completedXi u) ⊤ with ht | ht
        · simp [ht]
        · rw [← ENat.natCast_toNat ht]; exact Int.natCast_nonneg _
      · exact (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu).ge
    exact_mod_cast qk
  have qy : R / r = 2 := mul_div_cancel_right₀ 2 hr.ne'
  have ql : log (M / ‖completedXi 2‖) ≤ (160 + C₀) * T * log (T + 2) := by
    rw [log_div (by positivity) qe.ne', log_exp]
    have qF : R + 7 ≤ 13 * T := by simp only [R, r]; linarith
    have qr : log (R + 7) ≤ 3 * log (T + 2) := by
      have qz : R + 7 ≤ (T + 2) ^ 3 := by simp only [R, r]; nlinarith [sq_nonneg T]
      calc log (R + 7) ≤ log ((T + 2) ^ 3) := log_le_log (by positivity) qz
        _ = 3 * log (T + 2) := by rw [log_pow]; norm_num
    have qt : (1 : ℝ) ≤ log (T + 2) :=
      (le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
    have hc : -log ‖completedXi 2‖ ≤ C₀ := le_max_right _ _
    have qG : 1 ≤ T * log (T + 2) := by nlinarith
    have qu : 0 ≤ log (R + 7) := log_nonneg (by simp only [R, r]; linarith)
    nlinarith
  rw [qy] at qd
  calc (zetaZeroCount T : ℝ) ≤ log (M / ‖completedXi 2‖) / log 2 :=
        le_trans qg qd
    _ ≤ ((160 + C₀) * T * log (T + 2)) / log 2 :=
        div_le_div_of_nonneg_right ql qi.le
    _ ≤ ((160 + C₀) / log 2 + 1) * T * log (T + 2) := by
        have h1 : ((160 + C₀) * T * log (T + 2)) / log 2 =
            ((160 + C₀) / log 2) * T * log (T + 2) := by ring
        rw [h1]; have : 0 ≤ T * log (T + 2) :=
          mul_nonneg (by linarith) (log_nonneg (by linarith)); nlinarith

private lemma jed (R : ℝ) (hR : 2 ≤ R) : (∑ᶠ u, (MeromorphicOn.divisor completedXi (closedBall (2 :
  ℂ) |R|) u : ℝ) * log (R * ‖(2 : ℂ) - u‖⁻¹)) ≤ 2 * ∫ t in (1 : ℝ)..R, (zetaZeroCount t : ℝ) / t
  := by
  have qh : 0 < R := by linarith
  have qq : AnalyticOnNhd ℂ completedXi (closedBall (2 : ℂ) |R|) := fun w _ =>
    (completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd isOpen_univ) w (mem_univ _)
  rcases zee R with ⟨S, hS, qg, _⟩
  let Sc : Finset ℂ := S.image (starRingEnd ℂ); have qx : Disjoint S Sc := by
    rw [Finset.disjoint_left]; intro ρ hρ qJ
    rcases mem_image.mp qJ with ⟨w, hw, rfl⟩
    have h1 : 0 < (starRingEnd ℂ w).im := (hS _ hρ).2.2.2.1; have h2 : 0 < w.im := (hS w hw).2.2.2.1
    simp at h1; linarith
  have qy : Function.support (fun u : ℂ =>
      (MeromorphicOn.divisor completedXi (closedBall (2 : ℂ) |R|) u : ℝ) *
        log (R * ‖(2 : ℂ) - u‖⁻¹)) ⊆ (S ∪ Sc : Finset ℂ) := by
    intro u hu; simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hu
    have qb : u ∈ closedBall (2 : ℂ) |R| := by by_contra qI; exact hu.1 (by simp [qI])
    rw [qq.meromorphicOn.divisor_apply qb] at hu; have qG : completedXi u = 0 := by
      by_contra qT; have qr : AnalyticAt ℂ completedXi u := qq u qb
      have h0 : analyticOrderAt completedXi u = 0 := qr.analyticOrderAt_eq_zero.mpr qT
      exact hu.1 (by rw [qr.meromorphicOrderAt_eq, h0]; simp)
    rcases (completedXi_entire_and_symm.2.2 u).mp qG with ⟨hzu', qK, qL⟩
    have qt : u.im ≠ 0 := by
      intro qE; have qH : u = (u.re : ℂ) := Complex.ext rfl (by simpa using qE); rw [qH] at hzu'
      exact (riemannZeta_neg_on_unit_interval u.re qK qL).2 hzu'
    have qk : |u.im| ≤ R := le_trans (by simpa using abs_im_le_norm (u - 2))
      (by simpa [mem_closedBall, dist_eq_norm, abs_of_pos qh] using qb)
    rw [Finset.coe_union, Set.mem_union, mem_coe, mem_coe]
    rcases lt_or_gt_of_ne qt with hneg | hpos
    · right
      refine mem_image.mpr ⟨starRingEnd ℂ u, qg _ ?_ (by simp; linarith)
        (by rw [abs_of_neg hneg] at qk; simp; linarith), by simp⟩
      rw [coc, qG, map_zero]
    · left
      exact qg u qG hpos (by rwa [abs_of_pos hpos] at qk)
  have ql : ∀ ρ ∈ S, (MeromorphicOn.divisor completedXi (closedBall (2 : ℂ) |R|) ρ : ℝ) * log (R *
    ‖(2 : ℂ) - ρ‖⁻¹) ≤ ((analyticOrderAt completedXi ρ).toNat : ℝ) * ∫ t in (1 : ℝ)..R, (if ρ.im ≤ t
    then (1 : ℝ) / t else 0) := by
    intro ρ hρ
    rcases hS ρ hρ with ⟨_, qK, qL, qE, qU⟩
    by_cases qb : ρ ∈ closedBall (2 : ℂ) |R|
    · rw [qq.meromorphicOn.divisor_apply qb]
      have qi : 1 < ‖(2 : ℂ) - ρ‖ :=
        lt_of_lt_of_le (by simp; linarith : (1 : ℝ) < (2 - ρ).re) (re_le_norm (2 - ρ))
      have qc : ρ.im ≤ ‖(2 : ℂ) - ρ‖ :=
        le_trans (le_abs_self ρ.im) (by simpa using abs_im_le_norm (2 - ρ))
      have qe : ‖(2 : ℂ) - ρ‖ ≤ R := by
        simpa [mem_closedBall, dist_eq_norm, norm_sub_rev, abs_of_pos qh] using qb
      set a₀ := max 1 ρ.im; have qm : 1 ≤ a₀ := le_max_left _ _
      have qd : a₀ ≤ ‖(2 : ℂ) - ρ‖ := max_le qi.le qc; have qf : a₀ ≤ R := le_trans qd qe
      have qn : log (R * ‖(2 : ℂ) - ρ‖⁻¹) ≤ log (R / a₀) := by
        rw [div_eq_mul_inv]; exact log_le_log (by positivity)
          (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) qd) qh.le)
      have qo : log (R / a₀) = ∫ t in (1 : ℝ)..R, (if ρ.im ≤ t then (1 : ℝ) / t else 0) := by
        have qz : IntervalIntegrable (fun t : ℝ => if ρ.im ≤ t then (1 : ℝ) / t else 0) volume 1 a₀
          := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le qm]
          refine integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Ioo
          have qM : t < ρ.im := by
            by_cases h1 : ρ.im ≤ 1
            · have ha : a₀ = 1 := max_eq_left h1; linarith [ht.1, ht.2]
            · have ha : a₀ = ρ.im := max_eq_right (le_of_not_ge h1); linarith [ht.2]
          exact (if_neg (not_le.mpr qM)).symm
        have qA : IntervalIntegrable (fun t : ℝ => if ρ.im ≤ t then (1 : ℝ) / t else 0) volume a₀ R
          := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le qf]
          have qu : IntegrableOn (fun t : ℝ => (1 : ℝ) / t) (Ioc a₀ R) :=
            (ContinuousOn.integrableOn_compact isCompact_Icc fun (t : ℝ) ht =>
            continuousWithinAt_const.div continuousWithinAt_id
            (by linarith [ht.1, show (1 : ℝ) ≤ a₀ from le_max_left 1 ρ.im] : t ≠ 0)).mono_set
            Ioc_subset_Icc_self; refine qu.congr_fun (fun t ht => ?_) measurableSet_Ioc
          exact (if_pos (le_trans (le_max_right 1 ρ.im) ht.1.le)).symm
        rw [← integral_add_adjacent_intervals qz qA]
        have qN : ∫ t in (1 : ℝ)..a₀, (if ρ.im ≤ t then (1 : ℝ) / t else 0) = 0 := by
          rw [integral_of_le qm, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
          by_cases h1 : ρ.im ≤ 1
          · have ha : a₀ = 1 := max_eq_left h1; linarith [ht.1, ht.2]
          · have ha : a₀ = ρ.im := max_eq_right (le_of_not_ge h1)
            exact if_neg (not_le.mpr (by linarith [ht.2]))
        have qO : ∫ t in a₀..R, (if ρ.im ≤ t then (1 : ℝ) / t else 0) = log (R / a₀) := by
          have qv : ∫ t in a₀..R, (if ρ.im ≤ t then (1 : ℝ) / t else 0) = ∫ t in a₀..R, t⁻¹ := by
            rw [integral_of_le qf, integral_of_le qf]
            refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
            rw [if_pos (le_trans (le_max_right 1 ρ.im) ht.1.le), one_div]
          rw [qv, integral_inv_of_pos (by linarith) qh]
        rw [qN, qO, zero_add]
      rw [← qo]; have qP : analyticOrderAt completedXi ρ ≠ ⊤ := fun ht => cot
        ((completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd
        isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ρ)
        (analyticOrderAt_eq_top.mp ht) (mem_univ 2))
      have qB : ((meromorphicOrderAt completedXi ρ).untop₀ : ℝ) = ((analyticOrderAt completedXi
        ρ).toNat : ℝ) := by
        rw [(qq ρ qb).meromorphicOrderAt_eq, ← ENat.natCast_toNat qP]; simp
      rw [qB]; exact mul_le_mul_of_nonneg_left qn (Nat.cast_nonneg _)
    · have qQ : MeromorphicOn.divisor completedXi (closedBall (2 : ℂ) |R|) ρ = 0 :=
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ qb
      rw [qQ, Int.cast_zero, zero_mul]; refine mul_nonneg (Nat.cast_nonneg _)
        (intervalIntegral.integral_nonneg (by linarith) fun t (ht : t ∈ Set.Icc (1 : ℝ) R) => ?_)
      have qD : 0 < t := lt_of_lt_of_le one_pos ht.1
      split_ifs <;> positivity
  rw [finsum_eq_sum_of_support_subset _ qy, sum_union qx]
  have qC : ∑ u ∈ Sc, (MeromorphicOn.divisor completedXi (closedBall (2 : ℂ) |R|) u : ℝ) * log (R *
    ‖(2 : ℂ) - u‖⁻¹) = ∑ ρ ∈ S, (MeromorphicOn.divisor completedXi (closedBall (2 : ℂ) |R|) ρ : ℝ) *
    log (R * ‖(2 : ℂ) - ρ‖⁻¹) := by
    rw [Finset.sum_image (fun a _ b _ h => (starRingEnd ℂ).injective h)]
    refine sum_congr rfl fun ρ _ => ?_
    have qs : ‖(2 : ℂ) - starRingEnd ℂ ρ‖ = ‖(2 : ℂ) - ρ‖ := by
      have : (2 : ℂ) - starRingEnd ℂ ρ = starRingEnd ℂ ((2 : ℂ) - ρ) := by rw [map_sub, map_ofNat]
      rw [this, RingHomIsometric.norm_map]
    have qa : starRingEnd ℂ ρ ∈ closedBall (2 : ℂ) |R| ↔ ρ ∈ closedBall (2 : ℂ) |R| := by
      simp only [mem_closedBall, dist_eq_norm, norm_sub_rev, qs]
    rw [qs]; congr 1
    by_cases hm : ρ ∈ closedBall (2 : ℂ) |R|
    · rw [qq.meromorphicOn.divisor_apply (qa.mpr hm), qq.meromorphicOn.divisor_apply hm, (qq _
        (qa.mpr hm)).meromorphicOrderAt_eq, (qq _ hm).meromorphicOrderAt_eq, an1]
    · have qR : starRingEnd ℂ ρ ∉ closedBall (2 : ℂ) |R| := fun h => hm (qa.mp h)
      simp [hm, qR]
  rw [qC, ← two_mul]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have qj : ∀ ρ ∈ S, IntervalIntegrable (fun t : ℝ => ((analyticOrderAt completedXi ρ).toNat : ℝ) *
    (if ρ.im ≤ t then (1 : ℝ) / t else 0)) volume 1 R := by
    intro ρ hρ; refine IntervalIntegrable.const_mul ?_ _
    have qu : IntegrableOn (fun t : ℝ => (1 : ℝ) / t) (Ioc 1 R) :=
      (ContinuousOn.integrableOn_compact isCompact_Icc fun t (ht : t ∈ Set.Icc (1 : ℝ) R) =>
      continuousWithinAt_const.div continuousWithinAt_id (lt_of_lt_of_le one_pos ht.1).ne').mono_set
      Ioc_subset_Icc_self; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine qu.mono' ?_ ?_
    · exact (Measurable.ite (measurableSet_Ici) (measurable_const.div measurable_id)
        measurable_const).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      split_ifs
      · have qD : 0 < t := lt_trans one_pos ht.1
        rw [norm_of_nonneg (div_nonneg zero_le_one qD.le)]
      · have qD : 0 < t := lt_trans one_pos ht.1
        rw [norm_zero]; exact div_nonneg zero_le_one qD.le
  calc ∑ ρ ∈ S, (MeromorphicOn.divisor completedXi (closedBall (2 : ℂ) |R|) ρ : ℝ) *
          log (R * ‖(2 : ℂ) - ρ‖⁻¹)
      ≤ ∑ ρ ∈ S, ∫ t in (1 : ℝ)..R,
          ((analyticOrderAt completedXi ρ).toNat : ℝ) *
            (if ρ.im ≤ t then (1 : ℝ) / t else 0) := by
        refine sum_le_sum fun ρ hρ => ?_
        rw [intervalIntegral.integral_const_mul]; exact ql ρ hρ
    _ = ∫ t in (1 : ℝ)..R, ∑ ρ ∈ S,
          ((analyticOrderAt completedXi ρ).toNat : ℝ) *
            (if ρ.im ≤ t then (1 : ℝ) / t else 0) :=
        (intervalIntegral.integral_finsetSum qj).symm
    _ = ∫ t in (1 : ℝ)..R, (zetaZeroCount t : ℝ) / t := by
        rw [integral_of_le (by linarith),
          integral_of_le (by linarith)]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rcases zee t with ⟨St, qS, qp, heqt⟩
        have qw : St = S.filter (fun ρ => ρ.im ≤ t) := by
          ext ρ
          simp only [mem_filter]; constructor
          · intro hm
            rcases qS ρ hm with ⟨hz, _, _, qE, qF⟩
            exact ⟨qg ρ hz qE (le_trans qF ht.2), qF⟩
          · rintro ⟨hm, qF⟩
            exact qp ρ (hS ρ hm).1 (hS ρ hm).2.2.2.1 qF
        rw [heqt, qw, Nat.cast_sum, sum_div, sum_filter]
        refine sum_congr rfl fun ρ _ => ?_
        split_ifs <;> ring

private lemma arn : ∃ C_a : ℝ, 1 ≤ C_a ∧ ∀ k : ℕ, 10 ≤ k → (∫⁻ w in closedBall ((2 : ℂ) + (k : ℂ) *
  I) 5, ofReal (max 0 (-log ‖completedXi w‖))) ≤ ofReal (C_a * (k : ℝ)) := by
  rcases lo3 with ⟨C₂, qN, qI⟩
  refine ⟨25 * pi * (4 * C₂ + 40) + 1, by nlinarith [pi_gt_three], fun k hk => ?_⟩
  set c : ℂ := (2 : ℂ) + (k : ℂ) * I
  have qP : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have qf : c.re = 2 := by simp [c]
  have ql : c.im = (k : ℝ) := by simp [c]
  have qx : (k : ℝ) ≤ ‖c‖ ∧ ‖c‖ ≤ (k : ℝ) + 2 := by
    refine ⟨by simpa [ql, abs_of_pos (by linarith : (0 : ℝ) < k)] using
      abs_im_le_norm c, ?_⟩
    calc ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖(k : ℂ) * I‖ := norm_add_le _ _
      _ = (k : ℝ) + 2 := by simp; ring
  have qm : completedXi c ≠ 0 := fun hz => by
    have := (completedXi_entire_and_symm.2.2 c).mp hz; linarith [this.2.2]
  have qJ : -4 * C₂ * (k : ℝ) ≤ log ‖completedXi c‖ := by
    have h := qI c (by linarith); rw [qf] at h; have qy : log (‖c‖ / 2) ≤ (k : ℝ) / 2 :=
      le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
    have qK : 0 ≤ log (‖c‖ / 2) := log_nonneg (by linarith); nlinarith
  set B : ℝ := 20 * (k : ℝ); have qn : ∀ w ∈ closedBall c 5, max 0 (log ‖completedXi w‖) ≤ B := by
    intro w hw; refine max_le (by positivity) ?_
    have qB : ‖w - c‖ ≤ 5 := by simpa [mem_closedBall, dist_eq_norm] using hw
    have qq : -4 ≤ w.re := by
      have : |w.re - 2| ≤ 5 := le_trans (by simpa [qf] using abs_re_le_norm (w - c)) qB
      rw [abs_le] at this; linarith
    have qr : w.re ≤ 8 := by
      have : |w.re - 2| ≤ 5 := le_trans (by simpa [qf] using abs_re_le_norm (w - c)) qB
      rw [abs_le] at this; linarith
    have qt : 2 ≤ |w.im| := by
      have : |w.im - (k : ℝ)| ≤ 5 := le_trans (by simpa [ql] using abs_im_le_norm (w - c)) qB
      rw [abs_le] at this; exact le_trans (by linarith) (le_abs_self w.im)
    have qz : ‖w‖ ≤ 2 * (k : ℝ) := by
      have : ‖w‖ ≤ ‖w - c‖ + ‖c‖ := by simpa using norm_add_le (w - c) c
      linarith
    by_cases h0 : completedXi w = 0
    · simp only [h0, norm_zero, Real.log_zero]; positivity
    · have qQ := no2 qq qr qt
      have h1 := log_le_log (norm_pos_iff.mpr h0) qQ
      rw [log_mul (by norm_num) (by positivity), log_pow] at h1; have qY : log 2000 ≤ 10 := by
        rw [log_le_iff_le_exp (by norm_num)]
        have he : (25 : ℝ) / 10 ≤ Real.exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
        have : ((25 : ℝ) / 10) ^ 10 ≤ Real.exp 10 := by
          rw [show Real.exp 10 = Real.exp 1 ^ 10 by rw [← Real.exp_nat_mul]; norm_num]
          exact pow_le_pow_left₀ (by norm_num) he 10
        linarith
      have qZ : log (‖w‖ + 2) ≤ 3 * (k : ℝ) := by
        calc log (‖w‖ + 2) ≤ (‖w‖ + 2) - 1 := log_le_sub_one_of_pos (by positivity)
          _ ≤ 3 * (k : ℝ) := by linarith
      simp only [Nat.cast_ofNat] at h1; simp only [B]; linarith
  have qa : ∀ r : ℝ, 0 < r → r ≤ 5 → (∫ θ in (0 : ℝ)..2 * pi, max 0 (-log ‖completedXi (circleMap c
    r θ)‖)) ≤ 2 * pi * (B - log ‖completedXi c‖) := by
    intro r hr qp; have qo : AnalyticOnNhd ℂ completedXi (closedBall c |r|) := fun w _ =>
      (completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd isOpen_univ) w (mem_univ _)
    have hj := qo.circleAverage_log_norm hr.ne' qm
    have qL : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor completedXi (closedBall c |r|) u : ℝ) * log (r * ‖c -
      u‖⁻¹) := by
      refine finsum_nonneg fun u => ?_
      by_cases hu : u ∈ closedBall c |r|
      · rw [qo.meromorphicOn.divisor_apply hu]
        by_cases qO : u = c
        · subst qO
          rw [(qo _ hu).meromorphicOrderAt_eq, (qo _ hu).analyticOrderAt_eq_zero.mpr qm]; simp
        · have qC : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm qO))
          have qR : ‖c - u‖ ≤ r := by
            simpa [mem_closedBall, dist_eq_norm, norm_sub_rev, abs_of_pos hr] using hu
          have qD : 1 ≤ r * ‖c - u‖⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div qC).mpr qR
          have qu : (0 : ℝ) ≤ ((meromorphicOrderAt completedXi u).untop₀ : ℝ) := by
            rw [(qo u hu).meromorphicOrderAt_eq]
            rcases eq_or_ne (analyticOrderAt completedXi u) ⊤ with ht | ht
            · simp [ht]
            · rw [← ENat.natCast_toNat ht]
              change (0 : ℝ) ≤ (((analyticOrderAt completedXi u).toNat : ℤ) : ℝ)
              exact_mod_cast Nat.zero_le _
          exact mul_nonneg qu (log_nonneg qD)
      · simp [hu]
    have qM : log ‖completedXi c‖ ≤
        circleAverage (fun w => log ‖completedXi w‖) c r := by linarith
    have qb : CircleIntegrable (fun w => log ‖completedXi w‖) c r :=
      (qo.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    have qc : IntervalIntegrable (fun θ => max 0 (log ‖completedXi (circleMap c r θ)‖)) volume 0 (2
      * pi) := inm qb
    have qg : IntervalIntegrable (fun θ => max 0 (-log ‖completedXi (circleMap c r θ)‖)) volume 0 (2
      * pi) := inm qb.neg
    have qE : (∫ θ in (0 : ℝ)..2 * pi, log ‖completedXi (circleMap c r θ)‖) = (∫ θ in (0 : ℝ)..2 *
      pi, max 0 (log ‖completedXi (circleMap c r θ)‖)) - ∫ θ in (0 : ℝ)..2 * pi, max 0 (-log
      ‖completedXi (circleMap c r θ)‖) := by
      rw [← intervalIntegral.integral_sub qc qg]
      refine integral_congr fun θ _ => ?_
      set x := log ‖completedXi (circleMap c r θ)‖; by_cases hx : 0 ≤ x
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have qA : (∫ θ in (0 : ℝ)..2 * pi, max 0 (log ‖completedXi (circleMap c r θ)‖)) ≤ 2 * pi * B
      := by
      calc (∫ θ in (0 : ℝ)..2 * pi, max 0 (log ‖completedXi (circleMap c r θ)‖))
          ≤ ∫ _θ in (0 : ℝ)..2 * pi, B := by
            refine integral_mono_on (by positivity) qc
              intervalIntegrable_const fun θ _ => qn _ ?_
            simp [circleMap, mem_closedBall, dist_eq_norm, abs_of_pos hr, qp]
        _ = 2 * pi * B := by simp [smul_eq_mul]
    rw [Real.circleAverage_def, smul_eq_mul] at qM
    have qS : 2 * pi * log ‖completedXi c‖ ≤ ∫ θ in (0 : ℝ)..2 * pi, log ‖completedXi (circleMap c r
      θ)‖ := by
      have qv : 0 < 2 * pi := by positivity
      calc 2 * pi * log ‖completedXi c‖
          ≤ 2 * pi * ((2 * pi)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * pi, log ‖completedXi (circleMap c r θ)‖) :=
            mul_le_mul_of_nonneg_left qM qv.le
        _ = ∫ θ in (0 : ℝ)..2 * pi, log ‖completedXi (circleMap c r θ)‖ := by field_simp [qv.ne']
    linarith
  let g : ℂ → ℝ := fun z => if ‖z‖ ≤ 5 then max 0 (-log ‖completedXi (c + z)‖) else 0
  have qe : Measurable g := Measurable.ite (isClosed_le continuous_norm
    continuous_const).measurableSet (measurable_const.max ((Real.measurable_log.comp
    (completedXi_entire_and_symm.1.continuous.comp (continuous_const.add
    continuous_id)).norm.measurable).neg)) measurable_const
  have qd : (∫⁻ w in closedBall c 5, ofReal (max 0 (-log ‖completedXi w‖))) = ∫⁻ z : ℂ, ofReal (g z)
    := by
    rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_add_left_eq_self _ c]
    congr 1; ext z
    simp only [g, indicator, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    split_ifs <;> simp
  have qh : (∫⁻ z : ℂ, ofReal (g z)) = ∫⁻ p in polarCoord.target, ofReal (p.1 * g
    (Complex.polarCoord.symm p)) := by
    have h1 := lintegral_comp_polarCoord_symm
      (fun p : ℝ × ℝ => ofReal (g (equivRealProdCLM.symm p)))
    have qT : MeasurePreserving equivRealProdCLM.symm volume volume :=
      Complex.volume_preserving_equiv_real_prod.symm
    rw [← qT.lintegral_comp qe.ennreal_ofReal, ← h1]
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    have qF : 0 ≤ p.1 := (Set.mem_Ioi.mp hp.1).le; have q0 : 0 ≤ g (Complex.polarCoord.symm p) := by
      simp only [g]; split_ifs <;> positivity
    rw [ENNReal.ofReal_mul qF]
    rfl
  have qi : (∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-pi) pi, ofReal (p.1 * g (Complex.polarCoord.symm
    p))) = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-pi) pi, ofReal (r * g (Complex.polarCoord.symm (r,
    θ))) := setLIntegral_prod _ ((measurable_fst.mul
        (qe.comp (show Continuous (fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ)) by
          have : (fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ)) = fun p => (p.1 : ℂ) * ((cos p.2
            : ℂ) + (sin p.2 : ℂ) * I) := by
            ext ⟨r, θ⟩; simp [Complex.polarCoord_symm_apply]
          rw [this]; exact (continuous_ofReal.comp continuous_fst).mul ((continuous_ofReal.comp
            (Real.continuous_cos.comp continuous_snd)).add ((continuous_ofReal.comp
            (Real.continuous_sin.comp continuous_snd)).mul
            continuous_const))).measurable)).ennreal_ofReal).aemeasurable
  rw [qd, qh, polarCoord_target, qi]; have q1 : 0 ≤ B - log ‖completedXi c‖ := by
    have h0 := qn c (Metric.mem_closedBall_self (by norm_num))
    linarith [le_max_right 0 (log ‖completedXi c‖)]
  have qs : ∀ r : ℝ, 0 < r → (∫⁻ θ in Ioo (-pi) pi, ofReal (r * g (Complex.polarCoord.symm (r, θ))))
    ≤ if r ≤ 5 then ofReal (r * (2 * pi * (B - log ‖completedXi c‖))) else 0 := by
    intro r hr; by_cases qp : r ≤ 5
    · rw [if_pos qp]
      have qo : AnalyticOnNhd ℂ completedXi (closedBall c |r|) := fun w _ =>
        (completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd isOpen_univ) w (mem_univ _)
      have hper' : Function.Periodic (fun θ : ℝ => max 0 (-log ‖completedXi (circleMap c r θ)‖))
          (2 * pi) := fun θ => by simp [periodic_circleMap c r θ]
      have qU : IntervalIntegrable (fun θ : ℝ => max 0 (-log ‖completedXi (circleMap c r θ)‖))
        volume (-pi) pi := by
        have qG : IntervalIntegrable (fun θ : ℝ => max 0 (-log ‖completedXi (circleMap c r θ)‖))
          volume 0 (2 * pi) := inm ((circleIntegrable_def _ c r).mp (qo.mono
          Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm).neg
        have qH : IntervalIntegrable (fun θ : ℝ => max 0 (-log ‖completedXi (circleMap c r θ)‖))
            volume 0 (0 + 2 * pi) := by simpa only [zero_add] using qG
        exact hper'.intervalIntegrable two_pi_pos.ne' qH (-pi) pi
      have qk : IntegrableOn (fun θ : ℝ => r * max 0 (-log ‖completedXi (circleMap c r θ)‖)) (Ioo
        (-pi) pi) := ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [pi_pos])).mp
        qU).const_mul r; have heq_fn : ∀ θ : ℝ, r * g (Complex.polarCoord.symm (r, θ)) =
          r * max 0 (-log ‖completedXi (circleMap c r θ)‖) := fun θ => by
        have hn : ‖Complex.polarCoord.symm (r, θ)‖ ≤ 5 := by
          simpa [Complex.polarCoord_symm_apply, abs_of_pos hr] using qp
        have qV : c + Complex.polarCoord.symm (r, θ) = circleMap c r θ := by
          simp [circleMap, Complex.polarCoord_symm_apply, exp_mul_I]
        simp only [g, hn, ↓reduceIte, qV]
      simp_rw [heq_fn]
      rw [← ofReal_integral_eq_lintegral_ofReal qk (Eventually.of_forall fun _ => mul_nonneg hr.le
        (le_max_left _ _)), MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ←
        integral_of_le (by linarith [pi_pos])]
      have qW : (∫ θ in (-pi)..Real.pi, max 0 (-log ‖completedXi (circleMap c r θ)‖)) = ∫ θ in (0 :
        ℝ)..2 * pi, max 0 (-log ‖completedXi (circleMap c r θ)‖) := by
        have h1 := hper'.intervalIntegral_add_eq (-pi) 0
        rwa [show -pi + 2 * pi = pi by ring, zero_add] at h1
      rw [qW]; exact ofReal_le_ofReal (mul_le_mul_of_nonneg_left (qa r hr qp) hr.le)
    · rw [if_neg qp]
      have h0 : ∀ θ : ℝ, r * g (Complex.polarCoord.symm (r, θ)) = 0 := fun θ => by
        have hn : ‖(Complex.polarCoord.symm (r, θ) : ℂ)‖ = r := by
          rw [Complex.polarCoord_symm_apply, norm_mul, norm_real, norm_of_nonneg hr.le,
            ofReal_cos, ofReal_sin, Complex.norm_cos_add_sin_mul_I, mul_one]
        have qX : g (Complex.polarCoord.symm (r, θ)) = 0 := if_neg (by rwa [hn]); rw [qX, mul_zero]
      simp_rw [h0, ENNReal.ofReal_zero, lintegral_zero]
      exact le_rfl
  have qj : IntegrableOn (fun r : ℝ => r * (2 * pi * (B - log ‖completedXi c‖))) (Ioc 0 5) :=
    ((continuous_id.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ioc_subset_Icc_self
  calc (∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-pi) pi,
          ofReal (r * g (Complex.polarCoord.symm (r, θ))))
      ≤ ∫⁻ r in Ioi (0 : ℝ),
          (if r ≤ 5 then ofReal (r * (2 * pi * (B - log ‖completedXi c‖)))
           else 0) :=
        setLIntegral_mono_ae' measurableSet_Ioi
          (Eventually.of_forall fun r hr => qs r hr)
    _ = ∫⁻ r in Ioc (0 : ℝ) 5,
          ofReal (r * (2 * pi * (B - log ‖completedXi c‖))) := by
        rw [← lintegral_indicator measurableSet_Ioi,
          ← lintegral_indicator measurableSet_Ioc]; congr 1; ext r
        simp only [indicator, Set.mem_Ioi, Set.mem_Ioc]
        by_cases qF : 0 < r <;> by_cases qp : r ≤ 5 <;> simp [qF, qp]
    _ = ofReal (25 * pi * (B - log ‖completedXi c‖)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal qj
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              exact mul_nonneg hr.1.le (by positivity)),
          ← integral_of_le (by norm_num),
          intervalIntegral.integral_mul_const, integral_id]; congr 1; ring
    _ ≤ ofReal ((25 * pi * (4 * C₂ + 40) + 1) * (k : ℝ)) := by
        refine ofReal_le_ofReal ?_
        have qw : B - log ‖completedXi c‖ ≤ (4 * C₂ + 40) * (k : ℝ) := by simp only [B]; nlinarith
        have h1 : 25 * pi * (B - log ‖completedXi c‖) ≤
            25 * pi * ((4 * C₂ + 40) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left qw (by positivity); nlinarith [pi_pos]

private lemma stm {R₀ : ℝ} (qg : 100 ≤ R₀) {z : ℂ} (hz : R₀ ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R₀ ∧ -3 < z.re ∧ z.re
  < 0) : (∃ k ∈ Finset.Icc 10 ⌈2 * R₀⌉₊, (2 : ℂ) + z ∈ closedBall ((2 : ℂ) + (k : ℂ) * I) 5) ∨ (∃ k
  ∈ Finset.Icc 10 ⌈2 * R₀⌉₊, (2 : ℂ) + z ∈ closedBall ((2 : ℂ) - (k : ℂ) * I) 5) := by
  rcases hz with ⟨qk, qh, qi, qj⟩
  have qc : |z.re| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have qe : 90 ≤ |z.im| := by linarith [norm_le_abs_re_add_abs_im z]
  have qb : |z.im| ≤ 2 * R₀ := le_trans (abs_im_le_norm z) qh; set k : ℕ := ⌊|z.im|⌋₊
  have qa : k ∈ Finset.Icc 10 ⌈2 * R₀⌉₊ := mem_Icc.mpr ⟨le_floor
    (show ((10 : ℕ) : ℝ) ≤ |z.im| by norm_num; linarith), le_trans (Nat.floor_le_ceil |z.im|)
    (Nat.ceil_mono qb)⟩
  have h1 : (k : ℝ) ≤ |z.im| := floor_le (abs_nonneg z.im)
  have h2 : |z.im| < (k : ℝ) + 1 := lt_floor_add_one |z.im|
  have qd : |(|z.im| - (k : ℝ))| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_or_gt 0 z.im with hnn | hneg
  · refine inl ⟨k, qa, mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm, show (2 : ℂ) + z - ((2 : ℂ) + (k : ℂ) * I) = z - (k : ℂ) * I by ring]
    have qf := norm_le_abs_re_add_abs_im (z - (k : ℂ) * I)
    have hr : (z - (k : ℂ) * I).re = z.re := by simp
    have hi : (z - (k : ℂ) * I).im = |z.im| - (k : ℝ) := by simp [abs_of_nonneg hnn]
    rw [hr, hi] at qf; linarith
  · refine inr ⟨k, qa, mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm, show (2 : ℂ) + z - ((2 : ℂ) - (k : ℂ) * I) = z + (k : ℂ) * I by ring]
    have qf := norm_le_abs_re_add_abs_im (z + (k : ℂ) * I)
    have hr : (z + (k : ℂ) * I).re = z.re := by simp
    have hi : |(z + (k : ℂ) * I).im| = |(|z.im| - (k : ℝ))| := by
      rw [show (z + (k : ℂ) * I).im = -(|z.im| - (k : ℝ)) by
        simp [abs_of_neg hneg]; ring, abs_neg]
    rw [hr, hi] at qf; linarith

private lemma coj {c T₁ : ℝ} (qd : 0 < c) (qk : 2 ≤ T₁) (qq : ∀ T : ℝ, T₁ ≤ T → (zetaZeroCount T :
  ℝ) < c * T * log T) (R : ℝ) (hR : max T₁ 40 ≤ R) : circleAverage (fun w => log ‖completedXi w‖) (2
  : ℂ) R ≤ 2 * c * R * log R + (2 * (zetaZeroCount T₁ : ℝ) * log T₁ + |log ‖completedXi 2‖|) := by
  have qb : T₁ ≤ R := le_trans (le_max_left _ _) hR
  have ql : 40 ≤ R := le_trans (le_max_right _ _) hR
  have qe : AnalyticOnNhd ℂ completedXi (closedBall (2 : ℂ) |R|) := fun w _ =>
    (completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd isOpen_univ) w (mem_univ _)
  rw [qe.meromorphicOn.circleAverage_log_norm (by linarith)]
  have qm : MeromorphicOn.divisor completedXi (closedBall (2 : ℂ) |R|) 2 = 0 := by
    have qg := Metric.mem_closedBall_self (abs_nonneg R) (x := (2 : ℂ))
    rw [qe.meromorphicOn.divisor_apply qg, (qe 2 qg).meromorphicOrderAt_eq,
      (qe 2 qg).analyticOrderAt_eq_zero.mpr cot]; rfl
  have qh : meromorphicTrailingCoeffAt completedXi 2 = completedXi 2 := (qe 2
    (Metric.mem_closedBall_self (abs_nonneg R))).meromorphicTrailingCoeffAt_of_ne_zero cot
  rw [qm, Int.cast_zero, zero_mul, add_zero, qh]; have qi := jed R (by linarith)
  have qa : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable (fun t : ℝ => (zetaZeroCount t : ℝ) / t)
    volume a b := by
    intro a b ha qr; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le qr]
    have qn : IntegrableOn (fun _t : ℝ => (zetaZeroCount b : ℝ)) (Ioc a b) := integrableOn_const
      (hs := by simp)
    refine qn.mono' ?_ ?_
    · exact ((Nat.mono_cast.comp zem).measurable.div measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have qj : 1 ≤ t := by linarith [ht.1]
      rw [norm_of_nonneg (by positivity)]
      exact le_trans (div_le_self (Nat.cast_nonneg _) qj) (by exact_mod_cast zem ht.2)
  have qo := (integral_add_adjacent_intervals
    (qa 1 T₁ (by norm_num) (by linarith)) (qa T₁ R (by linarith) qb)).symm
  have qs : (∫ t in (1 : ℝ)..T₁, (zetaZeroCount t : ℝ) / t) ≤ (zetaZeroCount T₁ : ℝ) * log T₁ := by
    calc (∫ t in (1 : ℝ)..T₁, (zetaZeroCount t : ℝ) / t)
        ≤ ∫ t in (1 : ℝ)..T₁, (zetaZeroCount T₁ : ℝ) * t⁻¹ := by
          refine integral_mono_on (by linarith)
            (qa 1 T₁ (by norm_num) (by linarith))
            ((ContinuousOn.intervalIntegrable fun t ht =>
              continuousWithinAt_id.inv₀ (by
                have qj : t ∈ Set.Icc (1 : ℝ) T₁ := by
                  rwa [uIcc_of_le (by linarith : (1 : ℝ) ≤ T₁)] at ht
                exact (lt_of_lt_of_le one_pos qj.1).ne')).const_mul _)
            fun t ht => ?_
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast zem ht.2) (inv_nonneg.mpr (by linarith [ht.1]))
      _ = (zetaZeroCount T₁ : ℝ) * log T₁ := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (by linarith),
            div_one]
  have qt : (∫ t in T₁..R, (zetaZeroCount t : ℝ) / t) ≤ c * R * log R := by
    calc (∫ t in T₁..R, (zetaZeroCount t : ℝ) / t)
        ≤ ∫ _t in T₁..R, c * log R := by
          refine integral_mono_on qb
            (qa T₁ R (by linarith) qb) intervalIntegrable_const fun t ht => ?_
          have qc : 0 < t := by linarith [ht.1]
          have qp := (qq t ht.1).le
          calc (zetaZeroCount t : ℝ) / t ≤ (c * t * log t) / t :=
                div_le_div_of_nonneg_right qp qc.le
            _ = c * log t := by field_simp [qc.ne']
            _ ≤ c * log R :=
                mul_le_mul_of_nonneg_left (log_le_log qc ht.2) qd.le
      _ = (R - T₁) * (c * log R) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ c * R * log R := by
          have : 0 ≤ c * log R :=
            mul_nonneg qd.le (log_nonneg (by linarith)); nlinarith
  have qf : log ‖completedXi 2‖ ≤ |log ‖completedXi 2‖| := le_abs_self _; rw [qo] at qi; linarith

private lemma co1 {R₀ C_a : ℝ} (qu : 100 ≤ R₀) (qH : 0 < C_a) (qy : ∀ k : ℕ, 10 ≤ k → (∫⁻ w in
  closedBall ((2 : ℂ) + (k : ℂ) * I) 5, ofReal (max 0 (-log ‖completedXi w‖))) ≤ ofReal (C_a * (k :
  ℝ))) : (∫⁻ R in Ioc R₀ (2 * R₀), ofReal ((2 * pi)⁻¹ * ∫ θ in Ioo (-pi) pi, if -3 / R < cos θ ∧ cos
  θ < 0 then max 0 (-log ‖completedXi (circleMap (2 : ℂ) R θ)‖) else 0)) ≤ ofReal (8 * C_a * R₀)
  := by
  let strip : Set ℂ := {z : ℂ | R₀ ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R₀ ∧ -3 < z.re ∧ z.re < 0}
  have qh : MeasurableSet strip := (isClosed_le continuous_const
    continuous_norm).measurableSet.inter ((isClosed_le continuous_norm
    continuous_const).measurableSet.inter ((isOpen_lt continuous_const
    continuous_re).measurableSet.inter (isOpen_lt continuous_re continuous_const).measurableSet))
  let g0 : ℂ → ℝ := fun z => max 0 (-log ‖completedXi (2 + z)‖)
  have qi : Measurable g0 := measurable_const.max (Real.measurable_log.comp
    (completedXi_entire_and_symm.1.continuous.comp (continuous_const.add
    continuous_id)).norm.measurable).neg; let qd : ℂ → ℝ := strip.indicator g0
  let qa : Finset ℕ := Finset.Icc 10 ⌈2 * R₀⌉₊
  let qn : ℕ → Set ℂ := fun k => (fun z : ℂ => (2 : ℂ) + z) ⁻¹' closedBall ((2 : ℂ) + (k : ℂ) * I) 5
  have qq : ∀ k : ℕ, MeasurableSet (qn k) := fun _ =>
    measurableSet_closedBall.preimage (continuous_const.add continuous_id).measurable
  let qk : ℕ → ℂ → ENNReal := fun k z => ofReal ((qn k).indicator g0 z)
  have qc : ∀ k : ℕ, Measurable (qk k) := fun k => (qi.indicator (qq k)).ennreal_ofReal
  have qo : ∀ k ∈ qa, (∫⁻ z : ℂ, qk k z) ≤ ofReal (C_a * (k : ℝ)) := by
    intro k hk
    have qJ : (∫⁻ z : ℂ, qk k z) = ∫⁻ w in closedBall ((2 : ℂ) + (k : ℂ) * I) 5, ofReal (max 0 (-log
      ‖completedXi w‖)) := by
      rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_add_left_eq_self ((closedBall
        ((2 : ℂ) + (k : ℂ) * I) 5).indicator fun w => ofReal (max 0 (-log ‖completedXi w‖))) (2 :
        ℂ)]; congr 1; ext z
      by_cases hm : (2 : ℂ) + z ∈ closedBall ((2 : ℂ) + (k : ℂ) * I) 5
      · have qA : z ∈ qn k := hm
        simp only [qk, g0, indicator_of_mem qA, indicator_of_mem hm]
      · have qA : z ∉ qn k := hm
        simp only [qk, Set.indicator_of_notMem qA, Set.indicator_of_notMem hm, ENNReal.ofReal_zero]
    rw [qJ]; exact qy k (mem_Icc.mp hk).1
  have qg : (∫⁻ z : ℂ, ofReal (qd z)) ≤ ofReal (32 * C_a * R₀ ^ 2) := by
    have qt : ∀ z : ℂ, ofReal (qd z) ≤ (∑ k ∈ qa, qk k z) + ∑ k ∈ qa, qk k (starRingEnd ℂ z) := by
      intro z; by_cases hz : z ∈ strip
      · simp only [qd, indicator_of_mem hz]
        rcases stm (by linarith) hz with ⟨k, hk, qI⟩ | ⟨k, hk, qI⟩
        · refine le_trans ?_ le_self_add
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hk)
          simp [qk, indicator_of_mem (show z ∈ qn k from qI)]
        · refine le_trans ?_ le_add_self
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hk)
          have qB : starRingEnd ℂ z ∈ qn k := by
            change (2 : ℂ) + starRingEnd ℂ z ∈ closedBall ((2 : ℂ) + (k : ℂ) * I) 5
            rw [mem_closedBall, dist_eq_norm] at qI ⊢
            have heq : (2 : ℂ) + starRingEnd ℂ z - ((2 : ℂ) + (k : ℂ) * I) =
                starRingEnd ℂ ((2 : ℂ) + z - ((2 : ℂ) - (k : ℂ) * I)) := by simp; ring
            rwa [heq, RCLike.norm_conj]
          have qK : g0 (starRingEnd ℂ z) = g0 z := by
            simp only [g0]; have : (2 : ℂ) + starRingEnd ℂ z = starRingEnd ℂ ((2 : ℂ) + z) := by
              simp only [map_add, map_ofNat]
            rw [this, coc, RCLike.norm_conj]
          simp [qk, indicator_of_mem qB, qK]
      · simp [qd, Set.indicator_of_notMem hz]
    have qp : MeasurePreserving (starRingEnd ℂ) volume volume := Complex.conjLIE.measurePreserving
    calc (∫⁻ z : ℂ, ofReal (qd z))
        ≤ ∫⁻ z : ℂ, ((∑ k ∈ qa, qk k z) + ∑ k ∈ qa, qk k (starRingEnd ℂ z)) :=
          lintegral_mono qt
      _ = (∑ k ∈ qa, ∫⁻ z : ℂ, qk k z) +
          ∑ k ∈ qa, ∫⁻ z : ℂ, qk k (starRingEnd ℂ z) := by
          rw [lintegral_add_left (Finset.measurable_sum _ fun k _ => qc k),
            lintegral_finsetSum _ (fun k _ => qc k),
            lintegral_finsetSum qa
              (f := fun k z => qk k (starRingEnd ℂ z))
              (fun k _ => (qc k).comp continuous_conj.measurable)]
      _ = 2 * ∑ k ∈ qa, ∫⁻ z : ℂ, qk k z := by
          rw [two_mul]; exact congr_arg _ (sum_congr rfl fun k _ =>
            qp.lintegral_comp (qc k))
      _ ≤ 2 * ∑ k ∈ qa, ofReal (C_a * (k : ℝ)) :=
          mul_le_mul_right (sum_le_sum fun k hk => qo k hk) 2
      _ ≤ ofReal (32 * C_a * R₀ ^ 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
            show (2 : ENNReal) = ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]; refine ofReal_le_ofReal ?_
          have qs : (⌈2 * R₀⌉₊ : ℝ) ≤ 3 * R₀ :=
            le_trans (Nat.ceil_lt_add_one (by linarith)).le (by linarith)
          have qz : (∑ k ∈ qa, C_a * (k : ℝ)) ≤ 16 * C_a * R₀ ^ 2 := by
            calc (∑ k ∈ qa, C_a * (k : ℝ))
                ≤ ∑ _k ∈ qa, C_a * (3 * R₀) :=
                  sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
                    (le_trans (by exact_mod_cast (mem_Icc.mp hk).2) qs) qH.le
              _ = (qa.card : ℝ) * (C_a * (3 * R₀)) := by simp
              _ ≤ (3 * R₀) * (C_a * (3 * R₀)) :=
                  mul_le_mul_of_nonneg_right
                    (le_trans (by
                      have : qa.card ≤ ⌈2 * R₀⌉₊ := by simp only [qa, Nat.card_Icc]; omega
                      exact_mod_cast this) qs) (by positivity)
              _ ≤ 16 * C_a * R₀ ^ 2 := by nlinarith
          linarith
  have ql : (∫⁻ R in Ioc R₀ (2 * R₀), ofReal ((2 * pi)⁻¹ * ∫ θ in Ioo (-pi) pi, if -3 / R < cos θ ∧
    cos θ < 0 then max 0 (-log ‖completedXi (circleMap (2 : ℂ) R θ)‖) else 0)) ≤ ofReal (8 * C_a *
    R₀) := by
    have qb : Measurable qd := qi.indicator qh; have qe : Measurable Complex.polarCoord.symm :=
      Complex.measurableEquivRealProd.symm.measurable.comp continuous_polarCoord_symm.measurable
    have qj : (∫⁻ p in polarCoord.target, ofReal (p.1 * qd (Complex.polarCoord.symm p))) ≤ ofReal
      (32 * C_a * R₀ ^ 2) := by
      have qL := Complex.lintegral_comp_polarCoord_symm (fun z => ofReal (qd z))
      have qM : (∫⁻ p in polarCoord.target, ofReal (p.1 * qd (Complex.polarCoord.symm p))) = ∫⁻ z :
        ℂ, ofReal (qd z) := by
        rw [← qL]
        refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
        rw [smul_eq_mul, ENNReal.ofReal_mul (Set.mem_Ioi.mp hp.1).le]
      rw [qM]; exact qg
    have qN : (∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-pi) pi, ofReal (p.1 * qd
      (Complex.polarCoord.symm p))) = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-pi) pi, ofReal (r * qd
      (Complex.polarCoord.symm (r, θ))) := setLIntegral_prod _ ((measurable_fst.mul (qb.comp
      qe)).ennreal_ofReal).aemeasurable
    rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-pi) pi from rfl, qN] at qj
    have qf : (∫⁻ R in Ioc R₀ (2 * R₀), ofReal R₀ * ∫⁻ θ in Ioo (-pi) pi, ofReal (qd
      (Complex.polarCoord.symm (R, θ)))) ≤ ofReal (32 * C_a * R₀ ^ 2) := by
      refine le_trans ?_ qj
      refine le_trans ?_ (lintegral_mono' (MeasureTheory.Measure.restrict_mono (show Ioc R₀ (2 * R₀)
        ⊆ Ioi 0 from fun r hr => lt_trans (by linarith) hr.1) le_rfl) le_rfl)
      refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun R hR => ?_)
      have qv : Measurable (fun θ : ℝ => ofReal (qd (Complex.polarCoord.symm (R, θ)))) := (qb.comp
        (qe.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
      rw [← lintegral_const_mul _ qv]
      refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun θ _ => ?_)
      have qO : 0 ≤ qd (Complex.polarCoord.symm (R, θ)) :=
        Set.indicator_nonneg (fun _ _ => le_max_left _ _) _
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ofReal_le_ofReal (mul_le_mul_of_nonneg_right hR.1.le qO)
    have qw : Measurable (fun R : ℝ => ∫⁻ θ in Ioo (-pi) pi, ofReal (qd (Complex.polarCoord.symm (R,
      θ)))) := Measurable.lintegral_prod_right' (show Measurable fun p : ℝ × ℝ => ofReal (qd
      (Complex.polarCoord.symm p)) from (qb.comp qe).ennreal_ofReal)
    rw [lintegral_const_mul _ qw] at qf
    calc (∫⁻ R in Ioc R₀ (2 * R₀), ofReal
          ((2 * pi)⁻¹ * ∫ θ in Ioo (-pi) pi,
            if -3 / R < cos θ ∧ cos θ < 0 then
              max 0 (-log ‖completedXi (circleMap (2 : ℂ) R θ)‖)
            else 0))
        ≤ ofReal (2 * pi)⁻¹ * ∫⁻ R in Ioc R₀ (2 * R₀),
            ∫⁻ θ in Ioo (-pi) pi,
              ofReal (qd (Complex.polarCoord.symm (R, θ))) := by
          rw [← lintegral_const_mul _ qw]; refine setLIntegral_mono_ae' measurableSet_Ioc
            (Eventually.of_forall fun R hR => ?_)
          rw [ENNReal.ofReal_mul (by positivity)]; refine mul_le_mul_right ?_ _; have qC : ∀ θ : ℝ,
              (if -3 / R < cos θ ∧ cos θ < 0 then
                max 0 (-log ‖completedXi (circleMap (2 : ℂ) R θ)‖) else 0) =
              qd (Complex.polarCoord.symm (R, θ)) := fun θ => by
            have qm : 0 < R := by linarith [hR.1]
            have hn : ‖Complex.polarCoord.symm (R, θ)‖ = R := by
              simp [Complex.polarCoord_symm_apply, abs_of_pos qm]
            have qP : (Complex.polarCoord.symm (R, θ)).re = R * cos θ := by
              rw [Complex.polarCoord_symm_apply]
              simp only [Complex.mul_re, Complex.add_re, ofReal_re, ofReal_im,
                I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]
            have qB : (2 : ℂ) + Complex.polarCoord.symm (R, θ) = circleMap (2 : ℂ) R θ := by
              simp [circleMap, Complex.polarCoord_symm_apply, exp_mul_I]
            have qx : (-3 / R < cos θ ∧ cos θ < 0) ↔
                Complex.polarCoord.symm (R, θ) ∈ strip := by
              change _ ↔ R₀ ≤ _ ∧ _ ≤ 2 * R₀ ∧ -3 < _ ∧ _ < 0
              simp only [hn, qP, hR.1.le, hR.2, true_and]
              exact ⟨fun ⟨a, b⟩ => ⟨by have := (div_lt_iff₀ qm).mp a; linarith,
                  mul_neg_of_pos_of_neg qm b⟩,
                fun ⟨a, b⟩ => ⟨(div_lt_iff₀ qm).mpr (by linarith),
                  by nlinarith⟩⟩
            by_cases hc' : -3 / R < cos θ ∧ cos θ < 0
            · rw [if_pos hc']; dsimp only [qd]
              rw [indicator_of_mem (qx.mp hc')]; dsimp only [g0]; rw [qB]
            · rw [if_neg hc']; dsimp only [qd]
              rw [Set.indicator_of_notMem (fun h => hc' (qx.mpr h))]
          have qr : (∫⁻ θ in Ioo (-pi) pi,
              ofReal (if -3 / R < cos θ ∧ cos θ < 0 then
                max 0 (-log ‖completedXi (circleMap (2 : ℂ) R θ)‖) else 0)) =
              ∫⁻ θ in Ioo (-pi) pi,
                ofReal (qd (Complex.polarCoord.symm (R, θ))) :=
            setLIntegral_congr_fun measurableSet_Ioo fun θ _ => by rw [qC θ]
          rw [← qr]; by_cases hi : IntegrableOn
              (fun θ : ℝ => if -3 / R < cos θ ∧ cos θ < 0 then
                max 0 (-log ‖completedXi (circleMap (2 : ℂ) R θ)‖) else 0)
              (Ioo (-pi) pi)
          · exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hi
              (Eventually.of_forall fun θ => by dsimp only; split_ifs <;> positivity))
          · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le
        _ ≤ ofReal ((2 * pi)⁻¹ * (32 * C_a * R₀)) := by
          have qD : (∫⁻ R in Ioc R₀ (2 * R₀),
              ∫⁻ θ in Ioo (-pi) pi,
                ofReal (qd (Complex.polarCoord.symm (R, θ)))) ≤
              ofReal (32 * C_a * R₀) := by
            have qE : ofReal R₀ * ofReal (32 * C_a * R₀) =
                ofReal (32 * C_a * R₀ ^ 2) := by
              rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
            rw [← qE] at qf; exact (ENNReal.mul_le_mul_iff_right
              (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top).mp qf
          rw [ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul_right qD _
        _ ≤ ofReal (8 * C_a * R₀) := by
          refine ofReal_le_ofReal ?_
          have qF : (6 : ℝ) ≤ 2 * pi := by linarith [pi_gt_three]
          have qG : (2 * pi)⁻¹ ≤ (1 : ℝ) / 6 :=
            by simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 6) qF
          have : (2 * pi)⁻¹ * (32 * C_a * R₀) ≤ (1 / 6) * (32 * C_a * R₀) :=
            mul_le_mul_of_nonneg_right qG (by positivity); nlinarith
  exact ql

private lemma co2 {C₃ : ℝ} (qg : 0 < C₃) (qi : ∀ R : ℝ, 40 ≤ R → ∀ θ ∈ Ioo (-pi) pi, 0 ≤ cos θ ∨ cos
  θ ≤ -3 / R → (R * |cos θ| / 2) * log R - C₃ * R ≤ log ‖completedXi (circleMap (2 : ℂ) R θ)‖) (R :
  ℝ) (qx : 40 ≤ R) : (1 / pi) * R * log R - (C₃ + 4) * R - (2 * pi)⁻¹ * (∫ θ in Ioo (-pi) pi, if -3
  / R < cos θ ∧ cos θ < 0 then max 0 (-log ‖completedXi (circleMap (2 : ℂ) R θ)‖) else 0) ≤
  circleAverage (fun w => log ‖completedXi w‖) (2 : ℂ) R := by
  have qz : AnalyticOnNhd ℂ completedXi (closedBall (2 : ℂ) |R|) := fun w _ =>
    (completedXi_entire_and_symm.1.differentiableOn.analyticOnNhd isOpen_univ) w (mem_univ _)
  have qA : CircleIntegrable (fun w => log ‖completedXi w‖) (2 : ℂ) R :=
    (qz.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have qn : Function.Periodic (fun θ : ℝ => log ‖completedXi (circleMap (2 : ℂ) R θ)‖)
      (2 * pi) := fun θ => by simp [periodic_circleMap (2 : ℂ) R θ]
  have qe : circleAverage (fun w => log ‖completedXi w‖) (2 : ℂ) R = (2 * pi)⁻¹ * ∫ θ in Ioo (-pi)
    pi, log ‖completedXi (circleMap (2 : ℂ) R θ)‖ := by
    rw [Real.circleAverage_def, smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
      ← integral_of_le (by linarith [pi_pos])]; congr 1
    have qy := qn.intervalIntegral_add_eq (-pi) 0
    simp only [zero_add, show -pi + 2 * pi = pi by ring] at qy; exact qy.symm
  rw [qe]
  have qb : IntegrableOn (fun θ : ℝ => log ‖completedXi (circleMap (2 : ℂ) R θ)‖) (Ioo (-pi) pi) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [pi_pos])).mp
      (qn.intervalIntegrable two_pi_pos.ne' (by simpa [circleIntegrable_def] using qA :
        IntervalIntegrable _ _ 0 (0 + 2 * pi)) (-pi) pi)
  let ql : Set ℝ := {θ : ℝ | -3 / R < cos θ ∧ cos θ < 0}
  have qa : MeasurableSet ql := (isOpen_lt continuous_const Real.continuous_cos).measurableSet.inter
    (isOpen_lt Real.continuous_cos continuous_const).measurableSet
  let qm : ℝ → ℝ := fun θ => (R * |cos θ| / 2) * log R - C₃ * R -
    (if θ ∈ ql then (R * (3 / R) / 2) * log R else 0)
  let qj : ℝ → ℝ := fun θ =>
    if θ ∈ ql then max 0 (-log ‖completedXi (circleMap (2 : ℂ) R θ)‖) else 0
  have qB : ∀ θ ∈ Ioo (-pi) pi, qm θ - qj θ ≤ log ‖completedXi (circleMap (2 : ℂ) R θ)‖ := by
    intro θ hθ; by_cases hb : θ ∈ ql
    · simp only [qm, qj, hb, ↓reduceIte]
      have qk : |cos θ| ≤ 3 / R := by
        have qG : -(3 / R) < cos θ := by simpa [neg_div] using hb.1
        have qC : cos θ < 0 := hb.2; rw [abs_of_neg qC]; linarith
      have h1 : (R * |cos θ| / 2) * log R - (R * (3 / R) / 2) * log R ≤ 0 := by
        have : R * |cos θ| ≤ R * (3 / R) := mul_le_mul_of_nonneg_left qk (by linarith)
        have hl : 0 ≤ log R := log_nonneg (by linarith); nlinarith
      have h2 : -max 0 (-log ‖completedXi (circleMap (2 : ℂ) R θ)‖) ≤ log ‖completedXi (circleMap (2
        : ℂ) R θ)‖ := by
        have := le_max_right 0 (-log ‖completedXi (circleMap (2 : ℂ) R θ)‖); linarith
      have h3 : 0 ≤ C₃ * R := mul_nonneg qg.le (by linarith); linarith
    · simp only [qm, qj, hb, ↓reduceIte, sub_zero]
      have qo : 0 ≤ cos θ ∨ cos θ ≤ -3 / R := by
        by_cases h0 : 0 ≤ cos θ
        · exact inl h0
        · refine inr ?_
          by_contra qF; exact hb ⟨lt_of_not_ge qF, lt_of_not_ge h0⟩
      exact qi R qx θ hθ qo
  have qc : IntegrableOn qm (Ioo (-pi) pi) := by
    refine Integrable.sub ?_ ?_
    · exact (((((Real.continuous_cos.abs.const_mul R).div_const 2).mul
        continuous_const).sub continuous_const).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    · refine (integrableOn_const (hs := by simp) (C :=
      (R * (3 / R) / 2) * log R)).mono'
        (Measurable.ite qa measurable_const measurable_const).aestronglyMeasurable ?_
      filter_upwards with θ
      split_ifs
      · rw [norm_of_nonneg (mul_nonneg (by positivity) (log_nonneg (by linarith)))]
      · rw [norm_zero]; exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  have qd : IntegrableOn qj (Ioo (-pi) pi) := ((integrableOn_const (hs := by simp) (C := (0 :
    ℝ))).sup qb.neg).mono' (Measurable.ite qa (measurable_const.max (Real.measurable_log.comp
    (completedXi_entire_and_symm.1.continuous.comp (continuous_circleMap (2 : ℂ)
    R)).norm.measurable).neg) measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun θ => by
        simp only [qj]; split_ifs
        · rw [norm_of_nonneg (le_max_left _ _)]; exact le_rfl
        · rw [norm_zero]; exact le_max_left _ _)
  have qf : (∫ θ in Ioo (-pi) pi, (qm θ - qj θ)) ≤ ∫ θ in Ioo (-pi) pi, log ‖completedXi (circleMap
    (2 : ℂ) R θ)‖ := setIntegral_mono_on (qc.sub qd) qb measurableSet_Ioo qB
  rw [MeasureTheory.integral_sub qc qd] at qf; have qh : (∫ θ in Ioo (-pi) pi, |cos θ|) = 4 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le (by linarith [pi_pos])]
    have hc : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ => |cos θ|) volume a b := fun a b =>
      Real.continuous_cos.abs.intervalIntegrable a b
    have h1 := (integral_add_adjacent_intervals
      (hc (-pi) (-(pi / 2))) (hc (-(pi / 2)) (pi / 2))).symm
    have h2 := (integral_add_adjacent_intervals (hc (-pi) (pi / 2)) (hc (pi / 2) pi)).symm
    rw [h2, h1]; have i1 : (∫ θ in (-pi)..(-(pi / 2)), |cos θ|) = 1 := by
      have heq : ∫ θ in (-pi)..(-(pi / 2)), |cos θ| = ∫ θ in (-pi)..(-(pi / 2)), -cos θ :=
        integral_congr fun θ hθ => by
          rw [uIcc_of_le (by linarith [pi_pos])] at hθ
          exact abs_of_nonpos (by
            rw [← Real.cos_neg]; exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.2])
              (by linarith [hθ.1, pi_pos]))
      rw [heq, intervalIntegral.integral_neg, integral_cos]; simp
    have i2 : (∫ θ in (-(pi / 2))..(pi / 2), |cos θ|) = 2 := by
      have heq : ∫ θ in (-(pi / 2))..(pi / 2), |cos θ| = ∫ θ in (-(pi / 2))..(pi / 2), cos θ :=
        integral_congr fun θ hθ => by
          rw [uIcc_of_le (by linarith [pi_pos])] at hθ
          exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hθ)
      rw [heq, integral_cos]; simp; norm_num
    have i3 : (∫ θ in (pi / 2)..Real.pi, |cos θ|) = 1 := by
      have heq : ∫ θ in (pi / 2)..Real.pi, |cos θ| = ∫ θ in (pi / 2)..Real.pi, -cos θ :=
        integral_congr fun θ hθ => by
          rw [uIcc_of_le (by linarith [pi_pos])] at hθ
          exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1
            (by linarith [hθ.2, pi_pos]))
      rw [heq, intervalIntegral.integral_neg, integral_cos]; simp
    rw [i1, i2, i3]; norm_num
  have qp : 2 * R * log R - 2 * pi * (C₃ + 4) * R ≤ ∫ θ in Ioo (-pi) pi, qm θ := by
    have qs : (∫ θ in Ioo (-pi) pi, (if θ ∈ ql then (R * (3 / R) / 2) * log R else 0)) ≤ 2 * pi * (4
      * R) := by
      calc (∫ θ in Ioo (-pi) pi,
            (if θ ∈ ql then (R * (3 / R) / 2) * log R else 0))
          ≤ ∫ _θ in Ioo (-pi) pi, (4 * R : ℝ) := by
            refine setIntegral_mono_on ?_
              (integrableOn_const (hs := by simp)) measurableSet_Ioo fun θ _ => ?_
            · refine (integrableOn_const (hs := by simp)
                (C := (R * (3 / R) / 2) * log R)).mono'
                (Measurable.ite qa measurable_const measurable_const).aestronglyMeasurable
                (Eventually.of_forall fun θ => by
                  split_ifs
                  · rw [norm_of_nonneg (mul_nonneg (by positivity)
                      (log_nonneg (by linarith)))]
                  · rw [norm_zero]; exact mul_nonneg (by positivity)
                      (log_nonneg (by linarith)))
            · split_ifs
              · have qD : R * (3 / R) / 2 = 3 / 2 := by field_simp [(by linarith : R ≠ 0)]
                have qH : log R ≤ R :=
                  le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith); rw [qD]; linarith
              · linarith
        _ = 2 * pi * (4 * R) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
              max_eq_left (by linarith [pi_pos])]; ring
    have qq : (∫ θ in Ioo (-pi) pi, ((R * |cos θ| / 2) * log R - C₃ * R)) = 2 * R * log R - 2 * pi *
      C₃ * R := by
      have qt : IntegrableOn (fun θ : ℝ => (R * |cos θ| / 2) * log R) (Ioo (-pi) pi) :=
        ((((Real.continuous_cos.abs.const_mul R).div_const 2).mul
        continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self
      rw [MeasureTheory.integral_sub qt (integrableOn_const (hs := by simp)),
        show (fun θ : ℝ => (R * |cos θ| / 2) * log R) =
          (fun θ : ℝ => (R * log R / 2) * |cos θ|) by ext θ; ring,
        MeasureTheory.integral_const_mul, qh, setIntegral_const,
        smul_eq_mul, Real.volume_real_Ioo, max_eq_left (by linarith [pi_pos])]
      ring
    have qu : IntegrableOn (fun θ : ℝ => (R * |cos θ| / 2) * log R - C₃ * R) (Ioo (-pi) pi) :=
      (((((Real.continuous_cos.abs.const_mul R).div_const 2).mul continuous_const).sub
      continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
    have qv : IntegrableOn (fun θ : ℝ => if θ ∈ ql then (R * (3 / R) / 2) * log R else 0) (Ioo (-pi)
      pi) := (integrableOn_const (hs := by simp) (C := (R * (3 / R) / 2) * log R)).mono'
      (Measurable.ite qa measurable_const measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun θ => by
          split_ifs
          · rw [norm_of_nonneg (mul_nonneg (by positivity) (log_nonneg (by linarith)))]
          · rw [norm_zero]; exact mul_nonneg (by positivity) (log_nonneg (by linarith)))
    change 2 * R * log R - 2 * pi * (C₃ + 4) * R ≤ ∫ θ in Ioo (-pi) pi, (((R * |cos θ| / 2) * log R
      - C₃ * R) - (if θ ∈ ql then (R * (3 / R) / 2) * log R else 0))
    rw [MeasureTheory.integral_sub qu qv, qq]; linarith
  have qE : 0 < 2 * pi := by positivity
  have qr : (2 * pi)⁻¹ * ((2 * R * log R - 2 * pi * (C₃ + 4) * R) - ∫ θ in Ioo (-pi) pi, qj θ) ≤ (2
    * pi)⁻¹ * ∫ θ in Ioo (-pi) pi, log ‖completedXi (circleMap (2 : ℂ) R θ)‖ :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr qE.le)
  have qw : (1 / pi) * R * log R - (C₃ + 4) * R - (2 * pi)⁻¹ * ∫ θ in Ioo (-pi) pi, qj θ = (2 *
    pi)⁻¹ * ((2 * R * log R - 2 * pi * (C₃ + 4) * R) - ∫ θ in Ioo (-pi) pi, qj θ) := by
    generalize ∫ θ in Ioo (-pi) pi, qj θ = J; field_simp [pi_pos.ne']
  exact le_trans (le_of_eq qw) qr

theorem zetaZeroCount_jensen_lower_bound (c : ℝ) (hc : c < 1 / (2 * Real.pi)) (T₀ : ℝ) :
    ∃ T : ℝ, T₀ ≤ T ∧ c * T * Real.log T ≤ (zetaZeroCount T : ℝ) := by
  by_cases qO : c ≤ 0
  · refine ⟨max T₀ 2, le_max_left _ _, ?_⟩
    have hT : 2 ≤ max T₀ 2 := le_max_right _ _
    have qP : c * max T₀ 2 * log (max T₀ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg qO (by linarith)) (log_nonneg (by linarith))
    exact le_trans qP (Nat.cast_nonneg _)
  have qz : 0 < c := lt_of_not_ge qO; by_contra qY
  have qQ : ∀ T : ℝ, max T₀ 2 ≤ T → (zetaZeroCount T : ℝ) < c * T * log T := by
    intro T hT; by_contra qZ; exact qY ⟨T, le_trans (le_max_left _ _) hT, le_of_not_gt qZ⟩
  set T₁ : ℝ := max T₀ 2
  rcases lo3 with ⟨C₂, qN, qq⟩
  rcases arn with ⟨C_a, qX, qD⟩
  have qe := coj qz (le_max_right _ _) qQ; set C₃ : ℝ := 12 * C₂ + 40
  have qi : ∀ R : ℝ, 40 ≤ R → ∀ θ ∈ Ioo (-pi) pi, (0 ≤ cos θ ∨ cos θ ≤ -3 / R) → (R * |cos θ| / 2) *
    log R - C₃ * R ≤ log ‖completedXi (circleMap (2 : ℂ) R θ)‖ := by
    intro R hR θ _ qJ; set w : ℂ := circleMap (2 : ℂ) R θ
    have qj : w.re = 2 + R * cos θ := by simp [w, circleMap]
    have qK : |cos θ| ≤ 1 := Real.abs_cos_le_one θ; have qu : ‖w‖ ≤ R + 2 := by
      calc ‖w‖ ≤ ‖(2 : ℂ)‖ + ‖(R : ℂ) * Complex.exp ((θ : ℂ) * I)‖ := norm_add_le _ _
        _ = R + 2 := by
            rw [Complex.norm_ofNat, norm_mul, norm_real,
              norm_of_nonneg (by linarith), norm_exp_ofReal_mul_I]; ring
    have qv : R - 2 ≤ ‖w‖ := by
      have : ‖(R : ℂ) * Complex.exp ((θ : ℂ) * I)‖ ≤ ‖w‖ + ‖(2 : ℂ)‖ := by
        have h1 : (R : ℂ) * Complex.exp ((θ : ℂ) * I) = w - 2 := by simp [w, circleMap]
        rw [h1]; exact norm_sub_le w 2
      rw [Complex.norm_ofNat, norm_mul, norm_real, norm_of_nonneg (by linarith),
        norm_exp_ofReal_mul_I, mul_one] at this; linarith
    have qt : log R - 2 ≤ log ((R - 3) / 2) := by
      have h1 : R / 4 ≤ (R - 3) / 2 := by linarith
      have h2 := log_le_log (by linarith) h1; rw [log_div (by linarith) (by norm_num)] at h2
      have q0 : log 4 ≤ 2 := by
        rw [log_le_iff_le_exp (by norm_num)]
        have he : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
        have : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
        linarith
      linarith
    have qc : log ((R + 3) / 2) ≤ R := le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
    rcases qJ with hpos | hneg
    · have h := qq w (by rw [qj]; nlinarith)
      rw [qj] at h; rw [abs_of_nonneg (by linarith : 0 ≤ cos θ)]
      have qk : log R - 2 ≤ log (‖w‖ / 2) := le_trans qt (log_le_log (by linarith) (by linarith))
      have qA : log (‖w‖ / 2) ≤ R := le_trans (log_le_log (by linarith) (by linarith)) qc
      have qL : 0 ≤ log (‖w‖ / 2) := log_nonneg (by linarith)
      have h1 : (R * cos θ / 2) * (log R - 2) - 2 * R ≤ ((2 + R * cos θ) / 2 - 3) * log (‖w‖ / 2)
        := by
        have ha : (R * cos θ / 2) * (log R - 2) ≤ (R * cos θ / 2) * log (‖w‖ / 2) :=
          mul_le_mul_of_nonneg_left qk (by positivity); linarith
      have qR : C₂ * (‖w‖ + 1) ≤ 2 * C₂ * R := by nlinarith
      have qr : (R * cos θ / 2) * (log R - 2) =
          (R * cos θ / 2) * log R - R * cos θ := by ring
      have qw : R * cos θ ≤ R := by nlinarith [Real.cos_le_one θ]
      have qS : 3 * R + 2 * C₂ * R ≤ C₃ * R := by simp only [C₃]; nlinarith
      linarith
    · have ql : (1 - w).re = -1 - R * cos θ := by simp [qj]; ring
      have q1 : 3 ≤ -R * cos θ := by
        have := mul_le_mul_of_nonneg_left hneg (by linarith : 0 ≤ R)
        rw [mul_div_cancel₀ _ (by linarith : R ≠ 0)] at this; linarith
      have h := qq (1 - w) (by rw [ql]; linarith)
      rw [completedXi_entire_and_symm.2.1] at h; have qE : R - 3 ≤ ‖1 - w‖ := by
        have := norm_sub_le w 1; rw [norm_one] at this; have h2 : ‖w‖ ≤ ‖1 - w‖ + ‖(1 : ℂ)‖ := by
          simpa [norm_sub_rev] using norm_add_le (w - 1) 1
        rw [norm_one] at h2; linarith
      have qF : ‖1 - w‖ ≤ R + 3 := by have := norm_sub_le (1 : ℂ) w; rw [norm_one] at this; linarith
      have qs : cos θ ≤ 0 := by
        have q2 : (-3 : ℝ) / R < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith); linarith
      rw [ql] at h; rw [abs_of_nonpos qs]; have qk : log R - 2 ≤ log (‖1 - w‖ / 2) :=
        le_trans qt (log_le_log (by linarith) (by linarith))
      have qA : log (‖1 - w‖ / 2) ≤ R := le_trans (log_le_log (by linarith) (by linarith)) qc
      have h1 : (R * (-cos θ) / 2) * (log R - 2) - 4 * R ≤ ((-1 - R * cos θ) / 2 - 3) * log (‖1 - w‖
        / 2) := by
        have ha : (R * (-cos θ) / 2) * (log R - 2) ≤ (R * (-cos θ) / 2) * log (‖1 - w‖ / 2) :=
          mul_le_mul_of_nonneg_left qk (by nlinarith); linarith
      have qR : C₂ * (‖1 - w‖ + 1) ≤ 2 * C₂ * R := by nlinarith
      have qr : (R * (-cos θ) / 2) * (log R - 2) =
          (R * (-cos θ) / 2) * log R - R * (-cos θ) := by ring
      have qw : R * (-cos θ) ≤ R := by nlinarith [Real.neg_one_le_cos θ]
      have qS : 5 * R + 2 * C₂ * R ≤ C₃ * R := by simp only [C₃]; nlinarith
      have qM : R * (-cos θ) = R * -(cos θ) := rfl; linarith
  set qa : ℝ := 2 * (zetaZeroCount T₁ : ℝ) * log T₁ + |log ‖completedXi 2‖|
  have qG : 0 < 1 / pi - 2 * c := by
    have qT : 0 < pi := pi_pos
    have : 2 * c < 2 * (1 / (2 * pi)) := by linarith
    rw [show 2 * (1 / (2 * pi)) = 1 / pi by field_simp [qT.ne']] at this; linarith
  set qb : ℝ := 4 * C₃ + 8 * C_a + 2 * |qa| + 40
  set R₀ : ℝ := max (max T₁ 100) (Real.exp (2 * qb / (1 / pi - 2 * c) + 2))
  have qh : 100 ≤ R₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have qd : 40 ≤ R₀ := by linarith
  have qf : max T₁ 40 ≤ R₀ := max_le (le_trans (le_max_left _ _) (le_max_left _ _)) qd
  have qy : 2 * qb / (1 / pi - 2 * c) + 2 ≤ log R₀ := by
    rw [le_log_iff_exp_le (by linarith)]; exact le_max_right _ _
  have qm : ∀ R : ℝ, R ∈ Set.Icc R₀ (2 * R₀) → (1 / pi) * R * log R - (C₃ + 4) * R - (2 * pi)⁻¹ * (∫
    θ in Ioo (-pi) pi, if -3 / R < cos θ ∧ cos θ < 0 then max 0 (-log ‖completedXi (circleMap (2 :
    ℂ) R θ)‖) else 0) ≤ circleAverage (fun w => log ‖completedXi w‖) (2 : ℂ) R := fun R hR => co2
    (by dsimp only [C₃]; linarith) qi R (le_trans qd hR.1)
  have qx : ∀ R ∈ Set.Icc R₀ (2 * R₀), (1 / pi - 2 * c) * R * log R - ((C₃ + 4) * R + |qa|) ≤ (2 *
    pi)⁻¹ * ∫ θ in Ioo (-pi) pi, if -3 / R < cos θ ∧ cos θ < 0 then max 0 (-log ‖completedXi
    (circleMap (2 : ℂ) R θ)‖) else 0 := by
    intro R hR; have h1 := qm R hR; have h2 := qe R (le_trans qf hR.1)
    have h3 : qa ≤ |qa| := le_abs_self _; linarith
  have qg := co1 qh (by linarith) qD
  have qn : ofReal (((1 / pi - 2 * c) * R₀ * log R₀ - (2 * (C₃ + 4) * R₀ + |qa|)) * R₀) ≤ ∫⁻ R in
    Ioc R₀ (2 * R₀), ofReal ((2 * pi)⁻¹ * ∫ θ in Ioo (-pi) pi, if -3 / R < cos θ ∧ cos θ < 0 then
    max 0 (-log ‖completedXi (circleMap (2 : ℂ) R θ)‖) else 0) := by
    set L : ℝ := (1 / pi - 2 * c) * R₀ * log R₀ - (2 * (C₃ + 4) * R₀ + |qa|)
    calc ofReal (L * R₀)
        = ∫⁻ _R in Ioc R₀ (2 * R₀), ofReal L := by
          rw [setLIntegral_const, Real.volume_Ioc,
            show 2 * R₀ - R₀ = R₀ by ring, ← ENNReal.ofReal_mul' (by linarith)]
      _ ≤ ∫⁻ R in Ioc R₀ (2 * R₀), ofReal
            ((2 * pi)⁻¹ * ∫ θ in Ioo (-pi) pi,
              if -3 / R < cos θ ∧ cos θ < 0 then
                max 0 (-log ‖completedXi (circleMap (2 : ℂ) R θ)‖)
              else 0) := by
          refine setLIntegral_mono_ae' measurableSet_Ioc
            (Eventually.of_forall fun R hR => ofReal_le_ofReal ?_)
          refine le_trans ?_ (qx R ⟨hR.1.le, hR.2⟩); have h1 : (1 / pi - 2 * c) * R₀ * log R₀ ≤
              (1 / pi - 2 * c) * R * log R := by
            have qB : R₀ < R := hR.1; have ha : R₀ * log R₀ ≤ R * log R :=
              mul_le_mul qB.le (log_le_log (by linarith) qB.le)
                (log_nonneg (by linarith)) (by linarith); nlinarith
          have h2 : (C₃ + 4) * R ≤ 2 * (C₃ + 4) * R₀ := by
            have : 0 ≤ C₃ + 4 := by simp only [C₃]; positivity
            nlinarith [hR.2]
          simp only [L]; linarith
  have qH := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (le_trans qn qg)
  have qC : (1 / pi - 2 * c) * R₀ * log R₀ - (2 * (C₃ + 4) * R₀ + |qa|) ≤ 8 * C_a := by nlinarith
  have qo : 2 * qb ≤ (1 / pi - 2 * c) * log R₀ := by
    have := (div_le_iff₀ qG).mp (by linarith : 2 * qb / (1 / pi - 2 * c) ≤ log R₀); linarith
  have qp : 2 * (C₃ + 4) * R₀ + |qa| + 8 * C_a < 2 * qb * R₀ := by
    have qU : 0 ≤ |qa| := abs_nonneg qa
    have qB : 1 ≤ R₀ := by linarith
    have qI : 0 ≤ C₃ := by dsimp only [C₃]; linarith
    calc 2 * (C₃ + 4) * R₀ + |qa| + 8 * C_a
        ≤ 2 * (C₃ + 4) * R₀ + |qa| * R₀ + 8 * C_a * R₀ :=
          add_le_add (add_le_add le_rfl (le_mul_of_one_le_right qU qB))
            (le_mul_of_one_le_right (by linarith) qB)
      _ < 2 * qb * R₀ := by
          have qV : 2 * (C₃ + 4) + |qa| + 8 * C_a < 2 * qb := by dsimp only [qb]; linarith
          have hm := mul_lt_mul_of_pos_right qV (show 0 < R₀ by linarith); linarith
  have qW : 2 * qb * R₀ ≤ (1 / pi - 2 * c) * R₀ * log R₀ := by
    have hm := mul_le_mul_of_nonneg_right qo (show 0 ≤ R₀ by linarith)
    rwa [show (1 / pi - 2 * c) * log R₀ * R₀ = (1 / pi - 2 * c) * R₀ * log R₀ by ring] at hm
  linarith [qC, qp, qW]

private lemma zed (M : ℝ) (T₀ : ℝ) : ∃ T : ℝ, T₀ ≤ T ∧ M * T ≤ (zetaZeroCount T : ℝ) := by
  set T₁ := max (max T₀ 2) (Real.exp (4 * pi * max M 1))
  rcases zetaZeroCount_jensen_lower_bound (1 / (4 * pi))
    (by
      have qb : 0 < pi := pi_pos
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith) T₁ with ⟨T, hT, qc⟩
  refine ⟨T, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT, ?_⟩
  have qd : 2 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have qa : 4 * pi * max M 1 ≤ log T := by
    rw [le_log_iff_exp_le (by linarith)]; exact le_trans (le_max_right _ _) hT
  have hM : M ≤ (1 / (4 * pi)) * log T := by
    have h1 : max M 1 ≤ (1 / (4 * pi)) * log T := by
      have qb : 0 < 4 * pi := by positivity
      calc max M 1 = (1 / (4 * pi)) * (4 * pi * max M 1) := by field_simp [qb.ne']
        _ ≤ (1 / (4 * pi)) * log T :=
            mul_le_mul_of_nonneg_left qa (by positivity)
    exact le_trans (le_max_left _ _) h1
  calc M * T ≤ ((1 / (4 * pi)) * log T) * T :=
        mul_le_mul_of_nonneg_right hM (by linarith)
    _ = (1 / (4 * pi)) * T * log T := by ring
    _ ≤ (zetaZeroCount T : ℝ) := qc

theorem zetaZeroSup_mem_Icc : (1 : ℝ) / 2 ≤ zetaZeroSup ∧ zetaZeroSup ≤ 1 := by
  let Z : Set ℝ := {σ : ℝ | ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.re = σ}
  rcases zed 1 2 with ⟨T, hT, qg⟩
  rcases zee T with ⟨S, hS, _, heq⟩
  have qd : S.Nonempty := by
    by_contra qh; rw [Finset.not_nonempty_iff_eq_empty.mp qh, sum_empty] at heq
    rw [heq, Nat.cast_zero] at qg; linarith
  rcases qd with ⟨ρ₀, qa⟩
  rcases (completedXi_entire_and_symm.2.2 ρ₀).mp (hS ρ₀ qa).1 with ⟨qc, qi, qj⟩
  have qe : Z.Nonempty := ⟨ρ₀.re, ρ₀, qc, qi, qj, rfl⟩
  have qb : BddAbove Z := ⟨1, fun σ ⟨ρ, _, _, h1, he⟩ => he ▸ h1.le⟩
  refine ⟨?_, csSup_le qe fun σ ⟨ρ, _, _, h1, he⟩ => he ▸ h1.le⟩; by_cases qn : (1 : ℝ) / 2 ≤ ρ₀.re
  · exact le_trans qn (le_csSup qb ⟨ρ₀, qc, qi, qj, rfl⟩)
  · have qf : completedXi (1 - ρ₀) = 0 := by
      rw [completedXi_entire_and_symm.2.1]; exact (hS ρ₀ qa).1
    rcases (completedXi_entire_and_symm.2.2 (1 - ρ₀)).mp qf with ⟨qk, ql, qm⟩
    exact le_trans (by simp; linarith : (1 : ℝ) / 2 ≤ (1 - ρ₀).re)
      (le_csSup qb ⟨1 - ρ₀, qk, ql, qm, rfl⟩)

private lemma crz : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ (S : Finset ℂ), (∀ ρ ∈ S, completedXi ρ = 0 ∧ 0 < ρ.im) →
  (∑ ρ ∈ S, ((analyticOrderAt completedXi ρ).toNat : ℝ) / ((9 : ℝ) / 4 + ρ.im ^ 2)) ≤ B₀ := by
  rcases zeu with ⟨C_u, qv, qw⟩
  have qm : Summable (fun m : ℕ => 16 * C_u * ((m : ℝ) + 3) * ((3 : ℝ) / 4) ^ m) := by
    have qg : Summable (fun m : ℕ => (16 * C_u * 4) * ((7 : ℝ) / 8) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) qg
    have qn : ∀ n : ℕ, ((n : ℝ) + 3) * ((3 : ℝ) / 4) ^ n ≤ 4 * ((7 : ℝ) / 8) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ j ih =>
        rw [Nat.cast_succ, pow_succ, pow_succ]; by_cases hj : j ≤ 6
        · interval_cases j <;> norm_num
        · have qy : (7 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 7 ≤ j)
          have qh : ((j : ℝ) + 1 + 3) * (3 / 4) ≤ ((j : ℝ) + 3) * (7 / 8) := by linarith
          calc ((j : ℝ) + 1 + 3) * (((3 : ℝ) / 4) ^ j * (3 / 4))
              = (((j : ℝ) + 1 + 3) * (3 / 4)) * ((3 : ℝ) / 4) ^ j := by ring
            _ ≤ (((j : ℝ) + 3) * (7 / 8)) * ((3 : ℝ) / 4) ^ j :=
                mul_le_mul_of_nonneg_right qh (by positivity)
            _ = (((j : ℝ) + 3) * ((3 : ℝ) / 4) ^ j) * (7 / 8) := by ring
            _ ≤ (4 * ((7 : ℝ) / 8) ^ j) * (7 / 8) :=
                mul_le_mul_of_nonneg_right ih (by norm_num)
            _ = 4 * (((7 : ℝ) / 8) ^ j * (7 / 8)) := by ring
    calc 16 * C_u * ((m : ℝ) + 3) * ((3 : ℝ) / 4) ^ m
        = 16 * C_u * (((m : ℝ) + 3) * ((3 : ℝ) / 4) ^ m) := by ring
      _ ≤ 16 * C_u * (4 * ((7 : ℝ) / 8) ^ m) := mul_le_mul_of_nonneg_left (qn m) (by positivity)
      _ = 16 * C_u * 4 * ((7 : ℝ) / 8) ^ m := by ring
  refine ⟨(zetaZeroCount 1 : ℝ) + ∑' m : ℕ, 16 * C_u * ((m : ℝ) + 3) * ((3 : ℝ) / 4) ^ m,
    add_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => by positivity), fun S hS => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]; exact add_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => by positivity)
  have qe : S = S.filter (fun ρ => ρ.im ≤ 1) ∪ S.filter (fun ρ => 1 < ρ.im) := by
    ext ρ; simp only [Finset.mem_union, mem_filter]
    exact ⟨fun h => (le_or_gt ρ.im 1).imp (fun a => ⟨h, a⟩) (fun b => ⟨h, b⟩),
      fun h => h.elim And.left And.left⟩
  have qi : Disjoint (S.filter (fun ρ => ρ.im ≤ 1)) (S.filter (fun ρ => 1 < ρ.im)) :=
    Finset.disjoint_filter.mpr fun _ _ a b => not_lt_of_ge a b
  conv_lhs => rw [qe]
  rw [sum_union qi]
  refine add_le_add ?_ ?_
  · rcases zee 1 with ⟨S₁, _, ql, heq₁⟩
    rw [heq₁, Nat.cast_sum]
    calc ∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 1),
            ((analyticOrderAt completedXi ρ).toNat : ℝ) / ((9 : ℝ) / 4 + ρ.im ^ 2)
        ≤ ∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 1), ((analyticOrderAt completedXi ρ).toNat : ℝ) :=
          sum_le_sum fun ρ _ => div_le_self (Nat.cast_nonneg _)
            (by nlinarith [sq_nonneg ρ.im])
      _ ≤ ∑ ρ ∈ S₁, ((analyticOrderAt completedXi ρ).toNat : ℝ) :=
          sum_le_sum_of_subset_of_nonneg
            (fun ρ hρ => by
              rw [mem_filter] at hρ
              exact ql ρ (hS ρ hρ.1).1 (hS ρ hρ.1).2 hρ.2)
            (fun _ _ _ => Nat.cast_nonneg _)
  · set qb : ℕ := (S.image fun ρ => ⌊log ρ.im / log 2⌋₊).max' (hne.image _) + 1
    let qa : ℕ → Finset ℂ := fun m => (S.filter (fun ρ => 1 < ρ.im)).filter (fun ρ => (2 : ℝ) ^ m ≤
      ρ.im ∧ ρ.im < (2 : ℝ) ^ (m + 1))
    have qj : ∀ ρ ∈ S.filter (fun ρ => 1 < ρ.im), ∃ m ∈ Finset.range qb, ρ ∈ qa m := by
      intro ρ hρ; rw [mem_filter] at hρ
      have qo : 0 < log 2 := log_pos one_lt_two; set m := ⌊log ρ.im / log 2⌋₊
      have qr : 0 ≤ log ρ.im / log 2 := div_nonneg (log_nonneg hρ.2.le) qo.le
      have qk : m ≤ (S.image fun z => ⌊log z.im / log 2⌋₊).max' (hne.image _) :=
        Finset.le_max' _ m (mem_image.mpr ⟨ρ, hρ.1, rfl⟩)
      refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le qk),
        mem_filter.mpr ⟨mem_filter.mpr hρ, ?_, ?_⟩⟩
      · rw [← rpow_natCast, rpow_def_of_pos two_pos, mul_comm]
        have := (le_div_iff₀ qo).mp (floor_le qr)
        calc Real.exp ((m : ℝ) * log 2) ≤ Real.exp (log ρ.im) := exp_le_exp.mpr this
          _ = ρ.im := Real.exp_log (by linarith [hρ.2])
      · rw [← rpow_natCast, rpow_def_of_pos two_pos, mul_comm, Nat.cast_succ]
        have := (div_lt_iff₀ qo).mp (lt_floor_add_one (log ρ.im / log 2))
        simpa [Real.exp_log (by linarith [hρ.2] : 0 < ρ.im)] using Real.exp_lt_exp.mpr this
    have qf : S.filter (fun ρ => 1 < ρ.im) ⊆ (Finset.range qb).biUnion qa :=
      fun ρ hρ => Finset.mem_biUnion.mpr (qj ρ hρ)
    calc ∑ ρ ∈ S.filter (fun ρ => 1 < ρ.im),
            ((analyticOrderAt completedXi ρ).toNat : ℝ) / ((9 : ℝ) / 4 + ρ.im ^ 2)
        ≤ ∑ m ∈ Finset.range qb, ∑ ρ ∈ qa m,
            ((analyticOrderAt completedXi ρ).toNat : ℝ) / ((9 : ℝ) / 4 + ρ.im ^ 2) := by
          refine le_trans (sum_le_sum_of_subset_of_nonneg qf
            (fun _ _ _ => by positivity)) ?_
          refine le_of_eq (Finset.sum_biUnion fun i _ j _ hij => ?_)
          rw [Function.onFun, Finset.disjoint_left]; intro ρ hi hj
          simp only [qa, mem_filter] at hi hj
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hlt
            linarith [hi.2.2, hj.2.1]
          · have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ one_le_two hgt
            linarith [hj.2.2, hi.2.1]
      _ ≤ ∑ m ∈ Finset.range qb, 16 * C_u * ((m : ℝ) + 3) * ((3 : ℝ) / 4) ^ m := by
          refine sum_le_sum fun m _ => ?_
          rcases zee ((2 : ℝ) ^ (m + 1)) with ⟨Sm, _, qx, heqm⟩
          have qc : (∑ ρ ∈ qa m, ((analyticOrderAt completedXi ρ).toNat : ℝ)) ≤
              (zetaZeroCount ((2 : ℝ) ^ (m + 1)) : ℝ) := by
            rw [heqm, Nat.cast_sum]; refine sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_)
              (fun _ _ _ => Nat.cast_nonneg _); simp only [qa, mem_filter] at hρ
            exact qx ρ (hS ρ hρ.1.1).1 (hS ρ hρ.1.1).2 hρ.2.2.le
          have qp : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ one_le_two
          have qd : log ((2 : ℝ) ^ (m + 1) + 2) ≤ (m : ℝ) + 3 := by
            have qs : (2 : ℝ) ^ (m + 1) + 2 ≤ (2 : ℝ) ^ (m + 3) := by
              rw [pow_add, pow_add]; norm_num
              linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := m)]
            calc log ((2 : ℝ) ^ (m + 1) + 2)
                ≤ log ((2 : ℝ) ^ (m + 3)) := log_le_log (by positivity) qs
              _ = ((m : ℝ) + 3) * log 2 := by rw [log_pow]; push_cast; ring
              _ ≤ ((m : ℝ) + 3) * 1 :=
                  mul_le_mul_of_nonneg_left (le_trans Real.log_two_lt_d9.le (by norm_num))
                    (by positivity)
              _ = (m : ℝ) + 3 := mul_one _
          have qt : ((1 : ℝ) / 2) ^ m ≤ ((3 : ℝ) / 4) ^ m :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) m
          calc ∑ ρ ∈ qa m,
                  ((analyticOrderAt completedXi ρ).toNat : ℝ) / ((9 : ℝ) / 4 + ρ.im ^ 2)
              ≤ ∑ ρ ∈ qa m,
                  ((analyticOrderAt completedXi ρ).toNat : ℝ) * (((4 : ℝ) ^ m)⁻¹) := by
                refine sum_le_sum fun ρ hρ => ?_
                simp only [qa, mem_filter] at hρ
                rw [div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_)
                  (Nat.cast_nonneg _); have qz : ((2 : ℝ) ^ m) ^ 2 ≤ ρ.im ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hρ.2.1 2
                have h4 : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num
                linarith
            _ = (∑ ρ ∈ qa m, ((analyticOrderAt completedXi ρ).toNat : ℝ)) * ((4 : ℝ) ^ m)⁻¹ :=
                (sum_mul _ _ _).symm
            _ ≤ (C_u * (2 : ℝ) ^ (m + 1) * ((m : ℝ) + 3)) * ((4 : ℝ) ^ m)⁻¹ := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                calc (∑ ρ ∈ qa m, ((analyticOrderAt completedXi ρ).toNat : ℝ))
                    ≤ (zetaZeroCount ((2 : ℝ) ^ (m + 1)) : ℝ) := qc
                  _ ≤ C_u * (2 : ℝ) ^ (m + 1) * log ((2 : ℝ) ^ (m + 1) + 2) :=
                      qw _ qp
                  _ ≤ C_u * (2 : ℝ) ^ (m + 1) * ((m : ℝ) + 3) :=
                      mul_le_mul_of_nonneg_left qd (by positivity)
            _ = 2 * C_u * ((m : ℝ) + 3) * ((1 : ℝ) / 2) ^ m := by
                have qu : (2 : ℝ) ^ (m + 1) * ((4 : ℝ) ^ m)⁻¹ = 2 * ((1 : ℝ) / 2) ^ m := by
                  rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_inv,
                    one_div, inv_pow]
                  have qq : (2 : ℝ) ^ m ≠ 0 := by positivity
                  field_simp [qq]
                calc C_u * (2 : ℝ) ^ (m + 1) * ((m : ℝ) + 3) * ((4 : ℝ) ^ m)⁻¹
                    = C_u * ((m : ℝ) + 3) * ((2 : ℝ) ^ (m + 1) * ((4 : ℝ) ^ m)⁻¹) := by ring
                  _ = 2 * C_u * ((m : ℝ) + 3) * ((1 : ℝ) / 2) ^ m := by rw [qu]; ring
            _ ≤ 16 * C_u * ((m : ℝ) + 3) * ((3 : ℝ) / 4) ^ m := by
                have h1 : 2 * C_u * ((m : ℝ) + 3) ≤ 16 * C_u * ((m : ℝ) + 3) := by
                  have : 0 ≤ C_u * ((m : ℝ) + 3) := by positivity
                  linarith
                exact mul_le_mul h1 qt (by positivity) (by positivity)
      _ ≤ ∑' m : ℕ, 16 * C_u * ((m : ℝ) + 3) * ((3 : ℝ) / 4) ^ m :=
          qm.sum_le_tsum (Finset.range qb) (fun _ _ => by positivity)

private lemma meh {g : ℝ → ℝ} {C α : ℝ} (qi : Measurable g) (hC : 0 ≤ C) (qk : ∀ t : ℝ, 1 < t → |g
  t| ≤ C * t ^ α) {s : ℂ} (hs : α < s.re) : IntegrableOn (fun t : ℝ => (g t : ℂ) * (t : ℂ) ^ (-s -
  1)) (Ioi 1) ∧ IntegrableOn (fun t : ℝ => (g t : ℂ) * (log t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1) ∧
  HasDerivAt (fun w : ℂ => ∫ t in Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-w - 1)) (-(∫ t in Ioi (1 :
  ℝ), (g t : ℂ) * (log t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
  set ε : ℝ := (s.re - α) / 2
  have hε : 0 < ε := by simp [ε]; linarith
  have qa : IntegrableOn (fun t : ℝ => C * log t * t ^ (-ε - 1)) (Ioi 1) := by
    have qf : IntegrableOn (fun t : ℝ => C * (2 / ε) * t ^ (-(ε / 2) - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    refine qf.mono' ?_ ?_
    · have hc : ContinuousOn (fun t : ℝ => C * log t * t ^ (-ε - 1)) (Ioi 1) := fun t (ht : 1 <
        t) => ((continuousAt_const.mul (Real.continuousAt_log (lt_trans one_pos ht).ne')).mul
        (continuousAt_id.rpow_const (inl (lt_trans one_pos ht).ne'))).continuousWithinAt
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have qj : (1 : ℝ) < t := ht; have qc : 0 < t := lt_trans one_pos qj
      rw [norm_of_nonneg (mul_nonneg (mul_nonneg hC (log_nonneg qj.le)) (by positivity))]
      have qg : log t ≤ (2 / ε) * t ^ (ε / 2) := by
        have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos qc (ε / 2)); rw [log_rpow qc] at h1
        calc log t ≤ t ^ (ε / 2) / (ε / 2) := (le_div_iff₀ (half_pos hε)).mpr (by linarith)
          _ = (2 / ε) * t ^ (ε / 2) := by rw [div_eq_mul_inv, inv_div, mul_comm, div_eq_mul_inv]
      calc C * log t * t ^ (-ε - 1)
          ≤ C * (((2 / ε) * t ^ (ε / 2)) * t ^ (-ε - 1)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right qg (by positivity)) hC
        _ = C * (2 / ε) * t ^ (-(ε / 2) - 1) := by
            rw [show C * ((2 / ε) * t ^ (ε / 2) * t ^ (-ε - 1)) = C * (2 / ε) * (t ^ (ε / 2) * t ^
              (-ε - 1)) by ring, ← rpow_add qc]; congr 2; ring
  have qd : IntegrableOn (fun t : ℝ => (g t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : α - s.re - 1 < -1) one_pos).const_mul
      C).mono' ((continuous_ofReal.measurable.comp qi).mul (meo _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have qc : 0 < t := lt_trans one_pos ht
    rw [norm_mul, norm_real, norm_eq_abs, norm_cpow_eq_rpow_re_of_pos qc]
    have qh : (-s - 1).re = -s.re - 1 := by simp
    rw [qh]
    calc |g t| * t ^ (-s.re - 1) ≤ (C * t ^ α) * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (qk t ht) (by positivity)
      _ = C * t ^ (α - s.re - 1) := by rw [mul_assoc, ← rpow_add qc]; congr 2; ring
  have qb : ∀ t : ℝ, 1 < t → ∀ w ∈ ball s ε, ‖-((g t : ℂ) * (log t : ℂ) * (t : ℂ) ^ (-w - 1))‖ ≤ C *
    log t * t ^ (-ε - 1) := by
    intro t ht w hw; have qc : 0 < t := lt_trans one_pos ht; have ql : α + ε < w.re := by
      have : |w.re - s.re| < ε := lt_of_le_of_lt (abs_re_le_norm (w - s))
        (by simpa [mem_ball, dist_eq_norm] using hw)
      rw [abs_lt] at this; simp only [ε] at this ⊢; linarith
    rw [norm_neg, norm_mul, norm_mul, norm_real, norm_eq_abs, norm_real,
      norm_of_nonneg (log_nonneg ht.le), norm_cpow_eq_rpow_re_of_pos qc]
    have qh : (-w - 1).re = -w.re - 1 := by simp
    rw [qh]
    calc |g t| * log t * t ^ (-w.re - 1)
        ≤ (C * t ^ α) * log t * t ^ (-w.re - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (qk t ht) (log_nonneg ht.le)) (by positivity)
      _ = C * log t * t ^ (α - w.re - 1) := by
          rw [show C * t ^ α * log t * t ^ (-w.re - 1) =
            C * log t * (t ^ α * t ^ (-w.re - 1)) by ring, ← rpow_add qc]; congr 2; ring
      _ ≤ C * log t * t ^ (-ε - 1) :=
          mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_exponent_le ht.le (by linarith))
            (mul_nonneg hC (log_nonneg ht.le))
  have qe := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (w : ℂ) (t : ℝ) => (g t : ℂ)
    * (t : ℂ) ^ (-w - 1)) (F' := fun (w : ℂ) (t : ℝ) => -((g t : ℂ) * (log t : ℂ) * (t : ℂ) ^ (-w -
    1))) (ball_mem_nhds s hε) (Eventually.of_forall fun w => ((continuous_ofReal.measurable.comp
    qi).mul (meo _)).aestronglyMeasurable) qd (((continuous_ofReal.measurable.comp qi).mul
    (continuous_ofReal.measurable.comp Real.measurable_log)).mul (meo _)).neg.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
        exact qb t ht w hw)
    qa
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
        have qc : 0 < t := lt_trans one_pos ht
        have hd := (((hasDerivAt_id w).neg.sub_const 1).const_cpow
          (inl (ofReal_ne_zero.mpr qc.ne'))).const_mul (g t : ℂ)
        exact hd.congr_deriv (by simp only [Pi.neg_apply, id_eq, ofReal_log qc.le]; ring))
  refine ⟨qd, qe.1.neg.congr (Eventually.of_forall fun t => by simp), ?_⟩
  rw [← MeasureTheory.integral_neg]; exact qe.2

private noncomputable def pr (w : ℂ) : ℂ :=
  ∑' p : ℕ, if p.Prime then (log (p : ℝ) : ℂ) * (p : ℂ) ^ (-w) else 0

private lemma su1 {σ : ℝ} (hσ : 1 < σ) : Summable (fun p : ℕ => if p.Prime then log (p : ℝ) * (p :
  ℝ) ^ (-σ) else 0) := by
  set ε : ℝ := (σ - 1) / 2
  have hε : 0 < ε := by simp [ε]; linarith
  have qb : Summable (fun p : ℕ => (1 / ε) * (1 / (p : ℝ) ^ (1 + ε))) :=
    (Real.summable_one_div_nat_rpow.mpr (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun p => by
    split_ifs with hp
    · exact mul_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)
    · exact le_rfl) (fun p => ?_) qb
  split_ifs with hp
  · have qa : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have qc : log (p : ℝ) ≤ (1 / ε) * (p : ℝ) ^ ε := by
      have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos qa ε); rw [log_rpow qa] at h1
      calc log (p : ℝ) ≤ (p : ℝ) ^ ε / ε := (le_div_iff₀ hε).mpr (by linarith)
        _ = (1 / ε) * (p : ℝ) ^ ε := by ring
    calc log (p : ℝ) * (p : ℝ) ^ (-σ)
        ≤ ((1 / ε) * (p : ℝ) ^ ε) * (p : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right qc (by positivity)
      _ = (1 / ε) * (1 / (p : ℝ) ^ (1 + ε)) := by
          rw [one_div, one_div, ← rpow_neg qa.le, mul_assoc, ← rpow_add qa]
          congr 1; congr 1; simp only [ε]; ring
  · positivity

private lemma hap {z₀ : ℂ} (qd : 1 < z₀.re) : HasDerivAt (fun z : ℂ => ∑' p : ℕ, if p.Prime then (p
  : ℂ) ^ (-z) else 0) (-pr z₀) z₀ := by
  let σ₀ : ℝ := (1 + z₀.re) / 2
  have qb : 1 < σ₀ := by simp [σ₀]; linarith
  have qa : z₀ ∈ {z : ℂ | σ₀ < z.re} := by simp [σ₀]; linarith
  let g : ℕ → ℂ → ℂ := fun p z => if p.Prime then (p : ℂ) ^ (-z) else 0
  let g' : ℕ → ℂ → ℂ := fun p z => if p.Prime then -(log (p : ℝ) : ℂ) * (p : ℂ) ^ (-z) else 0
  let u : ℕ → ℝ := fun p => if p.Prime then log (p : ℝ) * (p : ℝ) ^ (-σ₀) else 0
  have qg : ∀ p : ℕ, ∀ z ∈ {z : ℂ | σ₀ < z.re}, HasDerivAt (g p) (g' p z) z := by
    intro p z _; by_cases hp : p.Prime
    · have qc : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      simp only [g, g', hp, ↓reduceIte]
      exact ((hasDerivAt_id z).neg.const_cpow (inl (Nat.cast_ne_zero.mpr hp.ne_zero))).congr_deriv
        (by simp only [Pi.neg_apply, id_eq, ← ofReal_natCast p,
          ofReal_log qc.le]; ring)
    · simp only [g, g', hp, ↓reduceIte]; exact hasDerivAt_const z 0
  have qh : ∀ p : ℕ, ∀ z ∈ {z : ℂ | σ₀ < z.re}, ‖g' p z‖ ≤ u p := by
    intro p z hz; by_cases hp : p.Prime
    · have qe : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
      have qc : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      simp only [g', u, hp, ↓reduceIte, norm_neg, norm_mul, norm_real, norm_of_nonneg (log_nonneg
        qe), ← ofReal_natCast p, norm_cpow_eq_rpow_re_of_pos qc, Complex.neg_re]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le qe
        (by linarith [show σ₀ < z.re from hz])) (log_nonneg qe)
    · simp [g', u, hp]
  have qi : Summable (fun p : ℕ => g p z₀) := by
    refine Summable.of_norm_bounded (Real.summable_one_div_nat_rpow.mpr qd) fun p => ?_
    by_cases hp : p.Prime
    · have qc : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      simp only [g, hp, ↓reduceIte, ← ofReal_natCast p, norm_cpow_eq_rpow_re_of_pos qc,
        Complex.neg_re, rpow_neg qc.le, one_div, le_refl]
    · simp only [g, hp, ↓reduceIte, norm_zero]; positivity
  have qf : HasDerivAt (fun z => ∑' p : ℕ, g p z) (∑' p : ℕ, g' p z₀) z₀ :=
    hasDerivAt_tsum_of_isPreconnected (su1 qb) (isOpen_lt continuous_const continuous_re)
    (convex_halfSpace_gt reCLM.isLinear σ₀).isPreconnected qg qh qa qi qa; refine qf.congr_deriv ?_
  unfold pr
  rw [← tsum_neg]; congr 1; ext p; simp only [g']; split_ifs <;> ring

private lemma prm {s : ℂ} (hs : 1 < s.re) : deriv (fun w : ℂ => w * ∫ t in Ioi (1 : ℝ), ((primeCount
  ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1)) s = -pr s := by
  have hm : Measurable (fun t : ℝ => (primeCount ⌊t⌋₊ : ℝ)) :=
    measurable_from_nat.comp ((measurable_from_nat (f := primeCount)).comp Nat.measurable_floor)
  have qf : ∀ w : ℂ, 1 < w.re → w * (∫ t in Ioi (1 : ℝ), ((primeCount ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-w
    - 1)) = ∑' p : ℕ, if p.Prime then (p : ℂ) ^ (-w) else 0 := by
    intro w hw
    have qk : w ≠ 0 := fun h => by rw [h] at hw; simp at hw; linarith
    let fp : ℕ → ℝ → ℂ := fun p t => if p.Prime ∧ (p : ℝ) ≤ t then (t : ℂ) ^ (-w - 1) else 0
    have qb : Summable (fun p : ℕ => ∫ t in Ioi (1 : ℝ), ‖fp p t‖) := by
      have qn : Summable (fun p : ℕ => (1 / w.re) * (1 / (p : ℝ) ^ w.re)) :=
        (Real.summable_one_div_nat_rpow.mpr hw).mul_left _
      refine Summable.of_nonneg_of_le (fun _ => setIntegral_nonneg measurableSet_Ioi fun _ _ =>
        norm_nonneg _) (fun p => ?_) qn; by_cases hp : p.Prime
      · have qo : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have qm : (0 : ℝ) < (p : ℝ) := by linarith
        have heq : (∫ t in Ioi (1 : ℝ), ‖fp p t‖) = ∫ t in Ioi (p : ℝ), t ^ (-w.re - 1) := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
          refine integral_congr_ae ?_; have qa : ∀ᵐ t : ℝ, t ≠ (p : ℝ) := by
            rw [ae_iff]; simp
          filter_upwards [qa] with t ht
          simp only [indicator, Set.mem_Ioi, fp, hp, true_and]; by_cases qd : (p : ℝ) < t
          · have qq : 1 < t := lt_trans qo qd
            simp only [qq, qd.le, qd, ↓reduceIte]
            rw [norm_cpow_eq_rpow_re_of_pos (lt_trans one_pos qq)]; simp
          · have qg : ¬ (p : ℝ) ≤ t := fun hle => qd (lt_of_le_of_ne hle ht.symm)
            simp [qd, qg]
        rw [heq, integral_Ioi_rpow_of_lt (by linarith) qm]
        have : -w.re - 1 + 1 = -w.re := by ring
        rw [this, rpow_neg qm.le]; exact le_of_eq (by field_simp [(by linarith : w.re ≠ 0)])
      · have h0 : ∀ t, ‖fp p t‖ = 0 := fun t => by simp [fp, hp]
        simp only [h0, integral_zero]; positivity
    have qe : ∀ p : ℕ, IntegrableOn (fp p) (Ioi 1) := by
      intro p
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -w.re - 1 < -1) one_pos)).mono' ?_ ?_
      · exact (Measurable.ite ((MeasurableSet.const _).inter measurableSet_Ici)
          (meo _) measurable_const).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simp only [fp]; split_ifs
        · rw [norm_cpow_eq_rpow_re_of_pos (lt_trans one_pos ht)]; simp
        · rw [norm_zero]; exact rpow_nonneg (lt_trans one_pos ht).le _
    have qh : ∀ t : ℝ, 1 < t → HasSum (fun p : ℕ => fp p t) (((primeCount ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^
      (-w - 1)) := by
      intro t ht; let S : Finset ℕ := (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime
      have h : HasSum (fun p : ℕ => fp p t) (∑ p ∈ S, fp p t) :=
        hasSum_sum_of_ne_finset_zero fun p hp => by
        simp only [S, mem_filter, mem_Icc] at hp; simp only [fp]
        split_ifs with hc
        · exfalso; exact hp ⟨⟨hc.1.pos, le_floor hc.2⟩, hc.1⟩
        · rfl
      have qi : ∑ p ∈ S, fp p t = ∑ _p ∈ S, (t : ℂ) ^ (-w - 1) :=
        sum_congr rfl fun p hp => by
          simp only [S, mem_filter, mem_Icc] at hp
          exact if_pos ⟨hp.2, le_trans (by exact_mod_cast hp.1.2)
            (floor_le (lt_trans one_pos ht).le)⟩
      convert h using 1
      rw [qi, sum_const, nsmul_eq_mul]; rfl
    have ql := (hasSum_integral_of_summable_integral_norm qe qb).tsum_eq.symm
    have qj : (∫ t in Ioi (1 : ℝ), ∑' p : ℕ, fp p t) = ∫ t in Ioi (1 : ℝ), ((primeCount ⌊t⌋₊ : ℝ) :
      ℂ) * (t : ℂ) ^ (-w - 1) := setIntegral_congr_fun measurableSet_Ioi fun t ht => (qh t
      ht).tsum_eq
    rw [← qj, ql, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    by_cases hp : p.Prime
    · have qo : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have qm : (0 : ℝ) < (p : ℝ) := by linarith
      have heq : (∫ t in Ioi (1 : ℝ), fp p t) = ∫ t in Ioi (p : ℝ), (t : ℂ) ^ (-w - 1) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae ?_
        have qa : ∀ᵐ t : ℝ, t ≠ (p : ℝ) := by rw [ae_iff]; simp
        filter_upwards [qa] with t ht
        simp only [indicator, Set.mem_Ioi, fp, hp, true_and]; by_cases qd : (p : ℝ) < t
        · simp [lt_trans qo qd, qd.le, qd]
        · have qg : ¬ (p : ℝ) ≤ t := fun hle => qd (lt_of_le_of_ne hle ht.symm)
          simp [qd, qg]
      rw [if_pos hp, heq, integral_Ioi_cpow_of_lt (by simp; linarith) qm]
      have : -w - 1 + 1 = -w := by ring
      rw [this, neg_div, div_neg, neg_neg, mul_div_cancel₀ _ qk]; simp
    · simp [fp, hp]
  set σ₀ : ℝ := (1 + s.re) / 2
  have qp : 1 < σ₀ ∧ σ₀ < s.re := ⟨by simp [σ₀]; linarith, by simp [σ₀]; linarith⟩
  have qc : HasDerivAt (fun w : ℂ => ∑' p : ℕ, if p.Prime then (p : ℂ) ^ (-w) else 0) (-pr s) s :=
    hap hs
  have qr : (fun w : ℂ => w * ∫ t in Ioi (1 : ℝ), ((primeCount ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1))
    =ᶠ[nhds s] (fun w : ℂ => ∑' p : ℕ, if p.Prime then (p : ℂ) ^ (-w) else 0) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with w hw
    exact qf w hw
  exact (qc.congr_of_eventuallyEq qr).deriv

private lemma sus {s : ℂ} (hs : 1 < s.re) : deriv (fun w : ℂ => w * ∫ t in Ioi (1 : ℝ), ((sumPrimes
  (Nat.sqrt ⌊t⌋₊) : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1)) s = -2 * pr (2 * s - 1) := by
  have qf : ∀ w : ℂ, 1 < w.re → w * (∫ t in Ioi (1 : ℝ), ((sumPrimes (Nat.sqrt ⌊t⌋₊) : ℝ) : ℂ) * (t
    : ℂ) ^ (-w - 1)) = ∑' p : ℕ, if p.Prime then (p : ℂ) ^ (-(2 * w - 1)) else 0 := by
    intro w hw
    have ql : w ≠ 0 := fun h => by rw [h] at hw; simp at hw; linarith
    have qv : 1 < 2 * w.re - 1 := by linarith
    let fp : ℕ → ℝ → ℂ := fun p t =>
      if p.Prime ∧ ((p ^ 2 : ℕ) : ℝ) ≤ t then (p : ℂ) * (t : ℂ) ^ (-w - 1) else 0
    have qb : Summable (fun p : ℕ => ∫ t in Ioi (1 : ℝ), ‖fp p t‖) := by
      have qr : Summable (fun p : ℕ => (1 / w.re) * (1 / (p : ℝ) ^ (2 * w.re - 1))) :=
        (Real.summable_one_div_nat_rpow.mpr qv).mul_left _
      refine Summable.of_nonneg_of_le (fun _ => setIntegral_nonneg measurableSet_Ioi fun _ _ =>
        norm_nonneg _) (fun p => ?_) qr; by_cases hp : p.Prime
      · have qm : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have qc : (1 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast one_lt_pow₀ hp.one_lt (by norm_num)
        have heq : (∫ t in Ioi (1 : ℝ), ‖fp p t‖) = (p : ℝ) * ∫ t in Ioi ((p ^ 2 : ℕ) : ℝ), t ^
          (-w.re - 1) := by
          rw [← MeasureTheory.integral_const_mul, ← integral_indicator measurableSet_Ioi, ←
            integral_indicator measurableSet_Ioi]; refine integral_congr_ae ?_
          have qa : ∀ᵐ t : ℝ, t ≠ ((p ^ 2 : ℕ) : ℝ) := by rw [ae_iff]; simp
          filter_upwards [qa] with t ht
          simp only [indicator, Set.mem_Ioi, fp, hp, true_and]; by_cases qe : ((p ^ 2 : ℕ) : ℝ) < t
          · have qu : 1 < t := lt_trans qc qe
            simp only [qu, qe.le, qe, ↓reduceIte, norm_mul, Complex.norm_natCast,
              norm_cpow_eq_rpow_re_of_pos (lt_trans one_pos qu)]; simp
          · have qn : ¬ ((p ^ 2 : ℕ) : ℝ) ≤ t := fun hle => qe (lt_of_le_of_ne hle ht.symm)
            split_ifs <;> simp_all
        rw [heq, integral_Ioi_rpow_of_lt (by linarith) (by linarith),
          show -w.re - 1 + 1 = -w.re by ring, Nat.cast_pow, ← rpow_natCast (p : ℝ) 2,
          ← rpow_mul qm.le]
        have qg : (p : ℝ) * (p : ℝ) ^ ((2 : ℕ) * -w.re) = 1 / (p : ℝ) ^ (2 * w.re - 1) := by
          conv_lhs => arg 1; rw [← rpow_one (p : ℝ)]
          rw [← rpow_add qm, one_div, ← rpow_neg qm.le]; congr 1; push_cast; ring
        have qh : (p : ℝ) * (-(p : ℝ) ^ ((2 : ℕ) * -w.re) / -w.re) = (1 / w.re) * ((p : ℝ) * (p : ℝ)
          ^ ((2 : ℕ) * -w.re)) := by
          field_simp [(by linarith : w.re ≠ 0)]
        rw [qh, qg]
      · simp only [fp, hp, false_and, ↓reduceIte, norm_zero, integral_zero]
        positivity
    have qd : ∀ p : ℕ, IntegrableOn (fp p) (Ioi 1) := fun p => ((integrableOn_Ioi_rpow_of_lt
      (by linarith : -w.re - 1 < -1) one_pos).const_mul (p : ℝ)).mono' (Measurable.ite
      ((MeasurableSet.const _).inter measurableSet_Ici) ((meo _).const_mul _)
      measurable_const).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            simp only [fp]; split_ifs
            · rw [norm_mul, Complex.norm_natCast,
                norm_cpow_eq_rpow_re_of_pos (lt_trans one_pos ht)]; simp
            · rw [norm_zero]; exact mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (lt_trans
              one_pos ht).le _))
    have qi : ∀ t : ℝ, 1 < t → HasSum (fun p : ℕ => fp p t) (((sumPrimes (Nat.sqrt ⌊t⌋₊) : ℝ) : ℂ) *
      (t : ℂ) ^ (-w - 1)) := by
      intro t ht; let S : Finset ℕ := (Finset.Icc 1 (Nat.sqrt ⌊t⌋₊)).filter Nat.Prime
      have qo : ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ ((p ^ 2 : ℕ) : ℝ) ≤ t := fun p => by
        simp only [S, mem_filter, mem_Icc]; constructor
        · rintro ⟨⟨_, hps⟩, hp⟩
          refine ⟨hp, le_trans ?_ (floor_le (lt_trans one_pos ht).le)⟩
          exact_mod_cast (show p ^ 2 ≤ ⌊t⌋₊ by simpa [sq] using le_sqrt.mp hps)
        · rintro ⟨hp, hle⟩
          refine ⟨⟨hp.pos, le_sqrt.mpr ?_⟩, hp⟩; simpa [sq] using le_floor hle
      have qw : HasSum (fun p : ℕ => fp p t) (∑ p ∈ S, fp p t) :=
        hasSum_sum_of_ne_finset_zero fun p hp => by
        have qx : ¬ (p.Prime ∧ ((p ^ 2 : ℕ) : ℝ) ≤ t) := fun hc => hp ((qo p).mpr hc)
        dsimp only [fp]; exact if_neg qx
      convert qw using 1
      unfold sumPrimes; rw [Nat.cast_sum, Complex.ofReal_sum, sum_mul]
      exact (sum_congr rfl fun p hp => (if_pos ((qo p).mp hp)).symm)
    have qp := (hasSum_integral_of_summable_integral_norm qd qb).tsum_eq.symm
    have qj : (∫ t in Ioi (1 : ℝ), ∑' p : ℕ, fp p t) = ∫ t in Ioi (1 : ℝ), ((sumPrimes (Nat.sqrt
      ⌊t⌋₊) : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1) := setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      (qi t ht).tsum_eq
    rw [← qj, qp, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    by_cases hp : p.Prime
    · have qm : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have qc : (1 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast one_lt_pow₀ hp.one_lt (by norm_num)
      have heq : (∫ t in Ioi (1 : ℝ), fp p t) = (p : ℂ) * ∫ t in Ioi ((p ^ 2 : ℕ) : ℝ), (t : ℂ) ^
        (-w - 1) := by
        rw [← MeasureTheory.integral_const_mul, ← integral_indicator measurableSet_Ioi, ←
          integral_indicator measurableSet_Ioi]; refine integral_congr_ae ?_
        have qa : ∀ᵐ t : ℝ, t ≠ ((p ^ 2 : ℕ) : ℝ) := by rw [ae_iff]; simp
        filter_upwards [qa] with t ht
        simp only [indicator, Set.mem_Ioi, fp, hp, true_and]; by_cases qe : ((p ^ 2 : ℕ) : ℝ) < t
        · split_ifs with h1 h2
          · rfl
          · exact False.elim (h2 qe.le)
          · exact False.elim (h1 (lt_trans qc qe))
        · have qn : ¬ ((p ^ 2 : ℕ) : ℝ) ≤ t := fun hle => qe (lt_of_le_of_ne hle ht.symm)
          by_cases h1 : (1 : ℝ) < t <;> simp only [h1, qn, qe, ↓reduceIte]
      rw [if_pos hp, heq, integral_Ioi_cpow_of_lt (by simp; linarith) (by linarith),
        show -w - 1 + 1 = -w by ring, neg_div, div_neg, neg_neg]
      rw [show w * ((p : ℂ) * ((((p ^ 2 : ℕ) : ℝ) : ℂ) ^ (-w) / w)) =
        (p : ℂ) * (((p ^ 2 : ℕ) : ℝ) : ℂ) ^ (-w) by field_simp [ql]]
      have qg : (p : ℂ) * (((p ^ 2 : ℕ) : ℝ) : ℂ) ^ (-w) = (p : ℂ) ^ (-(2 * w - 1)) := by
        have h1 : (((p ^ 2 : ℕ) : ℝ) : ℂ) ^ (-w) = (p : ℂ) ^ (-2 * w) := by
          rw [cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hp.pos 2).ne'), cpow_def_of_ne_zero
            (Nat.cast_ne_zero.mpr hp.ne_zero), ← ofReal_log (by positivity), Nat.cast_pow, log_pow,
            ← ofReal_natCast p, ← ofReal_log qm.le]; congr 1; push_cast; ring
        rw [h1]
        conv_lhs => arg 1; rw [← cpow_one (p : ℂ)]
        rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]; congr 1; ring
      exact qg
    · simp [fp, hp]
  have qz : 1 < (2 * s - 1).re := by simp; linarith
  set σ₀ : ℝ := (1 + (2 * s - 1).re) / 2
  have qs : 1 < σ₀ ∧ σ₀ < (2 * s - 1).re := ⟨by simp [σ₀]; linarith, by simp [σ₀]; linarith⟩
  have qk : HasDerivAt (fun z : ℂ => ∑' p : ℕ, if p.Prime then (p : ℂ) ^ (-z) else 0) (-pr (2 * s -
    1)) (2 * s - 1) := hap (show 1 < (2 * s - 1).re by simp; linarith)
  have qq : HasDerivAt (fun w : ℂ => ∑' p : ℕ, if p.Prime then (p : ℂ) ^ (-(2 * w - 1)) else 0) (-2
    * pr (2 * s - 1)) s := by
    have qt : HasDerivAt (fun w : ℂ => 2 * w - 1) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℂ)).sub_const 1
    have hc := HasDerivAt.comp s qk qt; exact hc.congr_deriv (by ring)
  have qy : (fun w : ℂ => w * ∫ t in Ioi (1 : ℝ), ((sumPrimes (Nat.sqrt ⌊t⌋₊) : ℝ) : ℂ) * (t : ℂ) ^
    (-w - 1)) =ᶠ[nhds s] (fun w : ℂ => ∑' p : ℕ, if p.Prime then (p : ℂ) ^ (-(2 * w - 1)) else 0)
    := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with w hw
    exact qf w hw
  exact (qq.congr_of_eventuallyEq qy).deriv

private noncomputable def pr2 (k : ℕ) (w : ℂ) : ℂ := ∑' p : ℕ, if p.Prime then (log (p : ℝ) : ℂ) *
  ((p : ℂ) ^ (-(k : ℂ) * w) / (1 - (p : ℂ) ^ (-w))) else 0

private lemma pra (k : ℕ) (hk : 2 ≤ k) : AnalyticOnNhd ℂ (pr2 k) {w : ℂ | (1 : ℝ) / (k : ℝ) < w.re}
  := by
  have qg : (0 : ℝ) < (k : ℝ) := by positivity
  refine DifferentiableOn.analyticOnNhd (fun w₀ qf => ?_) (isOpen_lt continuous_const continuous_re)
  set σ₀ : ℝ := ((1 : ℝ) / (k : ℝ) + w₀.re) / 2; have qc : 1 < (k : ℝ) * σ₀ := by
    have h0 : (1 : ℝ) / (k : ℝ) < w₀.re := qf
    have : (1 : ℝ) / (k : ℝ) < σ₀ := by simp only [σ₀]; linarith
    have := (div_lt_iff₀ qg).mp this; linarith
  have qb : 0 < σ₀ := by nlinarith
  have qh : 0 < 1 - (2 : ℝ) ^ (-σ₀) :=
    sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have qa : ∀ p : ℕ, p.Prime → ∀ z : ℂ, σ₀ < z.re → 1 - (2 : ℝ) ^ (-σ₀) ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-z)‖
    := by
    intro p hp z hz
    have qi : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have qn : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have qq : ‖(p : ℂ) ^ (-z)‖ ≤ (2 : ℝ) ^ (-σ₀) := by
      rw [← ofReal_natCast p, norm_cpow_eq_rpow_re_of_pos qi, Complex.neg_re]
      calc (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (-σ₀) :=
            rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (-σ₀) := by
            rw [rpow_neg qi.le, rpow_neg two_pos.le]
            exact inv_anti₀ (by positivity) (rpow_le_rpow two_pos.le qn qb.le)
    have qj := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-z)); rw [norm_one] at qj; linarith
  have hd := Complex.differentiableOn_tsum_of_summable_norm (F := fun (p : ℕ) (z : ℂ) => if p.Prime
    then (log (p : ℝ) : ℂ) * (p : ℂ) ^ (-(k : ℂ) * z) / (1 - (p : ℂ) ^ (-z)) else 0) (U := {z : ℂ |
    σ₀ < z.re}) (u := fun p : ℕ => if p.Prime then (1 / (1 - (2 : ℝ) ^ (-σ₀))) * (log (p : ℝ) * (p :
    ℝ) ^ (-((k : ℝ) * σ₀))) else 0)
    (by
      have h1 := (su1 qc).mul_left (1 / (1 - (2 : ℝ) ^ (-σ₀)))
      refine h1.congr fun p => ?_
      split_ifs <;> ring)
    (fun p => by
      by_cases hp : p.Prime
      · simp only [hp, ↓reduceIte]
        refine fun z hz => DifferentiableAt.differentiableWithinAt ?_
        have qe : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have qd : (1 : ℂ) - (p : ℂ) ^ (-z) ≠ 0 := fun h => by
          have := qa p hp z hz; rw [h, norm_zero] at this; linarith
        have qk : DifferentiableAt ℂ (fun y : ℂ => (log (p : ℝ) : ℂ) * (p : ℂ) ^ (-(k : ℂ) * y)) z
          := ((differentiableAt_id.const_mul (-(k : ℂ))).const_cpow (inl qe)).const_mul _
        have qo : DifferentiableAt ℂ (fun y : ℂ => (1 : ℂ) - (p : ℂ) ^ (-y)) z :=
          (differentiableAt_const 1).fun_sub (differentiableAt_id.neg.const_cpow (inl qe))
        exact qk.div qo qd
      · simp only [hp, ↓reduceIte]; exact differentiableOn_const 0)
    (isOpen_lt continuous_const continuous_re)
    (fun p z hz => by
      by_cases hp : p.Prime
      · have ql : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
        have qi : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        simp only [hp, ↓reduceIte, norm_mul, norm_div, norm_real, norm_of_nonneg (log_nonneg ql), ←
          ofReal_natCast p, norm_cpow_eq_rpow_re_of_pos qi]
        have qp : (-(k : ℂ) * z).re = -((k : ℝ) * z.re) := by simp
        rw [qp]; have h1 : (p : ℝ) ^ (-((k : ℝ) * z.re)) ≤ (p : ℝ) ^ (-((k : ℝ) * σ₀)) :=
          rpow_le_rpow_of_exponent_le ql (by have hz' : σ₀ < z.re := hz; nlinarith)
        have h2 : (p : ℝ) ^ (-((k : ℝ) * z.re)) / ‖(1 : ℂ) - ((p : ℝ) : ℂ) ^ (-z)‖ ≤ (p : ℝ) ^ (-((k
          : ℝ) * σ₀)) / (1 - (2 : ℝ) ^ (-σ₀)) := div_le_div₀ (by positivity) h1 qh
          (by simpa using qa p hp z hz); rw [mul_div_assoc]
        calc log (p : ℝ) *
              ((p : ℝ) ^ (-((k : ℝ) * z.re)) / ‖(1 : ℂ) - ((p : ℝ) : ℂ) ^ (-z)‖)
            ≤ log (p : ℝ) * ((p : ℝ) ^ (-((k : ℝ) * σ₀)) / (1 - (2 : ℝ) ^ (-σ₀))) :=
              mul_le_mul_of_nonneg_left h2 (log_nonneg ql)
          _ = 1 / (1 - (2 : ℝ) ^ (-σ₀)) * (log (p : ℝ) * (p : ℝ) ^ (-((k : ℝ) * σ₀))) := by ring
      · simp [hp])
  have hw₀' : (1 : ℝ) / (k : ℝ) < w₀.re := qf
  have qm : σ₀ < w₀.re := by simp only [σ₀]; linarith
  have hd' : DifferentiableOn ℂ (pr2 k) {w : ℂ | σ₀ < w.re} :=
    hd.congr fun w _ => tsum_congr fun p => by
      by_cases hp : p.Prime <;> simp only [hp, ↓reduceIte, mul_div_assoc]
  exact (hd'.differentiableAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds qm)).differentiableWithinAt

private lemma nel {w : ℂ} (hw : 1 < w.re) : -(deriv riemannZeta w / riemannZeta w) = pr w + pr2 2 w
  := by
  have qy := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw; rw [neg_div] at qy
  rw [← qy]; have qp : Summable (fun n : ℕ => (vonMangoldt n : ℂ) / (n : ℂ) ^ w) := by
    have qz := ArithmeticFunction.LSeriesSummable_vonMangoldt hw
    refine qz.congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have qA : w ≠ 0 := by intro h; rw [h] at hw; norm_num at hw
      simp [LSeries.term, zero_cpow qA]
    · simp [LSeries.term, hn.ne']
  let qa : ℕ × ℕ → ℂ := fun pm => if pm.1.Prime then (log (pm.1 : ℝ) : ℂ) * (pm.1 : ℂ) ^ (-((pm.2 +
    1 : ℕ) : ℂ) * w) else 0
  have qe : Summable qa := by
    have qc : ∀ p : ℕ, Summable (fun m : ℕ => ‖qa (p, m)‖) := fun p => by
      by_cases hp : p.Prime
      · have qo : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have qb : (0 : ℝ) < (p : ℝ) := by linarith
        have hr : (p : ℝ) ^ (-w.re) < 1 := rpow_lt_one_of_one_lt_of_neg qo (by linarith)
        have qd := ((summable_geometric_of_lt_one (by positivity) hr).mul_left
          (log (p : ℝ) * (p : ℝ) ^ (-w.re)))
        refine qd.congr fun m => ?_
        simp only [qa, hp, ↓reduceIte, norm_mul, norm_real, norm_of_nonneg (log_nonneg qo.le), ←
          ofReal_natCast p, norm_cpow_eq_rpow_re_of_pos qb]
        have qq : (-((m + 1 : ℕ) : ℂ) * w).re = -((m : ℝ) * w.re) + (-w.re) := by simp; ring
        rw [qq, rpow_add qb, ← rpow_natCast ((p : ℝ) ^ (-w.re)) m, ← rpow_mul qb.le]
        rw [show -w.re * (m : ℝ) = -((m : ℝ) * w.re) by ring1]; ring1
      · simp [qa, hp]
    refine Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨qc, ?_⟩)
    have h2 : 0 < 1 - (2 : ℝ) ^ (-w.re) :=
      sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun p => ?_)
      ((su1 hw).mul_left (1 / (1 - (2 : ℝ) ^ (-w.re)))); by_cases hp : p.Prime
    · have ql : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have qb : (0 : ℝ) < (p : ℝ) := by linarith
      have hr : (p : ℝ) ^ (-w.re) < 1 := rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      have heq : (∑' m : ℕ, ‖qa (p, m)‖) = log (p : ℝ) * (p : ℝ) ^ (-w.re) / (1 - (p : ℝ) ^ (-w.re))
        := by
        have qh : (fun m : ℕ => ‖qa (p, m)‖) = fun m : ℕ => (log (p : ℝ) * (p : ℝ) ^ (-w.re)) * ((p
          : ℝ) ^ (-w.re)) ^ m := by
          ext m
          have qo : (1 : ℝ) ≤ (p : ℝ) := by linarith
          simp only [qa, hp, ↓reduceIte, norm_mul, norm_real, norm_of_nonneg (log_nonneg qo), ←
            ofReal_natCast p, norm_cpow_eq_rpow_re_of_pos qb]
          rw [← rpow_natCast ((p : ℝ) ^ (-w.re)) m, ← rpow_mul qb.le, mul_assoc, ← rpow_add qb]
          congr 2; simp; ring
        rw [qh, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr, div_eq_mul_inv]
      rw [heq, if_pos hp]; have qi : 1 - (2 : ℝ) ^ (-w.re) ≤ 1 - (p : ℝ) ^ (-w.re) := by
        have : (p : ℝ) ^ (-w.re) ≤ (2 : ℝ) ^ (-w.re) := by
          rw [rpow_neg qb.le, rpow_neg two_pos.le]
          exact inv_anti₀ (by positivity) (rpow_le_rpow two_pos.le ql (by linarith))
        linarith
      calc log (p : ℝ) * (p : ℝ) ^ (-w.re) / (1 - (p : ℝ) ^ (-w.re))
          ≤ log (p : ℝ) * (p : ℝ) ^ (-w.re) / (1 - (2 : ℝ) ^ (-w.re)) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (log_nonneg (by linarith)) (by positivity)) h2 qi
        _ = 1 / (1 - (2 : ℝ) ^ (-w.re)) * (log (p : ℝ) * (p : ℝ) ^ (-w.re)) := by ring
    · simp [qa, hp]
  have qs : LSeries (fun n => (vonMangoldt n : ℂ)) w = ∑' pm : ℕ × ℕ, qa pm := by
    rw [LSeries]
    refine tsum_eq_tsum_of_ne_zero_bij (fun pm => pm.1.1 ^ (pm.1.2 + 1)) ?_ ?_ ?_
    · rintro ⟨⟨p₁, m₁⟩, h₁⟩ ⟨⟨p₂, m₂⟩, h₂⟩ heq
      simp only [Function.mem_support, qa] at h₁ h₂
      have qf : p₁.Prime := by by_contra h; simp [h] at h₁
      have qm : p₂.Prime := by by_contra h; simp [h] at h₂
      dsimp only at heq
      have qt : p₁ = p₂ := by
        rw [← qf.pow_minFac (Nat.succ_ne_zero m₁), heq, qm.pow_minFac (Nat.succ_ne_zero m₂)]
      subst qt; have qu : m₁ = m₂ := Nat.succ.inj (Nat.pow_right_injective qf.two_le heq)
      subst qu; rfl
    · intro n hn
      simp only [Function.mem_support, LSeries.term] at hn
      have qB : n ≠ 0 := by rintro rfl; exact hn (if_pos rfl)
      simp only [qB, ↓reduceIte] at hn
      have qj : vonMangoldt n ≠ 0 := fun h => by simp [h] at hn
      have qC : IsPrimePow n := by
        by_contra h; exact qj (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
      rcases qC with ⟨p, e, hp, he, rfl⟩
      have qv : p.Prime := hp.nat_prime
      refine Set.mem_range.mpr ⟨⟨(p, e - 1), ?_⟩, by simp [Nat.sub_add_cancel he]⟩
      simp only [Function.mem_support, qa, qv, ↓reduceIte, ne_eq, mul_eq_zero, not_or,
        ofReal_eq_zero]; refine ⟨(log_pos (by exact_mod_cast qv.one_lt)).ne', ?_⟩
      rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr qv.ne_zero)]; exact Complex.exp_ne_zero _
    · rintro ⟨⟨p, m⟩, hpm⟩
      simp only [Function.mem_support, qa] at hpm
      have hp : p.Prime := by by_contra h; simp [h] at hpm
      have qn : p ^ (m + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
      simp only [qa, hp, ↓reduceIte, LSeries.term, qn, ArithmeticFunction.vonMangoldt_apply_pow
        (Nat.succ_ne_zero m), ArithmeticFunction.vonMangoldt_apply_prime hp]; rw [div_eq_mul_inv]
      congr 1
      rw [← cpow_neg, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero), cpow_def_of_ne_zero
        (Nat.cast_ne_zero.mpr qn), Nat.cast_pow, ← ofReal_natCast p, ← ofReal_log (by positivity), ←
        ofReal_pow, ← ofReal_log (by positivity), log_pow]; congr 1; push_cast; ring
  rw [qs, qe.tsum_prod]
  have qw : ∀ p : ℕ, (∑' m : ℕ, qa (p, m)) = (if p.Prime then (log (p : ℝ) : ℂ) * (p : ℂ) ^ (-w)
    else 0) + (if p.Prime then (log (p : ℝ) : ℂ) * ((p : ℂ) ^ (-(2 : ℂ) * w) / (1 - (p : ℂ) ^ (-w)))
    else 0) := by
    intro p; by_cases hp : p.Prime
    · have qb : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have qg : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero; have hr : ‖(p : ℂ) ^ (-w)‖ < 1 := by
        rw [← ofReal_natCast p, norm_cpow_eq_rpow_re_of_pos qb, Complex.neg_re]
        exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
      have qD : ∀ m : ℕ, qa (p, m) =
          (log (p : ℝ) : ℂ) * (p : ℂ) ^ (-w) * ((p : ℂ) ^ (-w)) ^ m := fun m => by
        simp only [qa, hp, ↓reduceIte, mul_assoc]; congr 1
        rw [← Complex.cpow_nat_mul, ← cpow_add _ _ qg]; congr 1; push_cast; ring
      have qd : Summable (fun m : ℕ => ((p : ℂ) ^ (-w)) ^ m) := summable_geometric_of_norm_lt_one hr
      simp_rw [qD, tsum_mul_left, ← qd.sum_add_tsum_nat_add 1, sum_range_one, pow_zero]
      have qk : (∑' m : ℕ, ((p : ℂ) ^ (-w)) ^ (m + 1)) = (p : ℂ) ^ (-w) * (1 - (p : ℂ) ^ (-w))⁻¹
        := by
        simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_norm_lt_one hr]
      rw [qk, if_pos hp, if_pos hp]
      have ql : (p : ℂ) ^ (-w) * (p : ℂ) ^ (-w) = (p : ℂ) ^ (-(2 : ℂ) * w) := by
        rw [← cpow_add _ _ qg]; congr 1; ring
      rw [div_eq_mul_inv, ← ql]; push_cast; ring
    · simp [qa, hp]
  simp_rw [qw]
  have qE : Summable (fun p : ℕ => if p.Prime then (log (p : ℝ) : ℂ) * (p : ℂ) ^ (-w) else 0) :=
    Summable.of_norm_bounded (su1 hw) fun p => by
      split_ifs with hp
      · have qb : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        rw [norm_mul, norm_real, norm_of_nonneg (log_nonneg (by exact_mod_cast hp.one_le)), ←
          ofReal_natCast p, norm_cpow_eq_rpow_re_of_pos qb, Complex.neg_re]
      · simp
  have qF : Summable (fun p : ℕ => if p.Prime then (log (p : ℝ) : ℂ) * ((p : ℂ) ^ (-(2 : ℂ) * w) /
    (1 - (p : ℂ) ^ (-w))) else 0) := by
    have h2 : 0 < 1 - (2 : ℝ) ^ (-w.re) :=
      sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    refine Summable.of_norm_bounded ((su1 (by linarith : 1 < 2 * w.re)).mul_left (1 / (1 - (2 : ℝ) ^
      (-w.re)))) fun p => ?_
    split_ifs with hp
    · have qb : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have ql : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      rw [norm_mul, norm_div, norm_real, norm_of_nonneg (log_nonneg (by linarith)), ← ofReal_natCast
        p, norm_cpow_eq_rpow_re_of_pos qb]
      have qq : (-(2 : ℂ) * w).re = -(2 * w.re) := by simp
      rw [qq]; have qi : 1 - (2 : ℝ) ^ (-w.re) ≤ ‖(1 : ℂ) - ((p : ℝ) : ℂ) ^ (-w)‖ := by
        have qx := norm_sub_norm_le (1 : ℂ) (((p : ℝ) : ℂ) ^ (-w))
        rw [norm_one, norm_cpow_eq_rpow_re_of_pos qb, Complex.neg_re] at qx
        have : (p : ℝ) ^ (-w.re) ≤ (2 : ℝ) ^ (-w.re) := by
          rw [rpow_neg qb.le, rpow_neg two_pos.le]
          exact inv_anti₀ (by positivity) (rpow_le_rpow two_pos.le ql (by linarith))
        linarith
      calc log (p : ℝ) * ((p : ℝ) ^ (-(2 * w.re)) / ‖(1 : ℂ) - ((p : ℝ) : ℂ) ^ (-w)‖)
          ≤ log (p : ℝ) * ((p : ℝ) ^ (-(2 * w.re)) / (1 - (2 : ℝ) ^ (-w.re))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) h2 qi)
              (log_nonneg (by linarith))
        _ = 1 / (1 - (2 : ℝ) ^ (-w.re)) * (log (p : ℝ) * (p : ℝ) ^ (-(2 * w.re))) := by ring
    · simp
  rw [qE.tsum_add qF]
  rfl

private noncomputable def pr3 (w : ℂ) : ℂ := ∑' p : ℕ, if p.Prime then (log (p : ℝ) : ℂ) * ((p : ℂ)
  ^ (-(3 : ℂ) * w) / (1 - (p : ℂ) ^ (-(2 : ℂ) * w))) else 0

private lemma pr4 : AnalyticOnNhd ℂ pr3 {w : ℂ | (1 : ℝ) / 3 < w.re} := by
  refine DifferentiableOn.analyticOnNhd (fun w₀ qb => ?_) (isOpen_lt continuous_const continuous_re)
  set σ₀ : ℝ := ((1 : ℝ) / 3 + w₀.re) / 2; have hw₀' : (1 : ℝ) / 3 < w₀.re := qb
  have qa : 1 < 3 * σ₀ ∧ 0 < 2 * σ₀ := ⟨by simp only [σ₀]; linarith, by simp only [σ₀]; linarith⟩
  have qe : 0 < 1 - (2 : ℝ) ^ (-(2 * σ₀)) :=
    sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have qf : ∀ p : ℕ, p.Prime → ∀ z : ℂ, σ₀ < z.re → 1 - (2 : ℝ) ^ (-(2 * σ₀)) ≤ ‖(1 : ℂ) - (p : ℂ) ^
    (-(2 : ℂ) * z)‖ := by
    intro p hp z hz
    have qh : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have qm : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have qd := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(2 : ℂ) * z))
    rw [norm_one, ← ofReal_natCast p, norm_cpow_eq_rpow_re_of_pos qh] at qd
    have qi : (-(2 : ℂ) * z).re = -(2 * z.re) := by simp
    rw [qi] at qd; have h1 : (p : ℝ) ^ (-(2 * z.re)) ≤ (p : ℝ) ^ (-(2 * σ₀)) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (p : ℝ) ^ (-(2 * σ₀)) ≤ (2 : ℝ) ^ (-(2 * σ₀)) := by
      rw [rpow_neg qh.le, rpow_neg two_pos.le]
      exact inv_anti₀ (by positivity) (rpow_le_rpow two_pos.le qm qa.2.le)
    have qo : 1 - (p : ℝ) ^ (-(2 * z.re)) ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-(2 : ℂ) * z)‖ := qd; linarith
  have hd := Complex.differentiableOn_tsum_of_summable_norm (F := fun (p : ℕ) (z : ℂ) => if p.Prime
    then (log (p : ℝ) : ℂ) * (p : ℂ) ^ (-(3 : ℂ) * z) / (1 - (p : ℂ) ^ (-(2 : ℂ) * z)) else 0) (U :=
    {z : ℂ | σ₀ < z.re}) (u := fun p : ℕ => if p.Prime then (1 / (1 - (2 : ℝ) ^ (-(2 * σ₀)))) * (log
    (p : ℝ) * (p : ℝ) ^ (-(3 * σ₀))) else 0)
    (by
      refine ((su1 qa.1).mul_left (1 / (1 - (2 : ℝ) ^ (-(2 * σ₀))))).congr fun p => ?_
      split_ifs <;> ring)
    (fun p => by
      by_cases hp : p.Prime
      · simp only [hp, ↓reduceIte]
        refine fun z hz => DifferentiableAt.differentiableWithinAt ?_
        have qc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have qg : (1 : ℂ) - (p : ℂ) ^ (-(2 : ℂ) * z) ≠ 0 := fun h => by
          have := qf p hp z hz; rw [h, norm_zero] at this; linarith
        have qj : DifferentiableAt ℂ (fun y : ℂ => (log (p : ℝ) : ℂ) * (p : ℂ) ^ (-(3 : ℂ) * y)) z
          := ((differentiableAt_id.const_mul (-(3 : ℂ))).const_cpow (inl qc)).const_mul _
        have qn : DifferentiableAt ℂ (fun y : ℂ => (1 : ℂ) - (p : ℂ) ^ (-(2 : ℂ) * y)) z :=
          (differentiableAt_const 1).fun_sub ((differentiableAt_id.const_mul (-(2 : ℂ))).const_cpow
          (inl qc)); exact qj.div qn qg
      · simp only [hp, ↓reduceIte]; exact differentiableOn_const 0)
    (isOpen_lt continuous_const continuous_re)
    (fun p z hz => by
      by_cases hp : p.Prime
      · have qk : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
        have qh : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        simp only [hp, ↓reduceIte, norm_mul, norm_div, norm_real, norm_of_nonneg (log_nonneg qk), ←
          ofReal_natCast p, norm_cpow_eq_rpow_re_of_pos qh]
        have qi : (-(3 : ℂ) * z).re = -(3 * z.re) := by simp
        rw [qi]; have h1 : (p : ℝ) ^ (-(3 * z.re)) ≤ (p : ℝ) ^ (-(3 * σ₀)) :=
          rpow_le_rpow_of_exponent_le qk (by have hz' : σ₀ < z.re := hz; linarith)
        rw [mul_div_assoc]
        calc log (p : ℝ) *
              ((p : ℝ) ^ (-(3 * z.re)) / ‖(1 : ℂ) - ((p : ℝ) : ℂ) ^ (-(2 : ℂ) * z)‖)
            ≤ log (p : ℝ) * ((p : ℝ) ^ (-(3 * σ₀)) / (1 - (2 : ℝ) ^ (-(2 * σ₀)))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) h1 qe (by simpa using qf p hp z hz))
                (log_nonneg qk)
          _ = 1 / (1 - (2 : ℝ) ^ (-(2 * σ₀))) * (log (p : ℝ) * (p : ℝ) ^ (-(3 * σ₀))) := by ring
      · simp [hp])
  have hw₀' : (1 : ℝ) / 3 < w₀.re := qb
  have ql : σ₀ < w₀.re := by simp only [σ₀]; linarith
  have hd' : DifferentiableOn ℂ pr3 {w : ℂ | σ₀ < w.re} :=
    hd.congr fun w _ => tsum_congr fun p => by
      by_cases hp : p.Prime <;> simp only [hp, ↓reduceIte, mul_div_assoc]
  exact (hd'.differentiableAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds ql)).differentiableWithinAt

private lemma pr5 {w : ℂ} (hw : 1 < w.re) : -pr w = deriv riemannZeta w / riemannZeta w - deriv
  riemannZeta (2 * w) / riemannZeta (2 * w) + pr3 w := by
  have h1 := nel hw; have h2 := nel (by simp; linarith : 1 < (2 * w).re)
  have qg : pr2 2 w - (pr (2 * w) + pr2 2 (2 * w)) = pr3 w := by
    have qh : ∀ σ : ℝ, 0 < σ → 0 < 1 - (2 : ℝ) ^ (-σ) := fun σ hσ =>
      sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    have qb : ∀ z : ℂ, 1 < z.re → Summable (fun p : ℕ => if p.Prime then (log (p : ℝ) : ℂ) * ((p :
      ℂ) ^ (-(2 : ℂ) * z) / (1 - (p : ℂ) ^ (-z))) else 0) := by
      intro z hz
      refine Summable.of_norm_bounded ((su1 (by linarith : 1 < 2 * z.re)).mul_left (1 / (1 - (2 : ℝ)
        ^ (-z.re)))) fun p => ?_
      split_ifs with hp
      · have qf : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have qn : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        rw [norm_mul, norm_div, norm_real, norm_of_nonneg (log_nonneg (by linarith)), ←
          ofReal_natCast p, norm_cpow_eq_rpow_re_of_pos qf]
        have qo : (-(2 : ℂ) * z).re = -(2 * z.re) := by simp
        rw [qo]; have hd : 1 - (2 : ℝ) ^ (-z.re) ≤ ‖(1 : ℂ) - ((p : ℝ) : ℂ) ^ (-z)‖ := by
          have ht := norm_sub_norm_le (1 : ℂ) (((p : ℝ) : ℂ) ^ (-z))
          rw [norm_one, norm_cpow_eq_rpow_re_of_pos qf, Complex.neg_re] at ht
          have : (p : ℝ) ^ (-z.re) ≤ (2 : ℝ) ^ (-z.re) := by
            rw [rpow_neg qf.le, rpow_neg two_pos.le]
            exact inv_anti₀ (by positivity) (rpow_le_rpow two_pos.le qn (by linarith))
          linarith
        calc log (p : ℝ) * ((p : ℝ) ^ (-(2 * z.re)) / ‖(1 : ℂ) - ((p : ℝ) : ℂ) ^ (-z)‖)
            ≤ log (p : ℝ) * ((p : ℝ) ^ (-(2 * z.re)) / (1 - (2 : ℝ) ^ (-z.re))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) (qh z.re (by linarith)) hd)
                (log_nonneg (by linarith))
          _ = 1 / (1 - (2 : ℝ) ^ (-z.re)) * (log (p : ℝ) * (p : ℝ) ^ (-(2 * z.re))) := by ring
      · simp
    have qa : Summable (fun p : ℕ => if p.Prime then (log (p : ℝ) : ℂ) * (p : ℂ) ^ (-(2 * w)) else
      0) :=
      Summable.of_norm_bounded (su1 (by linarith : 1 < 2 * w.re)) fun p => by
        split_ifs with hp
        · have qf : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
          rw [norm_mul, norm_real, norm_of_nonneg (log_nonneg (by exact_mod_cast hp.one_le)), ←
            ofReal_natCast p, norm_cpow_eq_rpow_re_of_pos qf]; simp
        · simp
    have qk := qb w hw; have qj := qb (2 * w) (by simp; linarith)
    dsimp only [pr2, pr, pr3] at qk qj qa ⊢; simp only [Nat.cast_ofNat] at qk qj qa ⊢
    rw [← qa.tsum_add qj, ← qk.tsum_sub (qa.add qj)]
    refine tsum_congr fun p => ?_
    by_cases hp : p.Prime
    · simp only [hp, ↓reduceIte]
      set u : ℂ := (p : ℂ) ^ (-w); have qc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have qf : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have qe : ‖u‖ < 1 := by
        simp only [u]; rw [← ofReal_natCast p, norm_cpow_eq_rpow_re_of_pos qf, Complex.neg_re]
        exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
      have qp : 1 - u ≠ 0 := fun h => by
        have : u = 1 := by linear_combination -h
        rw [this, norm_one] at qe; linarith
      have qd : 1 - u ^ 2 ≠ 0 := fun h => by
        have : u ^ 2 = 1 := by linear_combination -h
        have hn : ‖u‖ ^ 2 = 1 := by rw [← norm_pow, this, norm_one]
        nlinarith [norm_nonneg u]
      have ql : (p : ℂ) ^ (-(2 : ℂ) * w) = u ^ 2 := by
        simp only [u, sq, ← cpow_add _ _ qc]; congr 1; ring
      have hu2' : (p : ℂ) ^ (-(2 * w)) = u ^ 2 := by rw [← ql]; congr 1; ring
      have qq : (p : ℂ) ^ (-(3 : ℂ) * w) = u ^ 3 := by
        simp only [u, pow_succ, pow_zero, one_mul, ← cpow_add _ _ qc]; congr 1; ring
      have qr : (p : ℂ) ^ (-(2 : ℂ) * (2 * w)) = u ^ 4 := by
        have : u ^ 4 = u ^ 2 * u ^ 2 := by ring
        rw [this, ← ql, ← cpow_add _ _ qc]; congr 1; ring
      rw [ql, hu2', qq, qr]
      have qi : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      have qm : 1 + u ≠ 0 := fun h => qd (by rw [qi, h, mul_zero])
      field_simp [qp, qd, qm]; ring
    · simp [hp]
  have h1' : deriv riemannZeta w / riemannZeta w =
      -(pr w + pr2 2 w) := by linear_combination -h1
  have h2' : deriv riemannZeta (2 * w) / riemannZeta (2 * w) =
      -(pr (2 * w) + pr2 2 (2 * w)) := by linear_combination -h2
  rw [h1', h2']; linear_combination qg

private noncomputable def bi (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), ((higherPrimePowerBias ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)

private noncomputable def ho (s : ℂ) : ℂ := pr2 2 s - 2 * pr3 (2 * s - 1) + deriv (fun w : ℂ => w *
  bi w) s

private lemma hoa : AnalyticOnNhd ℂ ho {s : ℂ | (2 : ℝ) / 3 < s.re} := by
  have qc : Measurable (fun t : ℝ => (higherPrimePowerBias ⌊t⌋₊ : ℝ)) :=
    (measurable_from_nat (f := fun n : ℕ => (higherPrimePowerBias n : ℝ))).comp Nat.measurable_floor
  have qa : ∀ t : ℝ, 1 < t →
      |(higherPrimePowerBias ⌊t⌋₊ : ℝ)| ≤ 4 * t ^ ((2 : ℝ) / 3) := fun t ht =>
    le_trans (abs_higherPrimePowerBias_le ⌊t⌋₊ (le_floor (by exact_mod_cast ht.le)))
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) (floor_le (lt_trans one_pos
      ht).le) (by norm_num)) (by norm_num))
  have qb : AnalyticOnNhd ℂ (fun w : ℂ => w * bi w) {s : ℂ | (2 : ℝ) / 3 < s.re} :=
    DifferentiableOn.analyticOnNhd (fun w hw => (differentiableAt_id.mul (meh qc (by norm_num) qa
    hw).2.2.differentiableAt ).differentiableWithinAt) (isOpen_lt continuous_const continuous_re)
  intro s hs; have hs' : (2 : ℝ) / 3 < s.re := hs
  have h1 : AnalyticAt ℂ (pr2 2) s := pra 2 (by norm_num) s
    (show (1 : ℝ) / (2 : ℕ) < s.re by push_cast; linarith)
  have qd : AnalyticAt ℂ (fun w : ℂ => (2 : ℂ) * w - 1) s :=
    (analyticAt_const.fun_mul analyticAt_id).fun_sub analyticAt_const
  have h2 : AnalyticAt ℂ (fun w : ℂ => pr3 (2 * w - 1)) s := by
    have h2' : AnalyticAt ℂ pr3 ((2 : ℂ) * s - 1) :=
      pr4 ((2 : ℂ) * s - 1) (by
        have hs' : (2 : ℝ) / 3 < s.re := hs
        change (1 : ℝ) / 3 < ((2 : ℂ) * s - 1).re; simp; linarith)
    exact h2'.comp (x := s) qd
  have h3 : AnalyticAt ℂ (deriv (fun w : ℂ => w * bi w)) s := (qb s hs).deriv
  exact (h1.sub (analyticAt_const.mul h2)).add h3

private noncomputable def me (s : ℂ) : ℂ := deriv riemannZeta s / riemannZeta s - 2 * (deriv
  riemannZeta (2 * s - 1) / riemannZeta (2 * s - 1)) + 2 * (deriv riemannZeta (4 * s - 2) /
  riemannZeta (4 * s - 2)) + ho s

private lemma sel {s : ℂ} (hs : 1 < s.re) : deriv (fun w : ℂ => w * seqMellin w) s = me s := by
  have qd : Measurable (fun t : ℝ => (primeCount ⌊t⌋₊ : ℝ)) :=
    measurable_from_nat.comp ((measurable_from_nat (f := primeCount)).comp Nat.measurable_floor)
  have qe : Measurable (fun t : ℝ => (sumPrimes (Nat.sqrt ⌊t⌋₊) : ℝ)) := measurable_from_nat.comp
    ((measurable_from_nat (f := fun n => sumPrimes (Nat.sqrt n))).comp Nat.measurable_floor)
  have qf : Measurable (fun t : ℝ => (higherPrimePowerBias ⌊t⌋₊ : ℝ)) :=
    (measurable_from_nat (f := fun n : ℕ => (higherPrimePowerBias n : ℝ))).comp Nat.measurable_floor
  have qa : ∀ t : ℝ, 1 < t → |(primeCount ⌊t⌋₊ : ℝ)| ≤ 1 * t ^ (1 : ℝ) := fun t ht => by
    rw [abs_of_nonneg (Nat.cast_nonneg _), one_mul, rpow_one]
    exact le_trans (by exact_mod_cast prl ⌊t⌋₊) (floor_le (lt_trans one_pos ht).le)
  have qb : ∀ t : ℝ, 1 < t → |(sumPrimes (Nat.sqrt ⌊t⌋₊) : ℝ)| ≤ 1 * t ^ (1 : ℝ) :=
    fun t ht => by
      rw [abs_of_nonneg (Nat.cast_nonneg _), one_mul, rpow_one]
      have h1 : sumPrimes (Nat.sqrt ⌊t⌋₊) ≤ ⌊t⌋₊ := by
        unfold sumPrimes
        calc ∑ p ∈ (Finset.Icc 1 (Nat.sqrt ⌊t⌋₊)).filter Nat.Prime, p
            ≤ ∑ _p ∈ (Finset.Icc 1 (Nat.sqrt ⌊t⌋₊)).filter Nat.Prime, Nat.sqrt ⌊t⌋₊ :=
              sum_le_sum fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).2
          _ ≤ Nat.sqrt ⌊t⌋₊ * Nat.sqrt ⌊t⌋₊ := by
              simp only [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (prl _)
          _ ≤ ⌊t⌋₊ := sqrt_le _
      exact le_trans (by exact_mod_cast h1) (floor_le (lt_trans one_pos ht).le)
  have qc : ∀ t : ℝ, 1 < t →
      |(higherPrimePowerBias ⌊t⌋₊ : ℝ)| ≤ 4 * t ^ ((2 : ℝ) / 3) := fun t ht =>
    le_trans (abs_higherPrimePowerBias_le ⌊t⌋₊ (le_floor (by exact_mod_cast ht.le)))
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) (floor_le (lt_trans one_pos
      ht).le) (by norm_num)) (by norm_num))
  let F1 : ℂ → ℂ := fun w =>
    w * ∫ t in Ioi (1 : ℝ), ((primeCount ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1)
  let F2 : ℂ → ℂ := fun w =>
    w * ∫ t in Ioi (1 : ℝ), ((sumPrimes (Nat.sqrt ⌊t⌋₊) : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1)
  let F3 : ℂ → ℂ := fun w => w * bi w
  have qo : (fun w : ℂ => w * seqMellin w) =ᶠ[nhds s] fun w => F1 w - F2 w + F3 w := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with w hw
    have qj := (meh qd (by norm_num) qa hw).1; have qk := (meh qe (by norm_num) qb hw).1
    have hw' : 1 < w.re := hw
    have qp := (meh qf (by norm_num) qc (show (2 : ℝ) / 3 < w.re by linarith)).1
    simp only [F1, F2, F3, seqMellin, bi]
    have qi : (∫ t in Ioi (1 : ℝ), ((primeCount ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1)) - (∫ t in Ioi
      (1 : ℝ), ((sumPrimes (Nat.sqrt ⌊t⌋₊) : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1)) = ∫ t in Ioi (1 : ℝ),
      (((primeCount ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1) - ((sumPrimes (Nat.sqrt ⌊t⌋₊) : ℝ) : ℂ) * (t
      : ℂ) ^ (-w - 1)) := (MeasureTheory.integral_sub qj qk).symm
    have hi12' : IntegrableOn (fun t : ℝ => ((primeCount ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1) -
      ((sumPrimes (Nat.sqrt ⌊t⌋₊) : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1)) (Ioi 1) := qj.sub qk
    have qg : (∫ t in Ioi (1 : ℝ), (((primeCount ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1) - ((sumPrimes
      (Nat.sqrt ⌊t⌋₊) : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1))) + (∫ t in Ioi (1 : ℝ), ((higherPrimePowerBias
      ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1)) = ∫ t in Ioi (1 : ℝ), ((((primeCount ⌊t⌋₊ : ℝ) : ℂ) * (t
      : ℂ) ^ (-w - 1) - ((sumPrimes (Nat.sqrt ⌊t⌋₊) : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1)) +
      ((higherPrimePowerBias ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1)) := (MeasureTheory.integral_add
      hi12' qp).symm; rw [← mul_sub, ← mul_add, qi, qg]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have qh : (a ⌊t⌋₊ : ℂ) = ((primeCount ⌊t⌋₊ : ℝ) : ℂ) - ((sumPrimes (Nat.sqrt ⌊t⌋₊) : ℝ) : ℂ) +
      ((higherPrimePowerBias ⌊t⌋₊ : ℝ) : ℂ) := by
      unfold higherPrimePowerBias primeSquareRace; push_cast; ring
    rw [qh]; ring
  have ql : DifferentiableAt ℂ F1 s := differentiableAt_id.mul
    (meh qd (by norm_num) qa hs).2.2.differentiableAt
  have qm : DifferentiableAt ℂ F2 s := differentiableAt_id.mul
    (meh qe (by norm_num) qb hs).2.2.differentiableAt
  have qq : DifferentiableAt ℂ F3 s := differentiableAt_id.mul
    (meh qf (by norm_num) qc (by linarith)).2.2.differentiableAt
  rw [qo.deriv_eq, deriv_fun_add (ql.fun_sub qm) qq, deriv_fun_sub ql qm, prm hs, sus hs]
  have qr := nel hs; have qn := pr5 (by simp; linarith : 1 < (2 * s - 1).re)
  rw [show 2 * (2 * s - 1) = 4 * s - 2 by ring] at qn; unfold me ho
  change -pr s - -2 * pr (2 * s - 1) + deriv F3 s = _; linear_combination qr - 2 * qn

private lemma loz : ∃ q : ℂ → ℂ, AnalyticAt ℂ q 1 ∧ ∀ᶠ w in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, deriv
  riemannZeta w / riemannZeta w = -(1 : ℂ) / (w - 1) + q w := by
  let g : ℂ → ℂ := Function.update (fun w : ℂ => (w - 1) * riemannZeta w) 1 1
  have qd : ContinuousAt g 1 := by
    rw [ContinuousAt, show g 1 = 1 by simp [g]]
    refine Filter.tendsto_iff_forall_eventually_mem.mpr fun V hV => ?_
    have h1 := (riemannZeta_residue_one.congr'
      (eventually_of_mem self_mem_nhdsWithin fun w hw => by
        exact (Function.update_of_ne (mem_compl_singleton_iff.mp hw) (1 : ℂ)
          (fun z : ℂ => (z - 1) * riemannZeta z)).symm)).eventually hV
    filter_upwards [eventually_nhdsWithin_iff.mp h1] with w hw
    by_cases qf : w = 1
    · subst qf; simpa [g] using mem_of_mem_nhds hV
    · exact hw qf
  have qa : ∀ w : ℂ, w ≠ 1 → DifferentiableAt ℂ g w := by
    intro w hw; exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta
      hw)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ne.mem_nhds hw) fun z hz => Function.update_of_ne hz _ _)
  have qb : Differentiable ℂ g := fun w => by
    by_cases hw : w = 1
    · subst hw
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff (E := ℂ) (f := g) (c :=
        1) univ_mem).mp ⟨fun z hz => (qa z hz.2).differentiableWithinAt, qd⟩).differentiableAt
        univ_mem
    · exact qa w hw
  have qe : AnalyticAt ℂ g 1 := (qb.differentiableOn.analyticOnNhd isOpen_univ) 1 (mem_univ _)
  have qi : g 1 ≠ 0 := by simp [g]
  refine ⟨fun w => deriv g w / g w, qe.deriv.div qe qi, ?_⟩
  have qj : ∀ᶠ w in nhds (1 : ℂ), g w ≠ 0 := qb.continuous.continuousAt.eventually_ne qi
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds qj] with w hw ql
  have qf : w - 1 ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hw)
  have qg : ∀ᶠ z in nhds w, g z = (z - 1) * riemannZeta z := by
    filter_upwards [isOpen_ne.mem_nhds (mem_compl_singleton_iff.mp hw)] with z hz
    exact Function.update_of_ne hz _ _
  have qh : deriv g w = 1 * riemannZeta w + (w - 1) * deriv riemannZeta w := by
    rw [Filter.EventuallyEq.deriv_eq qg]; exact (((hasDerivAt_id w).sub_const 1).mul
      (differentiableAt_riemannZeta (mem_compl_singleton_iff.mp hw)).hasDerivAt).deriv
  have qc : g w = (w - 1) * riemannZeta w :=
    Function.update_of_ne (mem_compl_singleton_iff.mp hw) _ _
  have qk : riemannZeta w ≠ 0 := fun h => ql (by rw [qc, h, mul_zero])
  rw [qh, qc]; field_simp [qf, qk]; ring

private lemma lo5 {z₀ : ℂ} (qu : z₀ ≠ 1) (qw : riemannZeta z₀ = 0) : ∃ q : ℂ → ℂ, AnalyticAt ℂ q z₀
  ∧ 0 < (analyticOrderAt riemannZeta z₀).toNat ∧ ∀ᶠ w in nhdsWithin z₀ {z₀}ᶜ, deriv riemannZeta w /
  riemannZeta w = ((analyticOrderAt riemannZeta z₀).toNat : ℂ) / (w - z₀) + q w := by
  have qs : AnalyticAt ℂ riemannZeta z₀ := analyticOn_riemannZeta z₀ qu
  have qe : analyticOrderAt riemannZeta z₀ ≠ ⊤ := fun htop => by
    have qj : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) := (isConnected_compl_singleton_of_one_lt_rank
      (by simp : 1 < Module.rank ℝ ℂ) (1 : ℂ)).isPreconnected
    have qk := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      qj qu (analyticOrderAt_eq_top.mp htop)
    exact riemannZeta_ne_zero_of_one_le_re (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re)
      (qk (by norm_num : (2 : ℂ) ≠ 1))
  have qc : analyticOrderAt riemannZeta z₀ ≠ 0 := fun h0 => (qs.analyticOrderAt_eq_zero.mp h0) qw
  set m : ℕ := (analyticOrderAt riemannZeta z₀).toNat
  have qf : analyticOrderAt riemannZeta z₀ = (m : ℕ∞) := (ENat.natCast_toNat qe).symm
  have qd : 0 < m := Nat.pos_of_ne_zero fun h => qc (by rw [qf, h]; rfl)
  rcases qs.analyticOrderAt_eq_natCast.mp qf with ⟨g, qa, qg, qr⟩
  refine ⟨fun w => deriv g w / g w, qa.deriv.div qa qg, qd, ?_⟩
  have qh : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ g z :=
    qa.eventually_analyticAt.mono fun _ h => h.differentiableAt
  rcases Metric.mem_nhds_iff.mp
    ((qr.and (qa.continuousAt.eventually_ne qg)).and qh) with ⟨ε, hε, qb⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds z₀ hε)] with w hw qm
  have qt : w - z₀ ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hw)
  have qn : ∀ᶠ z in nhds w, riemannZeta z = (z - z₀) ^ m * g z := by
    filter_upwards [isOpen_ball.mem_nhds qm] with z hz
    simpa [smul_eq_mul] using (qb hz).1.1
  have qi : g w ≠ 0 := (qb qm).1.2; have ql : DifferentiableAt ℂ g w := (qb qm).2
  have qo : deriv riemannZeta w = (m : ℂ) * (w - z₀) ^ (m - 1) * g w + (w - z₀) ^ m * deriv g w
    := by
    rw [Filter.EventuallyEq.deriv_eq qn]
    have hp : HasDerivAt (fun z : ℂ => (z - z₀) ^ m) ((m : ℂ) * (w - z₀) ^ (m - 1)) w :=
      (((hasDerivAt_id w).sub_const z₀).pow m).congr_deriv (by simp)
    exact (hp.mul ql.hasDerivAt).deriv
  have qv : riemannZeta w = (w - z₀) ^ m * g w := by simpa [smul_eq_mul] using (qb qm).1.1
  have qp : (w - z₀) ^ m = (w - z₀) ^ (m - 1) * (w - z₀) := by
    rw [← pow_succ, Nat.sub_add_cancel qd]
  have qq : (w - z₀) ^ (m - 1) ≠ 0 := pow_ne_zero _ qt; rw [qo, qv, qp]; field_simp [qt, qi, qq]

private noncomputable def me1 : ℂ → ℂ := Function.update me 1 (Classical.choose loz 1 - 2 *
  Classical.choose loz 1 + 2 * (deriv riemannZeta 2 / riemannZeta 2) + ho 1)

private lemma mee {s : ℂ} (hs : s ≠ 1) : me1 s = me s := Function.update_of_ne hs _ _

private lemma mea {s : ℂ} (hs : (3 : ℝ) / 4 < s.re) (qx : s = 1 ∨ riemannZeta s ≠ 0) (qy : s = 1 ∨
  riemannZeta (2 * s - 1) ≠ 0) : AnalyticAt ℂ me1 s := by
  have qh : 1 < (4 * s - 2).re := by simp; linarith
  have qd : 4 * s - 2 ≠ 1 := fun h => by have := congr_arg Complex.re h; simp at this; linarith
  have qc : AnalyticAt ℂ (fun w : ℂ => 2 * (deriv riemannZeta (4 * w - 2) / riemannZeta (4 * w -
    2))) s := by
    have hz : AnalyticAt ℂ riemannZeta (4 * s - 2) := analyticOn_riemannZeta _ qd
    have qe : AnalyticAt ℂ (fun w : ℂ => 4 * w - 2) s :=
      (analyticAt_const.mul analyticAt_id).sub analyticAt_const
    exact analyticAt_const.mul (AnalyticAt.comp (g := fun z => deriv riemannZeta z / riemannZeta z)
      (f := fun w : ℂ => 4 * w - 2) (hz.deriv.div hz (riemannZeta_ne_zero_of_one_le_re qh.le)) qe)
  have qf : AnalyticAt ℂ ho s := hoa s (by simp; linarith)
  by_cases qj : s = 1
  · subst qj
    set q := Classical.choose loz; have qb := Classical.choose_spec loz
    have qk : AnalyticAt ℂ q 1 := qb.1; have qi : AnalyticAt ℂ (fun w : ℂ => q (2 * w - 1)) 1 := by
      have qe : AnalyticAt ℂ (fun w : ℂ => 2 * w - 1) 1 :=
        (analyticAt_const.mul analyticAt_id).sub analyticAt_const
      have hlin' : AnalyticAt ℂ (fun w : ℂ => (2 : ℂ) * w - 1) 1 :=
        (analyticAt_const.fun_mul analyticAt_id).fun_sub analyticAt_const
      have hq' : AnalyticAt ℂ q ((2 : ℂ) * 1 - 1) := by rwa [show (2 : ℂ) * 1 - 1 = 1 by norm_num]
      exact AnalyticAt.comp hq' hlin'
    let qa : ℂ → ℂ := fun w => q w - 2 * q (2 * w - 1) +
      2 * (deriv riemannZeta (4 * w - 2) / riemannZeta (4 * w - 2)) + ho w
    have ql : AnalyticAt ℂ qa 1 := ((qk.sub (analyticAt_const.mul qi)).add qc).add qf
    refine ql.congr ?_
    rcases Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp qb.2) with ⟨ε, hε, qg⟩
    filter_upwards [ball_mem_nhds (1 : ℂ) (half_pos hε)] with w hw
    by_cases qm : w = 1
    · subst qm
      simp only [qa, me1, Function.update_self, q]; norm_num
    · have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr qm
      have qn : w ∈ ball (1 : ℂ) ε := Metric.ball_subset_ball (by linarith) hw
      have qo : 2 * w - 1 ∈ ball (1 : ℂ) ε := by
        rw [mem_ball, dist_eq_norm] at hw ⊢
        have : (2 * w - 1) - 1 = 2 * (w - 1) := by ring
        rw [this, norm_mul, Complex.norm_ofNat]; linarith
      have qp : 2 * w - 1 ≠ 1 := fun h => qm (by linear_combination (1 / 2 : ℂ) * h)
      have qs := qg qn qm; have qt := qg qo qp; rw [mee qm]
      simp only [me, qa, qs, qt, show (2 * w - 1) - 1 = 2 * (w - 1) by ring]
      field_simp [hw1']; ring
  · have qu : riemannZeta s ≠ 0 := qx.resolve_left qj
    have qq : riemannZeta (2 * s - 1) ≠ 0 := qy.resolve_left qj
    have qr : 2 * s - 1 ≠ 1 := fun h => qj (by linear_combination (1 / 2 : ℂ) * h)
    have qv : AnalyticAt ℂ (fun w => deriv riemannZeta w / riemannZeta w) s :=
      (analyticOn_riemannZeta s qj).deriv.div (analyticOn_riemannZeta s qj) qu
    have qw : AnalyticAt ℂ (fun w => 2 * (deriv riemannZeta (2 * w - 1) / riemannZeta (2 * w - 1)))
      s := by
      have hz := analyticOn_riemannZeta (2 * s - 1) qr
      have qe : AnalyticAt ℂ (fun w : ℂ => (2 : ℂ) * w - 1) s :=
        (analyticAt_const.fun_mul analyticAt_id).fun_sub analyticAt_const
      have hq : AnalyticAt ℂ (fun z : ℂ => deriv riemannZeta z / riemannZeta z) ((2 : ℂ) * s - 1) :=
        hz.deriv.fun_div hz qq; exact analyticAt_const.fun_mul (hq.comp_of_eq qe rfl)
    exact (((qv.sub qw).add qc).add qf).congr (eventually_of_mem (isOpen_ne.mem_nhds qj) fun w hw =>
      (mee hw).symm)

private lemma me2 {σ : ℝ} (hσ : (3 : ℝ) / 4 < σ) : AnalyticAt ℂ me1 (σ : ℂ) := by
  refine mea (by simpa using hσ) ?_ ?_
  · rcases lt_trichotomy σ 1 with hlt | rfl | hgt
    · exact inr (riemannZeta_neg_on_unit_interval σ (by linarith) hlt).2
    · exact inl (by simp)
    · exact inr (riemannZeta_ne_zero_of_one_le_re (by simpa using hgt.le))
  · rcases lt_trichotomy σ 1 with hlt | rfl | hgt
    · right
      have heq : (2 : ℂ) * (σ : ℂ) - 1 = ((2 * σ - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [heq]; exact (riemannZeta_neg_on_unit_interval (2 * σ - 1) (by linarith) (by linarith)).2
    · exact inl (by simp)
    · exact inr (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))

private lemma ana {U : Set ℂ} (hU : IsOpen U) (_ : (2 : ℂ) ∈ U) (qd : ∀ s ∈ U, ∀ t ∈ Set.Icc (0 : ℝ)
  1, (2 : ℂ) + (t : ℂ) * (s - 2) ∈ U) {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ U) : ∃ Ψ : ℂ → ℂ,
  AnalyticOnNhd ℂ Ψ U ∧ Ψ 2 = 0 ∧ ∀ s ∈ U, deriv Ψ s = φ s := by
  let Ψ : ℂ → ℂ := fun s => ∫ t in (0 : ℝ)..1, (s - 2) * φ (2 + (t : ℂ) * (s - 2))
  have qi : ∀ s ∈ U, DifferentiableAt ℂ Ψ s := by
    intro s hs; have qb : IsCompact ((fun t : ℝ => (2 : ℂ) + (t : ℂ) * (s - 2)) '' Set.Icc 0 1) :=
      isCompact_Icc.image (continuous_const.add (continuous_ofReal.mul continuous_const))
    have qt : (fun t : ℝ => (2 : ℂ) + (t : ℂ) * (s - 2)) '' Set.Icc 0 1 ⊆ U := by
      rintro _ ⟨t, ht, rfl⟩; exact qd s hs t ht
    rcases qb.exists_thickening_subset_open hU qt with ⟨δ, hδ, qf⟩
    let K : Set ℂ := Metric.cthickening (δ / 2)
      ((fun t : ℝ => (2 : ℂ) + (t : ℂ) * (s - 2)) '' Set.Icc 0 1)
    have qg : IsCompact K := qb.cthickening; have qc : K ⊆ U :=
      Subset.trans (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) _) qf
    have qe : ∀ w ∈ ball s (δ / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1, (2 : ℂ) + (t : ℂ) * (w - 2) ∈ K := by
      intro w hw t ht
      refine Metric.mem_cthickening_of_dist_le _ ((2 : ℂ) + (t : ℂ) * (s - 2)) _ _ ⟨t, ht, rfl⟩ ?_
      rw [dist_eq_norm, show (2 : ℂ) + (t : ℂ) * (w - 2) - (2 + (t : ℂ) * (s - 2)) =
        (t : ℂ) * (w - s) by ring, norm_mul, norm_real, norm_of_nonneg ht.1]
      have qy : ‖w - s‖ ≤ δ / 2 := by rw [← dist_eq_norm]; exact (mem_ball.mp hw).le
      calc t * ‖w - s‖ ≤ 1 * (δ / 2) := mul_le_mul ht.2 qy (norm_nonneg _) zero_le_one
        _ = δ / 2 := one_mul _
    have qj : ContinuousOn φ K := (hφ.mono qc).continuousOn; have qh : ContinuousOn (deriv φ) K :=
      (fun z hz => (hφ z (qc hz)).deriv.continuousAt.continuousWithinAt)
    rcases qg.exists_bound_of_continuousOn qj with ⟨M₀, qn⟩
    rcases qg.exists_bound_of_continuousOn qh with ⟨M₁, qo⟩
    set B : ℝ := |M₀| + (‖s - 2‖ + δ) * |M₁| + 1
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds s (half_pos hδ))
      (eventually_of_mem (ball_mem_nhds s (half_pos hδ)) fun w hw => by
        rw [uIoc_of_le zero_le_one]
        refine ContinuousOn.aestronglyMeasurable (fun t (ht : t ∈ Ioc (0 : ℝ) 1) => ?_)
          measurableSet_Ioc; have qa : Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * (w - 2)) :=
          continuous_const.add (continuous_ofReal.mul continuous_const)
        exact continuousWithinAt_const.mul ((hφ _ (qc (qe w hw t ⟨ht.1.le,
          ht.2⟩))).continuousAt.comp (x := t) qa.continuousAt).continuousWithinAt)
      (ContinuousOn.intervalIntegrable fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        have qa : Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * (s - 2)) :=
          continuous_const.add (continuous_ofReal.mul continuous_const)
        exact continuousWithinAt_const.mul ((hφ _ (qd s hs t ht)).continuousAt.comp (x := t)
          qa.continuousAt).continuousWithinAt)
      (F' := fun w t => φ (2 + (t : ℂ) * (w - 2)) +
        (w - 2) * ((t : ℂ) * deriv φ (2 + (t : ℂ) * (w - 2))))
      (by
        rw [uIoc_of_le zero_le_one]
        have qa : Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * (s - 2)) :=
          continuous_const.add (continuous_ofReal.mul continuous_const)
        refine ContinuousOn.aestronglyMeasurable (fun t (ht : t ∈ Ioc (0 : ℝ) 1) => ?_)
          measurableSet_Ioc; have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        have qr : ContinuousAt (fun u : ℝ => φ (2 + (u : ℂ) * (s - 2))) t := ContinuousAt.comp (x :=
          t) (g := φ) (f := fun u : ℝ => (2 : ℂ) + (u : ℂ) * (s - 2)) (hφ _ (qd s hs t
          ht')).continuousAt qa.continuousAt
        have qs : ContinuousAt (fun u : ℝ => deriv φ (2 + (u : ℂ) * (s - 2))) t := ContinuousAt.comp
          (x := t) (g := deriv φ) (f := fun u : ℝ => (2 : ℂ) + (u : ℂ) * (s - 2)) (hφ _ (qd s hs t
          ht')).deriv.continuousAt qa.continuousAt; exact (qr.add (continuousAt_const.mul
          (continuous_ofReal.continuousAt.mul qs))).continuousWithinAt)
      (bound := fun _ => B)
      (by
        rw [uIoc_of_le zero_le_one]
        refine Eventually.of_forall fun t ht w hw => ?_
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩; have qp := qe w hw t ht'
        have qu : ‖φ (2 + (t : ℂ) * (w - 2))‖ ≤ |M₀| := le_trans (qn _ qp) (le_abs_self _)
        have qv : ‖deriv φ (2 + (t : ℂ) * (w - 2))‖ ≤ |M₁| := le_trans (qo _ qp) (le_abs_self _)
        have qw : ‖w - 2‖ ≤ ‖s - 2‖ + δ := by
          have h1 : ‖w - 2‖ ≤ ‖w - s‖ + ‖s - 2‖ := by simpa using norm_add_le (w - s) (s - 2)
          have h2 : ‖w - s‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hw
          linarith
        calc ‖φ (2 + (t : ℂ) * (w - 2)) +
                (w - 2) * ((t : ℂ) * deriv φ (2 + (t : ℂ) * (w - 2)))‖
            ≤ ‖φ (2 + (t : ℂ) * (w - 2))‖ +
                ‖w - 2‖ * (t * ‖deriv φ (2 + (t : ℂ) * (w - 2))‖) := by
              refine le_trans (norm_add_le _ _) (add_le_add_right ?_ _)
              rw [norm_mul, norm_mul, norm_real, norm_of_nonneg ht'.1]
          _ ≤ |M₀| + (‖s - 2‖ + δ) * (1 * |M₁|) :=
              add_le_add qu (mul_le_mul qw
                (mul_le_mul ht'.2 qv (norm_nonneg _) zero_le_one) (mul_nonneg ht'.1 (norm_nonneg
                  _))
                (by linarith [norm_nonneg (s - 2)]))
          _ ≤ B := by simp only [B]; linarith)
      intervalIntegrable_const
      (by
        rw [uIoc_of_le zero_le_one]
        refine Eventually.of_forall fun t ht w hw => ?_
        have qp := qe w hw t ⟨ht.1.le, ht.2⟩
        have qk : HasDerivAt (fun z : ℂ => (2 : ℂ) + (t : ℂ) * (z - 2)) (t : ℂ) w := by
          simpa using (((hasDerivAt_id w).sub_const 2).const_mul (t : ℂ)).const_add 2
        have ql := (hφ _ (qc qp)).differentiableAt.hasDerivAt.comp w qk
        exact (((hasDerivAt_id w).sub_const 2).mul ql).congr_deriv
          (by dsimp only [Function.comp_def, id_eq]; ring))).2.differentiableAt
  have qq : AnalyticOnNhd ℂ Ψ U :=
    DifferentiableOn.analyticOnNhd (fun s hs => (qi s hs).differentiableWithinAt) hU
  refine ⟨Ψ, qq, by simp [Ψ], fun s hs => ?_⟩
  have qb : IsCompact ((fun t : ℝ => (2 : ℂ) + (t : ℂ) * (s - 2)) '' Set.Icc 0 1) :=
    isCompact_Icc.image (continuous_const.add (continuous_ofReal.mul continuous_const))
  rcases qb.exists_thickening_subset_open hU
    (by rintro _ ⟨t, ht, rfl⟩; exact qd s hs t ht) with ⟨δ, hδ, qf⟩
  let K : Set ℂ := Metric.cthickening (δ / 2)
    ((fun t : ℝ => (2 : ℂ) + (t : ℂ) * (s - 2)) '' Set.Icc 0 1)
  have qc : K ⊆ U := Subset.trans (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) _) qf
  have qe : ∀ w ∈ ball s (δ / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1, (2 : ℂ) + (t : ℂ) * (w - 2) ∈ K := fun w
    hw t ht =>
    Metric.mem_cthickening_of_dist_le _ ((2 : ℂ) + (t : ℂ) * (s - 2)) _ _ ⟨t, ht, rfl⟩ (by
      rw [dist_eq_norm, show (2 : ℂ) + (t : ℂ) * (w - 2) - (2 + (t : ℂ) * (s - 2)) =
        (t : ℂ) * (w - s) by ring, norm_mul, norm_real, norm_of_nonneg ht.1]
      calc t * ‖w - s‖ ≤ 1 * (δ / 2) :=
            mul_le_mul ht.2 (by simpa [mem_ball,
              dist_eq_norm] using (mem_ball.mp hw).le) (norm_nonneg _) zero_le_one
        _ = δ / 2 := one_mul _)
  rcases qb.cthickening.exists_bound_of_continuousOn
    (fun z hz => (hφ z (qc hz)).continuousAt.continuousWithinAt) with ⟨M₀, qn⟩
  rcases qb.cthickening.exists_bound_of_continuousOn
    (fun z hz => (hφ z (qc hz)).deriv.continuousAt.continuousWithinAt) with ⟨M₁, qo⟩
  set B : ℝ := |M₀| + (‖s - 2‖ + δ) * |M₁| + 1
  have qm : deriv Ψ s = ∫ t in (0 : ℝ)..1, (φ (2 + (t : ℂ) * (s - 2)) + (s - 2) * ((t : ℂ) * deriv φ
    (2 + (t : ℂ) * (s - 2)))) := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (t : ℝ) => (w - 2) * φ (2 + (t : ℂ) * (w - 2))) (F' := fun (w : ℂ) (t : ℝ) =>
    φ (2 + (t : ℂ) * (w - 2)) + (w - 2) * ((t : ℂ) * deriv φ (2 + (t : ℂ) * (w - 2))))
    (ball_mem_nhds s (half_pos hδ))
      (eventually_of_mem (ball_mem_nhds s (half_pos hδ)) fun w hw => by
        rw [uIoc_of_le zero_le_one]
        have qa : Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * (w - 2)) :=
          continuous_const.add (continuous_ofReal.mul continuous_const)
        exact ContinuousOn.aestronglyMeasurable (fun t (ht : t ∈ Ioc (0 : ℝ) 1) =>
          continuousWithinAt_const.mul (ContinuousAt.comp (x := t) (g := φ) (f := fun u : ℝ => (2 :
          ℂ) + (u : ℂ) * (w - 2)) (hφ _ (qc (qe w hw t ⟨ht.1.le, ht.2⟩))).continuousAt
          qa.continuousAt).continuousWithinAt) measurableSet_Ioc)
      (ContinuousOn.intervalIntegrable fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        have qa : Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * (s - 2)) :=
          continuous_const.add (continuous_ofReal.mul continuous_const)
        exact continuousWithinAt_const.mul ((hφ _ (qd s hs t ht)).continuousAt.comp (x := t)
          qa.continuousAt).continuousWithinAt)
      (by
        rw [uIoc_of_le zero_le_one]
        have qa : Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * (s - 2)) :=
          continuous_const.add (continuous_ofReal.mul continuous_const)
        refine ContinuousOn.aestronglyMeasurable (fun t (ht : t ∈ Ioc (0 : ℝ) 1) => ?_)
          measurableSet_Ioc; have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        have qr : ContinuousAt (fun u : ℝ => φ (2 + (u : ℂ) * (s - 2))) t := ContinuousAt.comp (x :=
          t) (g := φ) (f := fun u : ℝ => (2 : ℂ) + (u : ℂ) * (s - 2)) (hφ _ (qd s hs t
          ht')).continuousAt qa.continuousAt
        have qs : ContinuousAt (fun u : ℝ => deriv φ (2 + (u : ℂ) * (s - 2))) t := ContinuousAt.comp
          (x := t) (g := deriv φ) (f := fun u : ℝ => (2 : ℂ) + (u : ℂ) * (s - 2)) (hφ _ (qd s hs t
          ht')).deriv.continuousAt qa.continuousAt; exact (qr.add (continuousAt_const.mul
          (continuous_ofReal.continuousAt.mul qs))).continuousWithinAt)
      (bound := fun _ => B)
      (by
        rw [uIoc_of_le zero_le_one]
        refine Eventually.of_forall fun t ht w hw => ?_
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩; have qp := qe w hw t ht'
        have qu : ‖φ (2 + (t : ℂ) * (w - 2))‖ ≤ |M₀| := le_trans (qn _ qp) (le_abs_self _)
        have qv : ‖deriv φ (2 + (t : ℂ) * (w - 2))‖ ≤ |M₁| := le_trans (qo _ qp) (le_abs_self _)
        have qw : ‖w - 2‖ ≤ ‖s - 2‖ + δ := by
          have h1 : ‖w - 2‖ ≤ ‖w - s‖ + ‖s - 2‖ := by simpa using norm_add_le (w - s) (s - 2)
          have qy : ‖w - s‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hw
          linarith
        calc ‖φ (2 + (t : ℂ) * (w - 2)) +
                (w - 2) * ((t : ℂ) * deriv φ (2 + (t : ℂ) * (w - 2)))‖
            ≤ ‖φ (2 + (t : ℂ) * (w - 2))‖ +
                ‖w - 2‖ * (t * ‖deriv φ (2 + (t : ℂ) * (w - 2))‖) := by
              refine le_trans (norm_add_le _ _) (add_le_add_right ?_ _)
              rw [norm_mul, norm_mul, norm_real, norm_of_nonneg ht'.1]
          _ ≤ |M₀| + (‖s - 2‖ + δ) * (1 * |M₁|) :=
              add_le_add qu (mul_le_mul qw
                (mul_le_mul ht'.2 qv (norm_nonneg _) zero_le_one) (mul_nonneg ht'.1 (norm_nonneg
                  _))
                (by linarith [norm_nonneg (s - 2)]))
          _ ≤ B := by simp only [B]; linarith)
      intervalIntegrable_const
      (by
        rw [uIoc_of_le zero_le_one]
        refine Eventually.of_forall fun t ht w hw => ?_
        have qp := qe w hw t ⟨ht.1.le, ht.2⟩
        have qk : HasDerivAt (fun z : ℂ => (2 : ℂ) + (t : ℂ) * (z - 2)) (t : ℂ) w := by
          simpa using (((hasDerivAt_id w).sub_const 2).const_mul (t : ℂ)).const_add 2
        exact (((hasDerivAt_id w).sub_const 2).mul ((hφ _ (qc qp)).differentiableAt.hasDerivAt.comp
          w qk)).congr_deriv (by dsimp only [Function.comp_def, id_eq]; ring))).2.deriv
  rw [qm]
  have qx : ∫ t in (0 : ℝ)..1, (φ (2 + (t : ℂ) * (s - 2)) + (s - 2) * ((t : ℂ) * deriv φ (2 + (t :
    ℂ) * (s - 2)))) = ((1 : ℝ) : ℂ) * φ (2 + ((1 : ℝ) : ℂ) * (s - 2)) - ((0 : ℝ) : ℂ) * φ (2 + ((0 :
    ℝ) : ℂ) * (s - 2)) := by
    refine integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => (u : ℂ) * φ (2 + (u : ℂ) * (s - 2))) (fun t ht => ?_) ?_
    · rw [uIcc_of_le zero_le_one] at ht
      have qk : HasDerivAt (fun u : ℝ => (2 : ℂ) + (u : ℂ) * (s - 2)) (s - 2) t :=
        (((ofRealCLM.hasDerivAt (x := t)).mul_const (s - 2)).const_add 2).congr_deriv (by simp)
      have ql : HasDerivAt (fun u : ℝ => φ (2 + (u : ℂ) * (s - 2))) (deriv φ (2 + (t : ℂ) * (s - 2))
        * (s - 2)) t := (hφ _ (qd s hs t ht)).differentiableAt.hasDerivAt.comp t qk
      exact ((ofRealCLM.hasDerivAt (x := t)).mul ql).congr_deriv
        (by simp only [ofRealCLM_apply, ofReal_one]; ring)
    · refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      have qz : Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * (s - 2)) :=
        continuous_const.add (continuous_ofReal.mul continuous_const)
      have qr : ContinuousAt (fun u : ℝ => φ (2 + (u : ℂ) * (s - 2))) t :=
        (hφ _ (qd s hs t ht)).continuousAt.comp (x := t) qz.continuousAt
      have qs : ContinuousAt (fun u : ℝ => deriv φ (2 + (u : ℂ) * (s - 2))) t :=
        (hφ _ (qd s hs t ht)).deriv.continuousAt.comp_of_eq qz.continuousAt rfl
      exact (qr.add (continuousAt_const.mul
        (continuous_ofReal.continuousAt.mul qs))).continuousWithinAt
  rw [qx]; simp

private lemma ser : ∃ (U : Set ℂ) (Ftilde : ℂ → ℂ), IsOpen U ∧ (∀ σ : ℝ, (3 : ℝ) / 4 < σ → (σ : ℂ) ∈
  U) ∧ {s : ℂ | 1 < s.re} ⊆ U ∧ (∀ s ∈ U, (3 : ℝ) / 4 < s.re) ∧ AnalyticOnNhd ℂ Ftilde U ∧ (∀ s : ℂ,
  1 < s.re → Ftilde s = seqMellin s) ∧ (∀ s ∈ U, deriv (fun w => w * Ftilde w) s = me1 s) := by
  let V : Set ℂ := {s : ℂ | (3 : ℝ) / 4 < s.re ∧ AnalyticAt ℂ me1 s}; have qg : IsOpen V := by
    rw [isOpen_iff_mem_nhds]; rintro s ⟨hs, han⟩
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs,
      han.eventually_analyticAt] with w qr qC
    exact ⟨qr, qC⟩
  let U : Set ℂ := {s : ℂ | ∀ t ∈ Set.Icc (0 : ℝ) 1, (2 : ℂ) + (t : ℂ) * (s - 2) ∈ V}
  have qa : U ⊆ V := fun s hs => by simpa using hs 1 ⟨zero_le_one, le_rfl⟩
  have qb : IsOpen U := by
    rw [isOpen_iff_mem_nhds]; intro s hs
    have qn : IsCompact ((fun t : ℝ => (2 : ℂ) + (t : ℂ) * (s - 2)) '' Set.Icc 0 1) :=
      isCompact_Icc.image (continuous_const.add (continuous_ofReal.mul continuous_const))
    rcases qn.exists_thickening_subset_open qg
      (by rintro _ ⟨t, ht, rfl⟩; exact hs t ht) with ⟨δ, hδ, qB⟩
    filter_upwards [ball_mem_nhds s hδ] with w hw t ht
    refine qB (Metric.mem_thickening_iff.mpr ⟨(2 : ℂ) + (t : ℂ) * (s - 2), ⟨t, ht, rfl⟩, ?_⟩)
    rw [dist_eq_norm, show (2 : ℂ) + (t : ℂ) * (w - 2) - (2 + (t : ℂ) * (s - 2)) =
      (t : ℂ) * (w - s) by ring, norm_mul, norm_real, norm_of_nonneg ht.1]
    calc t * ‖w - s‖ ≤ 1 * ‖w - s‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < δ := by rw [one_mul]; simpa [mem_ball, dist_eq_norm] using hw
  have qh : ∀ s ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, (2 : ℂ) + (t : ℂ) * (s - 2) ∈ U := by
    intro s hs t ht u hu
    have qu : t * u ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hu.1, mul_le_one₀ ht.2 hu.1 hu.2⟩
    convert hs (t * u) qu using 1; push_cast; ring
  have qd : ∀ σ : ℝ, (3 : ℝ) / 4 < σ → (σ : ℂ) ∈ U := by
    intro σ hσ t ht
    have heq : (2 : ℂ) + (t : ℂ) * ((σ : ℂ) - 2) = ((2 + t * (σ - 2) : ℝ) : ℂ) := by push_cast; ring
    have qt : (3 : ℝ) / 4 < 2 + t * (σ - 2) := by
      nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_pos.mpr hσ).le]
    rw [heq]; exact ⟨by simpa using qt, me2 qt⟩
  have qc : {s : ℂ | 1 < s.re} ⊆ U := by
    intro s hs t ht; set z : ℂ := 2 + (t : ℂ) * (s - 2); have qo : 1 < z.re := by
      have : z.re = 2 + t * (s.re - 2) := by simp [z]
      have hs' : 1 < s.re := hs
      rw [this]; nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_pos.mpr hs').le]
    exact ⟨by linarith, mea (by linarith)
      (inr (riemannZeta_ne_zero_of_one_le_re qo.le))
      (inr (riemannZeta_ne_zero_of_one_le_re (by simp; linarith)))⟩
  rcases ana qb (qd 2 (by norm_num)) qh
    (fun s hs => (qa hs).2) with ⟨Ψ, qm, qs, qk⟩
  let Ftilde : ℂ → ℂ := fun s => (2 * seqMellin 2 + Ψ s) / s
  have qe : AnalyticOnNhd ℂ Ftilde U := fun s hs => (analyticAt_const.add (qm s hs)).div
    analyticAt_id (fun h => by have := (qa hs).1; rw [h] at this; simp at this; linarith)
  have qf : ∀ s ∈ U, deriv (fun w => w * Ftilde w) s = me1 s := by
    intro s hs; have qv : (fun w => w * Ftilde w) =ᶠ[nhds s] fun w => 2 * seqMellin 2 + Ψ w := by
      filter_upwards [qb.mem_nhds hs] with w hw
      have qw : w ≠ 0 := fun h => by have := (qa hw).1; rw [h] at this; simp at this; linarith
      simp [Ftilde, mul_div_cancel₀ _ qw]
    rw [qv.deriv_eq, deriv_const_add, qk s hs]
  have qp : ∀ s : ℂ, 1 < s.re → Ftilde s = seqMellin s := by
    have qq : Measurable (fun t : ℝ => (a ⌊t⌋₊ : ℝ)) :=
      (measurable_from_nat (f := fun n : ℕ => (a n : ℝ))).comp Nat.measurable_floor
    have ql : ∀ t : ℝ, 1 < t → |(a ⌊t⌋₊ : ℝ)| ≤ 6 * t ^ (1 : ℝ) := fun t ht => by
      rw [rpow_one]; exact le_trans (aba ⌊t⌋₊)
        (mul_le_mul_of_nonneg_left (floor_le (lt_trans one_pos ht).le) (by norm_num))
    let D : ℂ → ℂ := fun w => w * Ftilde w - w * seqMellin w
    have qi : DifferentiableOn ℂ D {w : ℂ | 1 < w.re} := fun w hw => ((differentiableAt_id.mul (qe w
      (qc hw)).differentiableAt).sub (differentiableAt_id.mul (meh qq (by norm_num) ql
      hw).2.2.differentiableAt) ).differentiableWithinAt
    have qj : ∀ w : ℂ, 1 < w.re → deriv D w = 0 := by
      intro w hw
      have qr : w ≠ 1 := fun h => by rw [h] at hw; simp at hw
      have qx : DifferentiableAt ℂ (fun y : ℂ => y * Ftilde y) w :=
        differentiableAt_id.fun_mul (qe w (qc hw)).differentiableAt
      have qy : DifferentiableAt ℂ (fun y : ℂ => y * seqMellin y) w := differentiableAt_id.fun_mul
        (meh qq (by norm_num) ql hw).2.2.differentiableAt
      change deriv (fun y => y * Ftilde y - y * seqMellin y) w = 0
      rw [deriv_fun_sub qx qy, qf w (qc hw), sel hw, mee qr, sub_self]
    have qz : D 2 = 0 := by simp [D, Ftilde, qs]
    intro s hs
    have qA : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
    have heq := (isOpen_lt continuous_const continuous_re).is_const_of_deriv_eq_zero
      (convex_halfSpace_gt reCLM.isLinear 1).isPreconnected
      qi (fun w hw => qj w hw) hs (by norm_num : (1 : ℝ) < (2 : ℂ).re); rw [qz] at heq
    exact mul_left_cancel₀ qA (sub_eq_zero.mp heq)
  exact ⟨U, Ftilde, qb, qd, qc, fun s hs => (qa hs).1, qe, qp, qf⟩

private lemma mei {g : ℝ → ℝ} (qi : Measurable g) (qg : ∀ t : ℝ, 1 < t → 0 ≤ g t) {σ₀ : ℝ} (qj : ∀ σ
  : ℝ, σ₀ < σ → IntegrableOn (fun t : ℝ => (g t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) (Ioi 1)) (k : ℕ) {w
  : ℂ} (hw : σ₀ < w.re) : IntegrableOn (fun t : ℝ => (g t : ℂ) * (-(log t : ℂ)) ^ k * (t : ℂ) ^ (-w
  - 1)) (Ioi 1) ∧ iteratedDeriv k (fun z : ℂ => ∫ t in Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-z - 1))
  w = ∫ t in Ioi (1 : ℝ), (g t : ℂ) * (-(log t : ℂ)) ^ k * (t : ℂ) ^ (-w - 1) := by
  have qa : ∀ (m : ℕ) {η : ℝ}, 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 1 < t → (log t) ^ m ≤ A * t ^ η
    := by
    intro m η hη
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨1, one_pos, fun t ht => ?_⟩
      simp only [pow_zero, one_mul]; exact Real.one_le_rpow ht.le hη.le
    · have qc : (0 : ℝ) < (m : ℝ) := by positivity
      refine ⟨((m : ℝ) / η) ^ m, by positivity, fun t ht => ?_⟩
      have qd : 0 < t := lt_trans one_pos ht
      have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos qd (η / (m : ℝ))); rw [log_rpow qd] at h1
      have h2 : log t ≤ ((m : ℝ) / η) * t ^ (η / (m : ℝ)) := by
        calc log t ≤ t ^ (η / (m : ℝ)) / (η / (m : ℝ)) :=
              (le_div_iff₀ (div_pos hη qc)).mpr (by linarith)
          _ = ((m : ℝ) / η) * t ^ (η / (m : ℝ)) := by field_simp [hη.ne', qc.ne']
      calc (log t) ^ m ≤ (((m : ℝ) / η) * t ^ (η / (m : ℝ))) ^ m :=
            pow_le_pow_left₀ (log_nonneg ht.le) h2 m
        _ = ((m : ℝ) / η) ^ m * t ^ η := by
            rw [mul_pow, ← rpow_natCast (t ^ _), ← rpow_mul qd.le,
              div_mul_cancel₀ _ qc.ne']
  have qf : ∀ (m : ℕ) {z : ℂ}, σ₀ < z.re → IntegrableOn (fun t : ℝ => (g t : ℂ) * (-(log t : ℂ)) ^ m
    * (t : ℂ) ^ (-z - 1)) (Ioi 1) ∧ HasDerivAt (fun u : ℂ => ∫ t in Ioi (1 : ℝ), (g t : ℂ) * (-(log
    t : ℂ)) ^ m * (t : ℂ) ^ (-u - 1)) (∫ t in Ioi (1 : ℝ), (g t : ℂ) * (-(log t : ℂ)) ^ (m + 1) * (t
    : ℂ) ^ (-z - 1)) z := by
    intro m z hz; set ε : ℝ := (z.re - σ₀) / 3
    have hε : 0 < ε := by simp [ε]; linarith
    have qb : IntegrableOn (fun t : ℝ => g t * t ^ (-(σ₀ + ε) - 1)) (Ioi 1) := by
      have hc : IntegrableOn (fun t : ℝ => ‖(g t : ℂ) * (t : ℂ) ^ (-((σ₀ + ε : ℝ) : ℂ) - 1)‖) (Ioi
        1) := (qj (σ₀ + ε) (by linarith)).norm
      refine hc.congr_fun (fun t ht => ?_) measurableSet_Ioi; dsimp only
      have qd : 0 < t := lt_trans one_pos ht
      rw [norm_mul, norm_real, norm_of_nonneg (qg t ht), norm_cpow_eq_rpow_re_of_pos qd]; simp
    have qe : ∀ j : ℕ, ∀ {u : ℂ}, σ₀ + 2 * ε ≤ u.re → IntegrableOn (fun t : ℝ => (g t : ℂ) * (-(log
      t : ℂ)) ^ j * (t : ℂ) ^ (-u - 1)) (Ioi 1) := by
      intro j u hu
      rcases qa j hε with ⟨A, hA, qk⟩
      refine (qb.const_mul A).mono' (((continuous_ofReal.measurable.comp qi).mul
        ((continuous_ofReal.measurable.comp Real.measurable_log).neg.pow_const j)).mul (meo
        _)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have qd : 0 < t := lt_trans one_pos ht
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_real, norm_of_nonneg (qg t ht), norm_real,
        norm_of_nonneg (log_nonneg ht.le), norm_cpow_eq_rpow_re_of_pos qd]
      have qh : (-u - 1).re = -u.re - 1 := by simp
      rw [qh]
      calc g t * log t ^ j * t ^ (-u.re - 1)
          ≤ g t * (A * t ^ ε) * t ^ (-(σ₀ + 2 * ε) - 1) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (qk t ht) (qg t ht))
              (rpow_le_rpow_of_exponent_le ht.le (by linarith))
              (by positivity) (mul_nonneg (qg t ht) (by positivity))
        _ = A * (g t * t ^ (-(σ₀ + ε) - 1)) := by
            rw [show g t * (A * t ^ ε) * t ^ (-(σ₀ + 2 * ε) - 1) =
              A * (g t * (t ^ ε * t ^ (-(σ₀ + 2 * ε) - 1))) by ring, ← rpow_add qd]; congr 3; ring
    rcases qa (m + 1) hε with ⟨A, _, qk⟩
    have ql : σ₀ + 2 * ε ≤ z.re := by simp only [ε]; linarith
    refine ⟨qe m ql, (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (u : ℂ) (t : ℝ) =>
      (g t : ℂ) * (-(log t : ℂ)) ^ m * (t : ℂ) ^ (-u - 1)) (F' := fun (u : ℂ) (t : ℝ) => (g t : ℂ) *
      (-(log t : ℂ)) ^ (m + 1) * (t : ℂ) ^ (-u - 1)) (ball_mem_nhds z hε) (Eventually.of_forall fun
      u => (((continuous_ofReal.measurable.comp qi).mul ((continuous_ofReal.measurable.comp
      Real.measurable_log).neg.pow_const m)).mul (meo _)).aestronglyMeasurable) (qe m ql)
      (((continuous_ofReal.measurable.comp qi).mul ((continuous_ofReal.measurable.comp
      Real.measurable_log).neg.pow_const (m + 1))).mul (meo _)).aestronglyMeasurable (bound := fun
      t => A * (g t * t ^ (-(σ₀ + ε) - 1)))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
          have qd : 0 < t := lt_trans one_pos ht; have qm : σ₀ + 2 * ε < u.re := by
            have : |u.re - z.re| < ε := lt_of_le_of_lt (abs_re_le_norm (u - z))
              (by simpa [mem_ball, dist_eq_norm] using hu)
            rw [abs_lt] at this; simp only [ε] at this ⊢; linarith
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_real, norm_of_nonneg (qg t ht),
            norm_real, norm_of_nonneg (log_nonneg ht.le), norm_cpow_eq_rpow_re_of_pos qd]
          have qh : (-u - 1).re = -u.re - 1 := by simp
          rw [qh]
          calc g t * log t ^ (m + 1) * t ^ (-u.re - 1)
              ≤ g t * (A * t ^ ε) * t ^ (-(σ₀ + 2 * ε) - 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (qk t ht) (qg t ht))
                  (rpow_le_rpow_of_exponent_le ht.le (by linarith))
                  (by positivity) (mul_nonneg (qg t ht) (by positivity))
            _ = A * (g t * t ^ (-(σ₀ + ε) - 1)) := by
                rw [show g t * (A * t ^ ε) * t ^ (-(σ₀ + 2 * ε) - 1) =
                  A * (g t * (t ^ ε * t ^ (-(σ₀ + 2 * ε) - 1))) by ring, ← rpow_add qd]
                congr 3; ring)
        (qb.const_mul A)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u _
          have qd : 0 < t := lt_trans one_pos ht
          have hd := (((hasDerivAt_id u).neg.sub_const 1).const_cpow (inl (ofReal_ne_zero.mpr
            qd.ne'))).const_mul ((g t : ℂ) * (-(log t : ℂ)) ^ m); exact hd.congr_deriv
            (by simp only [Pi.neg_apply, id_eq, pow_succ, ofReal_log qd.le]; ring))).2⟩
  induction k generalizing w with
  | zero =>
    simp only [pow_zero, mul_one, iteratedDeriv_zero]; exact ⟨by simpa using (qf 0 hw).1, by simp⟩
  | succ j ih =>
    refine ⟨(qf (j + 1) hw).1, ?_⟩; rw [iteratedDeriv_succ]
    have qn : iteratedDeriv j (fun z : ℂ => ∫ t in Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-z - 1))
      =ᶠ[nhds w] (fun z : ℂ => ∫ t in Ioi (1 : ℝ), (g t : ℂ) * (-(log t : ℂ)) ^ j * (t : ℂ) ^ (-z -
      1)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hw] with z hz
      exact (ih hz).2
    rw [qn.deriv_eq]; exact (qf j hw).2.deriv

private lemma lam {g : ℝ → ℝ} {C B α N₀ : ℝ} (zr : Measurable g) (hC : 0 ≤ C) (hB : α < B) (q2 : 1 ≤
  N₀) (q6 : ∀ t : ℝ, 1 < t → |g t| ≤ C * t ^ B) (zn : ∀ t : ℝ, N₀ ≤ t → 0 ≤ g t) {U : Set ℂ} {G : ℂ
  → ℂ} (hU : IsOpen U) (qS : ∀ σ : ℝ, α < σ → (σ : ℂ) ∈ U) (q3 : AnalyticOnNhd ℂ G U) (q4 : ∀ s : ℂ,
  B < s.re → G s = ∫ t in Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-s - 1)) : (∀ s : ℂ, α < s.re →
  IntegrableOn (fun t : ℝ => (g t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1)) ∧ AnalyticOnNhd ℂ (fun s :
  ℂ => ∫ t in Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-s - 1)) {s : ℂ | α < s.re} := by
  let gp : ℝ → ℝ := fun t => if N₀ ≤ t then g t else 0
  let g₀ : ℝ → ℝ := fun t => if t < N₀ then g t else 0
  have qd : Measurable gp := Measurable.ite measurableSet_Ici zr measurable_const
  have qk : Measurable g₀ := Measurable.ite measurableSet_Iio zr measurable_const
  have qh : ∀ t : ℝ, g t = g₀ t + gp t := fun t => by
    simp only [g₀, gp]; by_cases h : N₀ ≤ t
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have qa : ∀ t : ℝ, 1 < t → 0 ≤ gp t := fun t _ => by
    simp only [gp]; split_ifs with h
    · exact zn t h
    · exact le_rfl
  have qf : ∀ s : ℂ, IntegrableOn (fun t : ℝ => (g₀ t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1) := by
    intro s; set M₀ : ℝ := C * max 1 (N₀ ^ B) * max 1 (N₀ ^ (-s.re - 1))
    have qN : IntegrableOn (fun t : ℝ => if t < N₀ then M₀ else 0) (Ioi 1) := by
      have h1 : IntegrableOn (fun _t : ℝ => M₀) (Ioo 1 N₀) := integrableOn_const (hs := by simp)
      rw [← integrable_indicator_iff measurableSet_Ioi]
      rw [← integrable_indicator_iff measurableSet_Ioo] at h1
      refine h1.congr (Eventually.of_forall fun t => ?_)
      simp only [indicator, Set.mem_Ioo, Set.mem_Ioi]
      by_cases zp : 1 < t <;> by_cases qF : t < N₀ <;> simp [zp, qF]
    refine qN.mono' ((continuous_ofReal.measurable.comp qk).mul (meo _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have qc : 0 < t := lt_trans one_pos ht; simp only [g₀]
    split_ifs with qF
    · rw [norm_mul, norm_real, norm_eq_abs, norm_cpow_eq_rpow_re_of_pos qc]
      have qs : (-s - 1).re = -s.re - 1 := by simp
      rw [qs]; have q7 : t ^ B ≤ max 1 (N₀ ^ B) := by
        rcases le_or_gt 0 B with hB0 | hBn
        · exact le_trans (rpow_le_rpow qc.le qF.le hB0) (le_max_right _ _)
        · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos ht.le hBn.le) (le_max_left _ _)
      have q8 : t ^ (-s.re - 1) ≤ max 1 (N₀ ^ (-s.re - 1)) := by
        rcases le_or_gt 0 (-s.re - 1) with hp | hn
        · exact le_trans (rpow_le_rpow qc.le qF.le hp) (le_max_right _ _)
        · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos ht.le hn.le) (le_max_left _ _)
      exact mul_le_mul (le_trans (q6 t ht) (mul_le_mul_of_nonneg_left q7 hC)) q8
        (by positivity) (by positivity)
    · simp
  have qg : Differentiable ℂ (fun s : ℂ => ∫ t in Ioi (1 : ℝ), (g₀ t : ℂ) * (t : ℂ) ^ (-s - 1))
    := by
    intro s; set M₁ : ℝ := C * max 1 (N₀ ^ B) * (log N₀ + 1) * max 1 (N₀ ^ (-(s.re - 1) - 1))
    have qN : IntegrableOn (fun t : ℝ => if t < N₀ then M₁ else 0) (Ioi 1) := by
      have h1 : IntegrableOn (fun _t : ℝ => M₁) (Ioo 1 N₀) := integrableOn_const (hs := by simp)
      rw [← integrable_indicator_iff measurableSet_Ioi]
      rw [← integrable_indicator_iff measurableSet_Ioo] at h1
      refine h1.congr (Eventually.of_forall fun t => ?_)
      simp only [indicator, Set.mem_Ioo, Set.mem_Ioi]
      by_cases zp : 1 < t <;> by_cases qF : t < N₀ <;> simp [zp, qF]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (w : ℂ) (t : ℝ) => (g₀ t : ℂ)
      * (t : ℂ) ^ (-w - 1)) (F' := fun (w : ℂ) (t : ℝ) => (g₀ t : ℂ) * (-(log t : ℂ)) * (t : ℂ) ^
      (-w - 1)) (ball_mem_nhds s one_pos) (Eventually.of_forall fun w =>
      ((continuous_ofReal.measurable.comp qk).mul (meo _)).aestronglyMeasurable) (qf s)
      (((continuous_ofReal.measurable.comp qk).mul (continuous_ofReal.measurable.comp
      Real.measurable_log).neg).mul (meo _)).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
        have qc : 0 < t := lt_trans one_pos ht; dsimp only [g₀]
        split_ifs with qF
        · have q9 : s.re - 1 < w.re := by
            have : |w.re - s.re| < 1 := lt_of_le_of_lt (abs_re_le_norm (w - s))
              (by simpa [mem_ball, dist_eq_norm] using hw); rw [abs_lt] at this; linarith
          rw [norm_mul, norm_mul, norm_neg, norm_real, norm_eq_abs, norm_real, norm_of_nonneg
            (log_nonneg ht.le), norm_cpow_eq_rpow_re_of_pos qc]
          have qs : (-w - 1).re = -w.re - 1 := by simp
          rw [qs]; have q7 : t ^ B ≤ max 1 (N₀ ^ B) := by
            rcases le_or_gt 0 B with hp | hn
            · exact le_trans (rpow_le_rpow qc.le qF.le hp) (le_max_right _ _)
            · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos ht.le hn.le) (le_max_left _ _)
          have zs : log t ≤ log N₀ + 1 := by have := log_le_log qc qF.le; linarith
          have q8 : t ^ (-w.re - 1) ≤ max 1 (N₀ ^ (-(s.re - 1) - 1)) := by
            have h1 : t ^ (-w.re - 1) ≤ t ^ (-(s.re - 1) - 1) :=
              rpow_le_rpow_of_exponent_le ht.le (by linarith); refine le_trans h1 ?_
            rcases le_or_gt 0 (-(s.re - 1) - 1) with hp | hn
            · exact le_trans (rpow_le_rpow qc.le qF.le hp) (le_max_right _ _)
            · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos ht.le hn.le) (le_max_left _ _)
          have zI : 0 ≤ log N₀ + 1 := by linarith [log_nonneg q2]
          exact mul_le_mul (mul_le_mul (le_trans (q6 t ht) (mul_le_mul_of_nonneg_left q7 hC)) zs
            (log_nonneg ht.le) (by positivity)) q8 (by positivity) (by positivity)
        · simp)
      qN
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
        have qc : 0 < t := lt_trans one_pos ht
        exact ((((hasDerivAt_id w).neg.sub_const 1).const_cpow
          (inl (ofReal_ne_zero.mpr qc.ne'))).const_mul (g₀ t : ℂ)).congr_deriv
          (by simp only [Pi.neg_apply, id_eq, ofReal_log qc.le]; ring))).2.differentiableAt
  let Gp : ℂ → ℂ := fun s => G s - ∫ t in Ioi (1 : ℝ), (g₀ t : ℂ) * (t : ℂ) ^ (-s - 1)
  have qn : AnalyticOnNhd ℂ Gp U := fun s hs => (q3 s hs).sub ((qg.differentiableOn.analyticOnNhd
    isOpen_univ) s (mem_univ _))
  let qi : Set ℝ := {σ : ℝ | α ≤ σ ∧ ∀ τ : ℝ, σ < τ →
    IntegrableOn (fun t : ℝ => (gp t : ℂ) * (t : ℂ) ^ (-(τ : ℂ) - 1)) (Ioi 1)}
  have qw : B ∈ qi := by
    refine ⟨hB.le, fun τ hτ => ?_⟩; have zt : ∀ t : ℝ, 1 < t → |gp t| ≤ C * t ^ B := fun t ht => by
      simp only [gp]; split_ifs
      · exact q6 t ht
      · rw [abs_zero]; exact mul_nonneg hC (by positivity)
    exact (meh qd hC zt (by simpa using hτ)).1
  have qK : qi.Nonempty := ⟨B, qw⟩; have qo : BddBelow qi := ⟨α, fun _ h => h.1⟩
  set σs : ℝ := sInf qi
  have qp : α ≤ σs := le_csInf qK fun _ h => h.1
  have qO : σs ≤ B := csInf_le qo qw
  have qb : ∀ τ : ℝ, σs < τ → IntegrableOn (fun t : ℝ => (gp t : ℂ) * (t : ℂ) ^ (-(τ : ℂ) - 1)) (Ioi
    1) := by
    intro τ hτ
    rcases (csInf_lt_iff qo qK).mp hτ with ⟨σ₁, qT, zE⟩
    exact qT.2 τ zE
  have qP : ∀ τ : ℝ, σs < τ → Gp (τ : ℂ) = ∫ t in Ioi (1 : ℝ), (gp t : ℂ) * (t : ℂ) ^ (-(τ : ℂ) - 1)
    := by
    have qU : AnalyticOnNhd ℂ (fun w : ℂ => ∫ t in Ioi (1 : ℝ), (gp t : ℂ) * (t : ℂ) ^ (-w - 1)) {w
      : ℂ | σs < w.re} :=
      DifferentiableOn.analyticOnNhd (fun w hw => by
          set qe := (σs + w.re) / 2; have hw' : σs < w.re := hw
          have za : σs < qe ∧ qe < w.re := ⟨by simp [qe]; linarith, by simp [qe]; linarith⟩
          set ε := (w.re - qe) / 2
          have hε : 0 < ε := by simp [ε]; linarith
          have qj : IntegrableOn (fun t : ℝ => gp t * t ^ (-qe - 1)) (Ioi 1) :=
            IntegrableOn.congr_fun (qb qe za.1).norm
              (fun t ht => by
              have qc : 0 < t := lt_trans one_pos ht
              rw [norm_mul, norm_real, norm_of_nonneg (qa t ht),
                norm_cpow_eq_rpow_re_of_pos qc]; simp) measurableSet_Ioi
          exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (z : ℂ) (t : ℝ) => (gp t
            : ℂ) * (t : ℂ) ^ (-z - 1)) (F' := fun (z : ℂ) (t : ℝ) => (gp t : ℂ) * (-(log t : ℂ)) *
            (t : ℂ) ^ (-z - 1)) (ball_mem_nhds w hε) (Eventually.of_forall fun z =>
            ((continuous_ofReal.measurable.comp qd).mul (meo _)).aestronglyMeasurable) ((qb w.re
            hw).norm.mono' ((continuous_ofReal.measurable.comp qd).mul (meo _)).aestronglyMeasurable
              (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                  have qc : 0 < t := lt_trans one_pos ht
                  change ‖(gp t : ℂ) * (t : ℂ) ^ _‖ ≤ ‖(gp t : ℂ) * (t : ℂ) ^ _‖
                  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos qc,
                    norm_cpow_eq_rpow_re_of_pos qc]; simp))
            (((continuous_ofReal.measurable.comp qd).mul (continuous_ofReal.measurable.comp
              Real.measurable_log).neg).mul (meo _)).aestronglyMeasurable
            (bound := fun t => (1 / ε) * (gp t * t ^ (-qe - 1)))
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
              have qc : 0 < t := lt_trans one_pos ht; have zu : qe + ε < z.re := by
                have : |z.re - w.re| < ε := lt_of_le_of_lt (abs_re_le_norm (z - w))
                  (by simpa [mem_ball, dist_eq_norm] using hz)
                rw [abs_lt] at this; simp only [ε] at this ⊢; linarith
              have qx : log t ≤ (1 / ε) * t ^ ε := by
                have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos qc ε); rw [log_rpow qc] at h1
                calc log t ≤ t ^ ε / ε := (le_div_iff₀ hε).mpr (by linarith)
                  _ = (1 / ε) * t ^ ε := by ring
              rw [norm_mul, norm_mul, norm_neg, norm_real, norm_of_nonneg (qa t ht), norm_real,
                norm_of_nonneg (log_nonneg ht.le), norm_cpow_eq_rpow_re_of_pos qc]
              have qs : (-z - 1).re = -z.re - 1 := by simp
              rw [qs]
              calc gp t * log t * t ^ (-z.re - 1)
                  ≤ gp t * ((1 / ε) * t ^ ε) * t ^ (-(qe + ε) - 1) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left qx (qa t ht))
                      (rpow_le_rpow_of_exponent_le ht.le (by linarith))
                      (by positivity) (mul_nonneg (qa t ht) (by positivity))
                _ = (1 / ε) * (gp t * t ^ (-qe - 1)) := by
                    rw [show gp t * ((1 / ε) * t ^ ε) * t ^ (-(qe + ε) - 1) =
                      (1 / ε) * (gp t * (t ^ ε * t ^ (-(qe + ε) - 1))) by ring,
                      ← rpow_add qc]; congr 3; ring)
            (qj.const_mul _)
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
              have qc : 0 < t := lt_trans one_pos ht
              exact ((((hasDerivAt_id z).neg.sub_const 1).const_cpow
                (inl (ofReal_ne_zero.mpr qc.ne'))).const_mul (gp t : ℂ)).congr_deriv
                (by simp only [Pi.neg_apply, id_eq, ofReal_log qc.le]
                    ring))).2.differentiableAt.differentiableWithinAt)
      (isOpen_lt continuous_const continuous_re)
    intro τ hτ; set a₁ : ℝ := min τ (B + 1); set b₁ : ℝ := max τ (B + 1)
    have zv : Set.Icc a₁ b₁ ⊆ {x : ℝ | (x : ℂ) ∈ U ∧ σs < x} := fun x hx => by
      have zq : σs < x := lt_of_lt_of_le (lt_min hτ (by linarith)) hx.1
      exact ⟨qS x (lt_of_le_of_lt qp zq), zq⟩
    let W : Set ℂ := U ∩ {w : ℂ | σs < w.re}
    have qG : IsOpen W := hU.inter (isOpen_lt continuous_const continuous_re)
    have qt : IsPreconnected ((fun x : ℝ => (x : ℂ)) '' Ioi σs) :=
      (isPreconnected_Ioi.image _ continuous_ofReal.continuousOn)
    have ql : (fun x : ℝ => (x : ℂ)) '' Ioi σs ⊆ W := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨qS x (lt_of_le_of_lt qp hx), by simpa using hx⟩
    have qy : σs < B + 1 := by linarith [qO]
    have zw : ((B + 1 : ℝ) : ℂ) ∈ connectedComponentIn W ((B + 1 : ℝ) : ℂ) :=
      mem_connectedComponentIn (ql ⟨B + 1, qy, rfl⟩)
    have qQ : (τ : ℂ) ∈ connectedComponentIn W ((B + 1 : ℝ) : ℂ) :=
      qt.subset_connectedComponentIn ⟨B + 1, qy, rfl⟩ ql ⟨τ, hτ, rfl⟩
    have qV : IsOpen (connectedComponentIn W ((B + 1 : ℝ) : ℂ)) := qG.connectedComponentIn
    have zb : Gp =ᶠ[nhds ((B + 1 : ℝ) : ℂ)] (fun w : ℂ => ∫ t in Ioi (1 : ℝ), (gp t : ℂ) * (t : ℂ) ^
      (-w - 1)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show B < ((B + 1 : ℝ) : ℂ).re by simp)] with w hw
      simp only [Gp, q4 w hw]; have zc : ∀ t : ℝ, 1 < t → |gp t| ≤ C * t ^ B := fun t ht => by
        simp only [gp]; split_ifs
        · exact q6 t ht
        · rw [abs_zero]; exact mul_nonneg hC (by positivity)
      have qW := (meh qd hC zc hw).1; have qX := qf w
      have zd : (∫ t in Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-w - 1)) = (∫ t in Ioi (1 : ℝ), (g₀ t :
        ℂ) * (t : ℂ) ^ (-w - 1)) + ∫ t in Ioi (1 : ℝ), (gp t : ℂ) * (t : ℂ) ^ (-w - 1) := by
        rw [← MeasureTheory.integral_add qX qW]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [qh t]; push_cast; ring
      rw [zd, add_sub_cancel_left]
    have qL : connectedComponentIn W ((B + 1 : ℝ) : ℂ) ⊆ W :=
      connectedComponentIn_subset W ((B + 1 : ℝ) : ℂ)
    have qY : connectedComponentIn W ((B + 1 : ℝ) : ℂ) ⊆ U := fun _ hz => (qL hz).1
    have qZ : connectedComponentIn W ((B + 1 : ℝ) : ℂ) ⊆ {w : ℂ | σs < w.re} :=
      fun _ hz => (qL hz).2
    exact (qn.mono qY).eqOn_of_preconnected_of_eventuallyEq (qU.mono qZ)
      isPreconnected_connectedComponentIn zw zb qQ
  have qz : σs = α := by
    by_contra zH; have zx : α < σs := lt_of_le_of_ne qp (Ne.symm zH)
    rcases Metric.isOpen_iff.mp hU (σs : ℂ) (qS σs zx) with ⟨δ, hδ, q5⟩
    set r : ℝ := min (δ / 4) (σs - α); have hr : 0 < r := lt_min (by linarith) (by linarith)
    set σ₁ : ℝ := σs + r; have qr : closedBall (σ₁ : ℂ) (2 * r) ⊆ U := by
      intro z hz; refine q5 (mem_ball.mpr ?_)
      have h1 : ‖z - (σ₁ : ℂ)‖ ≤ 2 * r := by simpa [mem_closedBall, dist_eq_norm] using hz
      have h2 : ‖(σ₁ : ℂ) - (σs : ℂ)‖ = r := by
        simp only [σ₁]; push_cast; rw [add_sub_cancel_left, norm_real, norm_of_nonneg hr.le]
      have h3 : ‖z - (σs : ℂ)‖ ≤ ‖z - (σ₁ : ℂ)‖ + ‖(σ₁ : ℂ) - (σs : ℂ)‖ := by
        simpa using norm_add_le (z - (σ₁ : ℂ)) ((σ₁ : ℂ) - (σs : ℂ))
      rw [dist_eq_norm]; have : r ≤ δ / 4 := min_le_left _ _; linarith
    let qM : NNReal := ⟨2 * r, by positivity⟩
    have ze : 0 < qM := by exact_mod_cast (show (0 : ℝ) < 2 * r by positivity)
    have zy : HasFPowerSeriesOnBall Gp (FormalMultilinearSeries.ofScalars ℂ fun k => iteratedDeriv k
      Gp (σ₁ : ℂ) / (k.factorial : ℂ)) (σ₁ : ℂ) qM := by
      rcases (qn.mono qr).differentiableOn.hasFPowerSeriesOnBall ze with hfp
      have zf : ∀ k : ℕ, (FormalMultilinearSeries.ofScalars ℂ fun n => iteratedDeriv n Gp (σ₁ : ℂ) /
        (n.factorial : ℂ)) k = (cauchyPowerSeries Gp (σ₁ : ℂ) qM) k := by
        intro k; refine ContinuousMultilinearMap.ext fun v => ?_
        have zg := hfp.factorial_smul (1 : ℂ) k; rw [FormalMultilinearSeries.ofScalars, smul_apply,
          ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, smul_eq_mul]
        have zz : (cauchyPowerSeries Gp (σ₁ : ℂ) qM k) v = (∏ i : Fin k, v i) * (cauchyPowerSeries
          Gp (σ₁ : ℂ) qM k) (fun _ => 1) := by
          have := (cauchyPowerSeries Gp (σ₁ : ℂ) qM k).map_smul_univ v (fun _ => (1 : ℂ))
          simp only [smul_eq_mul, mul_one] at this; exact this
        rw [zz, mul_comm]; congr 1
        rw [iteratedDeriv, ← zg, nsmul_eq_mul]
        have zh : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [zh]
      rwa [show FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n Gp (σ₁ : ℂ) /
        (n.factorial : ℂ)) = cauchyPowerSeries Gp (σ₁ : ℂ) qM from funext zf]
    set y : ℂ := ((-(3 * r / 2) : ℝ) : ℂ); have qR : y ∈ Metric.eball (0 : ℂ) qM := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]; exact_mod_cast (show ‖y‖ < 2 * r by
        simp only [y, norm_real, norm_neg, norm_of_nonneg (by positivity : 0 ≤ 3 * r / 2)]
        linarith)
    have zi : HasSum (fun k : ℕ => (iteratedDeriv k Gp (σ₁ : ℂ) / (k.factorial : ℂ)) * y ^ k) (Gp
      ((σ₁ : ℂ) + y)) := by
      have h := zy.hasSum qR
      refine h.congr_fun fun k => ?_
      rw [FormalMultilinearSeries.ofScalars, smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
        smul_eq_mul]
    have qA : ∀ k : ℕ, (iteratedDeriv k Gp (σ₁ : ℂ) / (k.factorial : ℂ)) * y ^ k = (((∫ t in Ioi (1
      : ℝ), gp t * ((3 * r / 2 * log t) ^ k / (k.factorial : ℝ)) * t ^ (-σ₁ - 1)) : ℝ) : ℂ) := by
      intro k
      have q0 : Gp =ᶠ[nhds (σ₁ : ℂ)] (fun z : ℂ => ∫ t in Ioi (1 : ℝ), (gp t : ℂ) * (t : ℂ) ^ (-z -
        1)) := by
        have qH : AnalyticOnNhd ℂ (fun z : ℂ => ∫ t in Ioi (1 : ℝ), (gp t : ℂ) * (t : ℂ) ^ (-z - 1))
          {z : ℂ | σs < z.re} :=
          DifferentiableOn.analyticOnNhd (fun z hz => by
              set qe := (σs + z.re) / 2; set ε := (z.re - qe) / 2; have hz' : σs < z.re := hz
              have hε : 0 < ε := by simp [ε, qe]; linarith
              have qj : IntegrableOn (fun t : ℝ => gp t * t ^ (-qe - 1)) (Ioi 1) :=
                IntegrableOn.congr_fun (qb qe (by simp [qe]; linarith [hz])).norm
                  (fun t ht => by
                    have qc : 0 < t := lt_trans one_pos ht
                    rw [norm_mul, norm_real, norm_of_nonneg (qa t ht),
                      norm_cpow_eq_rpow_re_of_pos qc]; simp) measurableSet_Ioi
              exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (u : ℂ) (t : ℝ) =>
                (gp t : ℂ) * (t : ℂ) ^ (-u - 1)) (F' := fun (u : ℂ) (t : ℝ) => (gp t : ℂ) * (-(log t
                : ℂ)) * (t : ℂ) ^ (-u - 1)) (ball_mem_nhds z hε) (Eventually.of_forall fun u =>
                ((continuous_ofReal.measurable.comp qd).mul (meo _)).aestronglyMeasurable) ((qb z.re
                hz).norm.mono' ((continuous_ofReal.measurable.comp qd).mul (meo
                _)).aestronglyMeasurable
                  (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                      have qc : 0 < t := lt_trans one_pos ht
                      change ‖(gp t : ℂ) * (t : ℂ) ^ _‖ ≤ ‖(gp t : ℂ) * (t : ℂ) ^ _‖
                      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos qc,
                        norm_cpow_eq_rpow_re_of_pos qc]; simp))
                (((continuous_ofReal.measurable.comp qd).mul (continuous_ofReal.measurable.comp
                  Real.measurable_log).neg).mul (meo _)).aestronglyMeasurable
                (bound := fun t => (1 / ε) * (gp t * t ^ (-qe - 1)))
                (by
                  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
                  have qc : 0 < t := lt_trans one_pos ht; have zA : qe + ε < u.re := by
                    have : |u.re - z.re| < ε := lt_of_le_of_lt (abs_re_le_norm (u - z))
                      (by simpa [mem_ball, dist_eq_norm] using hu)
                    rw [abs_lt] at this; simp only [ε, qe] at this ⊢; linarith
                  have qx : log t ≤ (1 / ε) * t ^ ε := by
                    have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos qc ε); rw [log_rpow qc] at h1
                    calc log t ≤ t ^ ε / ε := (le_div_iff₀ hε).mpr (by linarith)
                      _ = (1 / ε) * t ^ ε := by ring
                  rw [norm_mul, norm_mul, norm_neg, norm_real, norm_of_nonneg (qa t ht), norm_real,
                    norm_of_nonneg (log_nonneg ht.le), norm_cpow_eq_rpow_re_of_pos qc]
                  have qs : (-u - 1).re = -u.re - 1 := by simp
                  rw [qs]
                  calc gp t * log t * t ^ (-u.re - 1)
                      ≤ gp t * ((1 / ε) * t ^ ε) * t ^ (-(qe + ε) - 1) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left qx (qa t ht))
                          (rpow_le_rpow_of_exponent_le ht.le (by linarith))
                          (by positivity) (mul_nonneg (qa t ht) (by positivity))
                    _ = (1 / ε) * (gp t * t ^ (-qe - 1)) := by
                        rw [show gp t * ((1 / ε) * t ^ ε) * t ^ (-(qe + ε) - 1) =
                          (1 / ε) * (gp t * (t ^ ε * t ^ (-(qe + ε) - 1))) by ring,
                          ← rpow_add qc]; congr 3; ring)
                (qj.const_mul _)
                (by
                  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u _
                  have qc : 0 < t := lt_trans one_pos ht
                  exact ((((hasDerivAt_id u).neg.sub_const 1).const_cpow (inl (ofReal_ne_zero.mpr
                    qc.ne'))).const_mul (gp t : ℂ)).congr_deriv
                    (by simp only [Pi.neg_apply, id_eq, ofReal_log qc.le]
                        ring))).2.differentiableAt.differentiableWithinAt)
          (isOpen_lt continuous_const continuous_re)
        set d := min r ((σ₁ - σs) / 2); have qq : 0 < d := lt_min hr (by simp [σ₁]; linarith)
        have qB : ball (σ₁ : ℂ) d ⊆ U ∩ {z : ℂ | σs < z.re} := fun z hz => by
          refine ⟨qr (Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by linarith [min_le_left r ((σ₁ - σs) / 2)]) hz)), ?_⟩
          have : |z.re - σ₁| < d := lt_of_le_of_lt (abs_re_le_norm (z - (σ₁ : ℂ)))
            (by simpa [mem_ball, dist_eq_norm] using hz); rw [abs_lt] at this
          have : d ≤ (σ₁ - σs) / 2 := min_le_right _ _; simp only [Set.mem_ofPred_eq]; linarith
        have heq_ball := (qn.mono (Subset.trans qB Set.inter_subset_left)
          ).eqOn_of_preconnected_of_frequently_eq (qH.mono (Subset.trans qB Set.inter_subset_right))
          (convex_ball (σ₁ : ℂ) d).isPreconnected (Metric.mem_ball_self qq)
          (by
            rw [Filter.frequently_iff]; intro V hV
            rcases mem_nhdsWithin.mp hV with ⟨O, hO, zF, zG⟩
            rcases Metric.isOpen_iff.mp hO _ zF with ⟨η, hη, zo⟩
            set δ' := min (η / 2) (d / 2); have hδ' : 0 < δ' := lt_min (half_pos hη) (half_pos qq)
            refine ⟨((σ₁ + δ' : ℝ) : ℂ), zG ⟨zo (by
              rw [mem_ball, dist_eq_norm]
              have : ((σ₁ + δ' : ℝ) : ℂ) - (σ₁ : ℂ) = (δ' : ℂ) := by push_cast; ring
              rw [this, norm_real, norm_of_nonneg hδ'.le]
              exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)),
              mem_compl_singleton_iff.mpr (by exact_mod_cast (by linarith : σ₁ + δ' ≠ σ₁))⟩,
              qP (σ₁ + δ') (by simp [σ₁]; linarith)⟩)
        exact eventually_of_mem (ball_mem_nhds (σ₁ : ℂ) qq) heq_ball
      have zB := mei qd qa qb k (by simp [σ₁]; linarith : σs < (σ₁ : ℂ).re)
      rw [q0.iteratedDeriv_eq k, zB.2, div_mul_eq_mul_div, mul_div_assoc,
        ← MeasureTheory.integral_mul_const, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have qc : 0 < t := lt_trans one_pos ht; simp only [y]
      rw [ofReal_mul, ofReal_mul, ofReal_div, ofReal_pow,
        ofReal_mul, ofReal_natCast, ofReal_cpow qc.le]
      have zj : (-(log t : ℂ)) ^ k * ((-(3 * r / 2) : ℝ) : ℂ) ^ k = ((3 * r / 2 : ℝ) : ℂ) ^ k * (log
        t : ℂ) ^ k := by
        rw [← mul_pow, ← mul_pow]; congr 1; push_cast; ring
      have zk : (-(σ₁ : ℂ) - 1) = ((-σ₁ - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [zk, mul_pow, ← zj]; ring
    have qu : Summable (fun k : ℕ => ∫ t in Ioi (1 : ℝ), gp t * ((3 * r / 2 * log t) ^ k /
      (k.factorial : ℝ)) * t ^ (-σ₁ - 1)) := by
      have hc : Summable (fun k : ℕ => (((∫ t in Ioi (1 : ℝ), gp t * ((3 * r / 2 * log t) ^ k /
        (k.factorial : ℝ)) * t ^ (-σ₁ - 1)) : ℝ) : ℂ)) := zi.summable.congr qA
      exact Complex.summable_ofReal.mp hc
    set fk : ℕ → ℝ → ℝ := fun k t =>
      gp t * ((3 * r / 2 * log t) ^ k / (k.factorial : ℝ)) * t ^ (-σ₁ - 1)
    have qI : ∀ k : ℕ, IntegrableOn (fk k) (Ioi 1) := by
      intro k; have hc := (mei qd qa qb k (by simp [σ₁]; linarith : σs < (σ₁ : ℂ).re)).1.norm
      have hm := hc.const_mul ((3 * r / 2) ^ k / (k.factorial : ℝ))
      refine IntegrableOn.congr_fun hm (fun t ht => by
        have qc : 0 < t := lt_trans one_pos ht; simp only [fk]
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_real, norm_of_nonneg (qa t ht), norm_real,
          norm_of_nonneg (log_nonneg ht.le), norm_cpow_eq_rpow_re_of_pos qc, mul_pow]
        have qs : (-(σ₁ : ℂ) - 1).re = -σ₁ - 1 := by simp
        rw [qs]; ring) measurableSet_Ioi
    have qC : (∫⁻ t in Ioi (1 : ℝ), ofReal (gp t * t ^ (-(σs - r / 2) - 1))) < ⊤ := by
      have zC : ∀ t : ℝ, 1 < t → ofReal (gp t * t ^ (-(σs - r / 2) - 1)) = ∑' k : ℕ, ofReal (fk k t)
        := by
        intro t ht; have qc : 0 < t := lt_trans one_pos ht
        have qm : HasSum (fun k : ℕ => fk k t) (gp t * t ^ (-(σs - r / 2) - 1)) := by
          have q1 : HasSum (fun k : ℕ => (3 * r / 2 * log t) ^ k / (k.factorial : ℝ)) (Real.exp (3 *
            r /
            2 * log t)) := by
            simpa only [Real.exp_eq_exp_ℝ] using
              NormedSpace.expSeries_div_hasSum_exp (3 * r / 2 * log t)
          have he := (q1.mul_left (gp t)).mul_right (t ^ (-σ₁ - 1))
          have zl : gp t * Real.exp (3 * r / 2 * log t) * t ^ (-σ₁ - 1) = gp t * t ^ (-(σs - r / 2)
            - 1)
            := by
            rw [mul_comm (3 * r / 2), ← rpow_def_of_pos qc, mul_assoc, ← rpow_add qc]
            congr 2; simp only [σ₁]; ring
          rw [← zl]
          exact he.congr_fun fun k => rfl
        have zm : 0 ≤ 3 * r / 2 * log t := mul_nonneg (by positivity) (log_nonneg ht.le)
        rw [← qm.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (mul_nonneg (qa t ht)
          (div_nonneg (pow_nonneg zm k) (Nat.cast_nonneg _))) (rpow_nonneg qc.le _)) qm.summable]
      have qJ : ∀ k : ℕ, AEMeasurable (fun t => ofReal (fk k t)) (volume.restrict (Ioi 1)) := fun
        k => (((qd.mul (((Real.measurable_log.const_mul (3 * r / 2)).pow_const k).div_const
        (k.factorial : ℝ))).mul (measurable_id.pow_const (-σ₁ - 1))).ennreal_ofReal).aemeasurable
      rw [setLIntegral_congr_fun measurableSet_Ioi zC, lintegral_tsum qJ]
      have qv : ∀ k : ℕ, (∫⁻ t in Ioi (1 : ℝ), ofReal (fk k t)) = ofReal (∫ t in Ioi (1 : ℝ), fk k
        t) := fun k => (ofReal_integral_eq_lintegral_ofReal (qI k)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact mul_nonneg (mul_nonneg (qa t ht) (div_nonneg (pow_nonneg
            (mul_nonneg (by positivity) (log_nonneg (Set.mem_Ioi.mp ht).le)) k)
            (Nat.cast_nonneg _))) (rpow_nonneg (lt_trans one_pos ht).le _))).symm
      simp_rw [qv]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (mul_nonneg (qa t ht) (div_nonneg (pow_nonneg (mul_nonneg (by positivity)
        (log_nonneg (Set.mem_Ioi.mp ht).le)) k) (Nat.cast_nonneg _))) (rpow_nonneg (lt_trans one_pos
        ht).le _)) qu]; exact ENNReal.ofReal_lt_top
    have qD : σs - r / 2 ∈ qi := by
      refine ⟨by have : r ≤ σs - α := min_le_right _ _; linarith, fun τ hτ => ?_⟩
      refine ⟨((continuous_ofReal.measurable.comp qd).mul (meo _)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioi
        (Eventually.of_forall fun t ht => ofReal_le_ofReal ?_)) qC
      have qc : 0 < t := lt_trans one_pos ht
      rw [norm_mul, norm_real, norm_of_nonneg (qa t ht), norm_cpow_eq_rpow_re_of_pos qc]
      have qs : (-(τ : ℂ) - 1).re = -τ - 1 := by simp
      rw [qs]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht.le (by linarith)) (qa t ht)
    have := csInf_le qo qD; linarith
  rw [qz] at qb
  have qE : ∀ s : ℂ, α < s.re → IntegrableOn (fun t : ℝ => (g t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1)
    := by
    intro s hs
    have qW : IntegrableOn (fun t : ℝ => (gp t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1) := (qb s.re
      hs).norm.mono' ((continuous_ofReal.measurable.comp qd).mul (meo _)).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have qc : 0 < t := lt_trans one_pos ht
            change ‖(gp t : ℂ) * (t : ℂ) ^ _‖ ≤ ‖(gp t : ℂ) * (t : ℂ) ^ _‖
            rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos qc,
              norm_cpow_eq_rpow_re_of_pos qc]; simp)
    exact ((qf s).add qW).congr_fun
      (fun t _ => by simp only [Pi.add_apply, qh t]; push_cast; ring) measurableSet_Ioi
  refine ⟨qE, DifferentiableOn.analyticOnNhd (fun s hs => ?_)
    (isOpen_lt continuous_const continuous_re)⟩
  have zb : (fun w : ℂ => ∫ t in Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-w - 1)) =ᶠ[nhds s] (fun w :
    ℂ => (∫ t in Ioi (1 : ℝ), (g₀ t : ℂ) * (t : ℂ) ^ (-w - 1)) + ∫ t in Ioi (1 : ℝ), (gp t : ℂ) * (t
    : ℂ) ^ (-w - 1)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with w hw
    have qW : IntegrableOn (fun t : ℝ => (gp t : ℂ) * (t : ℂ) ^ (-w - 1)) (Ioi 1) := (qb w.re
      hw).norm.mono' ((continuous_ofReal.measurable.comp qd).mul (meo _)).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have qc : 0 < t := lt_trans one_pos ht
            change ‖(gp t : ℂ) * (t : ℂ) ^ _‖ ≤ ‖(gp t : ℂ) * (t : ℂ) ^ _‖
            rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos qc,
              norm_cpow_eq_rpow_re_of_pos qc]; simp)
    rw [← MeasureTheory.integral_add (qf w) qW]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [qh t]; push_cast; ring
  set qe := (α + s.re) / 2; set ε := (s.re - qe) / 2; have hs' : α < s.re := hs
  have hε : 0 < ε := by simp [ε, qe]; linarith
  have qj : IntegrableOn (fun t : ℝ => gp t * t ^ (-qe - 1)) (Ioi 1) := IntegrableOn.congr_fun (qb
    qe (by rw [← qz]; simp [qe]; linarith)).norm
      (fun t ht => by
        have qc : 0 < t := lt_trans one_pos ht; rw [norm_mul, norm_real, norm_of_nonneg (qa t ht),
          norm_cpow_eq_rpow_re_of_pos qc]; simp) measurableSet_Ioi
  have zD : DifferentiableAt ℂ (fun w : ℂ => ∫ t in Ioi (1 : ℝ), (gp t : ℂ) * (t : ℂ) ^ (-w - 1)) s
    := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (w : ℂ) (t : ℝ) => (gp t : ℂ) *
    (t : ℂ) ^ (-w - 1)) (F' := fun (w : ℂ) (t : ℝ) => (gp t : ℂ) * (-(log t : ℂ)) * (t : ℂ) ^ (-w -
    1)) (ball_mem_nhds s hε) (Eventually.of_forall fun w => ((continuous_ofReal.measurable.comp
    qd).mul (meo _)).aestronglyMeasurable) ((qb s.re hs).norm.mono'
    ((continuous_ofReal.measurable.comp qd).mul (meo _)).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have qc : 0 < t := lt_trans one_pos ht
            change ‖(gp t : ℂ) * (t : ℂ) ^ _‖ ≤ ‖(gp t : ℂ) * (t : ℂ) ^ _‖
            rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos qc,
              norm_cpow_eq_rpow_re_of_pos qc]; simp))
      (((continuous_ofReal.measurable.comp qd).mul (continuous_ofReal.measurable.comp
        Real.measurable_log).neg).mul (meo _)).aestronglyMeasurable
      (bound := fun t => (1 / ε) * (gp t * t ^ (-qe - 1)))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
        have qc : 0 < t := lt_trans one_pos ht; have q9 : qe + ε < w.re := by
          have : |w.re - s.re| < ε := lt_of_le_of_lt (abs_re_le_norm (w - s))
            (by simpa [mem_ball, dist_eq_norm] using hw)
          rw [abs_lt] at this; simp only [ε, qe] at this ⊢; linarith
        have qx : log t ≤ (1 / ε) * t ^ ε := by
          have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos qc ε); rw [log_rpow qc] at h1
          calc log t ≤ t ^ ε / ε := (le_div_iff₀ hε).mpr (by linarith)
            _ = (1 / ε) * t ^ ε := by ring
        rw [norm_mul, norm_mul, norm_neg, norm_real, norm_of_nonneg (qa t ht), norm_real,
          norm_of_nonneg (log_nonneg ht.le), norm_cpow_eq_rpow_re_of_pos qc]
        have qs : (-w - 1).re = -w.re - 1 := by simp
        rw [qs]
        calc gp t * log t * t ^ (-w.re - 1)
            ≤ gp t * ((1 / ε) * t ^ ε) * t ^ (-(qe + ε) - 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left qx (qa t ht))
                (rpow_le_rpow_of_exponent_le ht.le (by linarith))
                (by positivity) (mul_nonneg (qa t ht) (by positivity))
          _ = (1 / ε) * (gp t * t ^ (-qe - 1)) := by
              rw [show gp t * ((1 / ε) * t ^ ε) * t ^ (-(qe + ε) - 1) =
                (1 / ε) * (gp t * (t ^ ε * t ^ (-(qe + ε) - 1))) by ring,
                ← rpow_add qc]; congr 3; ring)
      (qj.const_mul _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
        have qc : 0 < t := lt_trans one_pos ht
        exact ((((hasDerivAt_id w).neg.sub_const 1).const_cpow
          (inl (ofReal_ne_zero.mpr qc.ne'))).const_mul (gp t : ℂ)).congr_deriv
          (by simp only [Pi.neg_apply, id_eq, ofReal_log qc.le]
              ring))).2.differentiableAt
  exact (((qg s).add zD).congr_of_eventuallyEq zb).differentiableWithinAt

private lemma exu {σ : ℝ} (qy : (3 : ℝ) / 4 < σ) (qz : σ < (1 + zetaZeroSup) / 2) : ∃ s₀ : ℂ, σ <
  s₀.re ∧ s₀.re < 1 ∧ s₀.im ≠ 0 ∧ riemannZeta (2 * s₀ - 1) = 0 ∧ riemannZeta s₀ ≠ 0 := by
  let Z : Set ℝ := {x : ℝ | ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.re = x}
  have qt : 2 * σ - 1 < zetaZeroSup := by linarith
  have qm : Z.Nonempty := by
    by_contra qs; have he : Z = ∅ := Set.not_nonempty_iff_eq_empty.mp qs
    have : zetaZeroSup = 0 := by change sSup Z = 0; rw [he, Real.sSup_empty]
    linarith [zetaZeroSup_mem_Icc.1]
  rcases exists_lt_of_lt_csSup qm qt with ⟨_, ⟨ρ, qj, qq, qr, rfl⟩, hρ_gt⟩
  have qg : ρ.im ≠ 0 := fun hi => by
    have heq : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simpa using hi); rw [heq] at qj
    exact (riemannZeta_neg_on_unit_interval ρ.re qq qr).2 qj
  let qa : ℕ → ℂ := fun j => 1 - (1 - ρ) / (2 : ℂ) ^ j
  have qb : ∀ j : ℕ, 2 * qa (j + 1) - 1 = qa j := fun j => by
    simp only [qa, pow_succ]; field_simp; ring
  have qc : Tendsto qa atTop (nhds 1) := by
    have h0 : Tendsto (fun j : ℕ => (1 - ρ) * ((1 / 2 : ℂ) ^ j)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)).const_mul (1 - ρ)
    simpa [qa, div_eq_mul_inv, inv_pow] using tendsto_const_nhds.sub h0
  have qd : ∀ j : ℕ, qa j ≠ 1 := fun j h => by
    have : (1 - ρ) / (2 : ℂ) ^ j = 0 := by linear_combination -h
    have qn : 1 - ρ = 0 := (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero j (by norm_num))
    have : ρ.re = 1 := by have := congr_arg Complex.re qn; simp at this; linarith
    linarith
  have qh : ∀ᶠ j : ℕ in atTop, riemannZeta (qa j) ≠ 0 := by
    have ht : Tendsto qa atTop (nhdsWithin 1 {(1 : ℂ)}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr ⟨qc, Eventually.of_forall qd⟩
    exact ht.eventually ((riemannZeta_residue_one.eventually_ne one_ne_zero).mono
      fun z hz (h0 : riemannZeta z = 0) => hz (by rw [h0, mul_zero]))
  rcases qh.exists with ⟨J, hJ⟩
  have qo : ∃ k : ℕ, riemannZeta (qa k) ≠ 0 := ⟨J, hJ⟩; set k := Nat.find qo
  have qf : riemannZeta (qa k) ≠ 0 := Nat.find_spec qo
  have qe : 0 < k := Nat.pos_of_ne_zero fun h0 => qf (by simpa [qa, h0] using qj)
  have qi : riemannZeta (qa (k - 1)) = 0 := by
    by_contra qA; exact Nat.find_min qo (Nat.sub_lt qe one_pos) qA
  refine ⟨qa k, ?_, ?_, ?_, ?_, qf⟩
  · have qp : (qa k).re = 1 - (1 - ρ.re) / (2 : ℝ) ^ k := by
      have qk : ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
      simp only [qa, qk, Complex.sub_re, Complex.one_re, Complex.div_ofReal_re]
    have qu : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two qe
    have qv : (1 - ρ.re) / (2 : ℝ) ^ k ≤ (1 - ρ.re) / 2 :=
      div_le_div_of_nonneg_left (by linarith) two_pos qu; rw [qp]; linarith
  · have qp : (qa k).re = 1 - (1 - ρ.re) / (2 : ℝ) ^ k := by
      have qk : ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
      simp only [qa, qk, Complex.sub_re, Complex.one_re, Complex.div_ofReal_re]
    have qw : 0 < (1 - ρ.re) / (2 : ℝ) ^ k := div_pos (by linarith) (by positivity)
    rw [qp]; linarith
  · have qx : (qa k).im = ρ.im / (2 : ℝ) ^ k := by
      have qk : ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
      simp only [qa, qk, Complex.sub_im, Complex.one_im, Complex.div_ofReal_im,
        zero_sub, neg_div, neg_neg]
    rw [qx]; exact div_ne_zero qg (by positivity)
  · have ql : k = (k - 1) + 1 := (Nat.sub_add_cancel qe).symm
    rw [ql, qb]; exact qi

theorem a_offCritical_oscillation (hΘ : (1 : ℝ) / 2 < zetaZeroSup) (σ : ℝ)
    (hσ : σ < (1 + zetaZeroSup) / 2) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ (n : ℝ) ^ σ < (a n : ℝ)} ∧
      Set.Infinite {n : ℕ | 1 ≤ n ∧ (a n : ℝ) < -(n : ℝ) ^ σ} := by
  set σ₁ : ℝ := max σ ((3 / 4 + (1 + zetaZeroSup) / 2) / 2)
  have qb : (3 : ℝ) / 4 < σ₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have qq : σ₁ < (1 + zetaZeroSup) / 2 := max_lt hσ (by linarith)
  have qO : σ ≤ σ₁ := le_max_left _ _
  have qa : σ₁ < 1 := by linarith [zetaZeroSup_mem_Icc.2]
  have qg : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → Set.Infinite {n : ℕ | 1 ≤ n ∧ (n : ℝ) ^ σ₁ < sgn *
    (a n : ℝ)} := by
    intro sgn zk; by_contra zA
    rcases (Finite.bddAbove (Set.not_infinite.mp zA)) with ⟨M, hM⟩
    set N₀ : ℕ := max M 1 + 1
    let g : ℝ → ℝ := fun t => t ^ σ₁ - sgn * (a ⌊t⌋₊ : ℝ)
    have zF : Measurable g := (measurable_id.pow_const σ₁).sub (measurable_const.mul
      ((measurable_from_nat (f := fun n => (a n : ℝ))).comp Nat.measurable_floor))
    have zG : ∀ t : ℝ, 1 < t → |g t| ≤ 7 * t ^ (1 : ℝ) := by
      intro t ht
      have q3 : |sgn| = 1 := by rcases zk with rfl | rfl <;> norm_num
      have h1 : |t ^ σ₁| ≤ t ^ (1 : ℝ) := by
        rw [abs_of_nonneg (by positivity)]; exact rpow_le_rpow_of_exponent_le ht.le qa.le
      have h2 : |sgn * (a ⌊t⌋₊ : ℝ)| ≤ 6 * t ^ (1 : ℝ) := by
        rw [abs_mul, q3, one_mul, rpow_one]; exact le_trans (aba ⌊t⌋₊)
          (mul_le_mul_of_nonneg_left (floor_le (lt_trans one_pos ht).le) (by norm_num))
      calc |g t| ≤ |t ^ σ₁| + |sgn * (a ⌊t⌋₊ : ℝ)| := abs_sub _ _
        _ ≤ 7 * t ^ (1 : ℝ) := by linarith
    have zo : ∀ t : ℝ, (N₀ : ℝ) ≤ t → 0 ≤ g t := by
      intro t ht; have zp : N₀ ≤ ⌊t⌋₊ := le_floor ht
      have zq : 1 ≤ ⌊t⌋₊ := by omega
      have zY : sgn * (a ⌊t⌋₊ : ℝ) ≤ (⌊t⌋₊ : ℝ) ^ σ₁ := by
        by_contra zV; have := hM ⟨zq, lt_of_not_ge zV⟩; omega
      have zH : (⌊t⌋₊ : ℝ) ^ σ₁ ≤ t ^ σ₁ := rpow_le_rpow (Nat.cast_nonneg _) (floor_le (le_trans
        (Nat.cast_nonneg N₀) ht)) (by linarith); simp only [g]; linarith
    rcases ser with
      ⟨U, Ftilde, qI, qJ, _, _, zf, qM, _⟩
    let W : Set ℂ := U ∩ {s : ℂ | σ₁ < s.re}
    let G : ℂ → ℂ := fun s => 1 / (s - (σ₁ : ℂ)) - (sgn : ℂ) * Ftilde s
    have q4 : AnalyticOnNhd ℂ G W := fun s hs =>
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (fun h => by
          change s - (σ₁ : ℂ) = 0 at h
          have qP : (s - (σ₁ : ℂ)).re = 0 := by rw [h]; rfl
          have zC : σ₁ < s.re := hs.2
          simp only [Complex.sub_re, ofReal_re] at qP; linarith)).sub
        (analyticAt_const.mul (zf s hs.1))
    have qK : ∀ s : ℂ, 1 < s.re → G s = ∫ t in Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      intro s hs
      have qv : IntegrableOn (fun t : ℝ => ((t ^ σ₁ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1) := (meh
        (g := fun t : ℝ => t ^ σ₁) (C := 1) (α := σ₁) ((measurable_id.pow_const σ₁)) zero_le_one
        (fun t ht => by rw [abs_of_nonneg (rpow_nonneg (lt_trans one_pos ht).le _), one_mul])
        (by linarith)).1
      have qQ : IntegrableOn (fun t : ℝ => (a ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1) :=
        by simpa using (meh (g := fun t : ℝ => (a ⌊t⌋₊ : ℝ)) (C :=
          6) (α := 1)
          ((measurable_from_nat (f := fun n : ℕ => (a n : ℝ))).comp Nat.measurable_floor)
          (by norm_num)
          (fun t ht => by
            rw [rpow_one]; exact le_trans (aba ⌊t⌋₊)
              (mul_le_mul_of_nonneg_left (floor_le (lt_trans one_pos ht).le) (by norm_num)))
          hs).1
      have qw : ∫ t in Ioi (1 : ℝ), ((t ^ σ₁ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) = 1 / (s - (σ₁ : ℂ))
        := by
        have qR : EqOn (fun t : ℝ => ((t ^ σ₁ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
            (fun t : ℝ => (t : ℂ) ^ ((σ₁ : ℂ) - s - 1)) (Ioi 1) := fun t ht => by
          have zn : 0 < t := lt_trans one_pos ht; dsimp only; rw [ofReal_cpow zn.le, ← cpow_add _ _
            (ofReal_ne_zero.mpr zn.ne')]; congr 1; ring
        rw [setIntegral_congr_fun measurableSet_Ioi qR,
          integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
        simp only [ofReal_one, one_cpow, neg_div]
        rw [show (σ₁ : ℂ) - s - 1 + 1 = -(s - (σ₁ : ℂ)) by ring, div_neg, neg_neg]
      simp only [G, qM s hs, seqMellin, ← qw, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_sub qv (qQ.const_mul _)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp [g]; ring
    have qF := (lam zF (by norm_num) qa (by exact_mod_cast (by omega : 1 ≤ N₀)) zG zo (qI.inter
      (isOpen_lt continuous_const continuous_re)) (fun τ hτ =>
      ⟨qJ τ (lt_trans qb hτ), by simpa using hτ⟩) q4 qK).2; let qx : ℂ → ℂ := fun s => (sgn : ℂ) *
      (1 / (s - (σ₁ : ℂ)) - ∫ t in Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-s - 1))
    have qy : AnalyticOnNhd ℂ qx {s : ℂ | σ₁ < s.re} := fun s hs =>
      analyticAt_const.mul ((analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (fun h => by
          change s - (σ₁ : ℂ) = 0 at h
          have : s.re - σ₁ = 0 := by simpa using congr_arg Complex.re h
          have hs' : σ₁ < s.re := hs; linarith)
        ).sub (qF s hs))
    let Φext : ℂ → ℂ := deriv (fun w => w * qx w)
    have qh : AnalyticOnNhd ℂ Φext {s : ℂ | σ₁ < s.re} := fun s hs =>
      (analyticAt_id.mul (qy s hs)).deriv
    have ql : ∀ s : ℂ, 1 < s.re → Φext s = me1 s := by
      intro s hs; have zI : (fun w => w * qx w) =ᶠ[nhds s] fun w => w * seqMellin w := by
        filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with w hw
        have zC : (sgn : ℂ) * (sgn : ℂ) = 1 := by rcases zk with rfl | rfl <;> norm_num
        have qS : (sgn : ℂ) * (1 / (w - (σ₁ : ℂ)) - G w) = seqMellin w := by
          dsimp only [G]; rw [qM w hw]; linear_combination seqMellin w * zC
        dsimp only [qx]; rw [← qK w hw, qS]
      have q3 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
      change deriv (fun w => w * qx w) s = _; rw [zI.deriv_eq, sel hs, mee q3]
    rcases exu qb qq with
      ⟨s₀, qe, q2, qD, qp, qE⟩
    let P : Set ℂ := {s : ℂ | s ≠ 1 ∧ (riemannZeta s = 0 ∨ riemannZeta (2 * s - 1) = 0)}
    have qr : IsClosed P := by
      have zD : IsClosed riemannZetaZeros := isClosed_riemannZetaZeros
      have zJ : IsClosed ((fun s : ℂ => 2 * s - 1) ⁻¹' riemannZetaZeros) :=
        zD.preimage ((continuous_const.mul continuous_id).sub continuous_const)
      have heq : P = riemannZetaZeros ∪ (fun s : ℂ => 2 * s - 1) ⁻¹' riemannZetaZeros := by
        ext s
        simp only [P, Set.mem_union, Set.mem_preimage, mem_riemannZetaZeros]; constructor
        · exact And.right
        · intro h; refine ⟨?_, h⟩
          rintro rfl
          have h1 : riemannZeta 1 ≠ 0 := riemannZeta_one_ne_zero
          rcases h with h | h
          · exact h1 h
          · norm_num at h; exact h1 h
      rw [heq]; exact zD.union zJ
    let Ω : Set ℂ := {s : ℂ | σ₁ < s.re} \ P
    have q5 : IsOpen Ω := (isOpen_lt continuous_const continuous_re).sdiff qr
    have qz : (P ∩ {s : ℂ | σ₁ < s.re}).Countable := by
      have qA : IsDiscrete riemannZetaZeros := isDiscrete_riemannZetaZeros
      have qT : Function.Injective (fun s : ℂ => (2 : ℂ) * s - 1) := fun a b h => by
        linear_combination (1 / 2 : ℂ) * h
      have qU : IsDiscrete ((fun s : ℂ => (2 : ℂ) * s - 1) ⁻¹' riemannZetaZeros) := by
        rw [isDiscrete_iff_nhdsNE]; intro x hx; have zK : (2 : ℂ) * x - 1 ∈ riemannZetaZeros := hx
        have zL : Disjoint (nhdsWithin (2 * x - 1) {2 * x - 1}ᶜ) (Filter.principal riemannZetaZeros)
          := disjoint_iff.mpr (isDiscrete_iff_nhdsNE.mp qA _ zK)
        rcases mem_nhdsWithin.mp (Filter.disjoint_principal_right.mp zL) with ⟨O, hO, zS, zg⟩
        rcases Metric.mem_nhds_iff.mp (hO.mem_nhds zS) with ⟨ε, hε, zh⟩
        refine disjoint_iff.mp (Filter.disjoint_principal_right.mpr (mem_nhdsWithin.mpr ?_))
        refine ⟨ball x (ε / 2), isOpen_ball, Metric.mem_ball_self (half_pos hε),
          fun y ⟨hy, hyx⟩ hyz => ?_⟩; refine zg ⟨zh ?_, fun h => hyx (qT h)⟩ hyz
        rw [mem_ball, dist_eq_norm] at hy ⊢
        rw [show (2 * y - 1) - (2 * x - 1) = 2 * (y - x) by ring, norm_mul, Complex.norm_ofNat]
        linarith
      have qd : ∀ {A : Set ℂ}, IsDiscrete A → A.Countable := fun {A} hd => by
        have q6 : ∀ x : A, ∃ u : Set ℂ, IsOpen u ∧ u ∩ A = {x.1} :=
          fun x => (isDiscrete_iff_forall_mem_exists_isOpen.mp hd) x.1 x.2
        have hB := TopologicalSpace.isBasis_countableBasis ℂ
        choose u hu hux using q6
        have zr : ∀ x : A, ∃ b ∈ TopologicalSpace.countableBasis ℂ, x.1 ∈ b ∧ b ⊆ u x :=
          fun x => hB.mem_nhds_iff.mp ((hu x).mem_nhds (((hux x).symm.subset rfl).1))
        choose b hb hxb hbu using zr
        have qT : Function.Injective (fun x : A => (⟨b x, hb x⟩ : TopologicalSpace.countableBasis
          ℂ)) := by
          intro x₁ x₂ heq; have q7 : b x₁ = b x₂ := Subtype.ext_iff.mp heq
          have zE : x₂.1 ∈ u x₁ ∩ A := ⟨hbu x₁ (q7 ▸ hxb x₂), x₂.2⟩
          rw [hux x₁, Set.mem_singleton_iff] at zE; exact Subtype.ext zE.symm
        have zZ : Countable (TopologicalSpace.countableBasis ℂ) :=
          (TopologicalSpace.countable_countableBasis ℂ).to_subtype
        exact Set.countable_coe_iff.mp (Function.Injective.countable qT)
      have h1 : riemannZetaZeros.Countable := qd qA
      have h2 : ((fun s : ℂ => (2 : ℂ) * s - 1) ⁻¹' riemannZetaZeros).Countable := qd qU
      refine (h1.union h2).mono fun s hs => ?_
      exact hs.1.2
    have qB : IsPreconnected Ω := by
      intro U₁ U₂ zl zm zB ⟨x₁, qj, q0⟩ ⟨x₂, qk, q1⟩
      by_contra q8; have hdisj' : Disjoint (Ω ∩ U₁) (Ω ∩ U₂) :=
        Set.disjoint_left.mpr fun z h1 h2 => q8 ⟨z, h1.1, h1.2, h2.2⟩
      set qL : ℝ := (σ₁ + min x₁.re x₂.re) / 2; have z0 : σ₁ < qL := by
        have h1' : σ₁ < x₁.re := qj.1; have h2' : σ₁ < x₂.re := qk.1
        simp only [qL]; linarith [lt_min h1' h2']
      let q9 : Set ℝ := {y : ℝ | (∃ t ∈ Set.Icc (0 : ℝ) 1, x₁ + (t : ℂ) * ((2 + (y : ℂ) * I) - x₁) ∈
        P ∩ {s : ℂ | σ₁ < s.re}) ∨ (∃ t ∈ Set.Icc (0 : ℝ) 1, x₂ + (t : ℂ) * ((2 + (y : ℂ) * I) - x₂)
        ∈ P ∩ {s : ℂ | σ₁ < s.re})}
      have qf : ∀ x : ℂ, x ∉ P → {y : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, x + (t : ℂ) * ((2 + (y : ℂ) * I)
        - x) ∈ P ∩ {s : ℂ | σ₁ < s.re}}.Countable := by
        intro x zX
        have qS : {y : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, x + (t : ℂ) * ((2 + (y : ℂ) * I) - x) ∈ P ∩ {s :
          ℂ | σ₁ < s.re}} ⊆ (fun p : ℂ => x.im + (2 - x.re) * (p.im - x.im) / (p.re - x.re)) '' (P ∩
          {s : ℂ | σ₁ < s.re}) := by
          intro y ⟨t, ht, hp⟩
          have zn : 0 < t := lt_of_le_of_ne ht.1 fun h => zX (by simpa [← h] using hp.1)
          set p : ℂ := x + (t : ℂ) * ((2 + (y : ℂ) * I) - x)
          have za : p.re - x.re = t * (2 - x.re) := by simp [p]
          have zs : p.im - x.im = t * (y - x.im) := by simp [p]
          have zb : x.re ≠ 2 := fun h => by
            have zt : p.re = 2 := by linarith [show p.re - x.re = 0 by rw [za, h]; ring]
            rcases hp.1.2 with hz | hz
            · exact riemannZeta_ne_zero_of_one_le_re (by linarith) hz
            · exact riemannZeta_ne_zero_of_one_le_re (by simp [zt]; norm_num) hz
          refine ⟨p, hp, ?_⟩
          dsimp only; rw [za, zs]; field_simp [zn.ne', sub_ne_zero.mpr zb.symm]; ring
        exact (qz.image _).mono qS
      have qm : q9.Countable := (qf x₁ qj.2).union (qf x₂ qk.2)
      have qs : ¬ (univ : Set ℝ).Countable := Cardinal.not_countable_real
      have zc : ∃ y : ℝ, y ∉ q9 := by
        by_contra zW; exact qs (qm.mono fun y _ => by by_contra hy; exact zW ⟨y, hy⟩)
      rcases zc with ⟨y₀, qN⟩
      set m₀ : ℂ := 2 + (y₀ : ℂ) * I
      let γ₁ : ℝ → ℂ := fun t => x₁ + (t : ℂ) * (m₀ - x₁)
      let γ₂ : ℝ → ℂ := fun t => x₂ + (t : ℂ) * (m₀ - x₂)
      have qV : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t ∈ Ω := fun t ht => by
        have qP : σ₁ < (γ₁ t).re := by
          have : (γ₁ t).re = (1 - t) * x₁.re + t * 2 := by simp [γ₁, m₀]; ring
          have hx1' : σ₁ < x₁.re := qj.1; rw [this]
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · linarith [qa]
          · have h1 : (1 - t) * σ₁ < (1 - t) * x₁.re := mul_lt_mul_of_pos_left hx1' (by linarith)
            have h2 : t * σ₁ ≤ t * 2 := mul_le_mul_of_nonneg_left (by linarith [qa]) ht.1; linarith
        exact ⟨qP, fun hp => qN (inl ⟨t, ht, hp, qP⟩)⟩
      have qW : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₂ t ∈ Ω := fun t ht => by
        have qP : σ₁ < (γ₂ t).re := by
          have : (γ₂ t).re = (1 - t) * x₂.re + t * 2 := by simp [γ₂, m₀]; ring
          have hx2' : σ₁ < x₂.re := qk.1; rw [this]
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · linarith [qa]
          · have h1 : (1 - t) * σ₁ < (1 - t) * x₂.re := mul_lt_mul_of_pos_left hx2' (by linarith)
            have h2 : t * σ₁ ≤ t * 2 := mul_le_mul_of_nonneg_left (by linarith [qa]) ht.1; linarith
        exact ⟨qP, fun hp => qN (inr ⟨t, ht, hp, qP⟩)⟩
      have zd : IsPreconnected (γ₁ '' Set.Icc 0 1 ∪ γ₂ '' Set.Icc 0 1) :=
        (isPreconnected_Icc.image _ (continuous_const.add (continuous_ofReal.mul
          continuous_const)).continuousOn).union' ⟨m₀, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ₁]⟩,
          ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ₂]⟩⟩ (isPreconnected_Icc.image _
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn)
      have qC : γ₁ '' Set.Icc 0 1 ∪ γ₂ '' Set.Icc 0 1 ⊆ Ω := by
        rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact qV t ht
        · exact qW t ht
      rcases zd U₁ U₂ zl zm (Subset.trans qC zB)
        ⟨x₁, inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ₁]⟩, q0⟩
        ⟨x₂, inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ₂]⟩, q1⟩ with ⟨z, hz, zT, zU⟩
      exact Set.disjoint_left.mp hdisj' ⟨qC hz, zT⟩ ⟨qC hz, zU⟩
    have zu : (2 : ℂ) ∈ Ω := ⟨by simp; linarith, fun h => by
      rcases h.2 with hz | hz
      · exact riemannZeta_ne_zero_of_one_le_re (by norm_num) hz
      · exact riemannZeta_ne_zero_of_one_le_re (by norm_num) hz⟩
    have qG : AnalyticOnNhd ℂ me1 Ω := fun s hs => mea (lt_trans qb hs.1) ((Classical.em (s =
      1)).imp_right fun h1 hz => hs.2 ⟨h1, inl hz⟩) ((Classical.em (s = 1)).imp_right fun h1 hz =>
      hs.2 ⟨h1, inr hz⟩)
    have qX : EqOn Φext me1 Ω := (qh.mono Set.sdiff_subset).eqOn_of_preconnected_of_eventuallyEq qG
      qB zu (eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)) ql)
    have qc : s₀ ≠ 1 := fun h => qD (by rw [h]; simp)
    have qn : 2 * s₀ - 1 ≠ 1 := fun h => qc (by linear_combination (1 / 2 : ℂ) * h)
    rcases lo5 qn qp with ⟨q, zi, qZ, zj⟩
    have qo : Tendsto (fun s : ℂ => (s - s₀) * Φext s) (nhdsWithin s₀ {s₀}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun s : ℂ => (s - s₀) * Φext s) s₀ :=
        (continuous_id.sub continuous_const).continuousAt.mul (qh s₀ qe).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    set m₀ : ℕ := (analyticOrderAt riemannZeta (2 * s₀ - 1)).toNat
    have qt : AnalyticAt ℂ (fun s : ℂ => deriv riemannZeta s / riemannZeta s - 2 * q (2 * s - 1) + 2
      * (deriv riemannZeta (4 * s - 2) / riemannZeta (4 * s - 2)) + ho s) s₀ := by
      have zM := (analyticOn_riemannZeta s₀ qc).deriv.div (analyticOn_riemannZeta s₀ qc) qE
      have zN : AnalyticAt ℂ (fun s : ℂ => 2 * q (2 * s - 1)) s₀ := analyticAt_const.mul
        (AnalyticAt.comp (g := q) (f := fun s : ℂ => 2 * s - 1) zi ((analyticAt_const.fun_mul
        analyticAt_id).fun_sub analyticAt_const))
      have zv : 1 < (4 * s₀ - 2).re := by simp; linarith [lt_trans qb qe]
      have ze : 4 * s₀ - 2 ≠ 1 := fun h => by have := congr_arg Complex.re h; simp at this; linarith
      have zO : AnalyticAt ℂ (fun s : ℂ => 2 * (deriv riemannZeta (4 * s - 2) / riemannZeta (4 * s -
        2))) s₀ := by
          have zP : AnalyticAt ℂ (fun w : ℂ => (4 : ℂ) * w - 2) s₀ :=
            (analyticAt_const.fun_mul analyticAt_id).fun_sub analyticAt_const
          have hq : AnalyticAt ℂ (fun z : ℂ => deriv riemannZeta z / riemannZeta z) ((4 : ℂ) * s₀ -
            2) := (analyticOn_riemannZeta _ ze).deriv.fun_div (analyticOn_riemannZeta _ ze)
            (riemannZeta_ne_zero_of_one_le_re zv.le)
          exact analyticAt_const.fun_mul (hq.comp_of_eq zP rfl)
      exact ((zM.sub zN).add zO).add (hoa s₀ (by simp; linarith [lt_trans qb qe]))
    have qu : ∀ᶠ s in nhdsWithin s₀ {s₀}ᶜ, (s - s₀) * Φext s = -(m₀ : ℂ) + (s - s₀) * (deriv
      riemannZeta s / riemannZeta s - 2 * q (2 * s - 1) + 2 * (deriv riemannZeta (4 * s - 2) /
      riemannZeta (4 * s - 2)) + ho s) := by
      have qi : Tendsto (fun s : ℂ => 2 * s - 1) (nhdsWithin s₀ {s₀}ᶜ) (nhdsWithin (2 * s₀ - 1) {2 *
        s₀ - 1}ᶜ) := tendsto_nhdsWithin_iff.mpr ⟨(((continuous_const.mul continuous_id).sub
        continuous_const).continuousAt.tendsto ).mono_left nhdsWithin_le_nhds, eventually_of_mem
        self_mem_nhdsWithin fun s (hs : s ≠ s₀) h => hs
        (by rw [Set.mem_singleton_iff] at h; linear_combination (1 / 2 : ℂ) * h)⟩
      have zw : ∀ᶠ s in nhdsWithin s₀ {s₀}ᶜ, riemannZeta s ≠ 0 :=
        nhdsWithin_le_nhds ((analyticOn_riemannZeta s₀ qc).continuousAt.eventually_ne qE)
      have zx : ∀ᶠ s in nhdsWithin s₀ {s₀}ᶜ, riemannZeta (2 * s - 1) ≠ 0 := qi.eventually
        (Filter.disjoint_principal_right.mp (disjoint_iff.mpr (isDiscrete_iff_nhdsNE.mp
        isDiscrete_riemannZetaZeros (2 * s₀ - 1) qp)))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_lt continuous_const
        continuous_re).mem_nhds qe), nhdsWithin_le_nhds (isOpen_ne.mem_nhds qc),
        zw, zx, qi.eventually zj] with s hss₀ hsre q3 h1 h2 hqe
      have zy : s ∈ Ω := ⟨hsre, fun hp => hp.2.elim h1 h2⟩
      have zz : s - s₀ ≠ 0 := sub_ne_zero.mpr hss₀; rw [qX zy, mee q3]
      simp only [me, hqe, m₀, show (2 * s - 1) - (2 * s₀ - 1) = 2 * (s - s₀) by ring]
      field_simp [zz]; ring
    have qH : Tendsto (fun s : ℂ => (s - s₀) * Φext s) (nhdsWithin s₀ {s₀}ᶜ) (nhds (-(m₀ : ℂ)))
      := by
      refine (Tendsto.congr' (qu.mono fun _ h => h.symm) ?_)
      have qY : ContinuousAt (fun s : ℂ => s - s₀) s₀ :=
        (continuous_id.sub continuous_const).continuousAt
      have h1 := (tendsto_const_nhds (x := -(m₀ : ℂ))).add (qY.fun_mul qt.continuousAt).tendsto
      simpa only [sub_self, zero_mul, add_zero] using h1.mono_left nhdsWithin_le_nhds
    have zQ : (nhdsWithin s₀ {s₀}ᶜ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by
        rw [Metric.mem_closure_iff]; intro ε hε
        refine ⟨s₀ + ((ε / 2 : ℝ) : ℂ), fun (h : s₀ + ((ε / 2 : ℝ) : ℂ) = s₀) => ?_, ?_⟩
        · have : ε / 2 = 0 := ofReal_eq_zero.mp (by linear_combination h); linarith
        · rw [dist_eq_norm, show s₀ - (s₀ + ((ε / 2 : ℝ) : ℂ)) = -((ε / 2 : ℝ) : ℂ) by ring,
            norm_neg, norm_real, norm_of_nonneg (half_pos hε).le]; linarith)
    have heq0 : -(m₀ : ℂ) = 0 := tendsto_nhds_unique (l := nhdsWithin s₀ {s₀}ᶜ) qH qo
    have : m₀ = 0 := by exact_mod_cast neg_eq_zero.mp heq0
    exact absurd this qZ.ne'
  refine ⟨(qg 1 (inl rfl)).mono fun n h => ⟨h.1, lt_of_le_of_lt (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast h.1) qO) (by simpa using h.2)⟩, (qg (-1) (inr rfl)).mono fun n h =>
      ⟨h.1, by
        have zR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.1
        have h1 : (n : ℝ) ^ σ ≤ (n : ℝ) ^ σ₁ := rpow_le_rpow_of_exponent_le zR (le_max_left _ _)
        have h2 : (n : ℝ) ^ σ₁ < (-1 : ℝ) * (a n : ℝ) := h.2
        linarith⟩⟩

private lemma dis {ι : Type*} (S : Finset ι) (α : ι → ℝ) (Q : ℕ) (hQ : 1 ≤ Q) (U : ℝ) : ∃ u₀ : ℝ, U
  ≤ u₀ ∧ ∀ i ∈ S, ∃ m : ℤ, |u₀ * α i - (m : ℝ)| ≤ 1 / (Q : ℝ) := by
  set M : ℕ := max 1 ⌈U⌉₊; set N : ℕ := Q ^ S.card
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let qa : Fin (N + 1) → (Fin S.card → Fin Q) := fun j i =>
    ⟨min (Q - 1) ⌊(Q : ℝ) * Int.fract (((j.1 * M : ℕ) : ℝ) * α (eS i).1)⌋₊, by omega⟩
  have qe : Fintype.card (Fin S.card → Fin Q) < Fintype.card (Fin (N + 1)) := by simp [N]
  rcases Fintype.exists_ne_map_eq_of_card_lt qa qe with ⟨j₁, j₂, ql, heq⟩
  set a : ℕ := min j₁.1 j₂.1; set b : ℕ := max j₁.1 j₂.1; have qm : a < b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ql) with h | h
    · simp [a, b, min_eq_left h.le, max_eq_right h.le, h]
    · simp [a, b, min_eq_right h.le, max_eq_left h.le, h]
  have qb : qa ⟨b, by omega⟩ = qa ⟨a, by omega⟩ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ql) with h | h
    · simpa [a, b, min_eq_left h.le, max_eq_right h.le] using heq.symm
    · simpa [a, b, min_eq_right h.le, max_eq_left h.le] using heq
  set q : ℕ := (b - a) * M; have qn : M ≤ q := le_mul_of_one_le_left (Nat.zero_le M) (by omega)
  refine ⟨(q : ℝ), le_trans (Nat.le_ceil U) (by exact_mod_cast le_trans (le_max_right 1 _) qn),
    fun i hi => ?_⟩
  have qi : (qa ⟨b, by omega⟩ (eS.symm ⟨i, hi⟩)).1 = (qa ⟨a, by omega⟩ (eS.symm ⟨i, hi⟩)).1 :=
    congr_arg (fun f : Fin S.card → Fin Q => (f (eS.symm ⟨i, hi⟩)).1) qb
  simp only [qa, Equiv.apply_symm_apply] at qi
  have qf : ∀ x : ℝ, 0 ≤ x → x < 1 → ((min (Q - 1) ⌊(Q : ℝ) * x⌋₊ : ℕ) : ℝ) ≤ (Q : ℝ) * x ∧
      (Q : ℝ) * x < ((min (Q - 1) ⌊(Q : ℝ) * x⌋₊ : ℕ) : ℝ) + 1 := fun x hx0 hx1 => by
    have qo : (Q : ℝ) * x < (Q : ℝ) := by nlinarith [show (0 : ℝ) < Q by positivity]
    have qg : ⌊(Q : ℝ) * x⌋₊ < Q := (Nat.floor_lt (by positivity)).mpr qo
    have qh : min (Q - 1) ⌊(Q : ℝ) * x⌋₊ = ⌊(Q : ℝ) * x⌋₊ := min_eq_right (by omega); rw [qh]
    exact ⟨floor_le (by positivity), lt_floor_add_one _⟩
  set fb := Int.fract (((b * M : ℕ) : ℝ) * α i); set fa := Int.fract (((a * M : ℕ) : ℝ) * α i)
  have qq := qf fb (Int.fract_nonneg _) (Int.fract_lt_one _)
  have qr := qf fa (Int.fract_nonneg _) (Int.fract_lt_one _)
  have qj : ((min (Q - 1) ⌊(Q : ℝ) * fb⌋₊ : ℕ) : ℝ) =
      ((min (Q - 1) ⌊(Q : ℝ) * fa⌋₊ : ℕ) : ℝ) := by exact_mod_cast qi
  have qk : |fb - fa| ≤ 1 / (Q : ℝ) := by
    have qd : (0 : ℝ) < (Q : ℝ) := by positivity
    rw [abs_le, neg_div', div_le_iff₀ qd, le_div_iff₀ qd]
    constructor <;> nlinarith
  refine ⟨⌊((b * M : ℕ) : ℝ) * α i⌋ - ⌊((a * M : ℕ) : ℝ) * α i⌋, ?_⟩
  have qp : (q : ℝ) * α i - ((⌊((b * M : ℕ) : ℝ) * α i⌋ - ⌊((a * M : ℕ) : ℝ) * α i⌋ : ℤ) : ℝ) = fb -
    fa := by
    have qc : (q : ℝ) = ((b * M : ℕ) : ℝ) - ((a * M : ℕ) : ℝ) := by
      simp only [q, Nat.cast_mul, Nat.cast_sub qm.le]; ring
    simp only [fb, fa, Int.fract, qc, Int.cast_sub]; ring
  rwa [qp]

private noncomputable def fe (T v : ℝ) : ℝ :=
  if v = 0 then T else 2 * (1 - cos (T * v)) / (T * v ^ 2)

private lemma fee {T : ℝ} (hT : 0 < T) (v : ℝ) : ((fe T v : ℝ) : ℂ) = ∫ τ in Ioc (-T) T, ((1 - |τ| /
  T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (v : ℂ)) := by
  have qf : Continuous (fun τ : ℝ => ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (v : ℂ)))
    :=
    (continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const T))).mul
    (Complex.continuous_exp.comp ((continuous_const.mul continuous_ofReal).mul continuous_const))
  rw [← integral_of_le (by linarith)]; by_cases hv : v = 0
  · subst hv
    simp only [fe, ↓reduceIte, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have qa : Continuous (fun τ : ℝ => ((1 - |τ| / T : ℝ) : ℂ)) :=
      continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const T))
    have qk := (integral_add_adjacent_intervals (qa.intervalIntegrable (μ := volume) (-T) 0)
      (qa.intervalIntegrable (μ := volume) 0 T)).symm
    rw [qk, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, ← ofReal_add]
    congr 1
    have h1 : (∫ τ in (-T)..0, (1 - |τ| / T)) = ∫ τ in (-T)..0, (1 + τ / T) :=
      integral_congr fun τ hτ => by
        rw [uIcc_of_le (by linarith)] at hτ
        rw [abs_of_nonpos hτ.2]; ring
    have h2 : (∫ τ in (0 : ℝ)..T, (1 - |τ| / T)) = ∫ τ in (0 : ℝ)..T, (1 - τ / T) :=
      integral_congr fun τ hτ => by
        rw [uIcc_of_le hT.le] at hτ
        rw [abs_of_nonneg hτ.1]
    rw [h1, h2, intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegrable_id.div_const T), intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_id.div_const T), intervalIntegral.integral_div,
      intervalIntegral.integral_div, integral_id, integral_id]; simp; field_simp [hT.ne']; ring
  · have qk := (integral_add_adjacent_intervals (qf.intervalIntegrable (μ := volume) (-T) 0)
      (qf.intervalIntegrable (μ := volume) 0 T)).symm
    rw [qk]; have qn : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv
    have qi : I * (v : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero qn
    have qj : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
    let qd : ℝ → ℂ := fun τ => (((1 - τ / T : ℝ) : ℂ) / (I * (v : ℂ)) + 1 / ((T : ℂ) * (I * (v : ℂ))
      ^ 2)) * Complex.exp (I * (τ : ℂ) * (v : ℂ))
    let qe : ℝ → ℂ := fun τ => (((1 + τ / T : ℝ) : ℂ) / (I * (v : ℂ)) - 1 / ((T : ℂ) * (I * (v : ℂ))
      ^ 2)) * Complex.exp (I * (τ : ℂ) * (v : ℂ))
    have qb : ∀ τ : ℝ, HasDerivAt qd
        (((1 - τ / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (v : ℂ))) τ := fun τ => by
      have he : HasDerivAt (fun x : ℝ => Complex.exp (I * (x : ℂ) * (v : ℂ))) (Complex.exp (I * (τ :
        ℂ) * (v : ℂ))
        * (I * (v : ℂ))) τ := ((hasDerivAt_exp _).comp τ (((ofRealCLM.hasDerivAt (x := τ)).const_mul
        I).mul_const (v : ℂ))).congr_deriv (by simp only [ofRealCLM_apply, ofReal_one]; ring)
      have hl : HasDerivAt (fun x : ℝ => ((1 - x / T : ℝ) : ℂ) / (I * (v : ℂ)) + 1 / ((T : ℂ) * (I *
        (v : ℂ)) ^ 2)) (-(1 : ℂ) / ((T : ℂ) * (I * (v : ℂ)))) τ := by
        have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x / T) (-(1 / T)) τ :=
          ((hasDerivAt_const τ (1 : ℝ)).sub ((hasDerivAt_id τ).div_const T)).congr_deriv (by ring)
        exact ((h1.ofReal_comp.div_const (I * (v : ℂ))).add_const _).congr_deriv
          (by push_cast; field_simp [qj, qi])
      exact (hl.mul he).congr_deriv (by field_simp [qj, qi]; ring)
    have qc : ∀ τ : ℝ, HasDerivAt qe
        (((1 + τ / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (v : ℂ))) τ := fun τ => by
      have he : HasDerivAt (fun x : ℝ => Complex.exp (I * (x : ℂ) * (v : ℂ))) (Complex.exp (I * (τ :
        ℂ) * (v : ℂ))
        * (I * (v : ℂ))) τ := ((hasDerivAt_exp _).comp τ (((ofRealCLM.hasDerivAt (x := τ)).const_mul
        I).mul_const (v : ℂ))).congr_deriv (by simp only [ofRealCLM_apply, ofReal_one]; ring)
      have hl : HasDerivAt (fun x : ℝ => ((1 + x / T : ℝ) : ℂ) / (I * (v : ℂ)) - 1 / ((T : ℂ) * (I *
        (v : ℂ)) ^ 2)) ((1 : ℂ) / ((T : ℂ) * (I * (v : ℂ)))) τ := by
        have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x / T) (1 / T) τ :=
          ((hasDerivAt_const τ (1 : ℝ)).add ((hasDerivAt_id τ).div_const T)).congr_deriv (by ring)
        exact ((h1.ofReal_comp.div_const (I * (v : ℂ))).sub_const _).congr_deriv
          (by push_cast; field_simp [qj, qi])
      exact (hl.mul he).congr_deriv (by field_simp [qj, qi]; ring)
    have qg : (∫ τ in (-T)..0, ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (v : ℂ))) = qe 0
      - qe
      (-T) := by
      rw [show (∫ τ in (-T)..0, ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (v : ℂ))) = ∫ τ
        in
        (-T)..0, ((1 + τ / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (v : ℂ)) from
        integral_congr fun τ hτ => by
          rw [uIcc_of_le (by linarith)] at hτ; rw [abs_of_nonpos hτ.2]; congr 2; ring]
      exact integral_eq_sub_of_hasDerivAt (fun τ _ => qc τ) (((continuous_ofReal.comp
        (continuous_const.add (continuous_id.div_const T))).mul (Complex.continuous_exp.comp
        ((continuous_const.mul continuous_ofReal).mul continuous_const))).intervalIntegrable _ _)
    have qh : (∫ τ in (0 : ℝ)..T, ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (v : ℂ))) =
      qd T -
      qd 0 := by
      rw [show (∫ τ in (0 : ℝ)..T, ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (v : ℂ))) =
        ∫ τ in
        (0 : ℝ)..T, ((1 - τ / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (v : ℂ)) from
        integral_congr fun τ hτ => by
          rw [uIcc_of_le hT.le] at hτ; rw [abs_of_nonneg hτ.1]]
      exact integral_eq_sub_of_hasDerivAt (fun τ _ => qb τ) (((continuous_ofReal.comp
        (continuous_const.sub (continuous_id.div_const T))).mul (Complex.continuous_exp.comp
        ((continuous_const.mul continuous_ofReal).mul continuous_const))).intervalIntegrable _ _)
    rw [qg, qh]; simp only [fe, hv, ↓reduceIte, qe, qd, div_self hT.ne', neg_div, add_neg_cancel,
      sub_self, zero_div, add_zero, sub_zero, ofReal_zero, ofReal_one,
      ofReal_neg, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have ql : ((cos (T * v) : ℝ) : ℂ) = (Complex.exp (I * (T : ℂ) * (v : ℂ)) + Complex.exp (I * -(T
      : ℂ) * (v :
      ℂ))) / 2 := by
      rw [ofReal_cos, Complex.cos]; congr 1; congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have qm : (I * (v : ℂ)) ^ 2 = -((v : ℂ) ^ 2) := by rw [mul_pow, I_sq]; ring
    rw [ofReal_div, ofReal_mul, Complex.ofReal_sub, ql]; push_cast; rw [qm]
    field_simp [qj, qn, qi]; ring

private lemma fep {T : ℝ} (hT : 0 < T) : (∀ v : ℝ, 0 ≤ fe T v) ∧ (∀ v : ℝ, fe T v ≤ T) ∧ (∀ v : ℝ, v
  ≠ 0 → fe T v ≤ 4 / (T * v ^ 2)) ∧ Continuous (fe T) ∧ Integrable (fe T) := by
  have qf : ∀ v : ℝ, 0 ≤ fe T v := fun v => by
    unfold fe
    split_ifs with hv
    · exact hT.le
    · exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one (T * v))))
        (mul_nonneg hT.le (sq_nonneg v))
  have qe : ∀ v : ℝ, fe T v ≤ T := fun v => by
    have heq := congr_arg (fun z : ℂ => ‖z‖) (fee hT v)
    rw [norm_real, norm_of_nonneg (qf v)] at heq; rw [heq]
    calc ‖∫ τ in Ioc (-T) T,
            ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (v : ℂ))‖
        ≤ ∫ τ in Ioc (-T) T, (1 - |τ| / T) := by
          refine le_trans (MeasureTheory.norm_integral_le_integral_norm _)
            (le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_))
          have qg : |τ| ≤ T := abs_le.mpr ⟨hτ.1.le, hτ.2⟩
          have h1 : 0 ≤ 1 - |τ| / T := sub_nonneg.mpr ((div_le_one hT).mpr qg)
          have qd : ‖Complex.exp (I * (τ : ℂ) * (v : ℂ))‖ = 1 := by
            rw [show I * (τ : ℂ) * (v : ℂ) = ((τ * v : ℝ) : ℂ) * I by
              push_cast; ring]
            exact norm_exp_ofReal_mul_I _
          rw [norm_mul, qd, mul_one, norm_real, norm_of_nonneg h1]
      _ = T := by
          have h0 := congr_arg Complex.re (fee hT 0)
          simp only [fe, ↓reduceIte, ofReal_re, ofReal_zero, mul_zero,
            Complex.exp_zero, mul_one] at h0; rw [← integral_of_le (by linarith),
            intervalIntegral.integral_ofReal, ofReal_re,
            integral_of_le (by linarith)] at h0; exact h0.symm
  have qb : ∀ v : ℝ, v ≠ 0 → fe T v ≤ 4 / (T * v ^ 2) := fun v hv => by
    simp only [fe, hv, ↓reduceIte]
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (T * v)]) (by positivity)
  have qc : Continuous (fe T) := by
    have qm : Continuous (fun v : ℝ => ((fe T v : ℝ) : ℂ)) := by
      simp_rw [fee hT]
      refine continuous_iff_continuousAt.mpr fun v₀ => continuousAt_of_dominated (bound := fun _ =>
        (1 : ℝ)) (Eventually.of_forall fun v => (((continuous_ofReal.comp (continuous_const.sub
        (continuous_abs.div_const T))).mul (Complex.continuous_exp.comp ((continuous_const.mul
        continuous_ofReal).mul continuous_const))).aestronglyMeasurable))
          (Eventually.of_forall fun v => by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
            have h1 : 0 ≤ 1 - |τ| / T :=
              sub_nonneg.mpr ((div_le_one hT).mpr (abs_le.mpr ⟨hτ.1.le, hτ.2⟩))
            have qd : ‖Complex.exp (I * (τ : ℂ) * (v : ℂ))‖ = 1 := by
              rw [show I * (τ : ℂ) * (v : ℂ) = ((τ * v : ℝ) : ℂ) * I by
                push_cast; ring]
              exact norm_exp_ofReal_mul_I _
            rw [norm_mul, qd, mul_one, norm_real, norm_of_nonneg h1]
            linarith [div_nonneg (abs_nonneg τ) hT.le])
          (integrableOn_const (hs := by simp))
          (Eventually.of_forall fun τ => (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul continuous_ofReal))).continuousAt)
    exact (continuous_re.comp qm).congr fun v => by
      dsimp only [Function.comp_apply]; exact ofReal_re _
  have qh : Integrable (fe T) := by
    let qi : ℝ → ℝ := fun v => if |v| ≤ 1 then T else 4 / (T * v ^ 2)
    have qa : Integrable qi := by
      have h1 : IntegrableOn (fun _v : ℝ => T) (Set.Icc (-1) 1) :=
        integrableOn_const (hs := by simp)
      have h2 : IntegrableOn (fun v : ℝ => (4 / T) * v ^ (-(2 : ℝ))) (Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
      have h3 : IntegrableOn (fun v : ℝ => (4 / T) * (-v) ^ (-(2 : ℝ))) (Iio (-(1 : ℝ))) := by
        have := h2.comp_neg; simpa using this
      rw [← integrable_indicator_iff measurableSet_Icc] at h1
      rw [← integrable_indicator_iff measurableSet_Ioi] at h2
      rw [← integrable_indicator_iff measurableSet_Iio] at h3
      refine ((h1.add h2).add h3).congr (Eventually.of_forall fun v => ?_)
      simp only [qi, indicator, Set.mem_Icc, Set.mem_Ioi, mem_Iio, Pi.add_apply]
      by_cases hv : |v| ≤ 1
      · rcases abs_le.mp hv with ⟨ha, hb⟩
        simp [hv, ha, hb, not_lt.mpr hb, not_lt.mpr ha]
      · have qj : 1 < |v| := lt_of_not_ge hv
        rcases lt_or_ge v 0 with hneg | hnn'
        · have qk : v < -1 := by rw [abs_of_neg hneg] at qj; linarith
          have ql : ¬ (-1 ≤ v ∧ v ≤ 1) := fun h => by linarith [h.1]
          simp only [hv, ql, show ¬ (1 < v) by linarith, qk, ↓reduceIte]
          rw [rpow_neg (by linarith), show (-v) ^ (2 : ℝ) = v ^ 2 by
            rw [rpow_two]; ring]
          field_simp [hT.ne']; ring
        · have qk : 1 < v := by rw [abs_of_nonneg hnn'] at qj; exact qj
          have ql : ¬ (-1 ≤ v ∧ v ≤ 1) := fun h => by linarith [h.2]
          simp only [hv, ql, qk, show ¬ (v < -1) by linarith, ↓reduceIte, add_zero]
          rw [rpow_neg (by linarith), rpow_two]; field_simp [hT.ne']; ring
    exact qa.mono' qc.aestronglyMeasurable (Eventually.of_forall fun v => by
      rw [norm_of_nonneg (qf v)]
      simp only [qi]; split_ifs with hv
      · exact qe v
      · exact qb v fun h0 => hv (by simp [h0]))
  exact ⟨qf, qe, qb, qc, qh⟩

private lemma fef {T : ℝ} (hT : 0 < T) (τ₀ : ℝ) : (∫ v : ℝ, Complex.exp (-I * (τ₀ : ℂ) * (v : ℂ)) *
  ((fe T
  v : ℝ) : ℂ)) = ((2 * pi * max 0 (1 - |τ₀| / T) : ℝ) : ℂ) := by
  rcases fep hT with ⟨_, _, _, qi, qf⟩
  let f : ℝ → ℂ := fun τ => ((max 0 (1 - |τ| / T) : ℝ) : ℂ)
  have qa : Continuous f := continuous_ofReal.comp (continuous_const.max (continuous_const.sub
    (continuous_abs.div_const T))); have qd : Integrable f := by
    have h1 : IntegrableOn f (Ioc (-T) T) :=
      (qa.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [← integrable_indicator_iff measurableSet_Ioc] at h1
    refine h1.congr (Eventually.of_forall fun τ => ?_); simp only [indicator, Set.mem_Ioc, f]
    by_cases h : -T < τ ∧ τ ≤ T
    · simp [h]
    · simp only [h, ↓reduceIte]
      have qj : T ≤ |τ| := by
        by_contra ql
        rcases abs_lt.mp (lt_of_not_ge ql) with ⟨a, b⟩
        exact h ⟨a, b.le⟩
      have h0 : max (0 : ℝ) (1 - |τ| / T) = 0 :=
        max_eq_left (sub_nonpos.mpr ((one_le_div hT).mpr qj)); simp [h0]
  have qm : ∀ w : ℝ, FourierTransform.fourier f w = ((fe T (-(2 * pi * w)) : ℝ) : ℂ) := by
    intro w; rw [Real.fourier_eq, fee hT, ← integral_indicator measurableSet_Ioc]; congr 1; ext τ
    simp only [indicator, Set.mem_Ioc, f]; by_cases h : -T < τ ∧ τ ≤ T
    · have qn : 0 ≤ 1 - |τ| / T := sub_nonneg.mpr ((div_le_one hT).mpr (abs_le.mpr ⟨h.1.le, h.2⟩))
      rw [if_pos h, max_eq_right qn, Circle.smul_def, smul_eq_mul, mul_comm]
      congr 1; rw [Real.fourierChar_apply]; congr 1; simp; ring
    · have qj : T ≤ |τ| := by
        by_contra ql
        rcases abs_lt.mp (lt_of_not_ge ql) with ⟨a, b⟩
        exact h ⟨a, b.le⟩
      simp [h, max_eq_left (sub_nonpos.mpr ((one_le_div hT).mpr qj))]
  have qb : Integrable (FourierTransform.fourier f) :=
    ((qf.comp_mul_left' (neg_ne_zero.mpr (mul_pos two_pos pi_pos).ne')).ofReal).congr
      (Eventually.of_forall fun w => by
        dsimp only [Function.comp_apply]; rw [qm w]; congr 2; ring)
  have qe := qd.fourierInv_fourier_eq qb (qa.continuousAt (x := τ₀)); rw [Real.fourierInv_eq'] at qe
  have qc : ∀ x : ℝ, fe T (-x) = fe T x := fun x => by unfold fe; simp [neg_eq_zero]
  simp only [qm, qc, RCLike.inner_apply, conj_trivial, smul_eq_mul] at qe
  have qg := MeasureTheory.Measure.integral_comp_mul_left (fun v : ℝ => Complex.exp (I * (τ₀ : ℂ) *
    (v :
    ℂ)) * ((fe T v : ℝ) : ℂ)) (2 * pi); have qh : (0 : ℝ) < 2 * pi := two_pi_pos
  rw [abs_inv, abs_of_pos qh, eq_comm, inv_smul_eq_iff₀ qh.ne', eq_comm] at qg
  have hinv' : (∫ w : ℝ, Complex.exp (I * (τ₀ : ℂ) * (((2 * pi * w : ℝ) : ℂ))) * ((fe T (2 * pi * w)
    : ℝ) :
    ℂ)) = f τ₀ := by
    rw [← qe]; refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [ofReal_mul]; congr 2; ring
  have qk := integral_neg_eq_self (fun v : ℝ => Complex.exp (I * (τ₀ : ℂ) * (v : ℂ)) * ((fe T v : ℝ)
    : ℂ))
  have hneg' : (∫ v : ℝ, Complex.exp (-I * (τ₀ : ℂ) * (v : ℂ)) * ((fe T v : ℝ) : ℂ)) = ∫ v : ℝ,
    Complex.exp (I *
    (τ₀ : ℂ) * (v : ℂ)) * ((fe T v : ℝ) : ℂ) := by
    rw [← qk]; congr 1; ext v; simp only [ofReal_neg, qc]; congr 2; ring
  rw [hneg', ← qg, hinv']; simp only [f, Complex.real_smul, ofReal_mul, Complex.ofReal_ofNat]

private lemma fes {T : ℝ} (hT : 0 < T) (τ₀ : ℝ) {u : ℝ} (hu : 0 < u) : Tendsto (fun δ : ℝ => ∫ τ in
  Ioc (-T) T, ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (u : ℂ)) * (1 / ((δ : ℂ) + I *
    ((τ - τ₀
  : ℝ) : ℂ)))) (nhdsWithin 0 (Ioi 0)) (nhds (∫ y in Ioi (0 : ℝ), Complex.exp (I * (τ₀ : ℂ) * (y :
    ℂ)) *
  ((fe T (u - y) : ℝ) : ℂ))) ∧ ‖(∫ y in Ioi (0 : ℝ), Complex.exp (I * (τ₀ : ℂ) * (y : ℂ)) * ((fe T
    (u - y)
  : ℝ) : ℂ)) - ((2 * pi * max 0 (1 - |τ₀| / T) : ℝ) : ℂ) * Complex.exp (I * (τ₀ : ℂ) * (u : ℂ))‖ ≤ 4
    / (T *
  u) := by
  rcases fep hT with ⟨qb, _, qf, qc, qd⟩
  have qm : ∀ (δ : ℝ), 0 < δ → ∀ τ : ℝ, (1 : ℂ) / ((δ : ℂ) + I * ((τ - τ₀ : ℝ) : ℂ)) = ∫ y in Ioi (0
    : ℝ), Complex.exp (-(((δ : ℂ) + I * ((τ - τ₀ : ℝ) : ℂ)) * (y : ℂ))) := by
    intro δ hδ τ; set a : ℂ := -((δ : ℂ) + I * ((τ - τ₀ : ℝ) : ℂ))
    have qg : a.re < 0 := by simp [a]; linarith
    have qs : a ≠ 0 := fun h => by rw [h] at qg; simp at qg
    have h1 := integral_exp_mul_complex_Ioi qg 0
    simp only [ofReal_zero, mul_zero, Complex.exp_zero] at h1
    have h1' : (∫ y in Ioi (0 : ℝ), Complex.exp (-(((δ : ℂ) + I * ((τ - τ₀ : ℝ) : ℂ)) * (y : ℂ)))) =
      -1 / a
      := by
      rw [← h1]; exact setIntegral_congr_fun measurableSet_Ioi fun y _ => by
        dsimp only [a]; congr 1; ring
    rw [h1']; simp only [a, neg_div, div_neg, neg_neg]
  have qn : ∀ δ : ℝ, 0 < δ → (∫ τ in Ioc (-T) T, ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ)
    * (u :
    ℂ)) * (1 / ((δ : ℂ) + I * ((τ - τ₀ : ℝ) : ℂ)))) = ∫ y in Ioi (0 : ℝ), ((Real.exp (-δ * y) : ℝ) :
      ℂ)
    * Complex.exp (I * (τ₀ : ℂ) * (y : ℂ)) * ((fe T (u - y) : ℝ) : ℂ) := by
    intro δ hδ
    let H : ℝ × ℝ → ℂ := fun p => ((1 - |p.1| / T : ℝ) : ℂ) * Complex.exp (I * (p.1 : ℂ) * (u : ℂ))
      * Complex.exp
      (-(((δ : ℂ) + I * ((p.1 - τ₀ : ℝ) : ℂ)) * (p.2 : ℂ)))
    have qo : IntegrableOn H (Ioc (-T) T ×ˢ Ioi 0) := by
      have qp : IntegrableOn (fun p : ℝ × ℝ => (1 : ℝ) * Real.exp (-δ * p.2)) (Ioc (-T) T ×ˢ Ioi 0)
        := by
        have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (-T) T)) :=
          integrableOn_const (hs := by simp)
        have h2 : Integrable (fun y : ℝ => Real.exp (-δ * y)) (volume.restrict (Ioi 0)) :=
          integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0; have hp := h1.mul_prod h2
        rw [prod_restrict] at hp
        exact hp.congr (Eventually.of_forall fun p => by simp [one_mul, neg_mul])
      refine qp.mono'
        (Continuous.aestronglyMeasurable (by
          refine ((continuous_ofReal.comp (continuous_const.sub (continuous_fst.abs.div_const
            T))).mul (Complex.continuous_exp.comp ((continuous_const.mul (continuous_ofReal.comp
            continuous_fst)).mul continuous_const))).mul (Complex.continuous_exp.comp
            (((continuous_const.add (continuous_const.mul (continuous_ofReal.comp
            (continuous_fst.sub continuous_const)))).mul (continuous_ofReal.comp
            continuous_snd)).neg)))) ?_; filter_upwards [ae_restrict_mem
        (measurableSet_Ioc.prod measurableSet_Ioi)] with p ⟨hτ, _⟩
      have h1 : 0 ≤ 1 - |p.1| / T :=
        sub_nonneg.mpr ((div_le_one hT).mpr (abs_le.mpr ⟨hτ.1.le, hτ.2⟩))
      have qq : ‖Complex.exp (I * (p.1 : ℂ) * (u : ℂ))‖ = 1 := by
        rw [show I * (p.1 : ℂ) * (u : ℂ) = ((p.1 * u : ℝ) : ℂ) * I by
          push_cast; ring]
        exact norm_exp_ofReal_mul_I _
      have qv : ‖Complex.exp (-(((δ : ℂ) + I * ((p.1 - τ₀ : ℝ) : ℂ)) * (p.2 : ℂ)))‖ = Real.exp (-δ *
        p.2) := by
        rw [norm_exp]; simp [neg_mul]
      simp only [H, norm_mul, qq, mul_one, qv, norm_real, norm_of_nonneg h1]
      exact mul_le_mul_of_nonneg_right (by linarith [div_nonneg (abs_nonneg p.1) hT.le])
        (by positivity)
    have h1 : (∫ τ in Ioc (-T) T, ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (u : ℂ)) * (1
      / ((δ
      : ℂ) + I * ((τ - τ₀ : ℝ) : ℂ)))) = ∫ τ in Ioc (-T) T, ∫ y in Ioi (0 : ℝ), H (τ, y) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => ?_
      rw [qm δ hδ τ, ← MeasureTheory.integral_const_mul]
    have qe : Integrable H ((volume.restrict (Ioc (-T) T)).prod (volume.restrict (Ioi 0))) := by
      rwa [prod_restrict]
    rw [h1, integral_integral_swap qe]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    have qh : ∀ τ : ℝ, H (τ, y) = (((Real.exp (-δ * y) : ℝ) : ℂ) * Complex.exp (I * (τ₀ : ℂ) * (y :
      ℂ))) * (((1
      - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * ((u - y : ℝ) : ℂ))) := by
      intro τ; simp only [H, Complex.ofReal_exp]
      rw [mul_assoc (((1 - |τ| / T : ℝ) : ℂ)), ← Complex.exp_add,
        mul_left_comm _ (((1 - |τ| / T : ℝ) : ℂ)), ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [qh, MeasureTheory.integral_const_mul, ← fee hT]
  refine ⟨?_, ?_⟩
  · have qi : IntegrableOn (fun y : ℝ => fe T (u - y)) (Ioi 0) := ((qd.comp_sub_left u).restrict)
    refine (tendsto_integral_filter_of_dominated_convergence (bound := fun y => fe T (u - y))
      (eventually_of_mem self_mem_nhdsWithin fun δ _ => (((continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul
      continuous_ofReal))).mul (continuous_ofReal.comp (qc.comp (continuous_const.sub
      continuous_id)))).aestronglyMeasurable)
      (eventually_of_mem self_mem_nhdsWithin fun δ hδ => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have qw : 0 < δ := hδ; have qx : 0 < y := hy
        have qq : ‖Complex.exp (I * (τ₀ : ℂ) * (y : ℂ))‖ = 1 := by
          rw [show I * (τ₀ : ℂ) * (y : ℂ) = ((τ₀ * y : ℝ) : ℂ) * I by
            push_cast; ring]
          exact norm_exp_ofReal_mul_I _
        change ‖(((Real.exp (-δ * y) : ℝ) : ℂ) * Complex.exp (I * (τ₀ : ℂ) * (y : ℂ))) * ((fe T (u -
          y) : ℝ) :
          ℂ)‖ ≤ _
        rw [norm_mul, norm_mul, qq, mul_one, norm_real, norm_of_nonneg (exp_pos _).le, norm_real,
          norm_of_nonneg (qb _)]
        exact mul_le_of_le_one_left (qb _) (Real.exp_le_one_iff.mpr (by nlinarith)))
      qi
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
        have qj : Continuous (fun δ : ℝ => ((Real.exp (-δ * y) : ℝ) : ℂ)) := continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
        have ht : Tendsto (fun δ : ℝ => ((Real.exp (-δ * y) : ℝ) : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds
          1)
          := by
          simpa using (qj.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using (ht.mul_const _).mul_const _)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun δ hδ => (qn δ hδ).symm)
  · have qa : Integrable (fun v : ℝ => Complex.exp (-I * (τ₀ : ℂ) * (v : ℂ)) * ((fe T v : ℝ) : ℂ))
      :=
      qd.mono' ((Complex.continuous_exp.comp ((continuous_const.mul continuous_ofReal))).mul
      (continuous_ofReal.comp qc)).aestronglyMeasurable
        (Eventually.of_forall fun v => by
          have he : ‖Complex.exp (-I * (τ₀ : ℂ) * (v : ℂ))‖ = 1 := by
            rw [show -I * (τ₀ : ℂ) * (v : ℂ) = ((-(τ₀ * v) : ℝ) : ℂ) * I by
              push_cast; ring]
            exact norm_exp_ofReal_mul_I _
          rw [norm_mul, he, one_mul, norm_real, norm_of_nonneg (qb v)])
    have qr : (∫ y in Ioi (0 : ℝ), Complex.exp (I * (τ₀ : ℂ) * (y : ℂ)) * ((fe T (u - y) : ℝ) : ℂ))
      = Complex.exp
      (I * (τ₀ : ℂ) * (u : ℂ)) * ∫ v in Iio u, Complex.exp (-I * (τ₀ : ℂ) * (v : ℂ)) * ((fe T v : ℝ)
        : ℂ)
      := by
      rw [← MeasureTheory.integral_const_mul, ← integral_indicator measurableSet_Ioi, ←
        integral_indicator measurableSet_Iio]
      have h1 := integral_sub_left_eq_self (fun v : ℝ => indicator (Iio u) (fun x => Complex.exp (I
        * (τ₀ :
        ℂ) * (u : ℂ)) * (Complex.exp (-I * (τ₀ : ℂ) * (x : ℂ)) * ((fe T x : ℝ) : ℂ))) v) volume u
      rw [← h1]; congr 1; ext y
      simp only [indicator, Set.mem_Ioi, mem_Iio, sub_lt_self_iff]
      split_ifs with hy
      · rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      · rfl
    have qk : (∫ v : ℝ, Complex.exp (-I * (τ₀ : ℂ) * (v : ℂ)) * ((fe T v : ℝ) : ℂ)) = (∫ v in Iio u,
      Complex.exp
      (-I * (τ₀ : ℂ) * (v : ℂ)) * ((fe T v : ℝ) : ℂ)) + (∫ v in Ici u, Complex.exp (-I * (τ₀ : ℂ) *
        (v :
      ℂ)) * ((fe T v : ℝ) : ℂ)) := by
      have ql : Disjoint (Iio u) (Ici u) :=
        Set.disjoint_left.mpr fun _ (h1 : _ < u) (h2 : u ≤ _) => not_lt.mpr h2 h1
      have qt := setIntegral_union ql measurableSet_Ici qa.integrableOn qa.integrableOn
      rw [Set.Iio_union_Ici, setIntegral_univ] at qt; exact qt
    rw [qr, mul_comm (((2 * pi * max 0 (1 - |τ₀| / T) : ℝ) : ℂ)), ← fef hT τ₀, qk, mul_add,
      show ∀ A B : ℂ, A - (A + B) = -B from fun _ _ => by ring, norm_neg, norm_mul,
      show I * (τ₀ : ℂ) * (u : ℂ) = ((τ₀ * u : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul, integral_Ici_eq_integral_Ioi]
    calc ‖∫ v in Ioi u,
            Complex.exp (-I * (τ₀ : ℂ) * (v : ℂ)) * ((fe T v : ℝ) : ℂ)‖
        ≤ ∫ v in Ioi u, (4 / T) * v ^ (-(2 : ℝ)) := by
          refine le_trans (MeasureTheory.norm_integral_le_integral_norm _)
            (setIntegral_mono_on qa.integrableOn.norm
              ((integrableOn_Ioi_rpow_of_lt (by norm_num) hu).const_mul _)
              measurableSet_Ioi fun v hv => ?_); have qu : 0 < v := lt_trans hu hv
          have he : ‖Complex.exp (-I * (τ₀ : ℂ) * (v : ℂ))‖ = 1 := by
            rw [show -I * (τ₀ : ℂ) * (v : ℂ) = ((-(τ₀ * v) : ℝ) : ℂ) * I by
              push_cast; ring]
            exact norm_exp_ofReal_mul_I _
          rw [norm_mul, he, one_mul, norm_real, norm_of_nonneg (qb v)]
          refine le_trans (qf v qu.ne') (le_of_eq ?_)
          rw [rpow_neg qu.le, rpow_two]; field_simp [hT.ne']
      _ = 4 / (T * u) := by
          rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hu]
          have : -(2 : ℝ) + 1 = -1 := by norm_num
          rw [this, Real.rpow_neg_one]; field_simp [hT.ne', hu.ne']

private lemma ril {T : ℝ} (_ : 0 < T) {g : ℝ → ℂ} (hg : IntegrableOn g (Ioc (-T) T)) : Tendsto (fun
  u : ℝ => ∫ τ in Ioc (-T) T, Complex.exp (I * (τ : ℂ) * (u : ℂ)) * g τ) atTop (nhds 0) := by
  let qa : ℝ → ℂ := indicator (Ioc (-T) T) g
  have qc : Integrable qa := (integrable_indicator_iff measurableSet_Ioc).mpr hg
  have qd := Real.tendsto_integral_exp_smul_cocompact qa
  have qb : Tendsto (fun u : ℝ => -(u / (2 * pi))) atTop (Filter.cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]; exact (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.tendsto_id.atTop_div_const two_pi_pos)).mono_right le_sup_left
  refine (qd.comp qb).congr fun u => ?_
  simp only [Function.comp_apply, qa]; rw [← integral_indicator measurableSet_Ioc]; congr 1; ext τ
  simp only [indicator, Set.mem_Ioc]; split_ifs
  · rw [Circle.smul_def, Real.fourierChar_apply]
    congr 1; congr 1
    have qe : (pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_pos.ne'; push_cast; field_simp [qe]
  · simp

private lemma crl (q3 : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = (1 : ℝ) / 2) {T :
  ℝ} (_hT : 2 ≤ T) : ∃ (η : ℝ) (S : Finset ℂ) (R_T : ℂ → ℂ), 0 < η ∧ η ≤ 1 / 8 ∧ (∀ ρ ∈ S,
  completedXi ρ = 0 ∧ ρ.re = (1 : ℝ) / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ 2 * T) ∧ (∀ ρ : ℂ, completedXi ρ = 0 →
  0 < ρ.im → ρ.im ≤ 2 * T → ρ ∈ S) ∧ (∀ δ ∈ Ioo (0 : ℝ) η, ∀ τ ∈ Set.Icc (-T) T, -me1 (((3 / 4 + δ :
  ℝ) : ℂ) + (τ : ℂ) * I) = ((1 / 2 : ℂ) / ((((3 / 4 + δ : ℝ) : ℂ) + (τ : ℂ) * I) - (3 / 4 : ℂ))) +
  (∑ ρ ∈ S, (((analyticOrderAt completedXi ρ).toNat : ℂ) / ((((3 / 4 + δ : ℝ) : ℂ) + (τ : ℂ) * I) -
  ((3 / 4 : ℂ) + ((ρ.im / 2 : ℝ) : ℂ) * I)) + ((analyticOrderAt completedXi ρ).toNat : ℂ) / ((((3 /
  4 + δ : ℝ) : ℂ) + (τ : ℂ) * I) - ((3 / 4 : ℂ) + ((-(ρ.im / 2) : ℝ) : ℂ) * I)))) + R_T (((3 / 4 + δ
  : ℝ) : ℂ) + (τ : ℂ) * I)) ∧ ContinuousOn R_T (equivRealProdCLM ⁻¹' (Set.Icc (3 / 4 - η) (3 / 4 +
  η) ×ˢ Set.Icc (-T) T)) := by
  rcases zee (2 * T) with ⟨S, hS, qq, _⟩
  have qn : ∀ ρ ∈ S, ρ.re = (1 : ℝ) / 2 := fun ρ hρ => by
    rcases (completedXi_entire_and_symm.2.2 ρ).mp (hS ρ hρ).1 with ⟨hz, h0, h1⟩
    exact q3 ρ hz h0 h1
  let qb : ℂ → ℂ := fun ρ => (3 / 4 : ℂ) + ((ρ.im / 2 : ℝ) : ℂ) * I
  let qa : ℂ → ℂ := fun ρ => (3 / 4 : ℂ) + ((-(ρ.im / 2) : ℝ) : ℂ) * I
  let qs : ℂ → ℂ := fun s => (1 / 2 : ℂ) / (s - (3 / 4 : ℂ)) + ∑ ρ ∈ S, (((analyticOrderAt
    completedXi ρ).toNat : ℂ) / (s - qb ρ) + ((analyticOrderAt completedXi ρ).toNat : ℂ) / (s - qa
    ρ))
  have qj : ∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁.im = ρ₂.im → ρ₁ = ρ₂ := fun ρ₁ h1 ρ₂ h2 hi =>
    Complex.ext ((qn ρ₁ h1).trans (qn ρ₂ h2).symm) hi
  have qe : ∀ s₀ : ℂ, s₀.re = (3 : ℝ) / 4 → |s₀.im| ≤ T → ∃ g : ℂ → ℂ, AnalyticAt ℂ g s₀ ∧ ∀ᶠ s in
    nhdsWithin s₀ {s₀}ᶜ, -me1 s - qs s = g s := by
    intro s₀ qd qS
    have qh : s₀ ≠ 1 := fun h => by rw [h] at qd; norm_num at qd
    have qM : riemannZeta s₀ ≠ 0 := fun hz => by
      have := q3 s₀ hz (by linarith) (by linarith); linarith
    have q5 : AnalyticAt ℂ (fun s => -(deriv riemannZeta s / riemannZeta s)) s₀ :=
      ((analyticOn_riemannZeta s₀ qh).deriv.div (analyticOn_riemannZeta s₀ qh) qM).neg
    have q6 : AnalyticAt ℂ (fun s => -ho s) s₀ := (hoa s₀ (by simp [qd]; norm_num)).neg
    have q7 : ∃ g₃ : ℂ → ℂ, AnalyticAt ℂ g₃ s₀ ∧ ∀ᶠ s in nhdsWithin s₀ {s₀}ᶜ, -2 * (deriv
      riemannZeta (4 * s - 2) / riemannZeta (4 * s - 2)) - (1 / 2 : ℂ) / (s - (3 / 4 : ℂ)) = g₃ s
      := by
      by_cases qZ : s₀ = (3 / 4 : ℂ)
      · subst qZ
        rcases loz with ⟨q, qA, qr⟩
        have q8 : AnalyticAt ℂ (fun s => -2 * q (4 * s - 2)) (3 / 4 : ℂ) := by
          have q9 : (4 : ℂ) * (3 / 4 : ℂ) - 2 = 1 := by norm_num
          exact analyticAt_const.mul ((q9 ▸ qA : AnalyticAt ℂ q _).comp
            ((analyticAt_const.fun_mul analyticAt_id).fun_sub analyticAt_const))
        refine ⟨fun s => -2 * q (4 * s - 2), q8, ?_⟩
        have qO : Tendsto (fun s : ℂ => 4 * s - 2) (nhdsWithin (3 / 4 : ℂ) {(3 / 4 : ℂ)}ᶜ)
          (nhdsWithin 1 {1}ᶜ) := tendsto_nhdsWithin_iff.mpr
            ⟨(by
                have hc : ContinuousAt (fun s : ℂ => 4 * s - 2) (3 / 4 : ℂ) :=
                  ((continuous_const.mul continuous_id).sub continuous_const).continuousAt
                have hv : (4 : ℂ) * (3 / 4 : ℂ) - 2 = 1 := by norm_num
                exact (hv ▸ hc.tendsto).mono_left nhdsWithin_le_nhds),
             eventually_of_mem self_mem_nhdsWithin fun s (hs : s ≠ (3 / 4 : ℂ)) h =>
              hs (by rw [Set.mem_singleton_iff] at h; linear_combination (1 / 4 : ℂ) * h)⟩
        filter_upwards [self_mem_nhdsWithin, qO.eventually qr] with s hs qT
        have qH : s - (3 / 4 : ℂ) ≠ 0 := sub_ne_zero.mpr hs
        rw [qT, show (4 * s - 2) - 1 = 4 * (s - (3 / 4 : ℂ)) by ring]; field_simp [qH]; ring
      · have qP : 4 * s₀ - 2 ≠ 1 := fun h => qZ (by linear_combination (1 / 4 : ℂ) * h)
        have qU : (4 * s₀ - 2).re = 1 := by simp [qd]; ring
        have q1 := analyticOn_riemannZeta (4 * s₀ - 2) qP
        have qQ : AnalyticAt ℂ (fun s => -2 * (deriv riemannZeta (4 * s - 2) / riemannZeta (4 * s -
          2)) - (1 / 2 : ℂ) / (s - (3 / 4 : ℂ))) s₀ := by
            have za : AnalyticAt ℂ (fun w : ℂ => (4 : ℂ) * w - 2) s₀ :=
              (analyticAt_const.fun_mul analyticAt_id).fun_sub analyticAt_const
            have hq : AnalyticAt ℂ (fun z : ℂ => deriv riemannZeta z / riemannZeta z) (4 * s₀ - 2)
              := q1.deriv.fun_div q1 (riemannZeta_ne_zero_of_one_le_re qU.ge)
            exact (analyticAt_const.fun_mul (hq.comp (x := s₀) za)).fun_sub
              (analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr
              qZ))
        exact ⟨_, qQ, Eventually.of_forall fun _ => rfl⟩
    have zb : ∃ g₂ : ℂ → ℂ, AnalyticAt ℂ g₂ s₀ ∧ ∀ᶠ s in nhdsWithin s₀ {s₀}ᶜ, 2 * (deriv riemannZeta
      (2 * s - 1) / riemannZeta (2 * s - 1)) - (∑ ρ ∈ S, (((analyticOrderAt completedXi ρ).toNat :
      ℂ) / (s - qb ρ) + ((analyticOrderAt completedXi ρ).toNat : ℂ) / (s - qa ρ))) = g₂ s := by
      have qf : (2 * s₀ - 1).re = (1 : ℝ) / 2 := by simp [qd]; ring
      have qi : |(2 * s₀ - 1).im| ≤ 2 * T := by
        have : (2 * s₀ - 1).im = 2 * s₀.im := by simp
        rw [this, abs_mul, abs_of_pos two_pos]; linarith
      have qk : 2 * s₀ - 1 ≠ 1 := fun h => by rw [h] at qf; norm_num at qf
      by_cases qL : riemannZeta (2 * s₀ - 1) = 0
      · rcases lo5 qk qL with ⟨q, qA, _, qr⟩
        have qR : completedXi (2 * s₀ - 1) = 0 := (completedXi_entire_and_symm.2.2 _).mpr
          ⟨qL, by linarith, by linarith⟩; have qI : s₀.im ≠ 0 := fun hi => by
          have heq : (2 : ℂ) * s₀ - 1 = (((1 : ℝ) / 2 : ℝ) : ℂ) :=
            Complex.ext (by simp [qf]) (by simp [hi]); rw [heq] at qL
          exact (riemannZeta_neg_on_unit_interval (1 / 2) (by norm_num) (by norm_num)).2 qL
        have qv : AnalyticAt ℂ (fun s => 2 * q (2 * s - 1)) s₀ := analyticAt_const.mul
          (AnalyticAt.comp (g := q) (f := fun s : ℂ => 2 * s - 1) qA ((analyticAt_const.fun_mul
          analyticAt_id).fun_sub analyticAt_const))
        have qw : Tendsto (fun s : ℂ => 2 * s - 1) (nhdsWithin s₀ {s₀}ᶜ) (nhdsWithin (2 * s₀ - 1) {2
          * s₀ - 1}ᶜ) := tendsto_nhdsWithin_iff.mpr ⟨(((continuous_const.mul continuous_id).sub
          continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds, eventually_of_mem
          self_mem_nhdsWithin fun s hs (h : (2 : ℂ) * s - 1 = 2 * s₀ - 1) =>
          mem_compl_singleton_iff.mp hs (by linear_combination (1 / 2 : ℂ) * h)⟩
        rcases lt_or_gt_of_ne qI with hneg | hpos
        · set ρ₀ : ℂ := starRingEnd ℂ (2 * s₀ - 1)
          have qc : ρ₀ ∈ S := qq ρ₀ (by rw [coc, qR, map_zero]) (by simp [ρ₀]; linarith)
            (by
              have hi : (2 * s₀ - 1).im = 2 * s₀.im := by simp
              rw [hi, abs_of_neg (by linarith)] at qi
              simp [ρ₀]; linarith)
          have ql : qa ρ₀ = s₀ := Complex.ext (by simp [qa, qd]) (by simp [qa, ρ₀]; ring)
          have qg : (analyticOrderAt completedXi ρ₀).toNat = (analyticOrderAt riemannZeta (2 * s₀ -
            1)).toNat := by
            simp only [ρ₀, an1, anc (by linarith : 0 < (2 * s₀ - 1).re)
              (by linarith : (2 * s₀ - 1).re < 1)]
          let qo : ℂ → ℂ := fun s => (((analyticOrderAt completedXi ρ₀).toNat : ℂ) / (s - qb ρ₀)) +
            ∑ ρ ∈ S.erase ρ₀, (((analyticOrderAt completedXi ρ).toNat : ℂ) / (s - qb ρ) +
            ((analyticOrderAt completedXi ρ).toNat : ℂ) / (s - qa ρ))
          have qm : AnalyticAt ℂ qo s₀ := by
            refine (analyticAt_const.div (analyticAt_id.sub analyticAt_const) fun h => ?_).add
              (Finset.analyticAt_fun_sum _ fun ρ hρ => ?_)
            · have := congr_arg Complex.im (sub_eq_zero.mp h)
              simp [ρ₀] at this; linarith
            · rcases mem_erase.mp hρ with ⟨qH, hm⟩
              refine (analyticAt_const.div (analyticAt_id.sub analyticAt_const) fun h => ?_).add
                (analyticAt_const.div (analyticAt_id.sub analyticAt_const) fun h => ?_)
              · have := congr_arg Complex.im (sub_eq_zero.mp h)
                simp at this; linarith [(hS ρ hm).2.2.2.1]
              · have := congr_arg Complex.im (sub_eq_zero.mp h)
                simp [qa] at this
                exact qH (qj ρ hm ρ₀ qc (by simp [ρ₀]; linarith))
          refine ⟨fun s => 2 * q (2 * s - 1) - qo s, qv.sub qm, ?_⟩
          filter_upwards [self_mem_nhdsWithin, qw.eventually qr] with s hs qT
          have qH : s - s₀ ≠ 0 := sub_ne_zero.mpr hs; rw [← Finset.add_sum_erase S _ qc, qT, ql, qg,
            show (2 * s - 1) - (2 * s₀ - 1) = 2 * (s - s₀) by ring]
          have hc : (2 : ℂ) * (((analyticOrderAt completedXi ρ₀).toNat : ℂ) / (2 * (s - s₀))) =
              ((analyticOrderAt completedXi ρ₀).toNat : ℂ) / (s - s₀) := by field_simp [qH]
          simp only [qo]; rw [qg] at hc ⊢; linear_combination hc
        · set ρ₀ : ℂ := 2 * s₀ - 1
          have qc : ρ₀ ∈ S := qq ρ₀ qR (by simp [ρ₀]; linarith)
            (by
              have hi : ρ₀.im = 2 * s₀.im := by simp [ρ₀]
              rw [abs_of_pos (by rw [hi]; linarith)] at qi; exact qi)
          have ql : qb ρ₀ = s₀ := Complex.ext (by simp [qb, qd]) (by simp [qb, ρ₀])
          have qg : (analyticOrderAt completedXi ρ₀).toNat = (analyticOrderAt riemannZeta ρ₀).toNat
            := by
            rw [anc (by linarith) (by linarith)]
          let qo : ℂ → ℂ := fun s => (((analyticOrderAt completedXi ρ₀).toNat : ℂ) / (s - qa ρ₀)) +
            ∑ ρ ∈ S.erase ρ₀, (((analyticOrderAt completedXi ρ).toNat : ℂ) / (s - qb ρ) +
            ((analyticOrderAt completedXi ρ).toNat : ℂ) / (s - qa ρ))
          have qm : AnalyticAt ℂ qo s₀ := by
            refine (analyticAt_const.div (analyticAt_id.sub analyticAt_const) fun h => ?_).add
              (Finset.analyticAt_fun_sum _ fun ρ hρ => ?_)
            · have := congr_arg Complex.im (sub_eq_zero.mp h)
              simp [ρ₀] at this; linarith
            · rcases mem_erase.mp hρ with ⟨qH, hm⟩
              refine (analyticAt_const.div (analyticAt_id.sub analyticAt_const) fun h => ?_).add
                (analyticAt_const.div (analyticAt_id.sub analyticAt_const) fun h => ?_)
              · have := congr_arg Complex.im (sub_eq_zero.mp h)
                simp at this
                exact qH (qj ρ hm ρ₀ qc (by simp [ρ₀]; linarith))
              · have := congr_arg Complex.im (sub_eq_zero.mp h)
                simp [qa] at this; linarith [(hS ρ hm).2.2.2.1]
          refine ⟨fun s => 2 * q (2 * s - 1) - qo s, qv.sub qm, ?_⟩
          filter_upwards [self_mem_nhdsWithin, qw.eventually qr] with s hs qT
          have qH : s - s₀ ≠ 0 := sub_ne_zero.mpr hs; rw [← Finset.add_sum_erase S _ qc, qT, ql, qg,
            show (2 * s - 1) - ρ₀ = 2 * (s - s₀) by simp [ρ₀]; ring]
          have hc : (2 : ℂ) * (((analyticOrderAt completedXi ρ₀).toNat : ℂ) / (2 * (s - s₀))) =
              ((analyticOrderAt completedXi ρ₀).toNat : ℂ) / (s - s₀) := by field_simp [qH]
          simp only [qo]; rw [qg] at hc ⊢; linear_combination hc
      · have hz := analyticOn_riemannZeta (2 * s₀ - 1) qk
        have qJ : AnalyticAt ℂ (fun s => ∑ ρ ∈ S, (((analyticOrderAt completedXi ρ).toNat : ℂ) / (s
          - qb ρ) + ((analyticOrderAt completedXi ρ).toNat : ℂ) / (s - qa ρ))) s₀ :=
          Finset.analyticAt_fun_sum _ fun ρ hρ => by
            rcases hS ρ hρ with ⟨q4, _, _, zn, _⟩
            rcases (completedXi_entire_and_symm.2.2 ρ).mp q4 with ⟨qY, _, _⟩
            refine (analyticAt_const.div (analyticAt_id.sub analyticAt_const) fun h => ?_).add
              (analyticAt_const.div (analyticAt_id.sub analyticAt_const) fun h => ?_)
            · have heq : 2 * s₀ - 1 = ρ := Complex.ext (by rw [qf, qn ρ hρ])
                (by have him : s₀.im = (qb ρ).im := congr_arg Complex.im (sub_eq_zero.mp h)
                    simp [qb] at him ⊢; linarith)
              exact qL (heq ▸ qY)
            · have heq : 2 * s₀ - 1 = starRingEnd ℂ ρ := Complex.ext (by simp [qf, qn ρ hρ])
                (by have him : s₀.im = (qa ρ).im := congr_arg Complex.im (sub_eq_zero.mp h)
                    simp [qa] at him ⊢; linarith)
              have zc : completedXi (starRingEnd ℂ ρ) = 0 := by rw [coc, q4, map_zero]
              exact qL (heq ▸ ((completedXi_entire_and_symm.2.2 _).mp zc).1)
        exact ⟨_, (analyticAt_const.mul (AnalyticAt.comp (g := fun z => deriv riemannZeta z /
          riemannZeta z) (f := fun w : ℂ => 2 * w - 1) (hz.deriv.div hz qL)
          ((analyticAt_const.fun_mul analyticAt_id).fun_sub analyticAt_const))).sub qJ,
          Eventually.of_forall fun _ => rfl⟩
    rcases zb with ⟨g₂, qB, qC⟩
    rcases q7 with ⟨g₃, qD, qE⟩
    refine ⟨fun s => -(deriv riemannZeta s / riemannZeta s) + g₂ s + g₃ s - ho s,
      ((q5.add qB).add qD).add q6, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds qh), qC, qE]
      with s zh zi zj
    rw [mee zh]; simp only [me, qs]; linear_combination zi + zj
  let R_T : ℂ → ℂ := fun s => if hs : s.re = (3 : ℝ) / 4 ∧ |s.im| ≤ T then Classical.choose (qe s
    hs.1 hs.2) s else -me1 s - qs s
  have qp : ∀ s₀ : ℂ, s₀.re = (3 : ℝ) / 4 → |s₀.im| ≤ T → AnalyticAt ℂ R_T s₀ := by
    intro s₀ h1 h2; have qx := Classical.choose_spec (qe s₀ h1 h2); refine qx.1.congr ?_
    rcases Metric.mem_nhds_iff.mp
      ((eventually_nhdsWithin_iff.mp qx.2).and qx.1.eventually_continuousAt)
      with ⟨ε, hε, qF⟩
    filter_upwards [ball_mem_nhds s₀ hε] with w hw
    by_cases q0 : w = s₀
    · subst q0; simp [R_T, h1, h2]
    · by_cases qu : w.re = (3 : ℝ) / 4 ∧ |w.im| ≤ T
      · simp only [R_T, qu]
        have qy := Classical.choose_spec (qe w qu.1 qu.2)
        have zd : (nhdsWithin w {w}ᶜ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
          (Metric.mem_closure_iff.mpr fun r hr =>
            ⟨w + ((r / 2 : ℝ) : ℂ), fun (h : w + ((r / 2 : ℝ) : ℂ) = w) => by
              have : r / 2 = 0 := ofReal_eq_zero.mp (by linear_combination h); linarith,
              by rw [dist_eq_norm, show w - (w + ((r / 2 : ℝ) : ℂ)) = -((r / 2 : ℝ) : ℂ) by ring,
                   norm_neg, norm_real, norm_of_nonneg (half_pos hr).le]; linarith⟩)
        have ze : Tendsto (fun z => -me1 z - qs z) (nhdsWithin w {w}ᶜ) (nhds (Classical.choose (qe w
          qu.1 qu.2) w)) := (qy.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (qy.2.mono fun _ h => h.symm)
        have zf : Tendsto (fun z => -me1 z - qs z) (nhdsWithin w {w}ᶜ) (nhds (Classical.choose (qe
          s₀ h1 h2) w)) := ((qF hw).2.tendsto.mono_left nhdsWithin_le_nhds).congr'
            (by filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw),
                  nhdsWithin_le_nhds (isOpen_ne.mem_nhds q0)] with z zk qL
                exact ((qF zk).1 qL).symm); exact tendsto_nhds_unique (l := nhdsWithin w {w}ᶜ) zf ze
      · simp only [R_T, qu]; exact ((qF hw).1 q0).symm
  let q2 : Set ℂ := (fun τ : ℝ => (3 / 4 : ℂ) + (τ : ℂ) * I) '' Set.Icc (-T) T
  have qt : IsCompact q2 :=
    isCompact_Icc.image (continuous_const.add (continuous_ofReal.mul continuous_const))
  let qN : Set ℂ := {w : ℂ | AnalyticAt ℂ R_T w}
  have qK : IsOpen qN := isOpen_iff_mem_nhds.mpr fun _ hw => hw.eventually_analyticAt
  have qz : q2 ⊆ qN := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact qp _ (by simp) (by simpa using abs_le.mpr hτ)
  rcases qt.exists_thickening_subset_open qK qz with ⟨δ₀, qG, zg⟩
  set η : ℝ := min (δ₀ / 2) (1 / 8); have hη : 0 < η := lt_min (half_pos qG) (by norm_num)
  refine ⟨η, S, R_T, hη, min_le_right _ _, fun ρ hρ => ⟨(hS ρ hρ).1, qn ρ hρ, (hS ρ hρ).2.2.2.1, (hS
    ρ hρ).2.2.2.2⟩, qq, fun δ hδ τ hτ => ?_, fun w hw => ?_⟩
  · have qV : ¬ ((((3 / 4 + δ : ℝ) : ℂ) + (τ : ℂ) * I).re = (3 : ℝ) / 4 ∧
        |(((3 / 4 + δ : ℝ) : ℂ) + (τ : ℂ) * I).im| ≤ T) := fun h => by
      simp at h; linarith [hδ.1]
    simp only [R_T, qV, ↓reduceDIte, qs, qb, qa]; ring
  · have qW : w ∈ qN := zg (Metric.mem_thickening_iff.mpr
      ⟨(3 / 4 : ℂ) + (w.im : ℂ) * I, ⟨w.im, hw.2, rfl⟩, by
        rw [dist_eq_norm]
        have heq : w - ((3 / 4 : ℂ) + (w.im : ℂ) * I) = ((w.re - 3 / 4 : ℝ) : ℂ) :=
          Complex.ext (by simp) (by simp); rw [heq, norm_real, norm_eq_abs]
        have zl : (3 : ℝ) / 4 - η ≤ w.re := hw.1.1; have zm : w.re ≤ (3 : ℝ) / 4 + η := hw.1.2
        have qX : |w.re - 3 / 4| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
        exact lt_of_le_of_lt qX (lt_of_le_of_lt (min_le_left _ _) (half_lt_self qG))⟩)
    exact qW.continuousAt.continuousWithinAt

private lemma los {T η : ℝ} (hT : 0 < T) (hη : 0 < η) (τ₀ : ℝ) : IntegrableOn (fun τ : ℝ => if τ =
  τ₀ then 0 else 1 + max 0 (log (η / |τ - τ₀|))) (Ioc (-T) T) ∧ ∀ δ ∈ Ioo (0 : ℝ) η, ∀ τ : ℝ, τ ≠ τ₀
  → (∫ x in δ..η, ‖(1 : ℂ) / ((x : ℂ) + I * ((τ - τ₀ : ℝ) : ℂ))‖) ≤ 1 + max 0 (log (η / |τ - τ₀|))
  := by
  refine ⟨?_, fun δ hδ τ qn => ?_⟩
  · have qa : IntegrableOn (fun u : ℝ => log |u|) (Ioc (-T - τ₀) (T - τ₀)) := by
      set B : ℝ := T + |τ₀| + 1
      have hB : 0 < B := by positivity
      have qo : IntervalIntegrable log volume 0 B := intervalIntegral.intervalIntegrable_log'
      have qb : IntegrableOn (fun u : ℝ => log |u|) (Ioo 0 B) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hB.le).mp qo).congr_fun
        (fun u hu => by rw [abs_of_pos hu.1]) measurableSet_Ioo
      have qc : IntegrableOn (fun u : ℝ => log |u|) (Ioo (-B) 0) := by simpa using qb.comp_neg
      have qe : IntegrableOn (fun u : ℝ => log |u|) (Ioo (-B) B) := by
        have h0 : IntegrableOn (fun u : ℝ => log |u|) (Ioo (-B) 0 ∪ Ioo 0 B) := qc.union qb
        refine h0.congr_set_ae ?_; have qi : Ioo (-B) B = (Ioo (-B) 0 ∪ Ioo 0 B) ∪ {0} := by
          ext u; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]; constructor
          · intro ⟨a, b⟩
            rcases lt_trichotomy u 0 with h | rfl | h
            · exact inl (inl ⟨a, h⟩)
            · exact inr rfl
            · exact inl (inr ⟨h, b⟩)
          · rintro ((⟨a, b⟩ | ⟨a, b⟩) | rfl)
            · exact ⟨a, by linarith⟩
            · exact ⟨by linarith, b⟩
            · exact ⟨by linarith, hB⟩
        rw [qi]; exact ae_eq_set.mpr
          ⟨measure_mono_null (fun x hx => by
             simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff] at hx
             exact hx.1.resolve_left hx.2) (measure_singleton 0),
           measure_mono_null (fun x hx => absurd (Set.mem_union_left _ hx.1) hx.2) measure_empty⟩
      exact qe.mono_set fun u hu => by
        simp only [Set.mem_Ioc, Set.mem_Ioo, B] at hu ⊢
        have := neg_le_abs τ₀; have := le_abs_self τ₀; exact ⟨by linarith, by linarith⟩
    have qf : IntegrableOn (fun τ : ℝ => log |τ - τ₀|) (Ioc (-T) T) := by
      rw [← integrable_indicator_iff measurableSet_Ioc] at qa ⊢; have := qa.comp_sub_right τ₀
      refine this.congr (Eventually.of_forall fun τ => ?_); simp only [indicator, Set.mem_Ioc]
      have qj : (-T - τ₀ < τ - τ₀ ∧ τ - τ₀ ≤ T - τ₀) ↔ (-T < τ ∧ τ ≤ T) := by
        constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases h : -T < τ ∧ τ ≤ T
      · rw [if_pos (qj.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (qj.mp h')), if_neg h]
    have qk : IntegrableOn (fun τ : ℝ => (1 : ℝ) + max 0 (log η - log |τ - τ₀|)) (Ioc (-T) T) :=
      (integrableOn_const (hs := by simp)).add ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith)).mp (inm ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      ((integrableOn_const (hs := by simp)).sub qf)))); refine qk.congr ?_
    have qg : ∀ᵐ τ : ℝ ∂(volume.restrict (Ioc (-T) T)), τ ≠ τ₀ :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [qg] with τ qn
    simp [qn, log_div hη.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr qn))]
  · set a := |τ - τ₀|
    have ha : 0 < a := abs_pos.mpr (sub_ne_zero.mpr qn)
    have qr : ∀ x : ℝ, 0 < x → ‖(1 : ℂ) / ((x : ℂ) + I * ((τ - τ₀ : ℝ) : ℂ))‖ ≤ (max x a)⁻¹ := by
      intro x hx; rw [one_div, norm_inv]
      refine inv_anti₀ (by positivity) (max_le ?_ ?_)
      · simpa [abs_of_pos hx] using abs_re_le_norm ((x : ℂ) + I * ((τ - τ₀ : ℝ) : ℂ))
      · simpa [a] using abs_im_le_norm ((x : ℂ) + I * ((τ - τ₀ : ℝ) : ℂ))
    have ql : IntervalIntegrable (fun x : ℝ => ‖(1 : ℂ) / ((x : ℂ) + I * ((τ - τ₀ : ℝ) : ℂ))‖)
      volume δ η :=
      ContinuousOn.intervalIntegrable fun x hx => by
        rw [uIcc_of_le hδ.2.le] at hx; have qs : (x : ℂ) + I * ((τ - τ₀ : ℝ) : ℂ) ≠ 0 := fun h => by
          have := congr_arg Complex.re h; simp at this; linarith [hδ.1, hx.1]
        exact (continuousWithinAt_const.div
          (continuous_ofReal.continuousWithinAt.add continuousWithinAt_const) qs).norm
    have qd : IntervalIntegrable (fun x : ℝ => (max x a)⁻¹) volume δ η :=
      ContinuousOn.intervalIntegrable fun x _ => ((continuous_id.max
      continuous_const).continuousAt.inv₀ (lt_of_lt_of_le ha (le_max_right x
      a)).ne').continuousWithinAt
    refine le_trans (integral_mono_on hδ.2.le ql qd fun x hx => qr x (lt_of_lt_of_le hδ.1 hx.1)) ?_
    have qm : IntervalIntegrable (fun x : ℝ => (max x a)⁻¹) volume 0 η :=
      ContinuousOn.intervalIntegrable fun x _ => ((continuous_id.max
      continuous_const).continuousAt.inv₀ (lt_of_lt_of_le ha (le_max_right x
      a)).ne').continuousWithinAt
    have qp : (∫ x in δ..η, (max x a)⁻¹) ≤ ∫ x in (0 : ℝ)..η, (max x a)⁻¹ := by
      have qq := (integral_add_adjacent_intervals
        (qm.mono_set (by
          rw [uIcc_of_le hδ.1.le, uIcc_of_le hη.le]
          exact Set.Icc_subset_Icc_right hδ.2.le)) qd).symm
      have qu : 0 ≤ ∫ x in (0 : ℝ)..δ, (max x a)⁻¹ := intervalIntegral.integral_nonneg hδ.1.le fun x
        _ => inv_nonneg.mpr (le_trans ha.le (le_max_right x a))
      linarith
    refine le_trans qp ?_; by_cases qh : η ≤ a
    · have heq : (∫ x in (0 : ℝ)..η, (max x a)⁻¹) = ∫ _x in (0 : ℝ)..η, a⁻¹ :=
        integral_congr fun x hx => by
          rw [uIcc_of_le hη.le] at hx; rw [max_eq_right (le_trans hx.2 qh)]
      rw [heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have : η * a⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one ha).mpr qh
      linarith [le_max_left (0 : ℝ) (log (η / a))]
    · have qt : a < η := lt_of_not_ge qh
      have qq := (integral_add_adjacent_intervals (ContinuousOn.intervalIntegrable (μ := volume) (a
        := 0) (b := a) fun x _ => ((continuous_id.max continuous_const).continuousAt.inv₀
        (lt_of_lt_of_le ha (le_max_right x a)).ne').continuousWithinAt)
        (ContinuousOn.intervalIntegrable (μ := volume) (a := a) (b := η) fun x _ =>
        ((continuous_id.max continuous_const).continuousAt.inv₀ (lt_of_lt_of_le ha (le_max_right x
        a)).ne').continuousWithinAt)).symm; change (∫ x in (0 : ℝ)..η, (max x a)⁻¹) =
        (∫ x in (0 : ℝ)..a, (max x a)⁻¹) + ∫ x in a..η, (max x a)⁻¹ at qq
      rw [qq]; have h1 : (∫ x in (0 : ℝ)..a, (max x a)⁻¹) = 1 := by
        rw [show (∫ x in (0 : ℝ)..a, (max x a)⁻¹) = ∫ _x in (0 : ℝ)..a, a⁻¹ from
          integral_congr fun x hx => by
            rw [uIcc_of_le ha.le] at hx; rw [max_eq_right hx.2]]
        simp [smul_eq_mul, mul_inv_cancel₀ ha.ne']
      have h2 : (∫ x in a..η, (max x a)⁻¹) = log (η / a) := by
        rw [show (∫ x in a..η, (max x a)⁻¹) = ∫ x in a..η, x⁻¹ from
          integral_congr fun x hx => by rw [uIcc_of_le qt.le] at hx; rw [max_eq_left hx.1],
          integral_inv_of_pos ha hη]
      rw [h1, h2]; linarith [le_max_right (0 : ℝ) (log (η / a))]

private lemma fem {T η : ℝ} (qe : 0 < T) {N₀ : ℕ} (qo : 1 ≤ N₀) {g : ℝ → ℝ} (qG : Measurable g) (qt
  : ∀ t : ℝ, (N₀ : ℝ) < t → 0 ≤ g t) {G : ℂ → ℂ} (qi : ∀ s : ℂ, (3 : ℝ) / 4 < s.re → G s = ∫ t in
  Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-s - 1)) (qc : ∀ s : ℂ, (3 : ℝ) / 4 < s.re → IntegrableOn (fun
  t : ℝ => (g t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1)) :
    let I_bad : ℝ := ∫ t in Ioc (1 : ℝ) (N₀ : ℝ), |g t| * t ^ (-(7 : ℝ) / 4)
    ∀ δ ∈ Ioo (0 : ℝ) η, ∀ u : ℝ, log (N₀ : ℝ) + 1 < u → -(4 * |I_bad| / (T * (u - log (N₀ : ℝ)) ^
      2)) ≤ (∫ τ in Ioc (-T) T, ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (u : ℂ)) * G
        (((3 / 4
      + δ : ℝ) : ℂ) + (τ : ℂ) * I)).re := by
  intro I_bad
  rcases fep qe with ⟨qg, qz, qm, qn, _⟩
  intro δ hδ u hu
  let sτ : ℝ → ℂ := fun τ => ((3 / 4 + δ : ℝ) : ℂ) + (τ : ℂ) * I
  have qA : ∀ τ, (3 : ℝ) / 4 < (sτ τ).re := fun τ => by simp [sτ]; linarith [hδ.1]
  let H : ℝ × ℝ → ℂ := fun p => ((1 - |p.1| / T : ℝ) : ℂ) * Complex.exp (I * (p.1 : ℂ) * (u : ℂ)) *
    ((g p.2
    : ℂ) * (p.2 : ℂ) ^ (-sτ p.1 - 1))
  have qd : IntegrableOn (fun t : ℝ => |g t| * t ^ (-(3 / 4 + δ) - 1)) (Ioi 1) :=
    IntegrableOn.congr_fun (qc (((3 / 4 + δ : ℝ) : ℂ)) (by simp; linarith [hδ.1])).norm
      (fun t ht => by
        have qa : 0 < t := lt_trans one_pos ht; rw [norm_mul, norm_real, norm_eq_abs,
          norm_cpow_eq_rpow_re_of_pos qa]; simp) measurableSet_Ioi
  have qp : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (-T) T) := integrableOn_const (hs := by simp)
  have qh : IntegrableOn (fun p : ℝ × ℝ => |g p.2| * p.2 ^ (-(3 / 4 + δ) - 1)) (Ioc (-T) T ×ˢ Ioi 1)
    := by
    have hp := qp.mul_prod qd; rw [prod_restrict] at hp
    exact hp.congr (Eventually.of_forall fun p => by simp [one_mul])
  have qf : AEStronglyMeasurable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (-sτ p.1 - 1)) (volume.restrict (Ioc
    (-T) T ×ˢ Ioi 1)) := by
    have qq : Continuous (fun p : ℝ × ℝ => -sτ p.1 - 1) := (((continuous_const : Continuous fun _ :
      ℝ × ℝ => ((3 / 4 + δ : ℝ) : ℂ)).add ((continuous_ofReal.comp continuous_fst).mul
      continuous_const)).neg).sub continuous_const
    have qr : Measurable (fun p : ℝ × ℝ => ((log p.2 : ℝ) : ℂ)) :=
      continuous_ofReal.measurable.comp (Real.measurable_log.comp measurable_snd)
    refine (Complex.continuous_exp.measurable.comp
      (qr.mul qq.measurable)).aestronglyMeasurable.congr ?_; filter_upwards [ae_restrict_mem
      (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
    have qa : 0 < p.2 := lt_trans one_pos hp.2
    change Complex.exp (((log p.2 : ℝ) : ℂ) * (-sτ p.1 - 1)) = _
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr qa.ne'), ofReal_log qa.le]
  have qB : IntegrableOn H (Ioc (-T) T ×ˢ Ioi 1) := qh.mono' ((((continuous_ofReal.comp
    (continuous_const.sub (continuous_fst.abs.div_const T))).mul (Complex.continuous_exp.comp
    ((continuous_const.mul (continuous_ofReal.comp continuous_fst)).mul
    continuous_const))).measurable.aestronglyMeasurable).mul ((continuous_ofReal.measurable.comp
    (qG.comp measurable_snd)).aestronglyMeasurable.mul qf))
      (by
        filter_upwards [ae_restrict_mem
          (measurableSet_Ioc.prod measurableSet_Ioi)] with p ⟨hτ, ht⟩
        have qa : 0 < p.2 := lt_trans one_pos ht; have h1 : 0 ≤ 1 - |p.1| / T :=
          sub_nonneg.mpr ((div_le_one qe).mpr (abs_le.mpr ⟨hτ.1.le, hτ.2⟩))
        have he : ‖Complex.exp (I * (p.1 : ℂ) * (u : ℂ))‖ = 1 := by
          rw [show I * (p.1 : ℂ) * (u : ℂ) = ((p.1 * u : ℝ) : ℂ) * I by
            push_cast; ring]
          exact norm_exp_ofReal_mul_I _
        simp only [H, norm_mul, he, mul_one, norm_real, norm_of_nonneg h1,
          norm_eq_abs, norm_cpow_eq_rpow_re_of_pos qa]
        have hre' : (-sτ p.1 - 1).re = -(3 / 4 + δ) - 1 := by simp [sτ]
        rw [hre']; have qu : 1 - |p.1| / T ≤ 1 := sub_le_self _ (div_nonneg (abs_nonneg p.1) qe.le)
        have ql : 0 ≤ |g p.2| * p.2 ^ (-(3 / 4 + δ) - 1) :=
          mul_nonneg (abs_nonneg _) (rpow_nonneg qa.le _)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right qu ql)
  have qv : (∫ τ in Ioc (-T) T, ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (u : ℂ)) * G
    (sτ τ)) =
    ∫ t in Ioi (1 : ℝ), ((g t * t ^ (-(3 / 4 + δ) - 1) * fe T (u - log t) : ℝ) : ℂ) := by
    have h1 : (∫ τ in Ioc (-T) T, ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (u : ℂ)) * G
      (sτ τ))
      = ∫ τ in Ioc (-T) T, ∫ t in Ioi (1 : ℝ), H (τ, t) :=
      setIntegral_congr_fun measurableSet_Ioc fun τ _ => by
        rw [qi _ (qA τ), ← MeasureTheory.integral_const_mul]
    have qI : Integrable (Function.uncurry fun τ t => H (τ, t)) ((volume.restrict (Ioc (-T) T)).prod
      (volume.restrict (Ioi 1))) := by
      rwa [prod_restrict]
    rw [h1, integral_integral_swap qI]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have qa : 0 < t := lt_trans one_pos ht
    have qJ : ∀ τ : ℝ, H (τ, t) = ((g t * t ^ (-(3 / 4 + δ) - 1) : ℝ) : ℂ) * (((1 - |τ| / T : ℝ) :
      ℂ) *
            Complex.exp (I * (τ : ℂ) * ((u - log t : ℝ) : ℂ))) := fun τ => by
      simp only [H, sτ]
      rw [ofReal_mul, ofReal_cpow qa.le, cpow_def_of_ne_zero (ofReal_ne_zero.mpr qa.ne'),
        cpow_def_of_ne_zero (ofReal_ne_zero.mpr qa.ne'), ← ofReal_log qa.le]
      have : ∀ (a b c d : ℂ), a * Complex.exp b * (c * Complex.exp d) =
          c * a * Complex.exp (b + d) := fun _ _ _ _ => by rw [Complex.exp_add]; ring
      rw [this]; have h2 : ∀ (a b c d : ℂ), c * Complex.exp d * (a * Complex.exp b) =
          c * a * Complex.exp (d + b) := fun _ _ _ _ => by rw [Complex.exp_add]; ring
      rw [h2]; congr 2; push_cast; ring
    simp_rw [qJ, MeasureTheory.integral_const_mul, ← fee qe]
    push_cast; ring
  have qb : IntegrableOn (fun t : ℝ => g t * t ^ (-(3 / 4 + δ) - 1) * fe T (u - log t)) (Ioi 1) :=
    (qd.mul_const T).mono' ((qG.mul (measurable_id.pow_const _)).mul (qn.measurable.comp
    (measurable_const.sub Real.measurable_log)) ).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have qa : 0 < t := lt_trans one_pos ht
          have qw : 0 ≤ t ^ (-(3 / 4 + δ) - 1) := rpow_nonneg qa.le _
          rw [norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg qw, abs_of_nonneg (qg _)]
          exact mul_le_mul_of_nonneg_left (qz _) (mul_nonneg (abs_nonneg _) qw))
  rw [qv, integral_complex_ofReal, ofReal_re]
  have qs : Ioc (1 : ℝ) (N₀ : ℝ) ∪ Ioi (N₀ : ℝ) = Ioi 1 :=
    Set.Ioc_union_Ioi_eq_Ioi (by exact_mod_cast qo)
  rw [← qs, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (qb.mono_set
    Set.Ioc_subset_Ioi_self) (qb.mono_set (Set.Ioi_subset_Ioi (by exact_mod_cast qo)))]
  have qx : 0 ≤ ∫ t in Ioi (N₀ : ℝ), g t * t ^ (-(3 / 4 + δ) - 1) * fe T (u - log t) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      have qa : 0 < t := lt_trans (by exact_mod_cast (show 0 < N₀ by omega)) (Set.mem_Ioi.mp ht)
      mul_nonneg (mul_nonneg (qt t (Set.mem_Ioi.mp ht)) (rpow_nonneg qa.le _)) (qg _)
  have qj : IntegrableOn (fun t : ℝ => |g t| * t ^ (-(7 : ℝ) / 4)) (Ioc 1 (N₀ : ℝ)) := by
    have qC := (IntegrableOn.mono_set (qc (((3 / 4 + δ / 2 : ℝ) : ℂ))
      (by simp; linarith [hδ.1])).norm (show Ioc (1 : ℝ) (N₀ : ℝ) ⊆ Ioi 1 from
      Set.Ioc_subset_Ioi_self)).mul_const ((N₀ : ℝ) ^ (δ / 2))
    refine qC.mono' ((continuous_abs.measurable.comp qG).mul (measurable_id.pow_const
      _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have qa : 0 < t := lt_trans one_pos ht.1
    have qK : 0 ≤ t ^ (-(7 : ℝ) / 4) := rpow_nonneg qa.le _
    rw [norm_of_nonneg (mul_nonneg (abs_nonneg _) qK), norm_mul,
      norm_real, norm_eq_abs, norm_cpow_eq_rpow_re_of_pos qa]
    have qA : (-(((3 / 4 + δ / 2 : ℝ) : ℂ)) - 1).re = -(7 : ℝ) / 4 - δ / 2 := by simp; ring
    rw [qA, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc t ^ (-(7 : ℝ) / 4)
        = t ^ (-(7 : ℝ) / 4 - δ / 2) * t ^ (δ / 2) := by rw [← rpow_add qa]; congr 1; ring
      _ ≤ t ^ (-(7 : ℝ) / 4 - δ / 2) * (N₀ : ℝ) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow qa.le ht.2 (half_pos hδ.1).le)
            (rpow_nonneg qa.le _)
  have qk : ‖∫ t in Ioc (1 : ℝ) (N₀ : ℝ),
      g t * t ^ (-(3 / 4 + δ) - 1) * fe T (u - log t)‖ ≤
      4 * |I_bad| / (T * (u - log (N₀ : ℝ)) ^ 2) := by
    set qD := 4 / (T * (u - log (N₀ : ℝ)) ^ 2)
    have h1 : ‖∫ t in Ioc (1 : ℝ) (N₀ : ℝ), g t * t ^ (-(3 / 4 + δ) - 1) * fe T (u - log t)‖ ≤ ∫ t
      in Ioc (1 : ℝ) (N₀ : ℝ), (|g t| * t ^ (-(7 : ℝ) / 4)) * qD := by
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) (setIntegral_mono_on
        (qb.mono_set Set.Ioc_subset_Ioi_self).norm (qj.mul_const qD) measurableSet_Ioc fun t ht =>
        ?_); have qa : 0 < t := lt_trans one_pos ht.1; have qH : 1 < u - log t := by
        have := log_le_log qa ht.2; linarith
      have qE : 0 ≤ t ^ (-(3 / 4 + δ) - 1) := rpow_nonneg qa.le _
      have qF : 0 ≤ t ^ (-(7 : ℝ) / 4) := rpow_nonneg qa.le _
      rw [norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg qE, abs_of_nonneg (qg _)]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht.1.le
        (by linarith [hδ.1])) (abs_nonneg _)) (le_trans (qm _ (by linarith))
        (div_le_div_of_nonneg_left (by norm_num) (mul_pos qe (sq_pos_of_pos (by linarith)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
        (by linarith [log_le_log qa ht.2]) 2) qe.le))) (qg _) (mul_nonneg (abs_nonneg _) qF)
    rw [MeasureTheory.integral_mul_const] at h1; refine le_trans h1 ?_
    have hI : I_bad ≤ |I_bad| := le_abs_self _; simp only [qD]
    calc I_bad * (4 / (T * (u - log (N₀ : ℝ)) ^ 2))
        ≤ |I_bad| * (4 / (T * (u - log (N₀ : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_right hI (by positivity)
      _ = 4 * |I_bad| / (T * (u - log (N₀ : ℝ)) ^ 2) := by ring
  have qy : -(4 * |I_bad| / (T * (u - log (N₀ : ℝ)) ^ 2)) ≤ ∫ t in Ioc (1 : ℝ) (N₀ : ℝ), g t * t ^
    (-(3 / 4 + δ) - 1) * fe T (u - log t) := (abs_le.mp (by rwa [norm_eq_abs] at qk)).1; linarith

private lemma fed {T B₀ sgn u₀ : ℝ} (zk : 2 ≤ T) (qw : sgn = 1 ∨ sgn = -1) (qk : ∀ F : Finset ℂ, (∀
  ρ ∈ F, completedXi ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im) → (∑ ρ ∈ F, ((analyticOrderAt
  completedXi ρ).toNat : ℝ) / ((9 : ℝ) / 4 + ρ.im ^ 2)) ≤ B₀) (S : Finset ℂ) (hS : ∀ ρ ∈ S,
  completedXi ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ 2 * T) (qx : ∀ ρ : ℂ, completedXi ρ =
  0 → 0 < ρ.im → ρ.im ≤ 2 * T → ρ ∈ S) (qZ : ∀ ρ ∈ S, ∃ m : ℤ, |u₀ * (ρ.im / (4 * pi)) - (m : ℝ)| ≤
  1 / ((100 * ((∑ ρ ∈ S, (analyticOrderAt completedXi ρ).toNat) + 1) : ℕ) : ℝ)) (qu : 16 * (1 + ((∑
  ρ ∈ S, (analyticOrderAt completedXi ρ).toNat : ℕ) : ℝ)) / T ≤ u₀ - sgn * (pi / T)) :
    let u : ℝ := u₀ - sgn * (pi / T)
    let pPos : ℂ → ℂ := fun ρ => (3 / 4 : ℂ) + ((ρ.im / 2 : ℝ) : ℂ) * I
    let pNeg : ℂ → ℂ := fun ρ => (3 / 4 : ℂ) + ((-(ρ.im / 2) : ℝ) : ℂ) * I
    (∑ ρ ∈ S, ((sgn : ℂ) * ((analyticOrderAt completedXi ρ).toNat : ℂ) / pPos ρ * (∫ y in Ioi (0 :
      ℝ), Complex.exp (I * ((ρ.im / 2 : ℝ) : ℂ) * (y : ℂ)) * ((fe T (u - y) : ℝ) : ℂ)) + (sgn : ℂ) *
      ((analyticOrderAt completedXi ρ).toNat : ℂ) / pNeg ρ * (∫ y in Ioi (0 : ℝ), Complex.exp (I *
        ((-(ρ.im
      / 2) : ℝ) : ℂ) * (y : ℂ)) * ((fe T (u - y) : ℝ) : ℂ)))).re ≤ 2 * pi * (6 * B₀ + 1 / 2 -
      ((zetaZeroCount T : ℝ) - (zetaZeroCount (3 / 2) : ℝ)) / T) + 1 := by
  intro u pPos pNeg
  have qc : 0 < T := by linarith
  have qf : 0 < u := lt_of_lt_of_le (by positivity) qu
  have qq : sgn * sgn = 1 := by rcases qw with rfl | rfl <;> norm_num
  have qb : |sgn| = 1 := by rcases qw with rfl | rfl <;> norm_num
  set qa : ℕ := ∑ ρ ∈ S, (analyticOrderAt completedXi ρ).toNat; set Q : ℕ := 100 * (qa + 1)
  set q1 : ℂ := ∑ ρ ∈ S, ((sgn : ℂ) * ((analyticOrderAt completedXi ρ).toNat : ℂ) / pPos ρ * (∫ y in
    Ioi (0 : ℝ), Complex.exp (I * ((ρ.im / 2 : ℝ) : ℂ) * (y : ℂ)) * ((fe T (u - y) : ℝ) : ℂ)) + (sgn
      : ℂ) *
    ((analyticOrderAt completedXi ρ).toNat : ℂ) / pNeg ρ * (∫ y in Ioi (0 : ℝ), Complex.exp (I *
      ((-(ρ.im /
    2) : ℝ) : ℂ) * (y : ℂ)) * ((fe T (u - y) : ℝ) : ℂ)))
  let qd : ℂ → ℝ := fun ρ => 2 * pi * (1 - ρ.im / (2 * T)) * 4 * ((analyticOrderAt completedXi
    ρ).toNat : ℝ) * (sgn * (Complex.exp (I * ((ρ.im / 2 : ℝ) : ℂ) * (u : ℂ)) / ((3 / 2 : ℂ) + (ρ.im
      : ℂ) *
    I)).re)
  have qz : q1.re ≤ (∑ ρ ∈ S, qd ρ) + 1 := by
    have q2 : q1.re - ∑ ρ ∈ S, qd ρ ≤ ∑ ρ ∈ S, (4 * ((analyticOrderAt completedXi ρ).toNat : ℝ)) *
      (4 / (T * u)) := by
      rw [Complex.re_sum, ← sum_sub_distrib]
      refine sum_le_sum fun ρ hρ => ?_
      rcases hS ρ hρ with ⟨_, _, _, qy, qp⟩
      have q5 : max (0 : ℝ) (1 - |ρ.im / 2| / T) = 1 - ρ.im / (2 * T) := by
        rw [abs_of_pos (half_pos qy), show ρ.im / 2 / T = ρ.im / (2 * T) by ring]
        exact max_eq_right (sub_nonneg.mpr ((div_le_one (by positivity)).mpr qp))
      have h1m' : max (0 : ℝ) (1 - |-(ρ.im / 2)| / T) = 1 - ρ.im / (2 * T) := by rwa [abs_neg]
      set c₁ : ℂ := (sgn : ℂ) * ((analyticOrderAt completedXi ρ).toNat : ℂ) / pPos ρ
      set c₂ : ℂ := (sgn : ℂ) * ((analyticOrderAt completedXi ρ).toNat : ℂ) / pNeg ρ
      have qB : (c₁ * (((2 * pi * (1 - ρ.im / (2 * T)) : ℝ) : ℂ) * Complex.exp (I * ((ρ.im / 2 : ℝ)
        : ℂ) *
        (u : ℂ))) + c₂ * (((2 * pi * (1 - ρ.im / (2 * T)) : ℝ) : ℂ) * Complex.exp (I * ((-(ρ.im / 2)
          : ℝ) :
        ℂ) * (u : ℂ)))).re = qd ρ := by
        have qC : c₂ * (((2 * pi * (1 - ρ.im / (2 * T)) : ℝ) : ℂ) * Complex.exp (I * ((-(ρ.im / 2) :
          ℝ) :
          ℂ) * (u : ℂ))) = starRingEnd ℂ (c₁ * (((2 * pi * (1 - ρ.im / (2 * T)) : ℝ) : ℂ) *
            Complex.exp (I
          * ((ρ.im / 2 : ℝ) : ℂ) * (u : ℂ)))) := by
          simp only [c₁, c₂, pPos, pNeg, map_mul, map_div₀, conj_ofReal, map_natCast,
            ← Complex.exp_conj]; congr 1
          · congr 1; simp only [map_add, map_div₀, map_mul, map_ofNat, conj_ofReal,
              conj_I, ofReal_neg]; ring
          · congr 2; simp only [conj_I, ofReal_neg]; ring
        rw [qC, show ∀ z : ℂ, (z + starRingEnd ℂ z).re = 2 * z.re from fun z => by
          simp; ring]
        have q6 : pPos ρ = ((1 / 2 : ℂ)) * ((3 / 2 : ℂ) + (ρ.im : ℂ) * I) := by simp [pPos]; ring
        have qD : (c₁ * (((2 * pi * (1 - ρ.im / (2 * T)) : ℝ) : ℂ) * Complex.exp (I * ((ρ.im / 2 :
          ℝ) : ℂ)
          * (u : ℂ)))).re = 2 * pi * (1 - ρ.im / (2 * T)) * 2 * ((analyticOrderAt completedXi
          ρ).toNat : ℝ) * (sgn * (Complex.exp (I * ((ρ.im / 2 : ℝ) : ℂ) * (u : ℂ)) / ((3 / 2 : ℂ) +
            (ρ.im :
          ℂ) * I)).re) := by
          have heq : c₁ * (((2 * pi * (1 - ρ.im / (2 * T)) : ℝ) : ℂ) * Complex.exp (I * ((ρ.im / 2 :
            ℝ) :
            ℂ) * (u : ℂ))) = (((2 * pi * (1 - ρ.im / (2 * T)) * 2 * ((analyticOrderAt completedXi
            ρ).toNat : ℝ) * sgn : ℝ) : ℂ)) * (Complex.exp (I * ((ρ.im / 2 : ℝ) : ℂ) * (u : ℂ)) / ((3
              / 2 :
            ℂ) + (ρ.im : ℂ) * I)) := by
            simp only [c₁, q6]; push_cast; have q7 : (3 / 2 : ℂ) + (ρ.im : ℂ) * I ≠ 0 := fun h => by
              have := congr_arg Complex.re h; simp at this
            field_simp [q7]
          rw [heq, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; ring
        rw [qD]; simp only [qd]; ring
      have qE : ‖c₁‖ ≤ 2 * ((analyticOrderAt completedXi ρ).toNat : ℝ) := by
        simp only [c₁, norm_div, norm_mul, norm_real, norm_eq_abs, qb,
          one_mul, Complex.norm_natCast]
        have : (3 : ℝ) / 4 ≤ ‖pPos ρ‖ := le_trans (by simp [pPos]) (re_le_norm _)
        exact (div_le_iff₀ (by linarith)).mpr
          (by nlinarith [show (0 : ℝ) ≤ (analyticOrderAt completedXi ρ).toNat from
            Nat.cast_nonneg _])
      have qF : ‖c₂‖ ≤ 2 * ((analyticOrderAt completedXi ρ).toNat : ℝ) := by
        simp only [c₂, norm_div, norm_mul, norm_real, norm_eq_abs, qb,
          one_mul, Complex.norm_natCast]
        have : (3 : ℝ) / 4 ≤ ‖pNeg ρ‖ := le_trans (by simp [pNeg]) (re_le_norm _)
        exact (div_le_iff₀ (by linarith)).mpr
          (by nlinarith [show (0 : ℝ) ≤ (analyticOrderAt completedXi ρ).toNat from
            Nat.cast_nonneg _])
      have q3 := (fes qc (ρ.im / 2) qf).2; have q4 := (fes qc (-(ρ.im / 2)) qf).2
      rw [q5] at q3; rw [h1m'] at q4; rw [← qB, ← Complex.sub_re]; refine le_trans (re_le_norm _) ?_
      rw [show ∀ a1 a2 b1 b2 : ℂ, (a1 + a2) - (b1 + b2) = (a1 - b1) + (a2 - b2) from
        fun _ _ _ _ => by ring, ← mul_sub, ← mul_sub]; refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul]; have p1 := mul_le_mul qE q3 (norm_nonneg _) (by positivity)
      have p2 := mul_le_mul qF q4 (norm_nonneg _) (by positivity); linarith
    have qG : (∑ ρ ∈ S, (4 * ((analyticOrderAt completedXi ρ).toNat : ℝ)) * (4 / (T * u))) ≤ 1 := by
      rw [← sum_mul, ← mul_sum]
      have qQ : (∑ ρ ∈ S, ((analyticOrderAt completedXi ρ).toNat : ℝ)) = (qa : ℝ) := by simp [qa]
      rw [qQ]; have zg : 16 * (qa : ℝ) ≤ T * u := by
        have := (div_le_iff₀ qc).mp qu; linarith
      have qr : 0 < T * u := mul_pos qc qf; rw [mul_div_assoc', div_le_one qr]; linarith
    linarith
  have qg : ∀ ρ ∈ S, qd ρ ≤ 2 * pi * (6 * ((analyticOrderAt completedXi ρ).toNat : ℝ) / ((9 : ℝ) / 4
    + ρ.im ^ 2) + ((analyticOrderAt completedXi ρ).toNat : ℝ) / (2 * ((qa : ℝ) + 1)) - (if (3 : ℝ) /
    2 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt completedXi ρ).toNat : ℝ) / T else 0)) := by
    intro ρ hρ
    rcases hS ρ hρ with ⟨_, _, _, qy, qp⟩
    rcases qZ ρ hρ with ⟨m, hm⟩
    set α : ℝ := pi * ρ.im / (2 * T); set θ : ℝ := ρ.im / 2 * u
    set θ₀ : ℝ := (m : ℝ) * (2 * pi) - sgn * α; have ql : |θ - θ₀| ≤ 2 * pi / (Q : ℝ) := by
      have heq : θ - θ₀ = 2 * pi * (u₀ * (ρ.im / (4 * pi)) - (m : ℝ)) := by
        simp only [θ, θ₀, u, α]; field_simp [pi_pos.ne', qc.ne']; ring
      rw [heq, abs_mul, abs_of_pos two_pi_pos]
      have hm' : |u₀ * (ρ.im / (4 * pi)) - (m : ℝ)| ≤ 1 / (Q : ℝ) := hm
      calc 2 * pi * |u₀ * (ρ.im / (4 * pi)) - (m : ℝ)|
          ≤ 2 * pi * (1 / (Q : ℝ)) := mul_le_mul_of_nonneg_left hm' two_pi_pos.le
        _ = 2 * pi / (Q : ℝ) := mul_one_div _ _
    have qm : ‖Complex.exp (I * ((ρ.im / 2 : ℝ) : ℂ) * (u : ℂ)) - Complex.exp (I * (θ₀ : ℂ))‖ ≤ 2 *
      pi / (Q : ℝ)
      := by
      have h1 : I * ((ρ.im / 2 : ℝ) : ℂ) * (u : ℂ) = ((θ : ℝ) : ℂ) * I := by
        simp only [θ]; push_cast; ring
      have h2 : I * (θ₀ : ℂ) = (θ₀ : ℂ) * I := mul_comm _ _; rw [h1, h2]
      have qR : Complex.exp ((θ : ℂ) * I) - Complex.exp ((θ₀ : ℂ) * I) = Complex.exp ((θ₀ : ℂ) * I)
        * (Complex.exp (((θ - θ₀ :
        ℝ) : ℂ) * I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [qR, norm_mul, norm_exp_ofReal_mul_I, one_mul]
      have q8 := (convex_Icc (min 0 (θ - θ₀)) (max 0 (θ - θ₀)) ).norm_image_sub_le_of_norm_deriv_le
        (f := fun x : ℝ => Complex.exp ((x : ℂ) * I)) (fun x _ => ((hasDerivAt_exp _).comp x
        ((ofRealCLM.hasDerivAt (x := x)).mul_const I)).differentiableAt)
        (fun x _ => by
          have hd : deriv (fun y : ℝ => Complex.exp ((y : ℂ) * I)) x = Complex.exp ((x : ℂ) * I) * I
            :=
            (((hasDerivAt_exp _).comp x ((ofRealCLM.hasDerivAt (x := x)).mul_const I)).congr_deriv
            (by simp)).deriv
          rw [hd, norm_mul, norm_exp_ofReal_mul_I, norm_I, mul_one])
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      have hmv' : ‖Complex.exp (((θ - θ₀ : ℝ) : ℂ) * I) - 1‖ ≤ |θ - θ₀| := by simpa [norm_eq_abs]
        using q8
      exact le_trans hmv' ql
    have qv : sgn * (Complex.exp (I * (θ₀ : ℂ)) / ((3 / 2 : ℂ) + (ρ.im : ℂ) * I)).re = (sgn * (3 /
      2) * cos
      α - ρ.im * sin α) / ((9 : ℝ) / 4 + ρ.im ^ 2) := by
      have qH : Complex.exp (I * (θ₀ : ℂ)) = ((cos α : ℝ) : ℂ) - ((sgn * sin α : ℝ) : ℂ) * I := by
        have qS : Complex.exp (I * (θ₀ : ℂ)) = Complex.exp (((-sgn * α : ℝ) : ℂ) * I) := by
          simp only [θ₀]; push_cast; rw [show I * ((m : ℂ) * (2 * (pi : ℂ)) - (sgn : ℂ) * (α : ℂ)) =
            (m : ℂ) * (2 * (pi : ℂ) * I) + (-(sgn : ℂ) * (α : ℂ)) * I
            by ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
        rw [qS, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
        rcases qw with rfl | rfl <;> simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
      have qn : (0 : ℝ) < (9 : ℝ) / 4 + ρ.im ^ 2 := by positivity
      have qT : Complex.exp (I * (θ₀ : ℂ)) / ((3 / 2 : ℂ) + (ρ.im : ℂ) * I) = (((cos α : ℝ) : ℂ) -
        ((sgn *
        sin α : ℝ) : ℂ) * I) * ((3 / 2 : ℂ) - (ρ.im : ℂ) * I) / (((9 / 4 + ρ.im ^ 2 : ℝ) : ℂ)) := by
        rw [qH, div_eq_div_iff (fun h => by have := congr_arg Complex.re h; simp at this)
          (ofReal_ne_zero.mpr qn.ne')]
        have qU : I ^ 2 = -1 := I_sq
        simp only [ofReal_add, ofReal_div, ofReal_pow, ofReal_mul, Complex.ofReal_ofNat]
        linear_combination (((cos α : ℝ) : ℂ) - (sgn : ℂ) * ((sin α : ℝ) : ℂ) * I) * (ρ.im : ℂ) ^ 2
          * qU
      rw [qT, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
      simp only [ofReal_re, ofReal_im, mul_zero, sub_zero, Complex.mul_re, Complex.sub_re,
        Complex.sub_im, Complex.mul_im, I_re, I_im, mul_one, add_zero, sub_self]
      have qI : ((3 : ℂ) / 2).re = 3 / 2 := by norm_num
      have qJ : ((3 : ℂ) / 2).im = 0 := by norm_num
      rw [qI, qJ, div_eq_mul_inv]
      linear_combination -(ρ.im * sin α * ((9 : ℝ) / 4 + ρ.im ^ 2)⁻¹) * qq
    have qK : sgn * (Complex.exp (I * ((ρ.im / 2 : ℝ) : ℂ) * (u : ℂ)) / ((3 / 2 : ℂ) + (ρ.im : ℂ) *
      I)).re
      ≤ (sgn * (3 / 2) * cos α - ρ.im * sin α) / ((9 : ℝ) / 4 + ρ.im ^ 2) + (4 * pi / (3 * (Q : ℝ)))
      := by
      rw [← qv]
      have hd : sgn * (Complex.exp (I * ((ρ.im / 2 : ℝ) : ℂ) * (u : ℂ)) / ((3 / 2 : ℂ) + (ρ.im : ℂ)
        *
        I)).re - sgn * (Complex.exp (I * (θ₀ : ℂ)) / ((3 / 2 : ℂ) + (ρ.im : ℂ) * I)).re ≤
          ‖(Complex.exp (I *
        ((ρ.im / 2 : ℝ) : ℂ) * (u : ℂ)) - Complex.exp (I * (θ₀ : ℂ))) / ((3 / 2 : ℂ) + (ρ.im : ℂ) *
          I)‖
        := by
        rw [← mul_sub, ← Complex.sub_re, ← sub_div]; refine le_trans (le_abs_self _) ?_
        rw [abs_mul, qb, one_mul]; exact abs_re_le_norm _
      have qV : (3 : ℝ) / 2 ≤ ‖(3 / 2 : ℂ) + (ρ.im : ℂ) * I‖ := le_trans (by simp) (re_le_norm _)
      rw [norm_div] at hd
      have hq : ‖Complex.exp (I * ((ρ.im / 2 : ℝ) : ℂ) * (u : ℂ)) - Complex.exp (I * (θ₀ : ℂ))‖ /
        ‖(3 / 2 : ℂ) +
        (ρ.im : ℂ) * I‖ ≤ 4 * pi / (3 * (Q : ℝ)) := by
        calc _ ≤ (2 * pi / (Q : ℝ)) / (3 / 2) :=
              div_le_div₀ (by positivity) qm (by norm_num) qV
          _ = 4 * pi / (3 * (Q : ℝ)) := by ring
      linarith
    have qs : 0 ≤ sin α := Real.sin_nonneg_of_nonneg_of_le_pi (by simp only [α]; positivity)
      (by simp only [α]; rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos])
    have qN : (1 - ρ.im / (2 * T)) * 4 * (ρ.im * sin α / ((9 : ℝ) / 4 + ρ.im ^ 2)) ≥ (if (3 : ℝ) / 2
      < ρ.im ∧ ρ.im ≤ T then (1 : ℝ) / T else 0) := by
      split_ifs with hband
      · have qo : α ≤ pi / 2 := by
          simp only [α]; rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos, hband.2]
        have qe : ρ.im / T ≤ sin α := by
          have hj := Real.mul_le_sin (by simp only [α]; positivity : 0 ≤ α) qo
          have qW : 2 / pi * α = ρ.im / T := by simp only [α]; field_simp [pi_pos.ne', qc.ne']
          rwa [qW] at hj
        have h1 : (1 : ℝ) / 2 ≤ 1 - ρ.im / (2 * T) := by
          have : ρ.im / (2 * T) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [hband.2]
          linarith
        have h2 : (1 : ℝ) / (2 * T) ≤ ρ.im * sin α / ((9 : ℝ) / 4 + ρ.im ^ 2) := by
          calc (1 : ℝ) / (2 * T)
              ≤ (ρ.im ^ 2 / T) / ((9 : ℝ) / 4 + ρ.im ^ 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity),
                  show ρ.im ^ 2 / T * (2 * T) = 2 * (ρ.im ^ 2 / T * T) by ring,
                  div_mul_cancel₀ _ qc.ne']; nlinarith [hband.1]
            _ ≤ (ρ.im * sin α) / ((9 : ℝ) / 4 + ρ.im ^ 2) :=
                div_le_div_of_nonneg_right
                  (by rw [sq, mul_div_assoc]
                      exact mul_le_mul_of_nonneg_left qe qy.le)
                  (by positivity)
        calc (1 : ℝ) / T = (1 / 2) * 4 * (1 / (2 * T)) := by ring
          _ ≤ (1 - ρ.im / (2 * T)) * 4 * (ρ.im * sin α / ((9 : ℝ) / 4 + ρ.im ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 (by norm_num)) h2
                (by positivity) (by linarith)
      · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr qp))
          (by norm_num)) (div_nonneg (mul_nonneg qy.le qs) (by positivity))
    have qO : (1 - ρ.im / (2 * T)) * 4 * ((sgn * (3 / 2) * cos α) / ((9 : ℝ) / 4 + ρ.im ^ 2)) ≤ 6 /
      ((9 : ℝ) / 4 + ρ.im ^ 2) := by
      have h1 : sgn * (3 / 2) * cos α ≤ 3 / 2 := by
        have := le_abs_self (sgn * (3 / 2) * cos α)
        rw [abs_mul, abs_mul, qb, one_mul, abs_of_pos (by norm_num)] at this
        linarith [Real.abs_cos_le_one α]
      have hw : 0 ≤ 1 - ρ.im / (2 * T) ∧ 1 - ρ.im / (2 * T) ≤ 1 :=
        ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr qp),
          by linarith [show 0 ≤ ρ.im / (2 * T) by positivity]⟩
      calc (1 - ρ.im / (2 * T)) * 4 * ((sgn * (3 / 2) * cos α) / ((9 : ℝ) / 4 + ρ.im ^ 2))
          ≤ (1 - ρ.im / (2 * T)) * 4 * ((3 / 2) / ((9 : ℝ) / 4 + ρ.im ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right h1 (by positivity)) (by linarith)
        _ = (1 - ρ.im / (2 * T)) * (6 / ((9 : ℝ) / 4 + ρ.im ^ 2)) := by ring
        _ ≤ 6 / ((9 : ℝ) / 4 + ρ.im ^ 2) := mul_le_of_le_one_left (by positivity) hw.2
    have qX : (1 - ρ.im / (2 * T)) * 4 * (4 * pi / (3 * (Q : ℝ))) ≤ 1 / (2 * ((qa : ℝ) + 1)) := by
      have q9 : 1 - ρ.im / (2 * T) ≤ 1 := by linarith [show 0 ≤ ρ.im / (2 * T) by positivity]
      have za : pi < 4 := pi_lt_four
      have qL : (Q : ℝ) = 100 * ((qa : ℝ) + 1) := by simp [Q]
      calc (1 - ρ.im / (2 * T)) * 4 * (4 * pi / (3 * (Q : ℝ)))
          ≤ 1 * 4 * (4 * 4 / (3 * (100 * ((qa : ℝ) + 1)))) := by
            rw [qL]; exact mul_le_mul (mul_le_mul_of_nonneg_right q9 (by norm_num))
              (div_le_div_of_nonneg_right (by linarith) (by positivity))
              (by positivity) (by norm_num)
        _ ≤ 1 / (2 * ((qa : ℝ) + 1)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
            have : (0 : ℝ) ≤ ((qa : ℝ) + 1)⁻¹ := by positivity
            nlinarith
    set mr : ℝ := ((analyticOrderAt completedXi ρ).toNat : ℝ); have zb : 0 ≤ mr := Nat.cast_nonneg _
    have zc : 0 ≤ 1 - ρ.im / (2 * T) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr qp)
    simp only [qd]
    have qM : (1 - ρ.im / (2 * T)) * 4 * (sgn * (Complex.exp (I * ((ρ.im / 2 : ℝ) : ℂ) * (u : ℂ)) /
      ((3 / 2
      : ℂ) + (ρ.im : ℂ) * I)).re) ≤ 6 / ((9 : ℝ) / 4 + ρ.im ^ 2) + 1 / (2 * ((qa : ℝ) + 1)) - (if (3
      : ℝ) / 2 < ρ.im ∧ ρ.im ≤ T then (1 : ℝ) / T else 0) := by
      have := mul_le_mul_of_nonneg_left qK (mul_nonneg zc (by norm_num : (0 : ℝ) ≤ 4))
      rw [sub_div] at this; linarith
    have qY := mul_le_mul_of_nonneg_left qM (mul_nonneg two_pi_pos.le zb)
    refine le_trans (le_of_eq (by ring)) (le_trans qY (le_of_eq ?_))
    split_ifs <;> ring
  have qA : (∑ ρ ∈ S, qd ρ) ≤ 2 * pi * (6 * B₀ + 1 / 2 - ((zetaZeroCount T : ℝ) - (zetaZeroCount (3
    / 2) : ℝ)) / T) := by
    refine le_trans (sum_le_sum qg) ?_; rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ two_pi_pos.le
    simp_rw [sum_sub_distrib, Finset.sum_add_distrib]
    have zh : (∑ ρ ∈ S, 6 * ((analyticOrderAt completedXi ρ).toNat : ℝ) / ((9 : ℝ) / 4 + ρ.im ^ 2))
      ≤ 6 * B₀ := by
      simp_rw [mul_div_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (qk S fun ρ hρ => ⟨(hS ρ hρ).1, (hS ρ hρ).2.1, (hS ρ
        hρ).2.2.1, (hS ρ hρ).2.2.2.1⟩) (by norm_num)
    have zi : (∑ ρ ∈ S, ((analyticOrderAt completedXi ρ).toNat : ℝ) / (2 * ((qa : ℝ) + 1))) ≤ 1 / 2
      := by
      rw [← sum_div]
      have qQ : (∑ ρ ∈ S, ((analyticOrderAt completedXi ρ).toNat : ℝ)) = (qa : ℝ) := by simp [qa]
      rw [qQ, div_le_div_iff₀ (by positivity) two_pos]
      linarith [show (0 : ℝ) ≤ qa from Nat.cast_nonneg _]
    have zj : ((zetaZeroCount T : ℝ) - (zetaZeroCount (3 / 2) : ℝ)) / T ≤ ∑ ρ ∈ S, (if (3 : ℝ) / 2 <
      ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt completedXi ρ).toNat : ℝ) / T else 0) := by
      rcases zee T with ⟨ST, ze, qi, heqT⟩
      rcases zee (3 / 2) with ⟨S3, qP, qt, heq3⟩
      have qh : S3 ⊆ ST := fun ρ hρ =>
        qi ρ (qP ρ hρ).1 (qP ρ hρ).2.2.2.1 (by linarith [(qP ρ hρ).2.2.2.2])
      have qj : ST \ S3 = S.filter (fun ρ => (3 : ℝ) / 2 < ρ.im ∧ ρ.im ≤ T) := by
        ext ρ
        simp only [Finset.mem_sdiff, mem_filter]; constructor
        · rintro ⟨h1, h2⟩
          rcases ze ρ h1 with ⟨hz, _, _, qy, q0⟩
          refine ⟨qx ρ hz qy (by linarith), ?_, q0⟩
          by_contra zf; exact h2 (qt ρ hz qy (le_of_not_gt zf))
        · rintro ⟨h1, hgt, q0⟩
          exact ⟨qi ρ (hS ρ h1).1 (hS ρ h1).2.2.2.1 q0,
            fun h2 => not_le_of_gt hgt (qP ρ h2).2.2.2.2⟩
      have zd : (∑ x ∈ ST, (analyticOrderAt completedXi x).toNat) - (∑ x ∈ S3, (analyticOrderAt
        completedXi x).toNat) = ∑ x ∈ ST \ S3, (analyticOrderAt completedXi x).toNat :=
        Nat.sub_eq_of_eq_add (Finset.sum_sdiff qh).symm
      rw [heqT, heq3, ← Nat.cast_sub (Finset.sum_le_sum_of_subset qh),
        zd, qj, Nat.cast_sum, sum_div, sum_filter]
    linarith
  linarith

private lemma few {T η₁ u c0 : ℝ} (qd : 0 < T) (qg : 0 < η₁) (hu : 0 < u) (S : Finset ℂ) (cPos cNeg
  : ℂ → ℂ) (gfn rem_δ : ℝ → ℝ → ℂ) (rem_0 : ℝ → ℂ) (dom_rem : ℝ → ℝ) (poleSet : Finset ℝ) (qm : ∀ δ
  ∈ Ioo (0 : ℝ) η₁, ∀ τ ∈ Ioc (-T) T, gfn δ τ = (c0 : ℂ) * (1 / ((δ : ℂ) + I * ((τ - 0 : ℝ) : ℂ))) +
  (∑ ρ ∈ S, (cPos ρ * (1 / ((δ : ℂ) + I * ((τ - ρ.im / 2 : ℝ) : ℂ))) + cNeg ρ * (1 / ((δ : ℂ) + I *
  ((τ - -(ρ.im / 2) : ℝ) : ℂ))))) + rem_δ δ τ) (qe : IntegrableOn dom_rem (Ioc (-T) T)) (qc : ∀ δ ∈
  Ioo (0 : ℝ) η₁, AEStronglyMeasurable (rem_δ δ) (volume.restrict (Ioc (-T) T))) (qh : ∀ δ ∈ Ioo (0
  : ℝ) η₁, ∀ τ ∈ Ioc (-T) T, τ ∉ poleSet → ‖rem_δ δ τ‖ ≤ dom_rem τ) (qb : ∀ᵐ τ : ℝ ∂(volume.restrict
  (Ioc (-T) T)), τ ∉ poleSet) (qi : ∀ τ ∈ Ioc (-T) T, τ ∉ poleSet → Tendsto (fun δ : ℝ => rem_δ δ τ)
  (nhdsWithin 0 (Ioi 0)) (nhds (rem_0 τ))) : Tendsto (fun δ : ℝ => ∫ τ in Ioc (-T) T, ((1 - |τ| / T
  : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (u : ℂ)) * gfn δ τ) (nhdsWithin 0 (Ioi 0)) (nhds ((c0 : ℂ)
    * (∫ y
  in Ioi (0 : ℝ), Complex.exp (I * (0 : ℂ) * (y : ℂ)) * ((fe T (u - y) : ℝ) : ℂ)) + (∑ ρ ∈ S, (cPos
    ρ * (∫
  y in Ioi (0 : ℝ), Complex.exp (I * ((ρ.im / 2 : ℝ) : ℂ) * (y : ℂ)) * ((fe T (u - y) : ℝ) : ℂ)) +
    cNeg ρ *
  (∫ y in Ioi (0 : ℝ), Complex.exp (I * ((-(ρ.im / 2) : ℝ) : ℂ) * (y : ℂ)) * ((fe T (u - y) : ℝ) :
    ℂ)))) +
  (∫ τ in Ioc (-T) T, Complex.exp (I * (τ : ℂ) * (u : ℂ)) * (((1 - |τ| / T : ℝ) : ℂ) * rem_0 τ))))
    := by
  let wt : ℝ → ℂ := fun τ => ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ) * (u : ℂ))
  have qj : Continuous wt := (continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const
    T))).mul (Complex.continuous_exp.comp ((continuous_const.mul continuous_ofReal).mul
    continuous_const)); have qk : ∀ τ ∈ Ioc (-T) T, ‖wt τ‖ ≤ 1 := fun τ hτ => by
    have h1 : 0 ≤ 1 - |τ| / T := sub_nonneg.mpr ((div_le_one qd).mpr (abs_le.mpr ⟨hτ.1.le, hτ.2⟩))
    have he : ‖Complex.exp (I * (τ : ℂ) * (u : ℂ))‖ = 1 := by
      rw [show I * (τ : ℂ) * (u : ℂ) = ((τ * u : ℝ) : ℂ) * I by
        rw [ofReal_mul]; ring]
      exact norm_exp_ofReal_mul_I _
    dsimp only [wt]; rw [norm_mul, he, mul_one, norm_real, norm_of_nonneg h1]
    exact sub_le_self 1 (div_nonneg (abs_nonneg τ) qd.le)
  have ql : Tendsto (fun δ : ℝ => ∫ τ in Ioc (-T) T, wt τ * rem_δ δ τ) (nhdsWithin 0 (Ioi 0)) (nhds
    (∫ τ in Ioc (-T) T, Complex.exp (I * (τ : ℂ) * (u : ℂ)) * (((1 - |τ| / T : ℝ) : ℂ) * rem_0 τ)))
      :=
    tendsto_integral_filter_of_dominated_convergence dom_rem (eventually_of_mem (Ioo_mem_nhdsGT qg)
    fun δ hδ => qj.aestronglyMeasurable.mul (qc δ hδ))
      (eventually_of_mem (Ioo_mem_nhdsGT qg) fun δ hδ => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, qb] with τ hτ qr
        rw [norm_mul]
        exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (qk τ hτ)) (qh δ hδ τ hτ qr))
      qe
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc, qb] with τ hτ qr
          have h := (qi τ hτ qr).const_mul (wt τ)
          rwa [show wt τ * rem_0 τ = Complex.exp (I * (τ : ℂ) * (u : ℂ)) *
            (((1 - |τ| / T : ℝ) : ℂ) * rem_0 τ) by dsimp only [wt]; ring] at h)
  have qa : ∀ (δ : ℝ), 0 < δ → ∀ (c : ℂ) (y : ℝ),
      IntegrableOn (fun τ : ℝ => wt τ * (c * (1 / ((δ : ℂ) + I * ((τ - y : ℝ) : ℂ))))) (Ioc (-T) T)
        :=
    fun δ hδ c y => (ContinuousOn.integrableOn_compact isCompact_Icc fun τ _ =>
      (qj.continuousAt.mul (continuousAt_const.mul (continuousAt_const.div
        (continuousAt_const.add (continuousAt_const.mul
          (continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousAt))
        fun h => by have := congr_arg Complex.re h; simp at this; linarith))
        ).continuousWithinAt).mono_set Ioc_subset_Icc_self
  have qs := ((fes qd 0 hu).1).const_mul (c0 : ℂ)
  have qt := tendsto_finsetSum S fun ρ _ => (((fes qd (ρ.im / 2) hu).1).const_mul (cPos ρ)).add
    (((fes qd (-(ρ.im / 2)) hu).1).const_mul (cNeg ρ))
  refine ((qs.add qt).add ql).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT qg] with δ hδ
  have qn : IntegrableOn (fun τ : ℝ => wt τ * rem_δ δ τ) (Ioc (-T) T) :=
    qe.mono' (qj.aestronglyMeasurable.mul (qc δ hδ))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc, qb] with τ hτ qr
          rw [norm_mul]
          exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (qk τ hτ)) (qh δ hδ τ hτ qr))
  have qo : IntegrableOn (fun τ : ℝ => ∑ ρ ∈ S, (wt τ * (cPos ρ * (1 / ((δ : ℂ) + I * ((τ - ρ.im / 2
    : ℝ) : ℂ)))) + wt τ * (cNeg ρ * (1 / ((δ : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) : ℂ)))))) (Ioc (-T)
    T) := integrable_finsetSum S fun ρ _ => (qa δ hδ.1 (cPos ρ) (ρ.im / 2)).add (qa δ hδ.1 (cNeg ρ)
    (-(ρ.im / 2)))
  have qf : (∫ τ in Ioc (-T) T, wt τ * gfn δ τ) = (∫ τ in Ioc (-T) T, wt τ * ((c0 : ℂ) * (1 / ((δ :
    ℂ) + I * ((τ - 0 : ℝ) : ℂ))))) + (∫ τ in Ioc (-T) T, ∑ ρ ∈ S, (wt τ * (cPos ρ * (1 / ((δ : ℂ) +
    I * ((τ - ρ.im / 2 : ℝ) : ℂ)))) + wt τ * (cNeg ρ * (1 / ((δ : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) :
    ℂ)))))) + (∫ τ in Ioc (-T) T, wt τ * rem_δ δ τ) := by
    have qp : IntegrableOn (fun τ : ℝ => wt τ * ((c0 : ℂ) * (1 / ((δ : ℂ) + I * ((τ - 0 : ℝ) : ℂ))))
      + ∑ ρ ∈ S, (wt τ * (cPos ρ * (1 / ((δ : ℂ) + I * ((τ - ρ.im / 2 : ℝ) : ℂ)))) + wt τ * (cNeg ρ
      * (1 / ((δ : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) : ℂ)))))) (Ioc (-T) T) := (qa δ hδ.1 (c0 : ℂ)
      0).add qo
    rw [← MeasureTheory.integral_add (qa δ hδ.1 (c0 : ℂ) 0) qo, ← MeasureTheory.integral_add qp qn]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    rw [qm δ hδ τ hτ, mul_add, mul_add, mul_sum]; simp_rw [mul_add]
  have qq : (∫ τ in Ioc (-T) T, ∑ ρ ∈ S, (wt τ * (cPos ρ * (1 / ((δ : ℂ) + I * ((τ - ρ.im / 2 : ℝ) :
    ℂ)))) + wt τ * (cNeg ρ * (1 / ((δ : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) : ℂ)))))) = ∑ ρ ∈ S, ∫ τ in
    Ioc (-T) T, (wt τ * (cPos ρ * (1 / ((δ : ℂ) + I * ((τ - ρ.im / 2 : ℝ) : ℂ)))) + wt τ * (cNeg ρ *
    (1 / ((δ : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) : ℂ))))) := MeasureTheory.integral_finsetSum S (f :=
    fun ρ τ => wt τ * (cPos ρ * (1 / ((δ : ℂ) + I * ((τ - ρ.im / 2 : ℝ) : ℂ)))) + wt τ * (cNeg ρ *
    (1 / ((δ : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) : ℂ))))) fun ρ _ => (qa δ hδ.1 (cPos ρ) (ρ.im /
    2)).add (qa δ hδ.1 (cNeg ρ) (-(ρ.im / 2)))
  rw [qq] at qf; dsimp only [wt] at qf ⊢; rw [qf]; congr 1; congr 1
  · rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ => by ring
  · refine sum_congr rfl fun ρ _ => ?_
    rw [MeasureTheory.integral_add (qa δ hδ.1 _ _) (qa δ hδ.1 _ _),
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]; congr 1 <;>
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ => by ring

private lemma fe1 {K₁ B₀ T sgn I_bad N₀r u : ℝ} {zT z3 : ℕ}
    (qk : 0 ≤ K₁) (qz : 2 ≤ T) (qe : sgn = 1 ∨ sgn = -1)
    (qs : (K₁ + 6 * B₀ + (z3 : ℝ) + 4) * T ≤ (zT : ℝ))
    (qf : log N₀r + Real.sqrt (16 * |I_bad| / T) + 1 ≤ u)
    (qd : 16 * (K₁ + 2) / T ≤ u)
    {L0 LS LR : ℂ}
    (qb : -(4 * |I_bad| / (T * (u - log N₀r) ^ 2)) ≤ (L0 + LS + LR).re)
    (qt : ‖LR‖ ≤ pi / 4)
    (qu : ‖L0 - ((K₁ + sgn * (2 / 3) : ℝ) : ℂ) * ((2 * pi : ℝ) : ℂ)‖ ≤ (K₁ + 2) * (4 / (T * u)))
    (qA : LS.re ≤ 2 * pi * (6 * B₀ + 1 / 2 - ((zT : ℝ) - (z3 : ℝ)) / T) + 1) :
    False := by
  have qa : 0 < T := by linarith
  have qc : Real.sqrt (16 * |I_bad| / T) + 1 ≤ u - log N₀r := by linarith
  have ql : 4 * |I_bad| / (T * (u - log N₀r) ^ 2) ≤ 1 / 4 := by
    have qm : 16 * |I_bad| / T ≤ (u - log N₀r) ^ 2 :=
      calc 16 * |I_bad| / T = (Real.sqrt (16 * |I_bad| / T)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ (u - log N₀r) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    have qn : 0 < u - log N₀r := lt_of_lt_of_le (by positivity) qc
    rw [div_le_div_iff₀ (mul_pos qa (sq_pos_of_pos qn)) (by norm_num)]
    have := (div_le_iff₀ qa).mp qm; nlinarith
  have qg : LR.re ≤ pi / 4 := le_trans (re_le_norm LR) qt
  have qh : L0.re ≤ 2 * pi * (K₁ + 2 / 3) + 1 / 4 := by
    have qv : 16 * (K₁ + 2) ≤ T * u := by have := (div_le_iff₀ qa).mp qd; linarith
    have qw : 0 < u := lt_of_lt_of_le (by positivity) qd
    have qo : (K₁ + 2) * (4 / (T * u)) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have qp : (L0 - ((K₁ + sgn * (2 / 3) : ℝ) : ℂ) * ((2 * pi : ℝ) : ℂ)).re ≤ 1 / 4 :=
      le_trans (re_le_norm _) (le_trans qu qo)
    have qx : (((K₁ + sgn * (2 / 3) : ℝ) : ℂ) * ((2 * pi : ℝ) : ℂ)).re ≤ 2 * pi * (K₁ + 2 / 3) := by
      rw [← ofReal_mul, ofReal_re]
      have : sgn * (2 / 3) ≤ 2 / 3 := by rcases qe with rfl | rfl <;> norm_num
      nlinarith [pi_pos]
    rw [Complex.sub_re] at qp; linarith
  rw [Complex.add_re, Complex.add_re] at qb
  have qi : K₁ + 6 * B₀ + (z3 : ℝ) + 4 ≤ (zT : ℝ) / T := (le_div_iff₀ qa).mpr qs
  have qj : (z3 : ℝ) / T ≤ (z3 : ℝ) := div_le_self (Nat.cast_nonneg _) (by linarith)
  have qy : K₁ + 6 * B₀ + 4 ≤ ((zT : ℝ) - (z3 : ℝ)) / T := by rw [sub_div]; linarith
  have qq : (3 : ℝ) < pi := pi_gt_three; have qr : pi < 4 := pi_lt_four; nlinarith

private lemma sec (ql : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = (1 : ℝ) / 2) :
  AnalyticOnNhd ℂ me1 {s : ℂ | (3 : ℝ) / 4 < s.re} ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s : ℂ | (3 : ℝ)
  / 4 < s.re} ∧ (∀ s : ℂ, (3 : ℝ) / 4 < s.re → deriv (fun w => w * F w) s = me1 s) ∧ (∀ s : ℂ, 1 <
  s.re → F s = seqMellin s) ∧ (∀ s : ℂ, (3 : ℝ) / 4 < s.re → -deriv F s = (-me1 s + F s) / s) ∧
  (Measurable fun t : ℝ => (a ⌊t⌋₊ : ℝ)) ∧ (∀ t : ℝ, 1 < t → |(a ⌊t⌋₊ : ℝ)| ≤ 6 * t ^ (1 : ℝ)) := by
  have qc : AnalyticOnNhd ℂ me1 {s : ℂ | (3 : ℝ) / 4 < s.re} := fun s hs => mea hs
      ((Classical.em (s = 1)).imp_right fun _ hz => by
        have hs' : (3 : ℝ) / 4 < s.re := hs
        rcases lt_or_ge s.re 1 with hlt | hge
        · linarith [ql s hz (by linarith) hlt]
        · exact riemannZeta_ne_zero_of_one_le_re hge hz)
      ((Classical.em (s = 1)).imp_right fun _ hz => by
        have hs' : (3 : ℝ) / 4 < s.re := hs
        have qm : (1 : ℝ) / 2 < (2 * s - 1).re := by simp; linarith
        rcases lt_or_ge (2 * s - 1).re 1 with hlt | hge
        · have := ql (2 * s - 1) hz (by linarith) hlt; linarith
        · exact riemannZeta_ne_zero_of_one_le_re hge hz)
  rcases ana (isOpen_lt continuous_const continuous_re) (by norm_num : (3 : ℝ) / 4 < (2 : ℂ).re)
    (fun s hs t ht => by
      have hs' : (3 : ℝ) / 4 < s.re := hs; change (3 : ℝ) / 4 < ((2 : ℂ) + (t : ℂ) * (s - 2)).re
      have qf : ((2 : ℂ) + (t : ℂ) * (s - 2)).re = (1 - t) * 2 + t * s.re := by simp; ring
      rw [qf]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · norm_num
      · have h1 : (1 - t) * ((3 : ℝ) / 4) ≤ (1 - t) * 2 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by linarith [ht.2])
        have h2 : t * ((3 : ℝ) / 4) < t * s.re := mul_lt_mul_of_pos_left hs' ht0
        linarith)
    qc with ⟨Ψ, qh, qk, qe⟩
  let F : ℂ → ℂ := fun s => (2 * seqMellin 2 + Ψ s) / s
  have qb : AnalyticOnNhd ℂ F {s : ℂ | (3 : ℝ) / 4 < s.re} := fun s hs => (analyticAt_const.add (qh
    s hs)).div analyticAt_id (fun h => by have := hs; rw [h] at this; simp at this; linarith)
  have qa : ∀ s : ℂ, (3 : ℝ) / 4 < s.re →
      deriv (fun w => w * F w) s = me1 s := fun s hs => by
    have qn : (fun w => w * F w) =ᶠ[nhds s] fun w => 2 * seqMellin 2 + Ψ w := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with w hw
      have qo : w ≠ 0 := fun h => by rw [h] at hw; simp at hw; linarith
      simp [F, mul_div_cancel₀ _ qo]
    rw [qn.deriv_eq, deriv_const_add, qe s hs]
  have qg : Measurable (fun t : ℝ => (a ⌊t⌋₊ : ℝ)) :=
    (measurable_from_nat (f := fun n => (a n : ℝ))).comp Nat.measurable_floor
  have qd : ∀ t : ℝ, 1 < t → |(a ⌊t⌋₊ : ℝ)| ≤ 6 * t ^ (1 : ℝ) := fun t ht => by
    rw [rpow_one]; exact le_trans (aba ⌊t⌋₊)
      (mul_le_mul_of_nonneg_left (floor_le (lt_trans one_pos ht).le) (by norm_num))
  have qi : ∀ s : ℂ, 1 < s.re → F s = seqMellin s := by
    let D : ℂ → ℂ := fun w => w * F w - w * seqMellin w
    have qj : DifferentiableOn ℂ D {w : ℂ | 1 < w.re} := fun w hw =>
      have hw' : 1 < w.re := hw
      ((differentiableAt_id.fun_mul (qb w (show (3 : ℝ) / 4 < w.re by linarith)).differentiableAt
        ).fun_sub (differentiableAt_id.fun_mul (meh qg (by norm_num) qd hw).2.2.differentiableAt)
        ).differentiableWithinAt
    intro s hs; have heq : D s = D 2 := IsOpen.is_const_of_deriv_eq_zero (isOpen_lt continuous_const
      continuous_re) (convex_halfSpace_gt reCLM.isLinear 1).isPreconnected qj
      (fun w hw => by
        have hw' : 1 < w.re := hw
        have qp : w ≠ 1 := fun h => by rw [h] at hw'; norm_num at hw'
        have qq : DifferentiableAt ℂ (fun y : ℂ => y * F y) w := differentiableAt_id.fun_mul (qb w
          (show (3 : ℝ) / 4 < w.re by linarith)).differentiableAt
        have qr : DifferentiableAt ℂ (fun y : ℂ => y * seqMellin y) w := differentiableAt_id.fun_mul
          (meh qg (by norm_num) qd hw).2.2.differentiableAt
        change deriv (fun y => y * F y - y * seqMellin y) w = 0
        rw [deriv_fun_sub qq qr, qa w (show (3 : ℝ) / 4 < w.re by linarith), sel hw, mee qp,
          sub_self])
      hs (by norm_num : (1 : ℝ) < (2 : ℂ).re)
    have qs : D 2 = 0 := by simp [D, F, qk]
    rw [qs] at heq
    exact mul_left_cancel₀ (fun h => by rw [h] at hs; simp at hs; linarith) (sub_eq_zero.mp heq)
  have hnegF' : ∀ s : ℂ, (3 : ℝ) / 4 < s.re →
      -deriv F s = (-me1 s + F s) / s := fun s hs => by
    have qt : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
    have hd := ((hasDerivAt_id s).mul (qb s hs).differentiableAt.hasDerivAt).deriv
    change deriv (fun w => w * F w) s = 1 * F s + s * deriv F s at hd; rw [qa s hs, one_mul] at hd
    rw [eq_div_iff qt]; generalize F s = y at hd ⊢; linear_combination hd
  exact ⟨qc, F, qb, qa, qi, hnegF', qg, qd⟩

private lemma rpd (a₁ b₁ : ℝ) (qc : 20 ≤ a₁) (qf : a₁ ≤ b₁) : a₁ ^ ((3 : ℝ) / 4) / log a₁ ≤ b₁ ^ ((3
  : ℝ) / 4) / log b₁ := by
  let φ : ℝ → ℝ := fun t => t ^ ((3 : ℝ) / 4) / log t
  have qa : ∀ t ∈ Set.Icc a₁ b₁, HasDerivAt φ (t ^ (-(1 : ℝ) / 4) * ((3 / 4) * log t - 1) / (log t)
    ^ 2) t := by
    intro t ht
    have qd : 0 < t := by linarith [ht.1]
    have qe : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    have hd := ((Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 4) (inl qd.ne')).div
      (Real.hasDerivAt_log qd.ne') qe); refine hd.congr_deriv ?_
    have hp : t ^ ((3 : ℝ) / 4 - 1) = t ^ (-(1 : ℝ) / 4) := by congr 1; norm_num
    have qg : t ^ ((3 : ℝ) / 4) * t⁻¹ = t ^ (-(1 : ℝ) / 4) := by
      rw [← Real.rpow_neg_one, ← rpow_add qd]; congr 1; norm_num
    rw [hp, qg]; ring
  have qb : ∀ t ∈ Set.Icc a₁ b₁, 0 ≤ t ^ (-(1 : ℝ) / 4) * ((3 / 4) * log t - 1) / (log t) ^ 2 := by
    intro t ht; have qh : 20 ≤ t := le_trans qc ht.1; have qi : (2 : ℝ) ≤ log t := by
      rw [le_log_iff_exp_le (by linarith)]
      have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have : Real.exp 2 ≤ 9 := by
        rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
        nlinarith [exp_pos 1]
      linarith
    exact div_nonneg (mul_nonneg (rpow_nonneg (by linarith) _) (by linarith)) (sq_nonneg _)
  exact monotoneOn_of_deriv_nonneg (convex_Icc a₁ b₁)
    (fun t ht => (qa t ht).continuousAt.continuousWithinAt)
    (fun t ht => (qa t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(qa t (interior_subset ht)).deriv]; exact qb t (interior_subset
      ht))
    (Set.left_mem_Icc.mpr qf) (Set.right_mem_Icc.mpr qf) qf

private lemma fe2 {F : ℂ → ℂ} (qb : AnalyticOnNhd ℂ F {s : ℂ | (3 : ℝ) / 4 < s.re}) (qa : ∀ s : ℂ,
  (3 : ℝ) / 4 < s.re → deriv (fun w => w * F w) s = me1 s) {η₁ δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) η₁) (τ :
  ℝ) : (((3 / 4 + δ : ℝ) : ℂ) + (τ : ℂ) * I) * F (((3 / 4 + δ : ℝ) : ℂ) + (τ : ℂ) * I) = (((3 / 4 +
  η₁ : ℝ) : ℂ) + (τ : ℂ) * I) * F (((3 / 4 + η₁ : ℝ) : ℂ) + (τ : ℂ) * I) + ∫ x in δ..η₁, (-me1 (((3
  / 4 + x : ℝ) : ℂ) + (τ : ℂ) * I)) := by
  let sf : ℝ → ℂ := fun x => ((3 / 4 + x : ℝ) : ℂ) + (τ : ℂ) * I
  have qc : (∫ x in δ..η₁, deriv (fun w => w * F w) (sf x)) = sf η₁ * F (sf η₁) - sf δ * F (sf δ)
    := by
    refine integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => sf x * F (sf x)) (fun x hx => ?_) ?_
    · rw [uIcc_of_le hδ.2.le] at hx
      have qd : (3 : ℝ) / 4 < (sf x).re := by simp [sf]; linarith [hδ.1, hx.1]
      have h1 : HasDerivAt (fun y : ℝ => (3 : ℝ) / 4 + y) 1 x :=
        ((hasDerivAt_const x ((3 : ℝ) / 4)).add (hasDerivAt_id x)).congr_deriv (by simp)
      have qe : HasDerivAt sf 1 x := (h1.ofReal_comp.add_const ((τ : ℂ) * I)).congr_deriv (by simp)
      have qf : HasDerivAt (fun w : ℂ => w * F w) (deriv (fun w => w * F w) (sf x)) (sf x) :=
        (differentiableAt_id.fun_mul (qb _ qd).differentiableAt).hasDerivAt
      exact (qf.comp x qe).congr_deriv (mul_one _)
    · refine ContinuousOn.intervalIntegrable fun x hx => ?_
      rw [uIcc_of_le hδ.2.le] at hx
      have qd : (3 : ℝ) / 4 < (sf x).re := by simp [sf]; linarith [hδ.1, hx.1]
      have qg : Continuous sf :=
        (continuous_ofReal.comp (continuous_const.add continuous_id)).add continuous_const
      exact ((analyticAt_id.fun_mul (qb _ qd)).deriv.continuousAt.comp (x := x)
        qg.continuousAt).continuousWithinAt
  have hc : (∫ x in δ..η₁, (-me1 (sf x))) = -(∫ x in δ..η₁, deriv (fun w => w * F w) (sf x)) := by
    rw [← intervalIntegral.integral_neg]
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hδ.2.le] at hx; rw [qa (sf x) (by simp [sf]; linarith [hδ.1, hx.1])]
  change sf δ * F (sf δ) = sf η₁ * F (sf η₁) + ∫ x in δ..η₁, (-me1 (sf x)); rw [hc, qc]; ring

private lemma fea {F : ℂ → ℂ} {K₁ sgn : ℝ} (qc : 0 ≤ K₁) (qi : Measurable fun t : ℝ => (a ⌊t⌋₊ : ℝ))
  (qf : ∀ t : ℝ, 1 < t → |(a ⌊t⌋₊ : ℝ)| ≤ 6 * t ^ (1 : ℝ)) (qg : ∀ s : ℂ, 1 < s.re → F s = seqMellin
  s) (s : ℂ) (hs : (3 : ℝ) / 2 < s.re) : -(sgn : ℂ) * deriv F s + (K₁ : ℂ) / (s - (3 / 4 : ℂ)) = ∫ t
  in Ioi (1 : ℝ), ((sgn * (a ⌊t⌋₊ : ℝ) * log t + K₁ * t ^ ((3 : ℝ) / 4) : ℝ) : ℂ) * (t : ℂ) ^ (-s -
  1) := by
  have qj : (1 : ℝ) < s.re := by linarith
  have qk := meh qi (by norm_num) qf qj
  have qh : F =ᶠ[nhds s] seqMellin := eventually_of_mem ((isOpen_lt continuous_const
    continuous_re).mem_nhds qj) qg
  have ql : -deriv F s = ∫ t in Ioi (1 : ℝ), (a ⌊t⌋₊ : ℂ) * (log t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    have qm : deriv seqMellin s = -(∫ t in Ioi (1 : ℝ), (a ⌊t⌋₊ : ℂ) * (log t : ℂ) * (t : ℂ) ^ (-s -
      1)) := qk.2.2.deriv; rw [qh.deriv_eq, qm, neg_neg]
  have qa : IntegrableOn (fun t : ℝ => ((K₁ * t ^ ((3 : ℝ) / 4) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi
    1) := (meh (measurable_const.mul (measurable_id.pow_const _)) qc (fun t ht => le_of_eq
    (abs_of_nonneg (mul_nonneg qc (rpow_nonneg (lt_trans one_pos ht).le _))))
    (show (3 : ℝ) / 4 < s.re by linarith)).1
  have qb : (∫ t in Ioi (1 : ℝ), ((K₁ * t ^ ((3 : ℝ) / 4) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) = (K₁ : ℂ)
    / (s - (3 / 4 : ℂ)) := by
    have qd : EqOn (fun t : ℝ => ((K₁ * t ^ ((3 : ℝ) / 4) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (fun t :
      ℝ => (K₁ : ℂ) * (t : ℂ) ^ ((3 / 4 : ℂ) - s - 1)) (Ioi 1) :=
      fun t ht => by
        dsimp only; have ht0 : 0 < t := lt_trans one_pos ht
        rw [ofReal_mul, ofReal_cpow ht0.le, mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr ht0.ne')]
        congr 2; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi qd,
      MeasureTheory.integral_const_mul, integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
    simp only [ofReal_one, one_cpow, neg_div]
    rw [show (3 / 4 : ℂ) - s - 1 + 1 = -(s - (3 / 4 : ℂ)) by ring, div_neg, neg_neg,
      mul_one_div]
  have h1 : -(sgn : ℂ) * deriv F s = (sgn : ℂ) * (-deriv F s) := by ring
  have qe : IntegrableOn (fun t : ℝ => (sgn : ℂ) * ((a ⌊t⌋₊ : ℂ) * (log t : ℂ) * (t : ℂ) ^ (-s -
    1))) (Ioi 1) := IntegrableOn.congr_fun (qk.2.1.const_mul (sgn : ℂ))
    (fun t _ => by simp only [Complex.ofReal_intCast]) measurableSet_Ioi
  rw [h1, ql, ← MeasureTheory.integral_const_mul, ← qb, ← MeasureTheory.integral_add qe qa]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by push_cast; ring

private lemma feo {K₁ sgn B₀ T η η₁ I_bad : ℝ} {N₀ : ℕ} {S : Finset ℂ} {poleSet : Finset ℝ} {G : ℂ →
  ℂ} {rem_δ : ℝ → ℝ → ℂ} {rem_0 : ℝ → ℂ} {dom_rem : ℝ → ℝ} (qy : 0 ≤ K₁) (qw : sgn = 1 ∨ sgn = -1)
  (qZ : 2 ≤ T) (hη : 0 < η) (qk : η₁ = η / 2) (q2 : (K₁ + 6 * B₀ + (zetaZeroCount (3 / 2) : ℝ) + 4)
    * T ≤
      (zetaZeroCount T : ℝ)) (qp : ∀ F' : Finset ℂ, (∀ ρ ∈ F', completedXi ρ = 0 ∧ 0 < ρ.im) →
  (∑ ρ ∈ F', ((analyticOrderAt completedXi ρ).toNat : ℝ) / ((9 : ℝ) / 4 + ρ.im ^ 2)) ≤ B₀) (hS : ∀ ρ
  ∈ S, completedXi ρ = 0 ∧ ρ.re = (1 : ℝ) / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ 2 * T) (qF : ∀ ρ : ℂ, completedXi
  ρ = 0 → 0 < ρ.im → ρ.im ≤ 2 * T → ρ ∈ S) (qq : ∀ δ ∈ Ioo (0 : ℝ) η, ∀ u : ℝ, log (N₀ : ℝ) + 1 < u
  → -(4 * |I_bad| / (T * (u - log (N₀ : ℝ)) ^ 2)) ≤ (∫ τ in Ioc (-T) T, ((1 - |τ| / T : ℝ) : ℂ) *
  Complex.exp (I * (τ : ℂ) * (u : ℂ)) * G (((3 / 4 + δ : ℝ) : ℂ) + (τ : ℂ) * I)).re) (qr : ∀ δ ∈ Ioo
    (0 :
  ℝ) η₁, ∀ τ ∈ Ioc (-T) T, G (((3 / 4 + δ : ℝ) : ℂ) + (τ : ℂ) * I) = ((K₁ + sgn * (2 / 3) : ℝ) : ℂ)
  * (1 / ((δ : ℂ) + I * ((τ - 0 : ℝ) : ℂ))) + (∑ ρ ∈ S, ((sgn : ℂ) * ((analyticOrderAt completedXi
  ρ).toNat : ℂ) / ((3 / 4 : ℂ) + ((ρ.im / 2 : ℝ) : ℂ) * I) * (1 / ((δ : ℂ) + I * ((τ - ρ.im / 2 : ℝ)
  : ℂ))) + (sgn : ℂ) * ((analyticOrderAt completedXi ρ).toNat : ℂ) / ((3 / 4 : ℂ) + ((-(ρ.im / 2) :
  ℝ) : ℂ) * I) * (1 / ((δ : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) : ℂ))))) + rem_δ δ τ) (qc : IntegrableOn
  dom_rem (Ioc (-T) T)) (qd : ∀ δ ∈ Ioo (0 : ℝ) η₁, AEStronglyMeasurable (rem_δ δ) (volume.restrict
  (Ioc (-T) T))) (qh : ∀ δ ∈ Ioo (0 : ℝ) η₁, ∀ τ ∈ Ioc (-T) T, τ ∉ poleSet → ‖rem_δ δ τ‖ ≤ dom_rem
  τ) (qi : ∀ᵐ τ : ℝ ∂(volume.restrict (Ioc (-T) T)), τ ∉ poleSet) (qf : ∀ τ ∈ Ioc (-T) T, τ ∉
  poleSet → Tendsto (fun δ : ℝ => rem_δ δ τ) (nhdsWithin 0 (Ioi 0)) (nhds (rem_0 τ))) : False := by
  have qg : 0 < T := lt_of_lt_of_le two_pos qZ
  have qe : 0 < η₁ := by rw [qk]; exact half_pos hη
  have qs : |sgn| = 1 := by rcases qw with rfl | rfl <;> norm_num
  let qG : ℂ → ℂ := fun ρ => (3 / 4 : ℂ) + ((ρ.im / 2 : ℝ) : ℂ) * I
  let qH : ℂ → ℂ := fun ρ => (3 / 4 : ℂ) + ((-(ρ.im / 2) : ℝ) : ℂ) * I
  let qW : ℝ → ℝ → ℂ := fun δ τ => ((3 / 4 + δ : ℝ) : ℂ) + (τ : ℂ) * I
  have qm : AEStronglyMeasurable rem_0 (volume.restrict (Ioc (-T) T)) :=
    have ql : ∀ n : ℕ, η₁ / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) η₁ := fun n => by
      have q0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact ⟨div_pos qe (by positivity), div_lt_self qe (by linarith only [q0])⟩
    aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun n : ℕ => rem_δ (η₁ / ((n : ℝ) + 2)))
      (fun n => qd _ (ql n))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc, qi]
            with τ hτ qO
          refine (qf τ hτ qO).comp (tendsto_nhdsWithin_iff.mpr ⟨?_,
            Eventually.of_forall fun n => (ql n).1⟩); exact tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop))
  have qo : IntegrableOn (fun τ : ℝ => ((1 - |τ| / T : ℝ) : ℂ) * rem_0 τ) (Ioc (-T) T) := qc.mono'
    (((continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const
    T))).aestronglyMeasurable).mul qm)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, qi]
          with τ hτ qO
        have h1 : 0 ≤ 1 - |τ| / T :=
          sub_nonneg.mpr ((div_le_one qg).mpr (abs_le.mpr ⟨hτ.1.le, hτ.2⟩))
        rw [norm_mul, norm_real, norm_of_nonneg h1]
        have qP : ‖rem_0 τ‖ ≤ dom_rem τ := le_of_tendsto (qf τ hτ qO).norm (eventually_of_mem
          (Ioo_mem_nhdsGT qe) fun δ hδ => qh δ hδ τ hτ qO)
        exact le_trans (mul_le_of_le_one_left (norm_nonneg _)
          (sub_le_self 1 (div_nonneg (abs_nonneg τ) qg.le))) qP); have q1 := ril qg qo
  rcases Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp q1 (pi / 4)
    (by positivity)) with ⟨U_RL, qL⟩
  set qa : ℕ := ∑ ρ ∈ S, (analyticOrderAt completedXi ρ).toNat; set Q : ℕ := 100 * (qa + 1)
  set qj : ℝ := max (max U_RL (log (N₀ : ℝ) + 2)) (max (16 * (1 + (qa : ℝ)) / T + 16 * (K₁ + 2) / T
    + 2) (log (N₀ : ℝ) + Real.sqrt (16 * |I_bad| / T) + 2)) + pi / T + 1
  rcases dis S (fun ρ => ρ.im / (4 * pi)) Q (by omega) qj
    with ⟨u₀, qM, qV⟩
  set u : ℝ := u₀ - sgn * (pi / T); have qb : qj - pi / T - 1 ≤ u := by
    have qQ : sgn * (pi / T) ≤ pi / T := by
      have := le_abs_self (sgn * (pi / T))
      rwa [abs_mul, qs, one_mul, abs_of_pos (by positivity)] at this
    rw [sub_right_comm]; exact sub_le_sub (le_trans (sub_le_self qj zero_le_one) qM) qQ
  have qz : 1 < u := lt_of_lt_of_le (by
    have h1 : (2 : ℝ) ≤ max (16 * (1 + (qa : ℝ)) / T + 16 * (K₁ + 2) / T + 2)
      (log (N₀ : ℝ) + Real.sqrt (16 * |I_bad| / T) + 2) :=
      le_trans (le_add_of_nonneg_left (by positivity)) (le_max_left _ _)
    have h2 := le_max_right (max U_RL (log (N₀ : ℝ) + 2)) (max (16 * (1 + (qa : ℝ)) / T + 16 * (K₁ +
      2) / T + 2) (log (N₀ : ℝ) + Real.sqrt (16 * |I_bad| / T) + 2))
    rw [sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
    exact lt_of_lt_of_le one_lt_two (le_trans h1 h2)) qb
  have qI : U_RL ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (by rwa [sub_right_comm, add_sub_cancel_right, add_sub_cancel_right] at qb)
  have qA : log (N₀ : ℝ) + 1 < u := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (show max (max U_RL (log (N₀ : ℝ) + 2)) _ ≤ u by
        rwa [sub_right_comm, add_sub_cancel_right, add_sub_cancel_right] at qb)
    linarith only [this]
  let qN := ((K₁ + sgn * (2 / 3) : ℝ) : ℂ) * (∫ y in Ioi (0 : ℝ), Complex.exp (I * (0 : ℂ) * (y :
    ℂ)) *
    ((fe T (u - y) : ℝ) : ℂ))
  let qX := ∑ ρ ∈ S, ((sgn : ℂ) * ((analyticOrderAt completedXi ρ).toNat : ℂ) / qG ρ * (∫ y in Ioi
    (0 : ℝ), Complex.exp (I * ((ρ.im / 2 : ℝ) : ℂ) * (y : ℂ)) * ((fe T (u - y) : ℝ) : ℂ)) + (sgn :
      ℂ) *
    ((analyticOrderAt completedXi ρ).toNat : ℂ) / qH ρ * (∫ y in Ioi (0 : ℝ), Complex.exp (I *
      ((-(ρ.im /
    2) : ℝ) : ℂ) * (y : ℂ)) * ((fe T (u - y) : ℝ) : ℂ)))
  let qY := ∫ τ in Ioc (-T) T, Complex.exp (I * (τ : ℂ) * (u : ℂ)) * (((1 - |τ| / T : ℝ) : ℂ) *
    rem_0 τ)
  have qt : Tendsto (fun δ : ℝ => ∫ τ in Ioc (-T) T, ((1 - |τ| / T : ℝ) : ℂ) * Complex.exp (I * (τ :
    ℂ) *
    (u : ℂ)) * G (qW δ τ)) (nhdsWithin 0 (Ioi 0)) (nhds (qN + qX + qY)) :=
    few qg qe (lt_trans zero_lt_one qz) S
    (fun ρ => (sgn : ℂ) * ((analyticOrderAt completedXi ρ).toNat : ℂ) / qG ρ) (fun ρ => (sgn : ℂ) *
    ((analyticOrderAt completedXi ρ).toNat : ℂ) / qH ρ) (fun δ τ => G (qW δ τ)) rem_δ rem_0 dom_rem
    poleSet qr qc qd qh qi qf
  have qu : -(4 * |I_bad| / (T * (u - log (N₀ : ℝ)) ^ 2)) ≤ (qN + qX + qY).re := by
    have qx : ∀ n : ℕ, η₁ / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) η := fun n => by
      have q0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; exact ⟨div_pos qe (by positivity),
        lt_trans (div_lt_self qe (by linarith only [q0])) (by rw [qk]; exact half_lt_self hη)⟩
    have qJ : Tendsto (fun n : ℕ => η₁ / ((n : ℝ) + 2))
        atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ (2 : ℝ)
          tendsto_natCast_atTop_atTop), Eventually.of_forall fun n => (qx n).1⟩
    exact ge_of_tendsto (continuous_re.continuousAt.tendsto.comp (qt.comp qJ)) (Eventually.of_forall
      fun n => qq _ (qx n) u qA)
  have qB : max (16 * (1 + (qa : ℝ)) / T + 16 * (K₁ + 2) / T + 2)
      (log (N₀ : ℝ) + Real.sqrt (16 * |I_bad| / T) + 2) ≤ u :=
    le_trans (le_max_right _ _)
      (by rwa [sub_right_comm, add_sub_cancel_right, add_sub_cancel_right] at qb)
  have qC : log (N₀ : ℝ) + Real.sqrt (16 * |I_bad| / T) + 1 ≤ u := by
    exact le_trans (add_le_add le_rfl one_le_two) (le_trans (le_max_right _ _) qB)
  have qn := le_trans (le_max_left _ _) qB
  have qD : (0 : ℝ) ≤ 16 * (1 + (qa : ℝ)) / T := div_nonneg (mul_nonneg (by norm_num) (add_nonneg
    zero_le_one (Nat.cast_nonneg qa))) qg.le
  have qE : (0 : ℝ) ≤ 16 * (K₁ + 2) / T := div_nonneg (by positivity) qg.le
  have qS : 16 * (K₁ + 2) / T ≤ u := le_trans (le_trans (le_add_of_nonneg_left qD)
    (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))) qn
  have qK : 16 * (1 + (qa : ℝ)) / T ≤ u := le_trans (le_trans (le_add_of_nonneg_right qE)
    (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))) qn
  have qv : ‖qN - ((K₁ + sgn * (2 / 3) : ℝ) : ℂ) * ((2 * pi : ℝ) : ℂ)‖ ≤ (K₁ + 2) * (4 / (T * u))
    := by
    have qT : ‖(∫ y in Ioi (0 : ℝ), Complex.exp (I * (0 : ℂ) * (y : ℂ)) * ((fe T (u - y) : ℝ) : ℂ))
      - ((2 *
      pi : ℝ) : ℂ)‖ ≤ 4 / (T * u) := by
      have h0 := (fes qg 0 (lt_trans zero_lt_one qz)).2
      rwa [abs_zero, zero_div, sub_zero, max_eq_right zero_le_one, mul_one, ofReal_zero,
        show I * (0 : ℂ) * (u : ℂ) = 0 by ring, Complex.exp_zero, mul_one] at h0
    dsimp only [qN]; rw [← mul_sub, norm_mul, norm_real, norm_eq_abs]
    have qU : |K₁ + sgn * (2 / 3)| ≤ K₁ + 2 := by
      rcases qw with rfl | rfl <;> (rw [abs_le]; constructor <;> linarith only [qy])
    exact mul_le_mul qU qT (norm_nonneg _) (by linarith only [qy])
  exact fe1 qy qZ qw q2 qC qS qu (by simpa only [dist_zero_right] using (qL u qI).le) qv (fed qZ qw
    (fun F' hF' => qp F' fun ρ hρ => ⟨(hF' ρ hρ).1, (hF' ρ hρ).2.2.2⟩)
      S (fun ρ hρ => by
        rcases hS ρ hρ with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, by linarith only [h2], by linarith only [h2], h3, h4⟩) qF qV qK)

theorem a_critical_fejer_oscillation
    (hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = (1 : ℝ) / 2) (K : ℝ) :
    Set.Infinite {n : ℕ | 2 ≤ n ∧
        K * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.log (n : ℝ) < (a n : ℝ)} ∧
      Set.Infinite {n : ℕ | 2 ≤ n ∧
        (a n : ℝ) < -K * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.log (n : ℝ)} := by
  set K₁ : ℝ := max K 0; have qC : 0 ≤ K₁ := le_max_right _ _; have q3 : K ≤ K₁ := le_max_left _ _
  rcases sec hRH with
    ⟨zi, F, qH, q2, zD, hnegF', zE, q9⟩
  have qo : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → Set.Infinite {n : ℕ | 2 ≤ n ∧ sgn * (a n : ℝ) + K₁ *
    (n : ℝ) ^ ((3 : ℝ) / 4) / log (n : ℝ) < 0} := by
    intro sgn zn
    have zF : sgn * sgn = 1 := by rcases zn with rfl | rfl <;> norm_num
    have qt : |sgn| = 1 := by rcases zn with rfl | rfl <;> norm_num
    by_contra zU
    rcases (Finite.bddAbove (Set.not_infinite.mp zU)) with ⟨M_bad, zj⟩
    set N₀ : ℕ := max M_bad 20 + 1
    have qu : 20 ≤ N₀ := by omega
    let g : ℝ → ℝ := fun t => sgn * (a ⌊t⌋₊ : ℝ) * log t + K₁ * t ^ ((3 : ℝ) / 4)
    have zV : Measurable g := ((measurable_const.mul zE).mul Real.measurable_log).add
      (measurable_const.mul (measurable_id.pow_const _))
    have z6 : ∀ t : ℝ, 1 < t → |g t| ≤ (6 + K₁) * t ^ ((3 : ℝ) / 2) := by
      intro t ht; have zo : 0 < t := lt_trans one_pos ht
      have z7 : log t ≤ 2 * t ^ ((1 : ℝ) / 2) := by
        have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos zo ((1 : ℝ) / 2))
        rw [log_rpow zo] at h1; linarith
      have h1 : |sgn * (a ⌊t⌋₊ : ℝ) * log t| ≤ 6 * t ^ ((3 : ℝ) / 2) := by
        have hl' : log t ≤ t ^ ((1 : ℝ) / 2) := by
          have h4 := log_le_sub_one_of_pos (rpow_pos_of_pos zo ((1 : ℝ) / 4))
          rw [log_rpow zo] at h4; set u := t ^ ((1 : ℝ) / 4)
          have hu : 1 ≤ u := Real.one_le_rpow ht.le (by norm_num)
          have z8 : u ^ 2 = t ^ ((1 : ℝ) / 2) := by
            simp only [u, ← rpow_natCast, ← rpow_mul zo.le]; norm_num
          have vq : 4 * (u - 1) ≤ u ^ 2 := by nlinarith [sq_nonneg (u - 2)]
          rw [← z8]; linarith
        rw [abs_mul, abs_mul, qt, one_mul, abs_of_nonneg (log_nonneg ht.le)]
        calc |(a ⌊t⌋₊ : ℝ)| * log t ≤ (6 * t) * t ^ ((1 : ℝ) / 2) :=
              mul_le_mul (by simpa using q9 t ht) hl' (log_nonneg ht.le) (by positivity)
          _ = 6 * t ^ ((3 : ℝ) / 2) := by
              rw [mul_assoc]; congr 1
              conv_lhs => arg 1; rw [← rpow_one t]
              rw [← rpow_add zo]; congr 1; norm_num
      have h2 : |K₁ * t ^ ((3 : ℝ) / 4)| ≤ K₁ * t ^ ((3 : ℝ) / 2) := by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht.le (by norm_num)) qC
      calc |g t| ≤ |sgn * (a ⌊t⌋₊ : ℝ) * log t| + |K₁ * t ^ ((3 : ℝ) / 4)| := abs_add_le _ _
        _ ≤ (6 + K₁) * t ^ ((3 : ℝ) / 2) := by linarith
    have qR : ∀ t : ℝ, (N₀ : ℝ) ≤ t → 0 ≤ g t := by
      intro t ht; have z9 : N₀ ≤ ⌊t⌋₊ := le_floor ht
      have zp : (20 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast le_trans qu z9
      have zK : 0 ≤ sgn * (a ⌊t⌋₊ : ℝ) + K₁ * (⌊t⌋₊ : ℝ) ^ ((3 : ℝ) / 4) / log (⌊t⌋₊ : ℝ) := by
        by_contra zB; have := zj ⟨by omega, lt_of_not_ge zB⟩; omega
      have zW := mul_le_mul_of_nonneg_left (rpd (⌊t⌋₊ : ℝ) t zp (floor_le (by linarith))) qC
      have va : (20 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast qu
      have qD : 0 < log t := log_pos (by linarith)
      have zL : 0 ≤ sgn * (a ⌊t⌋₊ : ℝ) + K₁ * (t ^ ((3 : ℝ) / 4) / log t) := by
        rw [mul_div_assoc] at zK; linarith
      have zM := mul_nonneg zL qD.le
      simpa [g, add_mul, mul_assoc, div_mul_cancel₀ _ qD.ne'] using zM
    let G : ℂ → ℂ := fun s => -(sgn : ℂ) * deriv F s + (K₁ : ℂ) / (s - (3 / 4 : ℂ))
    have q4 : AnalyticOnNhd ℂ G {s : ℂ | (3 : ℝ) / 4 < s.re} := fun s hs =>
      (analyticAt_const.mul (qH s hs).deriv).add
        (analyticAt_const.div (analyticAt_id.sub analyticAt_const) fun h => by
          change s - (3 / 4 : ℂ) = 0 at h
          have : s.re - 3 / 4 = 0 := by simpa using congr_arg Complex.re h
          have hs' : (3 : ℝ) / 4 < s.re := hs; linarith)
    have qv : ∀ s : ℂ, (3 : ℝ) / 2 < s.re → G s = ∫ t in Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-s - 1)
      := fea qC zE q9 zD; have qE := lam zV (by linarith) (by norm_num : (3 : ℝ) / 4 < (3 : ℝ) / 2)
      (by exact_mod_cast (by omega : 1 ≤ N₀)) z6 qR (isOpen_lt continuous_const continuous_re)
      (fun σ hσ => by simpa using hσ) q4 qv
    have qI : ∀ s : ℂ, (3 : ℝ) / 4 < s.re → G s = ∫ t in Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-s - 1)
      := fun s hs => q4.eqOn_of_preconnected_of_eventuallyEq qE.2 (convex_halfSpace_gt
      reCLM.isLinear (3 / 4)).isPreconnected (by norm_num : (3 : ℝ) / 4 < (2 : ℂ).re)
      (eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (3 : ℝ) / 2 < (2 : ℂ).re)) qv) hs
    rcases crz with ⟨B₀, z2, qQ⟩
    set zq : ℝ := K₁ + 6 * B₀ + (zetaZeroCount (3 / 2) : ℝ) + 4
    rcases zed zq 2 with ⟨T, z3, vp⟩
    have qj : 0 < T := by linarith
    rcases crl hRH z3 with
      ⟨η, S, R_T, hη, zk, hS, zl, qn, qh⟩
    rcases fep qj with ⟨z4, z5, zI, zJ, _⟩
    set zX : ℝ := ∫ t in Ioc (1 : ℝ) (N₀ : ℝ), |g t| * t ^ (-(7 : ℝ) / 4)
    have qJ := fem (η := η) qj (by omega : 1 ≤ N₀) zV (fun t ht => qR t ht.le) qI qE.1
    let qb : ℂ → ℂ := fun ρ => (3 / 4 : ℂ) + ((ρ.im / 2 : ℝ) : ℂ) * I
    let qc : ℂ → ℂ := fun ρ => (3 / 4 : ℂ) + ((-(ρ.im / 2) : ℝ) : ℂ) * I
    let qa : ℝ → ℝ → ℂ := fun δ τ => ((3 / 4 + δ : ℝ) : ℂ) + (τ : ℂ) * I
    let zb : ℂ → ℂ := fun s => (1 / 2 : ℂ) / (s - (3 / 4 : ℂ)) + ∑ ρ ∈ S, (((analyticOrderAt
      completedXi ρ).toNat : ℂ) / (s - qb ρ) + ((analyticOrderAt completedXi ρ).toNat : ℂ) / (s - qc
      ρ))
    set η₁ : ℝ := η / 2; have qd : 0 < η₁ := half_pos hη
    have qw : ∀ δ ∈ Ioo (0 : ℝ) η₁, ∀ τ ∈ Set.Icc (-T) T, qa δ τ * F (qa δ τ) = qa η₁ τ * F (qa η₁
      τ) + ∫ x in δ..η₁, (-me1 (qa x τ)) := fun δ hδ τ _ => fe2 qH q2 hδ τ
    let qe : Finset ℝ := insert 0 (S.image (fun ρ => ρ.im / 2) ∪ S.image (fun ρ => -(ρ.im / 2)))
    let s0 : ℝ → ℂ := fun τ => (3 / 4 : ℂ) + (τ : ℂ) * I
    let qz : ℝ → ℂ := fun τ => if τ ∈ qe then 0 else qa η₁ τ * F (qa η₁ τ) + ∫ x in (0 : ℝ)..η₁, (zb
      (qa x τ) + R_T (qa x τ))
    let qi : ℝ → ℝ → ℂ := fun δ τ => (sgn : ℂ) * (-(1 / 2 : ℂ) / ((3 / 4 : ℂ) * qa δ τ) + (∑ ρ ∈ S,
      (-((analyticOrderAt completedXi ρ).toNat : ℂ) / (qb ρ * qa δ τ) + -((analyticOrderAt
      completedXi ρ).toNat : ℂ) / (qc ρ * qa δ τ))) + R_T (qa δ τ) / qa δ τ + (qa δ τ * F (qa δ τ))
      / (qa δ τ) ^ 2)
    let zr : ℝ → ℂ := fun τ => (sgn : ℂ) * (-(1 / 2 : ℂ) / ((3 / 4 : ℂ) * s0 τ) + (∑ ρ ∈ S,
      (-((analyticOrderAt completedXi ρ).toNat : ℂ) / (qb ρ * s0 τ) + -((analyticOrderAt completedXi
      ρ).toNat : ℂ) / (qc ρ * s0 τ))) + R_T (s0 τ) / s0 τ + qz τ / (s0 τ) ^ 2)
    have qK : ∀ δ ∈ Ioo (0 : ℝ) η₁, ∀ τ ∈ Ioc (-T) T, G (qa δ τ) = ((K₁ + sgn * (2 / 3) : ℝ) : ℂ) *
      (1 / ((δ : ℂ) + I * ((τ - 0 : ℝ) : ℂ))) + (∑ ρ ∈ S, ((sgn : ℂ) * ((analyticOrderAt completedXi
      ρ).toNat : ℂ) / qb ρ * (1 / ((δ : ℂ) + I * ((τ - ρ.im / 2 : ℝ) : ℂ))) + (sgn : ℂ) *
      ((analyticOrderAt completedXi ρ).toNat : ℂ) / qc ρ * (1 / ((δ : ℂ) + I * ((τ - -(ρ.im / 2) :
      ℝ) : ℂ))))) + qi δ τ := by
      intro δ hδ τ hτ
      have zN : (3 : ℝ) / 4 < (qa δ τ).re := by simp [qa]; linarith [hδ.1]
      have q5 : qa δ τ ≠ 0 := fun h => by rw [h] at zN; simp at zN; linarith
      have zs := qn δ ⟨hδ.1, lt_trans hδ.2 (half_lt_self hη)⟩ τ ⟨hτ.1.le, hτ.2⟩
      have qS : ∀ (c p : ℂ), p ≠ 0 → qa δ τ - p ≠ 0 → (c / (qa δ τ - p)) / qa δ τ = (c / p) * (1 /
        (qa δ τ - p)) + (-c / (p * qa δ τ)) :=
        fun c p hp hsp => by field_simp [hp, hsp, q5]; ring
      have zG : qa δ τ - (3 / 4 : ℂ) = (δ : ℂ) + I * ((τ - 0 : ℝ) : ℂ) := by simp [qa]; ring
      have zY : ∀ ρ : ℂ, qa δ τ - qb ρ = (δ : ℂ) + I * ((τ - ρ.im / 2 : ℝ) : ℂ) :=
        fun ρ => by simp [qa, qb]; ring
      have zZ : ∀ ρ : ℂ, qa δ τ - qc ρ = (δ : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) : ℂ) :=
        fun ρ => by simp [qa, qc]; ring
      have qT : ∀ y : ℝ, (δ : ℂ) + I * (y : ℂ) ≠ 0 := fun y h => by
        have := congr_arg Complex.re h; simp at this; linarith [hδ.1]
      have qk : ∀ ρ : ℂ, qb ρ ≠ 0 := fun ρ h => by have := congr_arg Complex.re h; simp [qb] at this
      have ql : ∀ ρ : ℂ, qc ρ ≠ 0 := fun ρ h => by have := congr_arg Complex.re h; simp [qc] at this
      have zt : G (qa δ τ) = (sgn : ℂ) * ((-me1 (qa δ τ) + F (qa δ τ)) / qa δ τ) + (K₁ : ℂ) / (qa δ
        τ - (3 / 4 : ℂ)) := by
        simp only [G, ← hnegF' _ zN]; ring
      rw [zt, zs, add_div, add_div, add_div, sum_div,
        qS (1 / 2) (3 / 4) (by norm_num) (by rw [zG]; exact qT _)]
      have qY : (∑ ρ ∈ S, (((analyticOrderAt completedXi ρ).toNat : ℂ) / (qa δ τ - qb ρ) +
        ((analyticOrderAt completedXi ρ).toNat : ℂ) / (qa δ τ - qc ρ)) / qa δ τ) = (∑ ρ ∈ S,
        (((analyticOrderAt completedXi ρ).toNat : ℂ) / qb ρ * (1 / (qa δ τ - qb ρ)) +
        ((analyticOrderAt completedXi ρ).toNat : ℂ) / qc ρ * (1 / (qa δ τ - qc ρ)))) + (∑ ρ ∈ S,
        (-((analyticOrderAt completedXi ρ).toNat : ℂ) / (qb ρ * qa δ τ) + -((analyticOrderAt
        completedXi ρ).toNat : ℂ) / (qc ρ * qa δ τ))) := by
        rw [← Finset.sum_add_distrib]
        refine sum_congr rfl fun ρ _ => ?_
        rw [add_div, qS _ _ (qk ρ) (by rw [zY]; exact qT _),
          qS _ _ (ql ρ) (by rw [zZ]; exact qT _)]; ring
      rw [qY]; have zO : F (qa δ τ) / qa δ τ = (qa δ τ * F (qa δ τ)) / (qa δ τ) ^ 2 := by
        field_simp [q5]
      have zP : (sgn : ℂ) * (∑ ρ ∈ S, (((analyticOrderAt completedXi ρ).toNat : ℂ) / qb ρ * (1 / (qa
        δ τ - qb ρ)) + ((analyticOrderAt completedXi ρ).toNat : ℂ) / qc ρ * (1 / (qa δ τ - qc ρ))))
        = ∑ ρ ∈ S, ((sgn : ℂ) * ((analyticOrderAt completedXi ρ).toNat : ℂ) / qb ρ * (1 / ((δ : ℂ) +
        I * ((τ - ρ.im / 2 : ℝ) : ℂ))) + (sgn : ℂ) * ((analyticOrderAt completedXi ρ).toNat : ℂ) /
        qc ρ * (1 / ((δ : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) : ℂ)))) := by
        rw [mul_sum]
        refine sum_congr rfl fun ρ _ => ?_
        rw [zY ρ, zZ ρ]; ring
      rw [zO]; dsimp only [qi]; simp only [zG, mul_add]; rw [zP]
      generalize (∑ ρ ∈ S, ((sgn : ℂ) * ((analyticOrderAt completedXi ρ).toNat : ℂ) / qb ρ * (1 /
        ((δ : ℂ) + I * ((τ - ρ.im / 2 : ℝ) : ℂ))) + (sgn : ℂ) * ((analyticOrderAt completedXi
        ρ).toNat : ℂ) / qc ρ * (1 / ((δ : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) : ℂ))))) = S1
      generalize (∑ ρ ∈ S, (-((analyticOrderAt completedXi ρ).toNat : ℂ) / (qb ρ * qa δ τ) +
        -((analyticOrderAt completedXi ρ).toNat : ℂ) / (qc ρ * qa δ τ))) = S2
      have zc : ((K₁ + sgn * (2 / 3) : ℝ) : ℂ) = (K₁ : ℂ) + (sgn : ℂ) * (2 / 3 : ℂ) := by
        push_cast; ring
      rw [zc]; ring
    let qx : Set ℂ := equivRealProdCLM ⁻¹' (Set.Icc (3 / 4 - η) (3 / 4 + η) ×ˢ Set.Icc (-T) T)
    have qA : IsCompact qx := equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
    rcases qA.exists_bound_of_continuousOn qh with ⟨M_R, zT⟩
    have qL : ContinuousOn (fun τ : ℝ => qa η₁ τ * F (qa η₁ τ)) (Set.Icc (-T) T) := fun τ _ =>
      ((continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt.mul ((qH (qa η₁
      τ) (by simp [qa]; linarith)).continuousAt.comp (continuous_const.add (continuous_ofReal.mul
      continuous_const)).continuousAt)).continuousWithinAt
    rcases isCompact_Icc.exists_bound_of_continuousOn qL with ⟨M_top, zm⟩
    set qF : ℝ := 4 + 16 * (∑ ρ ∈ S, ((analyticOrderAt completedXi ρ).toNat : ℝ)) + 4 * |M_R| + 4 *
      (|M_top| + |M_R|); let qq : ℝ → ℝ := fun τ => qF + 4 * ((1 / 2 : ℝ) * (if τ = 0 then 0 else 1
      + max 0 (log (η₁ / |τ - 0|))) + ∑ ρ ∈ S, ((analyticOrderAt completedXi ρ).toNat : ℝ) * ((if τ
      = ρ.im / 2 then 0 else 1 + max 0 (log (η₁ / |τ - ρ.im / 2|))) + (if τ = -(ρ.im / 2) then 0
      else 1 + max 0 (log (η₁ / |τ - -(ρ.im / 2)|)))))
    have qr : IntegrableOn qq (Ioc (-T) T) := (integrableOn_const (hs := by simp)).add ((((los qj qd
      0).1.const_mul (1 / 2)).add (integrable_finsetSum _ fun ρ _ => ((los qj qd (ρ.im / 2)).1.add
      (los qj qd (-(ρ.im / 2))).1).const_mul _) ).const_mul 4)
    have qB : ∀ δ ∈ Ioo (0 : ℝ) η₁, ∀ τ ∈ Ioc (-T) T, τ ∉ qe → ‖qi δ τ‖ ≤ qq τ := by
      intro δ hδ τ hτ za
      have qy : (3 : ℝ) / 4 ≤ ‖qa δ τ‖ := le_trans (by simp [qa]; linarith [hδ.1]) (re_le_norm _)
      have zd : (1 : ℝ) / 2 ≤ ‖(qa δ τ) ^ 2‖ := by rw [norm_pow]; nlinarith
      have q6 : ∀ ρ : ℂ, (3 : ℝ) / 4 ≤ ‖qb ρ‖ ∧ (3 : ℝ) / 4 ≤ ‖qc ρ‖ := fun ρ => ⟨le_trans
        (by simp [qb]) (re_le_norm _), le_trans (by simp [qc]) (re_le_norm _)⟩
      have qp : η₁ < η := half_lt_self hη
      have q7 : ∀ x ∈ Set.Icc (0 : ℝ) η₁, ‖R_T (qa x τ)‖ ≤ |M_R| := fun x hx => le_trans (zT _ (show
        qa x τ ∈ qx from ⟨⟨by simp [qa]; linarith [hx.1, hη], by simp [qa]; linarith [hx.2, qp]⟩,
        ⟨by simpa [qa] using hτ.1.le, by simpa [qa] using hτ.2⟩⟩)) (le_abs_self _)
      have qZ : τ ≠ 0 := fun h => za (by simp [qe, h])
      have q0 : ∀ ρ ∈ S, τ ≠ ρ.im / 2 := fun ρ hρ h => za (mem_insert_of_mem (mem_union_left _
        (mem_image.mpr ⟨ρ, hρ, h.symm⟩)))
      have q1 : ∀ ρ ∈ S, τ ≠ -(ρ.im / 2) := fun ρ hρ h => za (mem_insert_of_mem (mem_union_right _
        (mem_image.mpr ⟨ρ, hρ, h.symm⟩)))
      have zu : ‖∫ x in δ..η₁, (-me1 (qa x τ))‖ ≤
          |M_R| + ((1 / 2 : ℝ) * (if τ = 0 then 0 else 1 + max 0 (log (η₁ / |τ - 0|))) + ∑ ρ ∈ S,
            ((analyticOrderAt completedXi ρ).toNat : ℝ) * ((if τ = ρ.im / 2 then 0 else 1 + max 0
            (log (η₁ / |τ - ρ.im / 2|))) + (if τ = -(ρ.im / 2) then 0 else 1 + max 0 (log (η₁ / |τ -
            -(ρ.im / 2)|))))) := by
        have vb : ∀ x ∈ Set.Icc δ η₁, ‖-me1 (qa x τ)‖ ≤
            |M_R| + (1 / 2 : ℝ) * ‖(1 : ℂ) / ((x : ℂ) + I * ((τ - 0 : ℝ) : ℂ))‖ +
            ∑ ρ ∈ S, ((analyticOrderAt completedXi ρ).toNat : ℝ) * (‖(1 : ℂ) / ((x : ℂ) + I * ((τ -
              ρ.im / 2 : ℝ) : ℂ))‖ + ‖(1 : ℂ) / ((x : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) : ℂ))‖) := by
          intro x hx; rw [qn x ⟨lt_of_lt_of_le hδ.1 hx.1, lt_of_le_of_lt hx.2 qp⟩ τ ⟨hτ.1.le, hτ.2⟩]
          have zG : qa x τ - (3 / 4 : ℂ) = (x : ℂ) + I * ((τ - 0 : ℝ) : ℂ) := by simp [qa]; ring
          have h1 := norm_add_le ((1 / 2 : ℂ) / (qa x τ - (3 / 4 : ℂ)) + ∑ ρ ∈ S, (((analyticOrderAt
            completedXi ρ).toNat : ℂ) / (qa x τ - qb ρ) + ((analyticOrderAt completedXi ρ).toNat :
            ℂ) / (qa x τ - qc ρ))) (R_T (qa x τ))
          have h2 := norm_add_le ((1 / 2 : ℂ) / (qa x τ - (3 / 4 : ℂ))) (∑ ρ ∈ S, (((analyticOrderAt
            completedXi ρ).toNat : ℂ) / (qa x τ - qb ρ) + ((analyticOrderAt completedXi ρ).toNat :
            ℂ) / (qa x τ - qc ρ)))
          have h3 : ‖∑ ρ ∈ S, (((analyticOrderAt completedXi ρ).toNat : ℂ) / (qa x τ - qb ρ) +
            ((analyticOrderAt completedXi ρ).toNat : ℂ) / (qa x τ - qc ρ))‖ ≤ ∑ ρ ∈ S,
            ((analyticOrderAt completedXi ρ).toNat : ℝ) * (‖(1 : ℂ) / ((x : ℂ) + I * ((τ - ρ.im / 2
            : ℝ) : ℂ))‖ + ‖(1 : ℂ) / ((x : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) : ℂ))‖) := by
            refine le_trans (norm_sum_le _ _) (sum_le_sum fun ρ _ => ?_)
            refine le_trans (norm_add_le _ _) ?_
            have ha : qa x τ - qb ρ = (x : ℂ) + I * ((τ - ρ.im / 2 : ℝ) : ℂ) := by
              simp [qa, qb]; ring
            have hb : qa x τ - qc ρ =
                (x : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) : ℂ) := by simp [qa, qc]; ring
            simp only [ha, hb, div_eq_mul_inv, norm_mul, Complex.norm_natCast, one_mul, mul_add]
            exact le_rfl
          have vr : ‖(1 / 2 : ℂ) / (qa x τ - (3 / 4 : ℂ))‖ = (1 / 2 : ℝ) * ‖(1 : ℂ) / ((x : ℂ) + I *
            ((τ - 0 : ℝ) : ℂ))‖ := by
            rw [zG, div_eq_mul_one_div, norm_mul]; norm_num
          have z0 := q7 x ⟨le_trans hδ.1.le hx.1, hx.2⟩; change _ ≤ _ at h1 h2 h3
          simp only [qb, qc] at h1 h2 h3; linarith
        have qg : ∀ y : ℝ, IntervalIntegrable (fun x : ℝ => ‖(1 : ℂ) / ((x : ℂ) + I * ((τ - y : ℝ) :
          ℂ))‖) volume δ η₁ := fun y =>
          ContinuousOn.intervalIntegrable fun x hx => by
            rw [uIcc_of_le hδ.2.le] at hx; exact (continuousWithinAt_const.div
              (continuous_ofReal.continuousWithinAt.add continuousWithinAt_const)
              (fun h => by have := congr_arg Complex.re h; simp at this; linarith [hδ.1, hx.1])
              ).norm
        have qU : IntervalIntegrable (fun x : ℝ => ‖-me1 (qa x τ)‖) volume δ η₁ :=
          ContinuousOn.intervalIntegrable fun x hx => by
            rw [uIcc_of_le hδ.2.le] at hx; have ze : Continuous (fun y : ℝ => qa y τ) := by
              simp only [qa]; exact (continuous_ofReal.comp
                (continuous_const.add continuous_id)).add continuous_const
            exact ((zi (qa x τ) (by simp [qa]; linarith [hδ.1, hx.1])).continuousAt.comp
              (x := x) ze.continuousAt).neg.norm.continuousWithinAt
        have qG : IntervalIntegrable (fun x : ℝ => ∑ ρ ∈ S, ((analyticOrderAt completedXi ρ).toNat :
          ℝ) * (‖(1 : ℂ) / ((x : ℂ) + I * ((τ - ρ.im / 2 : ℝ) : ℂ))‖ + ‖(1 : ℂ) / ((x : ℂ) + I * ((τ
          - -(ρ.im / 2) : ℝ) : ℂ))‖)) volume δ η₁ := by
          have hs := IntervalIntegrable.sum S (μ := volume) (a := δ) (b := η₁) (f := fun ρ x =>
            ((analyticOrderAt completedXi ρ).toNat : ℝ) * (‖(1 : ℂ) / ((x : ℂ) + I * ((τ - ρ.im / 2
            : ℝ) : ℂ))‖ + ‖(1 : ℂ) / ((x : ℂ) + I * ((τ - -(ρ.im / 2) : ℝ) : ℂ))‖)) (fun ρ _ => ((qg
            (ρ.im / 2)).add (qg (-(ρ.im / 2)))).const_mul _)
          exact hs.congr fun x _ => Finset.sum_apply x S _
        have qV : IntervalIntegrable (fun x : ℝ => |M_R| + (1 / 2 : ℝ) * ‖(1 : ℂ) / ((x : ℂ) + I *
          ((τ - 0 : ℝ) : ℂ))‖ + ∑ ρ ∈ S, ((analyticOrderAt completedXi ρ).toNat : ℝ) * (‖(1 : ℂ) /
          ((x : ℂ) + I * ((τ - ρ.im / 2 : ℝ) : ℂ))‖ + ‖(1 : ℂ) / ((x : ℂ) + I * ((τ - -(ρ.im / 2) :
          ℝ) : ℂ))‖)) volume δ η₁ := (intervalIntegrable_const.add ((qg 0).const_mul _)).add qG
        refine le_trans (intervalIntegral.norm_integral_le_integral_norm hδ.2.le)
          (le_trans (integral_mono_on hδ.2.le qU qV vb) ?_)
        rw [intervalIntegral.integral_add (intervalIntegrable_const.add ((qg 0).const_mul _)) qG,
          intervalIntegral.integral_add intervalIntegrable_const ((qg 0).const_mul _),
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (fun ρ _ => ((qg _).add (qg _)).const_mul _)]
        have zH : (η₁ - δ) * |M_R| ≤ |M_R| :=
          mul_le_of_le_one_left (abs_nonneg _) (by linarith [hδ.1, zk])
        have vs := (los qj qd 0).2 δ hδ τ qZ
        have vt : (∑ ρ ∈ S, ∫ x in δ..η₁, ((analyticOrderAt completedXi ρ).toNat : ℝ) * (‖(1 : ℂ) /
          ((x : ℂ) + I * ((τ - ρ.im / 2 : ℝ) : ℂ))‖ + ‖(1 : ℂ) / ((x : ℂ) + I * ((τ - -(ρ.im / 2) :
          ℝ) : ℂ))‖)) ≤ ∑ ρ ∈ S, ((analyticOrderAt completedXi ρ).toNat : ℝ) * ((if τ = ρ.im / 2
          then 0 else 1 + max 0 (log (η₁ / |τ - ρ.im / 2|))) + (if τ = -(ρ.im / 2) then 0 else 1 +
          max 0 (log (η₁ / |τ - -(ρ.im / 2)|)))) :=
          sum_le_sum fun ρ hρ => by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (qg _) (qg _),
              if_neg (q0 ρ hρ), if_neg (q1 ρ hρ)]
            exact mul_le_mul_of_nonneg_left (add_le_add ((los qj qd _).2 δ hδ τ (q0 ρ hρ)) ((los qj
              qd _).2 δ hδ τ (q1 ρ hρ))) (Nat.cast_nonneg _)
        rw [if_neg qZ]; linarith
      simp only [qi]; rw [norm_mul, norm_real, norm_eq_abs, qt, one_mul]
      have vc : ‖-(1 / 2 : ℂ) / ((3 / 4 : ℂ) * qa δ τ)‖ ≤ 4 := by
        rw [norm_div, norm_mul, norm_neg]
        have vd : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
        have ve : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [ve, vd]
        exact (div_le_iff₀ (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) qy))).mpr (le_trans
          (by norm_num : (1 : ℝ) / 2 ≤ 4 * ((3 / 4) * (3 / 4))) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left qy (by norm_num)) (by norm_num)))
      have vf : ‖∑ ρ ∈ S, (-((analyticOrderAt completedXi ρ).toNat : ℂ) / (qb ρ * qa δ τ) +
        -((analyticOrderAt completedXi ρ).toNat : ℂ) / (qc ρ * qa δ τ))‖ ≤ 16 * ∑ ρ ∈ S,
        ((analyticOrderAt completedXi ρ).toNat : ℝ) := by
        rw [mul_sum]; refine le_trans (norm_sum_le _ _) (sum_le_sum fun ρ _ => ?_)
        refine le_trans (norm_add_le _ _) ?_
        simp only [norm_div, norm_neg, Complex.norm_natCast, norm_mul]
        have q8 : ∀ {a b m : ℝ}, 0 ≤ m → (3 : ℝ) / 4 ≤ a → (3 : ℝ) / 4 ≤ b → m / (a * b) ≤ 8 * m
          := by
          intro a b m hm ha hb; exact (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr
            (by have : (9 : ℝ) / 16 ≤ a * b := by nlinarith
                nlinarith)
        have z1 : (0 : ℝ) ≤ (analyticOrderAt completedXi ρ).toNat := Nat.cast_nonneg _
        exact le_trans (add_le_add (q8 z1 (q6 ρ).1 qy) (q8 z1 (q6 ρ).2 qy)) (le_of_eq (by ring))
      have vg : ‖R_T (qa δ τ) / qa δ τ‖ ≤ 4 * |M_R| := by
        rw [norm_div]; have z0 := q7 δ ⟨hδ.1.le, hδ.2.le⟩; have vh : 0 ≤ |M_R| := abs_nonneg M_R
        exact le_trans (div_le_div₀ vh z0 (by norm_num) qy) (by linarith)
      have vi : ‖(qa δ τ * F (qa δ τ)) / (qa δ τ) ^ 2‖ ≤ 4 * (|M_top| + ‖∫ x in δ..η₁, (-me1 (qa x
        τ))‖) := by
        rw [norm_div, qw δ hδ τ ⟨hτ.1.le, hτ.2⟩]; have zf : ‖qa η₁ τ * F (qa η₁ τ)‖ ≤ |M_top| :=
          le_trans (zm τ ⟨hτ.1.le, hτ.2⟩) (le_abs_self _)
        have zQ := norm_add_le (qa η₁ τ * F (qa η₁ τ)) (∫ x in δ..η₁, (-me1 (qa x τ)))
        set J : ℝ := ‖∫ x in δ..η₁, (-me1 (qa x τ))‖; have zg : 0 ≤ J := norm_nonneg _
        have vj : 0 ≤ |M_top| := abs_nonneg M_top
        have vk : ‖qa η₁ τ * F (qa η₁ τ) + ∫ x in δ..η₁, (-me1 (qa x τ))‖ ≤
            |M_top| + J := le_trans zQ (add_le_add zf le_rfl)
        exact le_trans (div_le_div₀ (add_nonneg vj zg) vk (by norm_num) zd) (by linarith)
      have zR : ‖-(1 / 2 : ℂ) / ((3 / 4 : ℂ) * qa δ τ) + (∑ ρ ∈ S, (-((analyticOrderAt completedXi
        ρ).toNat : ℂ) / (qb ρ * qa δ τ) + -((analyticOrderAt completedXi ρ).toNat : ℂ) / (qc ρ * qa
        δ τ))) + R_T (qa δ τ) / qa δ τ + (qa δ τ * F (qa δ τ)) / (qa δ τ) ^ 2‖ ≤ ‖-(1 / 2 : ℂ) / ((3
        / 4 : ℂ) * qa δ τ)‖ + ‖∑ ρ ∈ S, (-((analyticOrderAt completedXi ρ).toNat : ℂ) / (qb ρ * qa δ
        τ) + -((analyticOrderAt completedXi ρ).toNat : ℂ) / (qc ρ * qa δ τ))‖ + ‖R_T (qa δ τ) / qa δ
        τ‖ + ‖(qa δ τ * F (qa δ τ)) / (qa δ τ) ^ 2‖ := le_trans (norm_add_le _ _) (add_le_add
        (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      have zv := add_le_add (add_le_add (add_le_add vc vf) vg) vi
      have zw := mul_le_mul_of_nonneg_left zu (by norm_num : (0 : ℝ) ≤ 4)
      refine le_trans zR (le_trans zv ?_); dsimp only [qq, qF]
      generalize ‖∫ x in δ..η₁, (-me1 (qa x τ))‖ = J at zw ⊢
      generalize (1 / 2 : ℝ) * (if τ = 0 then 0 else 1 + max 0 (log (η₁ / |τ - 0|))) + ∑ ρ ∈ S,
        ((analyticOrderAt completedXi ρ).toNat : ℝ) * ((if τ = ρ.im / 2 then 0 else 1 + max 0 (log
        (η₁ / |τ - ρ.im / 2|))) + (if τ = -(ρ.im / 2) then 0 else 1 + max 0 (log (η₁ / |τ - -(ρ.im /
        2)|)))) = P at zw ⊢; generalize (∑ ρ ∈ S, ((analyticOrderAt completedXi ρ).toNat : ℝ)) = M
      linarith
    have qW : ∀ᵐ τ : ℝ ∂(volume.restrict (Ioc (-T) T)), τ ∉ qe :=
      ae_restrict_of_ae (by
        rw [ae_iff]
        simpa using qe.finite_toSet.measure_zero volume)
    have qM : ∀ τ ∈ Ioc (-T) T, τ ∉ qe → Tendsto (fun δ : ℝ => qi δ τ) (nhdsWithin 0 (Ioi 0)) (nhds
      (zr τ)) := by
      intro τ hτ za
      have qm : s0 τ ≠ 0 := fun h => by have := congr_arg Complex.re h; simp [s0] at this
      have qN : Tendsto (fun δ : ℝ => qa δ τ) (nhdsWithin 0 (Ioi 0)) (nhds (s0 τ)) := by
        have hc : Continuous (fun δ : ℝ => qa δ τ) := (continuous_ofReal.comp (continuous_const.add
          continuous_id)).add continuous_const
        simpa [qa, s0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have zx : Tendsto (fun δ : ℝ => R_T (qa δ τ)) (nhdsWithin 0 (Ioi 0)) (nhds (R_T (s0 τ))) :=
        have qf : η₁ < η := half_lt_self hη
        (qh (s0 τ) (show s0 τ ∈ qx from ⟨⟨by simp [s0]; linarith, by simp [s0]; linarith⟩,
          ⟨by simpa [s0] using hτ.1.le, by simpa [s0] using hτ.2⟩⟩)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨qN, eventually_of_mem (Ioo_mem_nhdsGT qd) fun δ hδ => show qa
          δ τ ∈ qx from ⟨⟨by simp [qa]; linarith [hδ.1], by simp [qa]; linarith [hδ.2, qf]⟩,
          ⟨by simpa [qa] using hτ.1.le, by simpa [qa] using hτ.2⟩⟩⟩)
      have qf : η₁ < η := half_lt_self hη
      have qO : ContinuousOn (fun x : ℝ => zb (qa x τ) + R_T (qa x τ)) (Set.Icc 0 η₁) := by
        intro x hx; have qZ : qa x τ - (3 / 4 : ℂ) ≠ 0 := fun h => by
          have : τ = 0 := by simpa [qa] using congr_arg Complex.im h
          exact za (by simp [qe, this])
        have q0 : ∀ ρ ∈ S, qa x τ - qb ρ ≠ 0 := fun ρ hρ h => by
          have := congr_arg Complex.im h; simp [qa, qb] at this
          exact za (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨ρ, hρ, by linarith⟩)))
        have q1 : ∀ ρ ∈ S, qa x τ - qc ρ ≠ 0 := fun ρ hρ h => by
          have := congr_arg Complex.im h; simp [qa, qc] at this
          exact za (mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨ρ, hρ, by linarith⟩)))
        have qP : ContinuousAt (fun y : ℝ => qa y τ) x := ((continuous_ofReal.comp
          (continuous_const.add continuous_id)).add continuous_const).continuousAt
        have vl : ContinuousWithinAt (fun y : ℝ => zb (qa y τ)) (Set.Icc 0 η₁) x :=
          ((continuousAt_const.div (qP.sub continuousAt_const) qZ).add (tendsto_finsetSum S fun ρ
          hρ => (continuousAt_const.div (qP.sub continuousAt_const) (q0 ρ hρ)).add
          (continuousAt_const.div (qP.sub continuousAt_const) (q1 ρ hρ))) ).continuousWithinAt
        have zS : ContinuousWithinAt (fun y : ℝ => R_T (qa y τ)) (Set.Icc 0 η₁) x :=
          ContinuousWithinAt.comp (f := fun y : ℝ => qa y τ) (qh (qa x τ) (show qa x τ ∈ qx from
          ⟨⟨by simp [qa]; linarith [hx.1], by simp [qa]; linarith [hx.2, qf]⟩,
          ⟨by simpa [qa] using hτ.1.le, by simpa [qa] using hτ.2⟩⟩)) qP.continuousWithinAt fun (y :
          ℝ) (hy : y ∈ Set.Icc 0 η₁) =>
              show qa y τ ∈ qx from
                ⟨⟨by simp [qa]; linarith [hy.1], by simp [qa]; linarith [hy.2, qf]⟩,
                ⟨by simpa [qa] using hτ.1.le, by simpa [qa] using hτ.2⟩⟩
        exact vl.add zS
      have zy : Tendsto (fun δ : ℝ => qa δ τ * F (qa δ τ)) (nhdsWithin 0 (Ioi 0)) (nhds (qz τ))
        := by
        simp only [qz, za, ↓reduceIte]
        have zh : Tendsto (fun δ : ℝ => ∫ x in δ..η₁, (zb (qa x τ) + R_T (qa x τ))) (nhdsWithin 0
          (Ioi 0)) (nhds (∫ x in (0 : ℝ)..η₁, (zb (qa x τ) + R_T (qa x τ)))) := by
          have vm : ContinuousOn (fun δ : ℝ => ∫ x in η₁..δ, (zb (qa x τ) + R_T (qa x τ))) (Set.Icc
            0 η₁) := by
            have hp := intervalIntegral.continuousOn_primitive_interval'
              (qO.intervalIntegrable_of_Icc (μ := volume) qd.le)
              (show η₁ ∈ Set.uIcc (0 : ℝ) η₁ by rw [uIcc_of_le qd.le]; exact ⟨qd.le, le_rfl⟩)
            rwa [uIcc_of_le qd.le] at hp
          have hc : ContinuousOn (fun δ : ℝ => ∫ x in δ..η₁, (zb (qa x τ) + R_T (qa x τ))) (Set.Icc
            0 η₁) := vm.neg.congr fun δ _ => intervalIntegral.integral_symm η₁ δ
          exact (hc 0 ⟨le_rfl, qd.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨Tendsto.mono_left
            Filter.tendsto_id nhdsWithin_le_nhds, eventually_of_mem (Ioo_mem_nhdsGT qd) fun x hx =>
            ⟨hx.1.le, hx.2.le⟩⟩)
        refine (tendsto_const_nhds.add zh).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT qd] with δ hδ
        rw [qw δ hδ τ ⟨hτ.1.le, hτ.2⟩]; congr 1
        refine integral_congr fun x hx => ?_
        rw [uIcc_of_le hδ.2.le] at hx; have h1 : x ≤ η₁ := hx.2; have h2 : η₁ < η := half_lt_self hη
        exact (qn x ⟨lt_of_lt_of_le hδ.1 hx.1, lt_of_le_of_lt h1 h2⟩ τ ⟨hτ.1.le, hτ.2⟩).symm
      have qk : ∀ ρ : ℂ, qb ρ ≠ 0 := fun ρ h => by have := congr_arg Complex.re h; simp [qb] at this
      have ql : ∀ ρ : ℂ, qc ρ ≠ 0 := fun ρ h => by have := congr_arg Complex.re h; simp [qc] at this
      exact Tendsto.const_mul _ ((((tendsto_const_nhds.div (qN.const_mul _) (mul_ne_zero
        (by norm_num) qm)).add (tendsto_finsetSum S fun ρ _ => (tendsto_const_nhds.div (qN.const_mul
        _) (mul_ne_zero (qk ρ) qm)).add (tendsto_const_nhds.div (qN.const_mul _) (mul_ne_zero (ql ρ)
        qm)))).add (zx.div qN qm)).add (zy.div (qN.pow 2) (pow_ne_zero 2 qm)))
    have qs : ∀ δ ∈ Ioo (0 : ℝ) η₁, AEStronglyMeasurable (qi δ) (volume.restrict (Ioc (-T) T)) :=
      fun δ hδ =>
      (ContinuousOn.aestronglyMeasurable (fun τ hτ => by
        have qP : ContinuousAt (fun y : ℝ => qa δ y) τ :=
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt
        have qX : qa δ τ ≠ 0 := fun h => by
          have := congr_arg Complex.re h; simp [qa] at this; linarith [hδ.1]
        have zz : ∀ ρ : ℂ, qb ρ ≠ 0 ∧ qc ρ ≠ 0 := fun ρ =>
          ⟨fun h => by have := congr_arg Complex.re h; simp [qb] at this,
           fun h => by have := congr_arg Complex.re h; simp [qc] at this⟩
        have zS : ContinuousWithinAt (fun y : ℝ => R_T (qa δ y)) (Set.Icc (-T) T) τ :=
          have zA : δ < η := lt_trans hδ.2 (half_lt_self hη)
          (qh (qa δ τ) (show qa δ τ ∈ qx from
            ⟨⟨by simp [qa]; linarith [hδ.1], by simp [qa]; linarith [zA]⟩,
            ⟨by simpa [qa] using hτ.1, by simpa [qa] using hτ.2⟩⟩)).comp qP.continuousWithinAt fun y
            hy => show qa δ y ∈ qx from
            ⟨⟨by simp [qa]; linarith [hδ.1], by simp [qa]; linarith [zA]⟩,
            ⟨by simpa [qa] using hy.1, by simpa [qa] using hy.2⟩⟩
        have vn : ContinuousAt (fun y : ℝ => F (qa δ y)) τ :=
          (qH (qa δ τ) (by simp [qa]; linarith [hδ.1])).continuousAt.comp qP
        exact continuousWithinAt_const.mul ((((continuousWithinAt_const.div
          (continuousWithinAt_const.mul qP.continuousWithinAt) (mul_ne_zero (by norm_num) qX)).add
          (tendsto_finsetSum S fun ρ _ => (continuousWithinAt_const.div
          (continuousWithinAt_const.mul qP.continuousWithinAt) (mul_ne_zero (zz ρ).1 qX)).add
          (continuousWithinAt_const.div (continuousWithinAt_const.mul qP.continuousWithinAt)
          (mul_ne_zero (zz ρ).2 qX)))).add (zS.div qP.continuousWithinAt qX)).add ((qP.mul
          vn).continuousWithinAt.div (qP.pow 2).continuousWithinAt (pow_ne_zero 2 qX))))
          measurableSet_Icc).mono_set Ioc_subset_Icc_self
    exact feo qC zn z3 hη rfl vp qQ hS zl qJ qK qr qs qB qW qM
  refine ⟨(qo (-1) (inr rfl)).mono fun n hn => ⟨hn.1, ?_⟩,
    (qo 1 (inl rfl)).mono fun n hn => ⟨hn.1, ?_⟩⟩
  · have zB : (-1 : ℝ) * (a n : ℝ) + K₁ * (n : ℝ) ^ ((3 : ℝ) / 4) / log (n : ℝ) < 0 := hn.2
    have zC : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_trans (by norm_num : 1 ≤ 2) hn.1)
    have hw : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) / log (n : ℝ) :=
      div_nonneg (rpow_nonneg (le_trans zero_le_one zC) _) (log_nonneg zC)
    have vo := mul_le_mul_of_nonneg_right q3 hw; rw [mul_div_assoc] at zB ⊢; linarith
  · have zB : (1 : ℝ) * (a n : ℝ) + K₁ * (n : ℝ) ^ ((3 : ℝ) / 4) / log (n : ℝ) < 0 := hn.2
    have zC : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_trans (by norm_num : 1 ≤ 2) hn.1)
    have hw : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) / log (n : ℝ) :=
      div_nonneg (rpow_nonneg (le_trans zero_le_one zC) _) (log_nonneg zC)
    have vo := mul_le_mul_of_nonneg_right q3 hw
    rw [neg_mul, neg_div, mul_div_assoc]; rw [mul_div_assoc] at zB; linarith

private lemma rpe {σ : ℝ} (hσ : (3 : ℝ) / 4 < σ) (K : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * (n : ℝ) ^
  ((3 : ℝ) / 4) / log (n : ℝ) ≤ (n : ℝ) ^ σ := by
  by_cases hK : K ≤ 0
  · refine ⟨2, fun n hn => le_trans (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      hK (by positivity)) (log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))) (by positivity)⟩
  · have qc : 0 < K := lt_of_not_ge hK
    set δ : ℝ := σ - (3 : ℝ) / 4
    have hδ : 0 < δ := by simp [δ]; linarith
    refine ⟨max 3 (⌈K ^ (1 / δ)⌉₊ + 1), fun n hn => ?_⟩
    have qd : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
    have qa : (1 : ℝ) ≤ log (n : ℝ) := by
      rw [le_log_iff_exp_le (by linarith)]
      exact le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) qd
    have qb : K ≤ (n : ℝ) ^ δ := by
      have h1 : K ^ (1 / δ) ≤ (n : ℝ) := le_trans (Nat.le_ceil _)
        (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn))
      calc K = (K ^ (1 / δ)) ^ δ := by
            rw [← rpow_mul qc.le, one_div_mul_cancel hδ.ne', rpow_one]
        _ ≤ (n : ℝ) ^ δ := rpow_le_rpow (by positivity) h1 hδ.le
    calc K * (n : ℝ) ^ ((3 : ℝ) / 4) / log (n : ℝ)
        ≤ K * (n : ℝ) ^ ((3 : ℝ) / 4) := div_le_self (by positivity) qa
      _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right qb (by positivity)
      _ = (n : ℝ) ^ σ := by rw [← rpow_add (by linarith)]; congr 1; simp [δ]

theorem a_unconditional_super_bias_oscillation (K : ℝ) :
    Set.Infinite {n : ℕ | 2 ≤ n ∧
        K * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.log (n : ℝ) < (a n : ℝ)} ∧
      Set.Infinite {n : ℕ | 2 ≤ n ∧
        (a n : ℝ) < -K * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.log (n : ℝ)} := by
  rcases eq_or_lt_of_le zetaZeroSup_mem_Icc.1 with hΘ_eq | hΘ_gt
  · refine a_critical_fejer_oscillation (fun ρ hz h0 h1 => ?_) K
    have qa : BddAbove {x : ℝ | ∃ w : ℂ, riemannZeta w = 0 ∧ 0 < w.re ∧ w.re < 1 ∧ w.re = x} :=
      ⟨1, fun _ ⟨_, _, _, hw1, he⟩ => he ▸ hw1.le⟩
    have qi : ρ.re ≤ (1 : ℝ) / 2 := hΘ_eq ▸ le_csSup qa ⟨ρ, hz, h0, h1, rfl⟩
    have qb : completedXi (1 - ρ) = 0 := by
      rw [completedXi_entire_and_symm.2.1]
      exact (completedXi_entire_and_symm.2.2 ρ).mpr ⟨hz, h0, h1⟩
    rcases (completedXi_entire_and_symm.2.2 (1 - ρ)).mp qb with ⟨hz', h0', h1'⟩
    have qc : (1 - ρ).re ≤ (1 : ℝ) / 2 := hΘ_eq ▸ le_csSup qa ⟨1 - ρ, hz', h0', h1', rfl⟩
    simp at qc; linarith
  · set σ : ℝ := (3 / 4 + (1 + zetaZeroSup) / 2) / 2
    have qd : (3 : ℝ) / 4 < σ := by simp [σ]; linarith
    have qe : σ < (1 + zetaZeroSup) / 2 := by simp [σ]; linarith
    rcases a_offCritical_oscillation hΘ_gt σ qe with ⟨qf, qg⟩
    rcases rpe qd K with ⟨N, hN⟩
    have qh : ∀ {S : Set ℕ}, S.Infinite → (S ∩ Ici (max N 2)).Infinite := fun hS => fun hfin => hS
      ((hfin.union (Set.finite_lt_nat (max N 2))).subset fun n hn => (lt_or_ge n (max N 2)).elim inr
      fun hge => inl ⟨hn, hge⟩)
    refine ⟨(qh qf).mono fun n hn => ⟨le_trans (le_max_right _ _) hn.2, lt_of_le_of_lt (hN n
      (le_trans (le_max_left _ _) hn.2)) hn.1.2⟩, (qh qg).mono fun n hn =>
        ⟨le_trans (le_max_right _ _) hn.2, by
          have h1 := hN n (le_trans (le_max_left _ _) hn.2)
          have h2 : (a n : ℝ) < -(n : ℝ) ^ σ := hn.1.2
          rw [neg_mul, neg_div] at *; linarith⟩⟩

theorem a_sign_changes_infinitely_often :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ 0 < a n} ∧ Set.Infinite {n : ℕ | 1 ≤ n ∧ a n < 0} := by
  rcases a_unconditional_super_bias_oscillation 0 with ⟨qa, qb⟩
  exact ⟨qa.mono fun n h => ⟨by have := h.1; omega, by
      have hl : (0 : ℝ) < (a n : ℝ) := by simpa using h.2
      exact_mod_cast hl⟩,
    qb.mono fun n h => ⟨by have := h.1; omega, by
      have hl : (a n : ℝ) < 0 := by simpa using h.2
      exact_mod_cast hl⟩⟩

end OeisA380117

theorem OMA.solution : type_of% @OMA.S_oeis_a380117.main :=
  OeisA380117.a_sign_changes_infinitely_often

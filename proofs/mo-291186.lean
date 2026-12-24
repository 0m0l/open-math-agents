import OMAStatements.S_mo_291186
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Set
open scoped BigOperators Interval

namespace OMA.X351w2

open OMA.S_mo_291186

lemma l2_bounds : (0.6931471803 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.6931471808 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

lemma two_pow_le_fact (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith

lemma liTerm_nonneg (n : ℕ) : 0 ≤ liTerm n := by
  unfold liTerm
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  positivity

lemma liTerm_le (n : ℕ) : liTerm n ≤ Real.log 2 * (Real.log 2 / 2) ^ n := by
  unfold liTerm
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h1 : (2:ℝ) ^ n ≤ (((n + 1) * (n + 1).factorial : ℕ) : ℝ) := by
    have : 2 ^ n ≤ (n + 1) * (n + 1).factorial := by
      have := two_pow_le_fact n
      nlinarith
    exact_mod_cast this
  have h2 : (0:ℝ) < 2 ^ n := by positivity
  rw [div_pow, pow_succ, div_le_iff₀ (by linarith)]
  calc Real.log 2 ^ n * Real.log 2
      = Real.log 2 * (Real.log 2 ^ n / 2 ^ n) * 2 ^ n := by field_simp
    _ ≤ Real.log 2 * (Real.log 2 ^ n / 2 ^ n) * (((n + 1) * (n + 1).factorial : ℕ) : ℝ) := by
      gcongr

lemma liTerm_summable : Summable liTerm := by
  have hl := l2_bounds
  refine Summable.of_nonneg_of_le liTerm_nonneg liTerm_le ?_
  exact (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _

noncomputable def LL : ℝ :=
  Real.eulerMascheroniConstant + Real.log (Real.log 2) + (∑' n, liTerm n)

lemma LL_lower : (3:ℝ) / 4 ≤ LL := by
  have hl := l2_bounds
  have hg := Real.one_half_lt_eulerMascheroniConstant
  have hlog := Real.one_sub_inv_le_log_of_pos (x := Real.log 2) (by linarith)
  have ht : liTerm 0 ≤ ∑' n, liTerm n :=
    liTerm_summable.le_tsum 0 (fun j _ => liTerm_nonneg j)
  have h0 : liTerm 0 = Real.log 2 := by simp [liTerm]
  have hinv : (Real.log 2)⁻¹ < 1.4427 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  unfold LL
  linarith

lemma LL_upper : LL ≤ (7:ℝ) / 4 := by
  have hl := l2_bounds
  have hg := Real.eulerMascheroniConstant_lt_two_thirds
  have hlog : Real.log (Real.log 2) < 0 := Real.log_neg (by linarith) (by linarith)
  have ht : ∑' n, liTerm n ≤ ∑' n : ℕ, Real.log 2 * (Real.log 2 / 2) ^ n :=
    Summable.tsum_le_tsum liTerm_le liTerm_summable
      ((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by linarith) (by linarith)] at ht
  have h2 : Real.log 2 * (1 - Real.log 2 / 2)⁻¹ ≤ 1.07 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  unfold LL
  linarith

lemma li_eq (x : ℝ) : li x = LL + ∫ t in (2:ℝ)..x, (Real.log t)⁻¹ := rfl

lemma invlog_ii {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t => (Real.log t)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.inv₀
  · exact Real.continuousOn_log.mono (fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have := ht.1; rw [min_le_iff] at this
      rcases this with h | h <;> intro h0 <;> linarith)
  · intro t ht
    have := ht.1; rw [min_le_iff] at this
    apply ne_of_gt; apply Real.log_pos
    rcases this with h | h <;> linarith

lemma li_lower {t : ℝ} (ht : 2 ≤ t) : LL + (t - 2) / Real.log t ≤ li t := by
  rw [li_eq]
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have : ∫ s in (2:ℝ)..t, (Real.log t)⁻¹ ≤ ∫ s in (2:ℝ)..t, (Real.log s)⁻¹ := by
    apply intervalIntegral.integral_mono_on ht intervalIntegrable_const (invlog_ii le_rfl ht)
    intro s hs
    have hs0 : 0 < Real.log s := Real.log_pos (by linarith [hs.1])
    exact inv_anti₀ hs0 (Real.log_le_log (by linarith [hs.1]) hs.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  rw [div_eq_mul_inv]
  linarith

lemma li_upper {t : ℝ} (ht : 2 ≤ t) : li t ≤ LL + (t - 2) / Real.log 2 := by
  rw [li_eq]
  have : ∫ s in (2:ℝ)..t, (Real.log s)⁻¹ ≤ ∫ s in (2:ℝ)..t, (Real.log 2)⁻¹ := by
    apply intervalIntegral.integral_mono_on ht (invlog_ii le_rfl ht) intervalIntegrable_const
    intro s hs
    have h20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact inv_anti₀ h20 (Real.log_le_log (by norm_num) hs.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  rw [div_eq_mul_inv]
  linarith

lemma li_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : li a ≤ li b := by
  rw [li_eq, li_eq]
  have h := intervalIntegral.integral_interval_sub_left (invlog_ii le_rfl (ha.trans hab))
    (invlog_ii le_rfl ha)
  have : 0 ≤ ∫ s in a..b, (Real.log s)⁻¹ := by
    apply intervalIntegral.integral_nonneg hab
    intro s hs
    exact inv_nonneg.mpr (Real.log_nonneg (by linarith [hs.1]))
  linarith

lemma li_ge {t : ℝ} (ht : 2 ≤ t) : (3:ℝ) / 4 ≤ li t := by
  have h := li_lower ht
  have : 0 ≤ (t - 2) / Real.log t :=
    div_nonneg (by linarith) (Real.log_nonneg (by linarith))
  linarith [LL_lower]

lemma tail_le {s : ℝ} (hs : 2 ≤ s) :
    tail s ≤ 4 / (3 * Real.log 2) * s ^ (-3 : ℝ) := by
  unfold tail
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hls : Real.log 2 ≤ Real.log s := Real.log_le_log (by norm_num) hs
  rw [Real.rpow_neg (by linarith), show ((3:ℝ)) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [← div_eq_mul_inv, div_div, ← one_div]
  push_cast
  have h1 : 3 * s ^ 2 / 4 ≤ s ^ 2 - 1 := by nlinarith
  have h2 : 0 < s ^ 2 - 1 := by nlinarith
  have h3 : 3 * Real.log 2 * s ^ 3 / 4 ≤ s * (s ^ 2 - 1) * Real.log s := by
    calc 3 * Real.log 2 * s ^ 3 / 4 = s * (3 * s ^ 2 / 4) * Real.log 2 := by ring
      _ ≤ s * (s ^ 2 - 1) * Real.log s := by
        apply mul_le_mul _ hls hl.le (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have hD : 0 < s * (s ^ 2 - 1) * Real.log s :=
    mul_pos (mul_pos (by linarith) h2) (Real.log_pos (by linarith))
  rw [div_le_div_iff₀ hD (by positivity)]
  linarith

lemma tail_nonneg {s : ℝ} (hs : 2 ≤ s) : 0 ≤ tail s := by
  unfold tail
  have : 0 < Real.log s := Real.log_pos (by linarith)
  have h2 : 0 < s ^ 2 - 1 := by nlinarith
  have : 0 < s := by linarith
  positivity

lemma triv_bounds {t : ℝ} (ht : 2 ≤ t) :
    -Real.log 2 ≤ trivialTerm t ∧ trivialTerm t ≤ -Real.log 2 + 1 / (6 * Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold trivialTerm
  constructor
  · have : 0 ≤ ∫ s in Ioi t, tail s :=
      setIntegral_nonneg measurableSet_Ioi (fun s hs => tail_nonneg (by linarith [mem_Ioi.mp hs]))
    linarith
  · have hle : ∫ s in Ioi t, tail s ≤ ∫ s in Ioi t, 4 / (3 * Real.log 2) * s ^ (-3 : ℝ) := by
      apply integral_mono_of_nonneg
      · exact (ae_restrict_iff' measurableSet_Ioi).mpr
          (Filter.Eventually.of_forall fun s hs => tail_nonneg (by linarith [mem_Ioi.mp hs]))
      · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul _
      · exact (ae_restrict_iff' measurableSet_Ioi).mpr
          (Filter.Eventually.of_forall fun s hs => tail_le (by linarith [mem_Ioi.mp hs]))
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (by linarith)] at hle
    have h2 : t ^ ((-3:ℝ) + 1) ≤ 1 / 4 := by
      rw [show (-3:ℝ) + 1 = -2 by norm_num, Real.rpow_neg (by linarith),
        show ((2:ℝ)) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      rw [← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith
    have h3 : 0 ≤ t ^ ((-3:ℝ) + 1) := by positivity
    have h4 : 4 / (3 * Real.log 2) * (-t ^ ((-3:ℝ) + 1) / ((-3:ℝ) + 1))
        ≤ 1 / (6 * Real.log 2) := by
      rw [show ((-3:ℝ) + 1) = -2 by norm_num] at *
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith


lemma keyK {m : ℝ} (hm : Real.log 2 ≤ m) :
    (6 * (m / Real.log 2) ^ 2 - 5 * (m / Real.log 2)) * Real.exp m ≤ Real.exp m ^ 3 - 2 := by
  have hl := l2_bounds
  have hl0 : 0 < Real.log 2 := by linarith
  set t := m - Real.log 2 with ht_def
  have ht : 0 ≤ t := by linarith
  have hy : Real.exp m = 2 * Real.exp t := by
    rw [show m = Real.log 2 + t by ring, Real.exp_add, Real.exp_log (by norm_num)]
  have he : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
    have := Real.sum_le_exp_of_nonneg ht 4
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  set p := 2 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6) with hp
  set y := Real.exp m with hy_def
  have hyp : p ≤ y := by rw [hy]; linarith
  have hp2 : 2 ≤ p := by
    have : 0 ≤ t ^ 2 / 2 + t ^ 3 / 6 := by positivity
    linarith
  have hinv : 1 / Real.log 2 ≤ 1.4427 := by
    rw [div_le_iff₀ hl0]; linarith
  set h := m / Real.log 2 with hh
  have hh1 : h = 1 + t * (1 / Real.log 2) := by
    rw [hh, ht_def]; field_simp; ring
  have hh0 : 0 ≤ t * (1 / Real.log 2) := by positivity
  have hhH : h ≤ 1 + 1.4427 * t := by
    rw [hh1]; nlinarith
  set H := 1 + 1.4427 * t with hH
  have hA : 6 * h ^ 2 - 5 * h ≤ 6 * H ^ 2 - 5 * H := by nlinarith
  have poly1 : 0 ≤ p ^ 3 - (6 * H ^ 2 - 5 * H) * p - 2 := by
    have hexp : p ^ 3 - (6 * H ^ 2 - 5 * H) * p - 2 =
        507270013 / 50000000 * (t ^ 2 - 11 / 20) ^ 2 + (t ^ 9 / 27 + t ^ 8 / 3 + 5 * t ^ 7 / 3
          + 17 * t ^ 6 / 3 + 491861671 * t ^ 5 / 50000000 + 44337539 * t ^ 3 / 75000000
          + 492770403 * t ^ 2 / 500000000 + 9011 * t / 5000 + 18620328427 / 20000000000) := by
      rw [hp, hH]; ring
    rw [hexp]
    positivity
  have poly2 : 6 * H ^ 2 - 5 * H ≤ 3 * p ^ 2 := by
    rw [hp, hH]
    nlinarith [pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6]
  have hy0 : 0 < y := Real.exp_pos m
  have key : 0 ≤ (y - p) * (y ^ 2 + y * p + p ^ 2 - (6 * H ^ 2 - 5 * H)) := by
    apply mul_nonneg (by linarith)
    nlinarith
  have h3 : (6 * h ^ 2 - 5 * h) * y ≤ (6 * H ^ 2 - 5 * H) * y :=
    mul_le_mul_of_nonneg_right hA hy0.le
  have hid : y ^ 3 - (6 * H ^ 2 - 5 * H) * y - 2 = (y - p) * (y ^ 2 + y * p + p ^ 2 - (6 * H ^ 2 - 5 * H))
      + (p ^ 3 - (6 * H ^ 2 - 5 * H) * p - 2) := by ring
  linarith

lemma root_ge_two {x : ℝ} {n : ℕ} (hn : n ≠ 0) (h : (2:ℝ) ^ n ≤ x) : 2 ≤ root x n := by
  unfold root
  calc (2:ℝ) = ((2:ℝ) ^ n) ^ ((n:ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by norm_num) hn).symm
    _ ≤ x ^ ((n:ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)

lemma root_le_six {x : ℝ} {n : ℕ} (hx : 1 ≤ x) (hn : 6 ≤ n) : root x n ≤ root x 6 := by
  unfold root
  apply Real.rpow_le_rpow_of_exponent_le hx
  apply inv_anti₀ (by norm_num)
  exact_mod_cast hn

lemma root_one (x : ℝ) : root x 1 = x := by simp [root]

lemma root_two {x : ℝ} : root x 2 = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]; unfold root; norm_num

lemma root6_cube {x : ℝ} (hx : 0 ≤ x) : root x 6 ^ 3 = Real.sqrt x := by
  unfold root
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]
  norm_num

lemma log_root6 {x : ℝ} (hx : 0 < x) : Real.log (root x 6) = Real.log x / 6 := by
  unfold root
  rw [Real.log_rpow hx]; push_cast; ring

lemma cut_le {x : ℝ} (hx : 1 ≤ x) : (cutoff x : ℝ) ≤ Real.log x / Real.log 2 :=
  Nat.floor_le (div_nonneg (Real.log_nonneg hx) (Real.log_pos (by norm_num)).le)

lemma cut_pow {x : ℝ} (hx : 1 ≤ x) : (2:ℝ) ^ (cutoff x) ≤ x := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := cut_le hx
  rw [le_div_iff₀ hl] at hc
  rw [← Real.log_le_log_iff (by positivity) (by linarith), Real.log_pow]
  linarith

lemma log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

lemma cut_small {x : ℝ} (hx1 : 1 < x) (hx4 : x < 4) : cutoff x ≤ 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : cutoff x < 2 := by
    unfold cutoff
    rw [Nat.floor_lt (div_nonneg (Real.log_nonneg hx1.le) hl.le), div_lt_iff₀ hl]
    have := Real.log_lt_log (by linarith) hx4
    rw [log_four] at this
    push_cast; linarith
  omega

lemma cut_big {x : ℝ} (hx : 4 ≤ x) : 2 ≤ cutoff x := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold cutoff
  apply Nat.le_floor
  rw [le_div_iff₀ hl]
  have := Real.log_le_log (by norm_num) hx
  rw [log_four] at this
  push_cast; linarith

noncomputable def SS (x : ℝ) : ℝ := ∑ n ∈ Finset.Ico 6 (cutoff x + 1), (1:ℝ) / n

lemma SS_nonneg (x : ℝ) : 0 ≤ SS x := Finset.sum_nonneg (fun n _ => by positivity)

lemma SS_le (x : ℝ) : SS x ≤ ((cutoff x + 1 - 6 : ℕ) : ℝ) / 6 := by
  unfold SS
  have := Finset.sum_le_card_nsmul (Finset.Ico 6 (cutoff x + 1)) (fun n => (1:ℝ) / n) (1 / 6)
    (by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hn.1)
  rw [Nat.card_Ico, nsmul_eq_mul] at this
  linarith

lemma root_ge_two' {x : ℝ} (hx : 4 ≤ x) {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ cutoff x) :
    2 ≤ root x n := by
  apply root_ge_two (by omega)
  calc (2:ℝ) ^ n ≤ 2 ^ (cutoff x) := pow_le_pow_right₀ (by norm_num) hn
    _ ≤ x := cut_pow (by linarith)

lemma mu_le (n : ℕ) : (ArithmeticFunction.moebius n : ℝ) ≤ 1 ∧ -1 ≤ (ArithmeticFunction.moebius n : ℝ) := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := n)
  rw [abs_le] at h
  constructor
  · exact_mod_cast h.2
  · exact_mod_cast h.1

lemma ppt_lower {x : ℝ} (hx : 4 ≤ x) :
    li (Real.sqrt x) / 2 - SS x * li (root x 6) ≤ primePowerTerm x := by
  have hc2 := cut_big hx
  set c := cutoff x with hc
  let g : ℕ → ℝ := fun n =>
    if n = 2 then li (Real.sqrt x) / 2 else if n < 6 then 0 else -(li (root x 6)) * (1 / n)
  have step1 : ∑ n ∈ Finset.Ico 2 (c + 1), g n ≤ primePowerTerm x := by
    unfold primePowerTerm
    apply Finset.sum_le_sum
    intro n hn
    simp only [Finset.mem_Ico] at hn
    have hr := root_ge_two' hx (n := n) (by omega) (by omega)
    have hli := li_ge hr
    unfold muWeight
    simp only [g]
    by_cases h2 : n = 2
    · subst h2
      rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two, root_two]
      simp
      linarith
    rw [if_neg h2]
    by_cases h6 : n < 6
    · rw [if_pos h6]
      by_cases h4 : n = 4
      · subst h4
        have : ArithmeticFunction.moebius 4 = 0 := by decide
        rw [this]; simp
      · have hp : n.Prime := by
          interval_cases n <;> first | omega | norm_num
        rw [ArithmeticFunction.moebius_apply_prime hp]
        have : (0:ℝ) < n := by exact_mod_cast hp.pos
        rw [show -((((-1:ℤ)):ℝ) / n) = 1 / n by push_cast; ring]
        exact mul_nonneg (by positivity) (by linarith)
    · rw [if_neg h6]
      push Not at h6
      have hle := li_mono hr (root_le_six (by linarith) h6)
      obtain ⟨hm1, hm2⟩ := mu_le n
      have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hk : (ArithmeticFunction.moebius n : ℝ) * li (root x n) ≤ li (root x 6) := by nlinarith
      rw [show -li (root x 6) * (1 / (n:ℝ)) = -(li (root x 6)) / n by ring,
        show -((ArithmeticFunction.moebius n : ℝ) / n) * li (root x n)
          = -((ArithmeticFunction.moebius n : ℝ) * li (root x n)) / n by ring,
        div_le_div_iff_of_pos_right hn0]
      linarith
  have step2 : ∑ n ∈ Finset.Ico 2 (c + 1), g n = li (Real.sqrt x) / 2 - SS x * li (root x 6) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun n => n < 6)]
    have e1 : ∑ n ∈ Finset.filter (fun n => n < 6) (Finset.Ico 2 (c + 1)), g n
        = li (Real.sqrt x) / 2 := by
      rw [Finset.sum_eq_single_of_mem 2 (by simp; omega)]
      · simp [g]
      · intro b hb hne
        simp only [Finset.mem_filter, Finset.mem_Ico] at hb
        simp [g, hne, hb.2]
    have e2 : Finset.filter (fun n => ¬ n < 6) (Finset.Ico 2 (c + 1)) = Finset.Ico 6 (c + 1) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [e1, e2]
    unfold SS
    rw [← hc, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Ico] at hn
    simp only [g, if_neg (show n ≠ 2 by omega), if_neg (show ¬ n < 6 by omega)]
    ring
  linarith

noncomputable def Cc : ℝ := Real.log 2 / 30 + 1 / (6 * Real.log 2)

lemma corr_upper {x : ℝ} (hx : 4 ≤ x) : correction x ≤ Cc + Real.log 2 * SS x := by
  have hc2 := cut_big hx
  have hl := l2_bounds
  have hl0 : 0 < Real.log 2 := by linarith
  have hsmall : 1 / (6 * Real.log 2) ≤ Real.log 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  set c := cutoff x with hc
  let b : ℕ → ℝ := fun n =>
    if n = 1 then -Real.log 2 + 1 / (6 * Real.log 2) else if n = 4 then 0 else Real.log 2 * (1 / n)
  have step1 : correction x ≤ ∑ n ∈ Finset.Ico 1 (c + 1), b n := by
    unfold correction
    apply Finset.sum_le_sum
    intro n hn
    simp only [Finset.mem_Ico] at hn
    have hr := root_ge_two' hx (n := n) (by omega) (by omega)
    obtain ⟨hT1, hT2⟩ := triv_bounds hr
    unfold muWeight
    simp only [b]
    by_cases h1 : n = 1
    · subst h1
      rw [if_pos rfl]
      simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, div_one,
        one_mul]
      exact hT2
    rw [if_neg h1]
    by_cases h4 : n = 4
    · subst h4
      have : ArithmeticFunction.moebius 4 = 0 := by decide
      rw [this]; simp
    rw [if_neg h4]
    obtain ⟨hm1, hm2⟩ := mu_le n
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_mul_eq_mul_div, mul_one_div, div_le_div_iff_of_pos_right hn0]
    nlinarith
  have step2 : ∑ n ∈ Finset.Ico 1 (c + 1), b n ≤ Cc + Real.log 2 * SS x := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun n => n < 6)]
    have e1 : ∑ n ∈ Finset.filter (fun n => n < 6) (Finset.Ico 1 (c + 1)), b n ≤ Cc := by
      have hsub : Finset.filter (fun n => n < 6) (Finset.Ico 1 (c + 1)) ⊆ Finset.Ico 1 6 := by
        intro n; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := b) (by
        intro i hi hni
        simp only [Finset.mem_filter, Finset.mem_Ico, not_and, not_lt] at hni hi
        have hi1 : i ≠ 1 := by
          intro h; subst h; have := hni (by omega); omega
        simp only [b, if_neg hi1]
        split_ifs
        · exact le_rfl
        · positivity)
      have hval : ∑ n ∈ Finset.Ico 1 6, b n = Cc := by
        simp [Finset.sum_Ico_succ_top, b, Cc]
        ring
      linarith
    have e2 : Finset.filter (fun n => ¬ n < 6) (Finset.Ico 1 (c + 1)) = Finset.Ico 6 (c + 1) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [e2]
    have e3 : ∑ n ∈ Finset.Ico 6 (c + 1), b n = Real.log 2 * SS x := by
      unfold SS
      rw [← hc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Finset.mem_Ico] at hn
      simp only [b, if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 4 by omega)]
    linarith
  linarith


lemma two_le_sqrt {x : ℝ} (hx : 4 ≤ x) : 2 ≤ Real.sqrt x := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.sqrt_le_sqrt hx

lemma ineq_all {x : ℝ} (hx : 4 ≤ x) :
    0 < Cc + Real.log 2 * SS x ∧
      Cc + Real.log 2 * SS x ≤ li (Real.sqrt x) / 2 - SS x * li (root x 6) := by
  have hl := l2_bounds
  have hl0 : 0 < Real.log 2 := by linarith
  have hinv : (Real.log 2)⁻¹ < 1.4427 := by
    rw [inv_lt_comm₀ hl0 (by norm_num)]
    norm_num
    linarith
  have hinv2 : (1.4426 : ℝ) < (Real.log 2)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hl0]
    norm_num
    linarith
  have hCc0 : 0 < Cc := by unfold Cc; positivity
  have hCc1 : Cc ≤ 0.27 := by
    unfold Cc
    rw [show 1 / (6 * Real.log 2) = (Real.log 2)⁻¹ / 6 by field_simp]
    linarith
  have hS0 := SS_nonneg x
  have hsq := two_le_sqrt hx
  have hLL1 := LL_lower
  have hLL2 := LL_upper
  constructor
  · nlinarith
  by_cases hc : cutoff x ≤ 5
  · have hS : SS x = 0 := by
      unfold SS
      rw [Finset.Ico_eq_empty_of_le (by omega)]
      simp
    rw [hS]
    have := li_ge hsq
    linarith
  push Not at hc
  have hx0 : 0 < x := by linarith
  have hu2 : 2 ≤ root x 6 := root_ge_two' hx (by norm_num) hc
  set u := root x 6 with hu
  have hm : Real.log u = Real.log x / 6 := log_root6 hx0
  set m := Real.log u with hm_def
  have hmℓ : Real.log 2 ≤ m := Real.log_le_log (by norm_num) hu2
  have hm0 : 0 < m := by linarith
  set S := SS x with hS_def
  have hSle : S ≤ m / Real.log 2 - 5 / 6 := by
    have h1 := SS_le x
    have h2 := cut_le (x := x) (by linarith)
    rw [Nat.cast_sub (by omega)] at h1
    push_cast at h1
    have h3 : Real.log x / Real.log 2 = 6 * (m / Real.log 2) := by
      rw [hm]; field_simp
    rw [h3] at h2
    linarith
  have hcube : Real.sqrt x = u ^ 3 := (root6_cube hx0.le).symm
  have hu3 : 2 ≤ u ^ 3 := by nlinarith
  have hlow := li_lower hu3
  rw [Real.log_pow] at hlow
  push_cast at hlow
  have hup := li_upper hu2
  have hK := keyK hmℓ
  rw [hm_def, Real.exp_log (by linarith)] at hK
  rw [← hm_def] at hK
  set h := m / Real.log 2 with hh
  have hQ : (h - 5 / 6) * (u / Real.log 2) ≤ (u ^ 3 - 2) / (6 * m) := by
    have e : (h - 5 / 6) * (u / Real.log 2) = (6 * h ^ 2 - 5 * h) * u / (6 * m) := by
      rw [hh]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hK (by positivity)
  have hQ2 : S * (u / Real.log 2) ≤ (h - 5 / 6) * (u / Real.log 2) :=
    mul_le_mul_of_nonneg_right hSle (by positivity)
  have e1 : (u ^ 3 - 2) / (3 * m) = 2 * ((u ^ 3 - 2) / (6 * m)) := by
    field_simp; ring
  rw [e1] at hlow
  have hSu : S * li u ≤ S * (LL + (u - 2) / Real.log 2) := mul_le_mul_of_nonneg_left hup hS0
  have e2 : S * (LL + (u - 2) / Real.log 2)
      = S * LL + S * (u / Real.log 2) - 2 * (S * (Real.log 2)⁻¹) := by ring
  have hprod : 0 ≤ 2 * (S * (Real.log 2)⁻¹) - S * LL - Real.log 2 * S := by
    rw [show 2 * (S * (Real.log 2)⁻¹) - S * LL - Real.log 2 * S
      = S * (2 * (Real.log 2)⁻¹ - LL - Real.log 2) by ring]
    exact mul_nonneg hS0 (by linarith)
  rw [hcube]
  linarith

end OMA.X351w2

open OMA.X351w2 OMA.S_mo_291186 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291186.main) := by
  rintro ⟨x, hx1, hD, hP, hF, hV⟩
  by_cases hx4 : x < 4
  · apply hP
    unfold primePowerTerm
    rw [Finset.Ico_eq_empty_of_le (by have := cut_small hx1 hx4; omega)]
    simp
  push Not at hx4
  have hli := li_ge (two_le_sqrt hx4)
  have hDneg : li x - piCount x < 0 := by
    by_contra hc
    push Not at hc
    unfold F at hF
    have := div_nonneg (by linarith : (0:ℝ) ≤ li (Real.sqrt x)) hc
    linarith
  obtain ⟨h1, h2⟩ := ineq_all hx4
  have hpl := ppt_lower hx4
  have hcu := corr_upper hx4
  have hppos : 0 < primePowerTerm x := by linarith
  unfold V at hV
  have : (li x - piCount x + correction x) / primePowerTerm x < 1 := by
    rw [div_lt_one hppos]; linarith
  linarith

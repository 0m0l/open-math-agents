import OMAReductions.R_mo_107534_R2

-- Step mo-107534.R3.H1: hypothesis H1 of reduction mo-107534.R3
-- Credit: @yofabrick
-- Proof via second-order composite trapezoid bounds on [1/(n+1), 1] for
-- t^x, t^x*(-log t), and t^x*(log t)^2, reducing the curvature inequality
-- to explicit Bernstein-positive polynomial inequalities on s = x + 1 in [1, 2].

namespace MO107534H1

open Finset MeasureTheory Set

/-! ### Part 1: Second-order trapezoid error on a positive compact interval -/

private lemma trapezoid_local_error {a b : ℝ} (hab : a ≤ b)
    (f f' f'' : ℝ → ℝ)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hc'' : ContinuousOn f'' (Icc a b)) :
    (f a + f b) / 2 * (b - a) - ∫ t in a..b, f t =
      (1 / 2) * ∫ t in a..b, (t - a) * (b - t) * f'' t := by
  have hcf : ContinuousOn f (Icc a b) := fun t ht => (hf' t ht).continuousAt.continuousWithinAt
  have hint_f : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hcf.integrableOn_Icc
  have hc_ker : ContinuousOn (fun t => (1 / 2 : ℝ) * ((t - a) * (b - t) * f'' t)) (Icc a b) := by
    refine ContinuousOn.mul continuousOn_const ?_
    exact ((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.sub continuousOn_id)).mul hc''
  have hint_ker : IntervalIntegrable (fun t => (1 / 2 : ℝ) * ((t - a) * (b - t) * f'' t))
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hc_ker.integrableOn_Icc
  let K : ℝ → ℝ := fun t => (t - (a + b) / 2) * f t + (1 / 2) * (t - a) * (b - t) * f' t
  have hK : ∀ t ∈ uIcc a b,
      HasDerivAt K (f t + (1 / 2) * ((t - a) * (b - t) * f'' t)) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have h1 : HasDerivAt (fun t => (t - (a + b) / 2) * f t)
        (1 * f t + (t - (a + b) / 2) * f' t) t :=
      ((hasDerivAt_id t).sub_const ((a + b) / 2)).mul (hf' t ht)
    have hq : HasDerivAt (fun t => (1 / 2 : ℝ) * (t - a) * (b - t))
        ((1 / 2 : ℝ) * 1 * (b - t) + (1 / 2 : ℝ) * (t - a) * (-1)) t := by
      have ha : HasDerivAt (fun t => (1 / 2 : ℝ) * (t - a)) ((1 / 2 : ℝ) * 1) t :=
        ((hasDerivAt_id t).sub_const a).const_mul (1 / 2)
      have hb : HasDerivAt (fun t => b - t) (-1) t :=
        (hasDerivAt_id t).const_sub b
      exact ha.mul hb
    have h2 : HasDerivAt (fun t => (1 / 2 : ℝ) * (t - a) * (b - t) * f' t)
        (((1 / 2 : ℝ) * 1 * (b - t) + (1 / 2 : ℝ) * (t - a) * (-1)) * f' t +
          (1 / 2 : ℝ) * (t - a) * (b - t) * f'' t) t :=
      hq.mul (hf'' t ht)
    exact (h1.add h2).congr_deriv (by ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hK (hint_f.add hint_ker)
  rw [intervalIntegral.integral_add hint_f hint_ker,
    intervalIntegral.integral_const_mul] at hFTC
  have hKb : K b - K a = (f a + f b) / 2 * (b - a) := by
    dsimp only [K]
    ring
  linarith

private lemma trapezoid_local_le {a b : ℝ} (hab : a ≤ b)
    (f f' f'' U : ℝ → ℝ)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hc'' : ContinuousOn f'' (Icc a b))
    (hcU : ContinuousOn U (Icc a b))
    (hU0 : ∀ t ∈ Icc a b, 0 ≤ U t)
    (hUb : ∀ t ∈ Icc a b, f'' t ≤ U t) :
    (f a + f b) / 2 * (b - a) - ∫ t in a..b, f t ≤
      (b - a) ^ 2 / 8 * ∫ t in a..b, U t := by
  rw [trapezoid_local_error hab f f' f'' hf' hf'' hc'']
  have hc1 : ContinuousOn (fun t => (t - a) * (b - t) * f'' t) (Icc a b) :=
    ((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.sub continuousOn_id)).mul hc''
  have hi1 : IntervalIntegrable (fun t => (t - a) * (b - t) * f'' t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc1.integrableOn_Icc
  have hiU : IntervalIntegrable U volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hcU.integrableOn_Icc
  have hi2 : IntervalIntegrable (fun t => (b - a) ^ 2 / 4 * U t) volume a b :=
    hiU.const_mul _
  have hmono : ∫ t in a..b, (t - a) * (b - t) * f'' t ≤
      ∫ t in a..b, (b - a) ^ 2 / 4 * U t := by
    refine intervalIntegral.integral_mono_on hab hi1 hi2 (fun t ht => ?_)
    have hprod_nonneg : 0 ≤ (t - a) * (b - t) :=
      mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    have hprod_le : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by
      nlinarith [sq_nonneg (2 * t - a - b)]
    calc (t - a) * (b - t) * f'' t
        ≤ (t - a) * (b - t) * U t := mul_le_mul_of_nonneg_left (hUb t ht) hprod_nonneg
      _ ≤ (b - a) ^ 2 / 4 * U t := mul_le_mul_of_nonneg_right hprod_le (hU0 t ht)
  rw [intervalIntegral.integral_const_mul] at hmono
  linarith

private lemma trapezoid_local_ge {a b : ℝ} (hab : a ≤ b)
    (f f' f'' U : ℝ → ℝ)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hc'' : ContinuousOn f'' (Icc a b))
    (hcU : ContinuousOn U (Icc a b))
    (hU0 : ∀ t ∈ Icc a b, 0 ≤ U t)
    (hUb : ∀ t ∈ Icc a b, -U t ≤ f'' t) :
    (∫ t in a..b, f t) - (f a + f b) / 2 * (b - a) ≤
      (b - a) ^ 2 / 8 * ∫ t in a..b, U t := by
  have h := trapezoid_local_le hab (fun t => -f t) (fun t => -f' t) (fun t => -f'' t) U
    (fun t ht => (hf' t ht).neg) (fun t ht => (hf'' t ht).neg) hc''.neg hcU hU0
    (fun t ht => neg_le.mp (hUb t ht))
  rw [intervalIntegral.integral_neg] at h
  linarith

private lemma sum_interval_split (g : ℝ → ℝ) (N : ℝ) (hN : 0 < N)
    (m : ℕ) (hg : ContinuousOn g (Icc (1 / N) ((m + 1 : ℕ) / N))) :
    ∑ k ∈ Icc 1 m, ∫ t in (k : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, g t =
      ∫ t in (1 / N)..((m + 1 : ℕ) / N), g t := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hle_m : ((m + 1 : ℕ) : ℝ) / N ≤ ((m + 1 + 1 : ℕ) : ℝ) / N := by
      apply div_le_div_of_nonneg_right _ hN.le
      exact_mod_cast Nat.le_succ (m + 1)
    have hsub : Icc (1 / N) ((m + 1 : ℕ) / N) ⊆ Icc (1 / N) ((m + 1 + 1 : ℕ) / N) :=
      Set.Icc_subset_Icc_right hle_m
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih (hg.mono hsub)]
    have hi1 : IntervalIntegrable g volume (1 / N) (((m + 1 : ℕ) : ℝ) / N) := by
      have h1m : 1 / N ≤ ((m + 1 : ℕ) : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ hN.le
        exact_mod_cast Nat.succ_pos m
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le h1m]
      exact (hg.mono hsub).integrableOn_Icc
    have hi2 : IntervalIntegrable g volume (((m + 1 : ℕ) : ℝ) / N)
        (((m + 1 + 1 : ℕ) : ℝ) / N) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle_m]
      have hsub2 : Icc (((m + 1 : ℕ) : ℝ) / N) (((m + 1 + 1 : ℕ) : ℝ) / N) ⊆
          Icc (1 / N) (((m + 1 + 1 : ℕ) : ℝ) / N) := by
        apply Set.Icc_subset_Icc_left
        apply div_le_div_of_nonneg_right _ hN.le
        exact_mod_cast Nat.succ_pos m
      exact (hg.mono hsub2).integrableOn_Icc
    exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2

private lemma sum_trapezoid_telescope (f : ℝ → ℝ) (N : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (f ((k : ℝ) / N) + f (((k + 1 : ℕ) : ℝ) / N)) / 2 =
      (∑ k ∈ Icc 1 n, f ((k : ℝ) / N)) - f (1 / N) / 2 + f (((n + 1 : ℕ) : ℝ) / N) / 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
      ring
    | succ m =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), ih (by omega)]
      ring

private lemma trapezoid_composite_le (n : ℕ) (hn : 1 ≤ n)
    (f f' f'' U : ℝ → ℝ)
    (hf' : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, HasDerivAt f' (f'' t) t)
    (hc'' : ContinuousOn f'' (Icc (1 / ((n : ℝ) + 1)) 1))
    (hcU : ContinuousOn U (Icc (1 / ((n : ℝ) + 1)) 1))
    (hU0 : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, 0 ≤ U t)
    (hUb : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, f'' t ≤ U t) :
    (∑ k ∈ Icc 1 n, f ((k : ℝ) / ((n : ℝ) + 1))) - f (1 / ((n : ℝ) + 1)) / 2 + f 1 / 2 ≤
      ((n : ℝ) + 1) * (∫ t in (1 / ((n : ℝ) + 1))..1, f t) +
        (1 / (8 * ((n : ℝ) + 1))) * (∫ t in (1 / ((n : ℝ) + 1))..1, U t) := by
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have hN1 : ((n + 1 : ℕ) : ℝ) / N = 1 := by
    push_cast [N]
    exact div_self hN.ne'
  have hcf : ContinuousOn f (Icc (1 / N) 1) := fun t ht => (hf' t ht).continuousAt.continuousWithinAt
  have hsum :
      ∑ k ∈ Icc 1 n,
        ((f ((k : ℝ) / N) + f (((k + 1 : ℕ) : ℝ) / N)) / 2 * (1 / N) -
          ∫ t in (k : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, f t) ≤
      ∑ k ∈ Icc 1 n,
        ((1 / N) ^ 2 / 8 * ∫ t in (k : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, U t) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hab : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by
      apply div_le_div_of_nonneg_right _ hN.le
      exact_mod_cast Nat.le_succ k
    have hsub : Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) ⊆ Icc (1 / N) 1 := by
      intro t ht
      refine ⟨le_trans ?_ ht.1, le_trans ht.2 ?_⟩
      · apply div_le_div_of_nonneg_right _ hN.le
        exact_mod_cast hk1
      · rw [← hN1]
        apply div_le_div_of_nonneg_right _ hN.le
        exact_mod_cast Nat.succ_le_succ hkn
    have hwidth : (((k + 1 : ℕ) : ℝ) / N) - (k : ℝ) / N = 1 / N := by
      push_cast
      ring
    have hloc := trapezoid_local_le hab f f' f'' U
      (fun t ht => hf' t (hsub ht)) (fun t ht => hf'' t (hsub ht))
      (hc''.mono hsub) (hcU.mono hsub) (fun t ht => hU0 t (hsub ht)) (fun t ht => hUb t (hsub ht))
    rwa [hwidth] at hloc
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_trapezoid_telescope f N n hn,
    sum_interval_split f N hN n (by rwa [hN1]),
    sum_interval_split U N hN n (by rwa [hN1]), hN1] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hN.le
  have hNne : N ≠ 0 := hN.ne'
  have h1 : N * (((∑ k ∈ Icc 1 n, f ((k : ℝ) / N)) - f (1 / N) / 2 + f 1 / 2) * (1 / N) -
      ∫ t in (1 / N)..1, f t) =
      (∑ k ∈ Icc 1 n, f ((k : ℝ) / N)) - f (1 / N) / 2 + f 1 / 2 -
        N * ∫ t in (1 / N)..1, f t := by
    field_simp [hNne]
  have h2 : N * ((1 / N) ^ 2 / 8 * ∫ t in (1 / N)..1, U t) =
      1 / (8 * N) * ∫ t in (1 / N)..1, U t := by
    field_simp [hNne]
  linarith

private lemma trapezoid_composite_ge (n : ℕ) (hn : 1 ≤ n)
    (f f' f'' U : ℝ → ℝ)
    (hf' : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, HasDerivAt f' (f'' t) t)
    (hc'' : ContinuousOn f'' (Icc (1 / ((n : ℝ) + 1)) 1))
    (hcU : ContinuousOn U (Icc (1 / ((n : ℝ) + 1)) 1))
    (hU0 : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, 0 ≤ U t)
    (hUb : ∀ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, -U t ≤ f'' t) :
    ((n : ℝ) + 1) * (∫ t in (1 / ((n : ℝ) + 1))..1, f t) -
        (1 / (8 * ((n : ℝ) + 1))) * (∫ t in (1 / ((n : ℝ) + 1))..1, U t) ≤
      (∑ k ∈ Icc 1 n, f ((k : ℝ) / ((n : ℝ) + 1))) - f (1 / ((n : ℝ) + 1)) / 2 + f 1 / 2 := by
  have h := trapezoid_composite_le n hn (fun t => -f t) (fun t => -f' t) (fun t => -f'' t) U
    (fun t ht => (hf' t ht).neg) (fun t ht => (hf'' t ht).neg) hc''.neg hcU hU0
    (fun t ht => neg_le.mp (hUb t ht))
  rw [Finset.sum_neg_distrib, intervalIntegral.integral_neg] at h
  linarith

/-! ### Part 2: Derivatives, exact integrals, and moment bounds on [1/N, 1] -/

private lemma hasDerivAt_rpow_const_pos (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => u ^ r) (r * t ^ (r - 1)) t := by
  simpa using Real.hasDerivAt_rpow_const (Or.inl ht.ne')

private lemma continuousOn_rpow_pos (r : ℝ) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun t : ℝ => t ^ r) (Icc c 1) :=
  fun t ht => (Real.continuousAt_rpow_const t r (Or.inl (lt_of_lt_of_le hc ht.1).ne')).continuousWithinAt

private lemma continuousOn_log_pos {c : ℝ} (hc : 0 < c) :
    ContinuousOn Real.log (Icc c 1) :=
  fun t ht => (Real.continuousAt_log (lt_of_lt_of_le hc ht.1).ne').continuousWithinAt

private lemma rpow_inv_eq_exp_neg (N r : ℝ) (hN : 0 < N) :
    (1 / N) ^ r = Real.exp (-r * Real.log N) := by
  rw [Real.rpow_def_of_pos (by positivity : 0 < 1 / N), one_div, Real.log_inv]
  ring_nf

private lemma S_upper_bound (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))) + 1 / 2 ≤
      ((n : ℝ) + 1) / (x + 1) := by
  set N : ℝ := (n : ℝ) + 1
  set c : ℝ := 1 / N
  set s : ℝ := x + 1
  have hN : 0 < N := by positivity
  have hc : 0 < c := by positivity
  have hs : 0 < s := by linarith
  have hc1 : c ≤ 1 := by
    dsimp only [c]
    rw [div_le_one hN]
    linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hsum_eq :
      ∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log N)) =
        ∑ k ∈ Icc 1 n, ((k : ℝ) / N) ^ x := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [Real.rpow_def_of_pos (div_pos hk0 hN), Real.log_div hk0.ne' hN.ne']
    ring_nf
  rw [hsum_eq]
  have htrap := trapezoid_composite_le n hn
    (fun t => t ^ x)
    (fun t => x * t ^ (x - 1))
    (fun t => x * (x - 1) * t ^ (x - 2))
    (fun _ => 0)
    (fun t ht => hasDerivAt_rpow_const_pos x (lt_of_lt_of_le hc ht.1))
    (fun t ht => by
      have h1 := (hasDerivAt_rpow_const_pos (x - 1) (lt_of_lt_of_le hc ht.1)).const_mul x
      refine h1.congr_deriv ?_
      have he : x - 1 - 1 = x - 2 := by ring
      rw [he]
      ring)
    (ContinuousOn.mul continuousOn_const (continuousOn_rpow_pos (x - 2) hc))
    continuousOn_const
    (fun _ _ => le_rfl)
    (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
      have hrp : 0 ≤ t ^ (x - 2) := (Real.rpow_pos_of_pos ht0 _).le
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hx0 (show x - 1 ≤ 0 by linarith)])
  have hint : ∫ t in c..1, t ^ x = (1 - c ^ s) / s := by
    have hF : ∀ t ∈ uIcc c 1, HasDerivAt (fun u => u ^ s / s) (t ^ x) t := by
      intro t ht
      rw [uIcc_of_le hc1] at ht
      have h1 := (hasDerivAt_rpow_const_pos s (lt_of_lt_of_le hc ht.1)).div_const s
      refine h1.congr_deriv ?_
      have he : s - 1 = x := by dsimp only [s]; ring
      rw [he]
      field_simp [hs.ne']
    have hci : IntervalIntegrable (fun t => t ^ x) volume c 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
        (continuousOn_rpow_pos x hc).integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci, Real.one_rpow]
    ring
  rw [hint, intervalIntegral.integral_zero, mul_zero, add_zero, Real.one_rpow] at htrap
  have hcx : c ^ s = c * c ^ x := by
    have : s = 1 + x := by dsimp only [s]; ring
    rw [this, Real.rpow_add hc, Real.rpow_one]
  have hNcs : N * (c ^ s / s) = c ^ x / s := by
    rw [hcx]
    dsimp only [c]
    field_simp [hN.ne', hs.ne']
  have hcx_pos : 0 < c ^ x := Real.rpow_pos_of_pos hc x
  have hdiv_le : c ^ x / 2 ≤ c ^ x / s :=
    div_le_div_of_nonneg_left hcx_pos.le hs (by dsimp only [s]; linarith)
  have hre : N * ((1 - c ^ s) / s) = N / s - c ^ x / s := by
    have : N * ((1 - c ^ s) / s) = N / s - N * (c ^ s / s) := by ring
    rw [this, hNcs]
  rw [hre] at htrap
  linarith

private lemma M1_lower_bound (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let N : ℝ := (n : ℝ) + 1
    let L : ℝ := Real.log N
    let s : ℝ := x + 1
    let q : ℝ := Real.exp (-s * L)
    let P1 : ℝ := 1 + s * L - (5 - s) * s ^ 2 / 8 * L
    N / s ^ 2 * (1 - q * P1) ≤
      ∑ k ∈ Icc 1 n,
        Real.exp (x * (Real.log k - Real.log N)) * (Real.log N - Real.log k) := by
  intro N L s q P1
  set c : ℝ := 1 / N
  have hN : 0 < N := by positivity
  have hc : 0 < c := by positivity
  have hs : 0 < s := by dsimp only [s]; linarith
  have hc1 : c ≤ 1 := by
    dsimp only [c, N]
    rw [div_le_one hN]
    linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hsum_eq :
      ∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log N)) * (Real.log N - Real.log k) =
        ∑ k ∈ Icc 1 n, ((k : ℝ) / N) ^ x * (-Real.log ((k : ℝ) / N)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [Real.rpow_def_of_pos (div_pos hk0 hN), Real.log_div hk0.ne' hN.ne']
    ring_nf
  rw [hsum_eq]
  let f : ℝ → ℝ := fun t => t ^ x * (-Real.log t)
  let f' : ℝ → ℝ := fun t => t ^ (x - 1) * (-x * Real.log t - 1)
  let f'' : ℝ → ℝ := fun t => t ^ (x - 2) * (x * (1 - x) * Real.log t + (1 - 2 * x))
  let U : ℝ → ℝ := fun t => t ^ (x - 2) * (x * (1 - x) * (-Real.log t) + x)
  have hf' : ∀ t ∈ Icc c 1, HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
    have h1 := (hasDerivAt_rpow_const_pos x ht0).mul (Real.hasDerivAt_log ht0.ne').neg
    refine h1.congr_deriv ?_
    have hr : t ^ x = t * t ^ (x - 1) := by
      conv_lhs => rw [show x = 1 + (x - 1) by ring]
      rw [Real.rpow_add ht0, Real.rpow_one]
    dsimp only [f']
    rw [hr]
    simp only [Pi.neg_apply]
    field_simp [ht0.ne']
    ring
  have hf'' : ∀ t ∈ Icc c 1, HasDerivAt f' (f'' t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
    have h2 : HasDerivAt (fun u => -x * Real.log u - 1) (-x * t⁻¹) t :=
      ((Real.hasDerivAt_log ht0.ne').const_mul (-x)).sub_const 1
    have h1 := (hasDerivAt_rpow_const_pos (x - 1) ht0).mul h2
    refine h1.congr_deriv ?_
    have hr : t ^ (x - 1) = t * t ^ (x - 2) := by
      conv_lhs => rw [show x - 1 = 1 + (x - 2) by ring]
      rw [Real.rpow_add ht0, Real.rpow_one]
    have he : x - 1 - 1 = x - 2 := by ring
    dsimp only [f'']
    rw [he, hr]
    field_simp [ht0.ne']
    ring
  have hc'' : ContinuousOn f'' (Icc c 1) :=
    (continuousOn_rpow_pos (x - 2) hc).mul
      ((continuousOn_const.mul (continuousOn_log_pos hc)).add continuousOn_const)
  have hcU : ContinuousOn U (Icc c 1) :=
    (continuousOn_rpow_pos (x - 2) hc).mul
      ((continuousOn_const.mul (continuousOn_log_pos hc).neg).add continuousOn_const)
  have hU0 : ∀ t ∈ Icc c 1, 0 ≤ U t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
    have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
    have hrp : 0 ≤ t ^ (x - 2) := (Real.rpow_pos_of_pos ht0 _).le
    have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
    exact mul_nonneg hrp (add_nonneg (mul_nonneg hxx hlog) hx0)
  have hUb : ∀ t ∈ Icc c 1, -U t ≤ f'' t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
    have hrp : 0 ≤ t ^ (x - 2) := (Real.rpow_pos_of_pos ht0 _).le
    have hdiff : f'' t - (-U t) = t ^ (x - 2) * (1 - x) := by
      dsimp only [f'', U]
      ring
    linarith [mul_nonneg hrp (show 0 ≤ 1 - x by linarith)]
  have htrap := trapezoid_composite_ge n hn f f' f'' U hf' hf'' hc'' hcU hU0 hUb
  have hint_f : ∫ t in c..1, f t = (1 - q * (1 + s * L)) / s ^ 2 := by
    let F : ℝ → ℝ := fun t => t ^ s * (1 / s ^ 2 - Real.log t / s)
    have hF : ∀ t ∈ uIcc c 1, HasDerivAt F (f t) t := by
      intro t ht
      rw [uIcc_of_le hc1] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
      have h2 : HasDerivAt (fun u => 1 / s ^ 2 - Real.log u / s) (-(t⁻¹ / s)) t :=
        ((Real.hasDerivAt_log ht0.ne').div_const s).const_sub (1 / s ^ 2)
      have h1 := (hasDerivAt_rpow_const_pos s ht0).mul h2
      refine h1.congr_deriv ?_
      have he : s - 1 = x := by dsimp only [s]; ring
      have hr : t ^ s = t * t ^ x := by
        conv_lhs => rw [show s = 1 + x by dsimp only [s]; ring]
        rw [Real.rpow_add ht0, Real.rpow_one]
      dsimp only [f]
      rw [he, hr]
      field_simp [hs.ne', ht0.ne']
      ring
    have hci : IntervalIntegrable f volume c 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
        ((continuousOn_rpow_pos x hc).mul (continuousOn_log_pos hc).neg).integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
    dsimp only [F]
    have hcs : c ^ s = q := rpow_inv_eq_exp_neg N s hN
    have hlc : Real.log c = -L := by
      dsimp only [c, L]
      rw [one_div, Real.log_inv]
    rw [Real.one_rpow, Real.log_one, hcs, hlc]
    field_simp [hs.ne']
    ring
  have hint_U : ∫ t in c..1, U t = x * N ^ 2 * q * L := by
    let G : ℝ → ℝ := fun t => x * t ^ (x - 1) * Real.log t
    have hG : ∀ t ∈ uIcc c 1, HasDerivAt G (U t) t := by
      intro t ht
      rw [uIcc_of_le hc1] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
      have h1 := ((hasDerivAt_rpow_const_pos (x - 1) ht0).const_mul x).mul
        (Real.hasDerivAt_log ht0.ne')
      refine h1.congr_deriv ?_
      have he : x - 1 - 1 = x - 2 := by ring
      have hr : t ^ (x - 1) = t * t ^ (x - 2) := by
        conv_lhs => rw [show x - 1 = 1 + (x - 2) by ring]
        rw [Real.rpow_add ht0, Real.rpow_one]
      dsimp only [U]
      rw [he, hr]
      field_simp [ht0.ne']
      ring
    have hci : IntervalIntegrable U volume c 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr hcU.integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hci]
    dsimp only [G]
    have hlc : Real.log c = -L := by
      dsimp only [c, L]
      rw [one_div, Real.log_inv]
    have hcx1 : c ^ (x - 1) = N ^ 2 * q := by
      rw [rpow_inv_eq_exp_neg N (x - 1) hN]
      have hN2 : N ^ 2 = Real.exp (2 * L) := by
        rw [show (2 : ℝ) * L = L + L by ring, Real.exp_add, Real.exp_log hN]
        ring
      rw [hN2]
      dsimp only [q, s]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.log_one, mul_zero, zero_sub, hlc, hcx1]
    ring
  have hf1 : f 1 = 0 := by simp [f]
  have hfc : f c = N * q * L := by
    dsimp only [f]
    have hlc : Real.log c = -L := by
      dsimp only [c, L]
      rw [one_div, Real.log_inv]
    have hcx : c ^ x = N * q := by
      rw [rpow_inv_eq_exp_neg N x hN]
      have hN1 : N = Real.exp L := (Real.exp_log hN).symm
      conv_rhs => rw [hN1]
      dsimp only [q, s]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hlc, hcx]
    ring
  rw [hint_f, hint_U, hf1, hfc] at htrap
  have hid : N / s ^ 2 * (1 - q * P1) =
      N * ((1 - q * (1 + s * L)) / s ^ 2) - 1 / (8 * N) * (x * N ^ 2 * q * L) +
        N * q * L / 2 := by
    dsimp only [P1, s]
    have hsne : (x + 1 : ℝ) ≠ 0 := hs.ne'
    field_simp [hN.ne', hsne]
    ring
  linarith

private lemma M2_integral (c N s q L x : ℝ) (hN : 0 < N) (hc : c = 1 / N)
    (hc1 : c ≤ 1) (hs : s = x + 1) (hs0 : 0 < s) (hL : L = Real.log N)
    (hq : q = Real.exp (-s * L)) :
    ∫ t in c..1, t ^ x * (Real.log t) ^ 2 =
      (2 - q * (2 + 2 * s * L + s ^ 2 * L ^ 2)) / s ^ 3 := by
  have hc0 : 0 < c := by rw [hc]; positivity
  let F : ℝ → ℝ := fun t =>
    t ^ s * ((Real.log t) ^ 2 / s - 2 * Real.log t / s ^ 2 + 2 / s ^ 3)
  have hF : ∀ t ∈ uIcc c 1, HasDerivAt F (t ^ x * (Real.log t) ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hc1] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
    have hlog := Real.hasDerivAt_log ht0.ne'
    have hsq : HasDerivAt (fun u => (Real.log u) ^ 2) (2 * Real.log t * t⁻¹) t :=
      (HasDerivAt.fun_pow hlog 2).congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt
        (fun u => (Real.log u) ^ 2 / s - 2 * Real.log u / s ^ 2 + 2 / s ^ 3)
        (2 * Real.log t * t⁻¹ / s - 2 * t⁻¹ / s ^ 2) t := by
      simpa using ((hsq.div_const s).sub ((hlog.const_mul 2).div_const (s ^ 2))).add_const (2 / s ^ 3)
    have h1 := (hasDerivAt_rpow_const_pos s ht0).mul h2
    refine h1.congr_deriv ?_
    have he : s - 1 = x := by linarith
    have hr : t ^ s = t * t ^ x := by
      conv_lhs => rw [show s = 1 + x by linarith]
      rw [Real.rpow_add ht0, Real.rpow_one]
    rw [he, hr]
    field_simp [hs0.ne', ht0.ne']
    ring
  have hci : IntervalIntegrable (fun t => t ^ x * (Real.log t) ^ 2) volume c 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr
      ((continuousOn_rpow_pos x hc0).mul ((continuousOn_log_pos hc0).pow 2)).integrableOn_Icc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
  dsimp only [F]
  have hcs : c ^ s = q := by rw [hc, hq, hL]; exact rpow_inv_eq_exp_neg N s hN
  have hlc : Real.log c = -L := by rw [hc, hL, one_div, Real.log_inv]
  rw [Real.one_rpow, Real.log_one, hcs, hlc]
  field_simp [hs0.ne']
  ring

private lemma M2_derivs {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (∀ t ∈ Icc c 1,
      HasDerivAt (fun u => u ^ x * (Real.log u) ^ 2)
        (t ^ (x - 1) * (x * (Real.log t) ^ 2 + 2 * Real.log t)) t) ∧
    (∀ t ∈ Icc c 1,
      HasDerivAt (fun u => u ^ (x - 1) * (x * (Real.log u) ^ 2 + 2 * Real.log u))
        (t ^ (x - 2) * (x * (x - 1) * (Real.log t) ^ 2 + 2 * (2 * x - 1) * Real.log t + 2)) t) := by
  constructor
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
    have hlog := Real.hasDerivAt_log ht0.ne'
    have hsq : HasDerivAt (fun u => (Real.log u) ^ 2) (2 * Real.log t * t⁻¹) t :=
      (HasDerivAt.fun_pow hlog 2).congr_deriv (by push_cast; ring)
    have h1 := (hasDerivAt_rpow_const_pos x ht0).mul hsq
    refine h1.congr_deriv ?_
    have hr : t ^ x = t * t ^ (x - 1) := by
      conv_lhs => rw [show x = 1 + (x - 1) by ring]
      rw [Real.rpow_add ht0, Real.rpow_one]
    rw [hr]
    field_simp [ht0.ne']
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
    have hlog := Real.hasDerivAt_log ht0.ne'
    have hsq : HasDerivAt (fun u => (Real.log u) ^ 2) (2 * Real.log t * t⁻¹) t :=
      (HasDerivAt.fun_pow hlog 2).congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun u => x * (Real.log u) ^ 2 + 2 * Real.log u)
        (x * (2 * Real.log t * t⁻¹) + 2 * t⁻¹) t :=
      (hsq.const_mul x).add (hlog.const_mul 2)
    have h1 := (hasDerivAt_rpow_const_pos (x - 1) ht0).mul h2
    refine h1.congr_deriv ?_
    have he : x - 1 - 1 = x - 2 := by ring
    have hr : t ^ (x - 1) = t * t ^ (x - 2) := by
      conv_lhs => rw [show x - 1 = 1 + (x - 2) by ring]
      rw [Real.rpow_add ht0, Real.rpow_one]
    rw [he, hr]
    field_simp [ht0.ne']
    ring

private lemma M2_upper_bound_low (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let N : ℝ := (n : ℝ) + 1
    let L : ℝ := Real.log N
    let s : ℝ := x + 1
    let q : ℝ := Real.exp (-s * L)
    let P2a : ℝ := 1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 8 * L
    (∑ k ∈ Icc 1 n,
      Real.exp (x * (Real.log k - Real.log N)) * (Real.log N - Real.log k) ^ 2) ≤
      2 * N / s ^ 3 * (1 - q * P2a) := by
  intro N L s q P2a
  set c : ℝ := 1 / N
  have hN : 0 < N := by positivity
  have hc : 0 < c := by positivity
  have hs : 0 < s := by dsimp only [s]; linarith
  have hc1 : c ≤ 1 := by
    dsimp only [c, N]
    rw [div_le_one hN]
    linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hsum_eq :
      ∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log N)) * (Real.log N - Real.log k) ^ 2 =
        ∑ k ∈ Icc 1 n, ((k : ℝ) / N) ^ x * (Real.log ((k : ℝ) / N)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [Real.rpow_def_of_pos (div_pos hk0 hN), Real.log_div hk0.ne' hN.ne']
    ring_nf
  rw [hsum_eq]
  let f : ℝ → ℝ := fun t => t ^ x * (Real.log t) ^ 2
  let f' : ℝ → ℝ := fun t => t ^ (x - 1) * (x * (Real.log t) ^ 2 + 2 * Real.log t)
  let f'' : ℝ → ℝ := fun t =>
    t ^ (x - 2) * (x * (x - 1) * (Real.log t) ^ 2 + 2 * (2 * x - 1) * Real.log t + 2)
  let U : ℝ → ℝ := fun t => t ^ (x - 2) * (2 * (1 - x) * (-Real.log t) + 2)
  obtain ⟨hf', hf''⟩ := M2_derivs hc x
  have hc'' : ContinuousOn f'' (Icc c 1) :=
    (continuousOn_rpow_pos (x - 2) hc).mul
      (((continuousOn_const.mul ((continuousOn_log_pos hc).pow 2)).add
        (continuousOn_const.mul (continuousOn_log_pos hc))).add continuousOn_const)
  have hcU : ContinuousOn U (Icc c 1) :=
    (continuousOn_rpow_pos (x - 2) hc).mul
      ((continuousOn_const.mul (continuousOn_log_pos hc).neg).add continuousOn_const)
  have hU0 : ∀ t ∈ Icc c 1, 0 ≤ U t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
    have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
    have hrp : 0 ≤ t ^ (x - 2) := (Real.rpow_pos_of_pos ht0 _).le
    exact mul_nonneg hrp (by nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith) hlog])
  have hUb : ∀ t ∈ Icc c 1, f'' t ≤ U t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
    have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
    have hrp : 0 ≤ t ^ (x - 2) := (Real.rpow_pos_of_pos ht0 _).le
    have hdiff : U t - f'' t =
        t ^ (x - 2) * (x * (1 - x) * (Real.log t) ^ 2 + 2 * x * (-Real.log t)) := by
      dsimp only [U, f'']
      ring
    have hnn : 0 ≤ x * (1 - x) * (Real.log t) ^ 2 + 2 * x * (-Real.log t) :=
      add_nonneg (mul_nonneg (mul_nonneg hx0 (by linarith)) (sq_nonneg _))
        (mul_nonneg (by linarith) hlog)
    linarith [mul_nonneg hrp hnn]
  have htrap := trapezoid_composite_le n hn f f' f'' U hf' hf'' hc'' hcU hU0 hUb
  have hint_f : ∫ t in c..1, f t = (2 - q * (2 + 2 * s * L + s ^ 2 * L ^ 2)) / s ^ 3 :=
    M2_integral c N s q L x hN rfl hc1 rfl hs rfl rfl
  have hint_U : ∫ t in c..1, U t = 2 * N ^ 2 * q * L := by
    let G : ℝ → ℝ := fun t => 2 * t ^ (x - 1) * Real.log t
    have hG : ∀ t ∈ uIcc c 1, HasDerivAt G (U t) t := by
      intro t ht
      rw [uIcc_of_le hc1] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
      have h1 := ((hasDerivAt_rpow_const_pos (x - 1) ht0).const_mul 2).mul
        (Real.hasDerivAt_log ht0.ne')
      refine h1.congr_deriv ?_
      have he : x - 1 - 1 = x - 2 := by ring
      have hr : t ^ (x - 1) = t * t ^ (x - 2) := by
        conv_lhs => rw [show x - 1 = 1 + (x - 2) by ring]
        rw [Real.rpow_add ht0, Real.rpow_one]
      dsimp only [U]
      rw [he, hr]
      field_simp [ht0.ne']
      ring
    have hci : IntervalIntegrable U volume c 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr hcU.integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hci]
    dsimp only [G]
    have hlc : Real.log c = -L := by dsimp only [c, L]; rw [one_div, Real.log_inv]
    have hcx1 : c ^ (x - 1) = N ^ 2 * q := by
      rw [rpow_inv_eq_exp_neg N (x - 1) hN]
      have hN2 : N ^ 2 = Real.exp (2 * L) := by
        rw [show (2 : ℝ) * L = L + L by ring, Real.exp_add, Real.exp_log hN]
        ring
      rw [hN2]
      dsimp only [q, s]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.log_one, mul_zero, zero_sub, hlc, hcx1]
    ring
  have hf1 : f 1 = 0 := by simp [f]
  have hfc : f c = N * q * L ^ 2 := by
    dsimp only [f]
    have hlc : Real.log c = -L := by dsimp only [c, L]; rw [one_div, Real.log_inv]
    have hcx : c ^ x = N * q := by
      rw [rpow_inv_eq_exp_neg N x hN]
      have hN1 : N = Real.exp L := (Real.exp_log hN).symm
      conv_rhs => rw [hN1]
      dsimp only [q, s]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hlc, hcx]
    ring
  rw [hint_f, hint_U, hf1, hfc] at htrap
  have hid : 2 * N / s ^ 3 * (1 - q * P2a) =
      N * ((2 - q * (2 + 2 * s * L + s ^ 2 * L ^ 2)) / s ^ 3) +
        1 / (8 * N) * (2 * N ^ 2 * q * L) + N * q * L ^ 2 / 2 := by
    dsimp only [P2a, s]
    have hsne : (x + 1 : ℝ) ≠ 0 := hs.ne'
    field_simp [hN.ne', hsne]
    ring
  linarith

private lemma M2_upper_bound_high (n : ℕ) (hn : 1 ≤ n) (x : ℝ)
    (hx_lo : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    let N : ℝ := (n : ℝ) + 1
    let L : ℝ := Real.log N
    let s : ℝ := x + 1
    let q : ℝ := Real.exp (-s * L)
    let P2b : ℝ := 1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 4
    (∑ k ∈ Icc 1 n,
      Real.exp (x * (Real.log k - Real.log N)) * (Real.log N - Real.log k) ^ 2) ≤
      2 * N / s ^ 3 * (1 - q * P2b - s ^ 3 / (8 * N ^ 2)) := by
  intro N L s q P2b
  set c : ℝ := 1 / N
  have hN : 0 < N := by positivity
  have hc : 0 < c := by positivity
  have hx0 : 0 < x := by linarith
  have hs : 0 < s := by dsimp only [s]; linarith
  have hc1 : c ≤ 1 := by
    dsimp only [c, N]
    rw [div_le_one hN]
    linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hsum_eq :
      ∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log N)) * (Real.log N - Real.log k) ^ 2 =
        ∑ k ∈ Icc 1 n, ((k : ℝ) / N) ^ x * (Real.log ((k : ℝ) / N)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [Real.rpow_def_of_pos (div_pos hk0 hN), Real.log_div hk0.ne' hN.ne']
    ring_nf
  rw [hsum_eq]
  let f : ℝ → ℝ := fun t => t ^ x * (Real.log t) ^ 2
  let f' : ℝ → ℝ := fun t => t ^ (x - 1) * (x * (Real.log t) ^ 2 + 2 * Real.log t)
  let f'' : ℝ → ℝ := fun t =>
    t ^ (x - 2) * (x * (x - 1) * (Real.log t) ^ 2 + 2 * (2 * x - 1) * Real.log t + 2)
  let U : ℝ → ℝ := fun t => 2 * (2 * x - 1) * t ^ (x - 1) + 4 * (1 - x) * t ^ (x - 2)
  obtain ⟨hf', hf''⟩ := M2_derivs hc x
  have hc'' : ContinuousOn f'' (Icc c 1) :=
    (continuousOn_rpow_pos (x - 2) hc).mul
      (((continuousOn_const.mul ((continuousOn_log_pos hc).pow 2)).add
        (continuousOn_const.mul (continuousOn_log_pos hc))).add continuousOn_const)
  have hcU : ContinuousOn U (Icc c 1) :=
    (continuousOn_const.mul (continuousOn_rpow_pos (x - 1) hc)).add
      (continuousOn_const.mul (continuousOn_rpow_pos (x - 2) hc))
  have hU0 : ∀ t ∈ Icc c 1, 0 ≤ U t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
    exact add_nonneg
      (mul_nonneg (by linarith) (Real.rpow_pos_of_pos ht0 _).le)
      (mul_nonneg (by linarith) (Real.rpow_pos_of_pos ht0 _).le)
  have hUb : ∀ t ∈ Icc c 1, f'' t ≤ U t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
    have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
    have hrp : 0 ≤ t ^ (x - 2) := (Real.rpow_pos_of_pos ht0 _).le
    have hr : t ^ (x - 1) = t * t ^ (x - 2) := by
      conv_lhs => rw [show x - 1 = 1 + (x - 2) by ring]
      rw [Real.rpow_add ht0, Real.rpow_one]
    have hUeq : U t = t ^ (x - 2) * (2 * (2 * x - 1) * (t - 1) + 2) := by
      dsimp only [U]
      rw [hr]
      ring
    rw [hUeq]
    dsimp only [f'']
    apply mul_le_mul_of_nonneg_left _ hrp
    have hterm1 : x * (x - 1) * (Real.log t) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
    have hterm2 : 2 * (2 * x - 1) * Real.log t ≤ 2 * (2 * x - 1) * (t - 1) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    linarith
  have htrap := trapezoid_composite_le n hn f f' f'' U hf' hf'' hc'' hcU hU0 hUb
  have hint_f : ∫ t in c..1, f t = (2 - q * (2 + 2 * s * L + s ^ 2 * L ^ 2)) / s ^ 3 :=
    M2_integral c N s q L x hN rfl hc1 rfl hs rfl rfl
  have hint_U_le : ∫ t in c..1, U t ≤ 4 * N ^ 2 * q - 2 := by
    let G : ℝ → ℝ := fun t => 2 * (2 * x - 1) / x * t ^ x - 4 * t ^ (x - 1)
    have hG : ∀ t ∈ uIcc c 1, HasDerivAt G (U t) t := by
      intro t ht
      rw [uIcc_of_le hc1] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hc ht.1
      have h1 := ((hasDerivAt_rpow_const_pos x ht0).const_mul (2 * (2 * x - 1) / x)).sub
        ((hasDerivAt_rpow_const_pos (x - 1) ht0).const_mul 4)
      refine h1.congr_deriv ?_
      have he : x - 1 - 1 = x - 2 := by ring
      dsimp only [U]
      rw [he]
      field_simp [hx0.ne']
      ring
    have hci : IntervalIntegrable U volume c 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc1).mpr hcU.integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hci]
    dsimp only [G]
    rw [Real.one_rpow, Real.one_rpow]
    have hcx1 : c ^ (x - 1) = N ^ 2 * q := by
      rw [rpow_inv_eq_exp_neg N (x - 1) hN]
      have hN2 : N ^ 2 = Real.exp (2 * L) := by
        rw [show (2 : ℝ) * L = L + L by ring, Real.exp_add, Real.exp_log hN]
        ring
      rw [hN2]
      dsimp only [q, s]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hcx1]
    have hcx_pos : 0 < c ^ x := Real.rpow_pos_of_pos hc x
    have hcoeff : 2 * (2 * x - 1) / x ≤ 2 := by
      rw [div_le_iff₀ hx0]
      linarith
    have hcoeff0 : 0 ≤ 2 * (2 * x - 1) / x := by
      apply div_nonneg <;> linarith
    have hcx1_le : 0 ≤ 1 - c ^ x := by
      have : c ^ x ≤ 1 ^ x := Real.rpow_le_rpow hc.le hc1 hx0.le
      rw [Real.one_rpow] at this
      linarith
    have hterm : 2 * (2 * x - 1) / x * (1 - c ^ x) ≤ 2 := by
      calc 2 * (2 * x - 1) / x * (1 - c ^ x)
          ≤ 2 * (1 - c ^ x) := mul_le_mul_of_nonneg_right hcoeff hcx1_le
        _ ≤ 2 := by linarith
    linarith
  have hf1 : f 1 = 0 := by simp [f]
  have hfc : f c = N * q * L ^ 2 := by
    dsimp only [f]
    have hlc : Real.log c = -L := by dsimp only [c, L]; rw [one_div, Real.log_inv]
    have hcx : c ^ x = N * q := by
      rw [rpow_inv_eq_exp_neg N x hN]
      have hN1 : N = Real.exp L := (Real.exp_log hN).symm
      conv_rhs => rw [hN1]
      dsimp only [q, s]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hlc, hcx]
    ring
  rw [hint_f, hf1, hfc] at htrap
  have hstep : 1 / (8 * N) * ∫ t in c..1, U t ≤ 1 / (8 * N) * (4 * N ^ 2 * q - 2) :=
    mul_le_mul_of_nonneg_left hint_U_le (by positivity)
  have hid : 2 * N / s ^ 3 * (1 - q * P2b - s ^ 3 / (8 * N ^ 2)) =
      N * ((2 - q * (2 + 2 * s * L + s ^ 2 * L ^ 2)) / s ^ 3) +
        1 / (8 * N) * (4 * N ^ 2 * q - 2) + N * q * L ^ 2 / 2 := by
    dsimp only [P2b, s]
    have hsne : (x + 1 : ℝ) ≠ 0 := hs.ne'
    field_simp [hN.ne', hsne]
    ring
  linarith

/-! ### Part 3: Explicit log and power bounds -/

private lemma log_gt_of_exp_pow_lt {N : ℝ} (hN : 0 < N) {a b : ℕ} (hb : 0 < b)
    (h : Real.exp 1 ^ a < N ^ b) : (a : ℝ) / (b : ℝ) < Real.log N := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_lt_iff₀ hbR]
  have hexp : Real.exp (a : ℝ) < Real.exp (Real.log N * (b : ℝ)) := by
    rw [← Real.exp_nat_mul, mul_one] at h
    rw [Real.exp_mul, Real.exp_log hN]
    have hpow : N ^ (b : ℝ) = N ^ b := Real.rpow_natCast N b
    rw [hpow]
    exact h
  exact Real.exp_lt_exp.mp hexp

private lemma log_lt_of_pow_lt_exp {N : ℝ} (hN : 0 < N) {a b : ℕ} (hb : 0 < b)
    (h : N ^ b < Real.exp 1 ^ a) : Real.log N < (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [lt_div_iff₀ hbR]
  have hexp : Real.exp (Real.log N * (b : ℝ)) < Real.exp (a : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one] at h
    rw [Real.exp_mul, Real.exp_log hN]
    have hpow : N ^ (b : ℝ) = N ^ b := Real.rpow_natCast N b
    rw [hpow]
    exact h
  exact Real.exp_lt_exp.mp hexp

private lemma exp1_pow_lt {k : ℕ} {B : ℝ} (h : (27182818286 / 10000000000 : ℝ) ^ k < B) :
    Real.exp 1 ^ k < B := by
  have he : Real.exp 1 < 27182818286 / 10000000000 := by
    have := Real.exp_one_lt_d9
    linarith
  exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le he.le k) h

private lemma exp1_pow_gt {k : ℕ} {A : ℝ} (h : A < (27182818283 / 10000000000 : ℝ) ^ k) :
    A < Real.exp 1 ^ k := by
  have he : 27182818283 / 10000000000 < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  exact lt_of_lt_of_le h (pow_le_pow_left₀ (by norm_num) he.le k)

private lemma log_five_gt : (8 / 5 : ℝ) < Real.log 5 := by
  have h := log_gt_of_exp_pow_lt (N := 5) (by norm_num) (a := 8) (b := 5) (by norm_num)
    (exp1_pow_lt (by norm_num))
  simpa using h

private lemma log_five_lt : Real.log 5 < (13 / 8 : ℝ) := by
  have h := log_lt_of_pow_lt_exp (N := 5) (by norm_num) (a := 13) (b := 8) (by norm_num)
    (exp1_pow_gt (by norm_num))
  simpa using h

private lemma log_six_gt : (16 / 9 : ℝ) < Real.log 6 := by
  have h := log_gt_of_exp_pow_lt (N := 6) (by norm_num) (a := 16) (b := 9) (by norm_num)
    (exp1_pow_lt (by norm_num))
  simpa using h

private lemma log_six_lt : Real.log 6 < (9 / 5 : ℝ) := by
  have h := log_lt_of_pow_lt_exp (N := 6) (by norm_num) (a := 9) (b := 5) (by norm_num)
    (exp1_pow_gt (by norm_num))
  simpa using h

private lemma log_seven_gt : (19 / 10 : ℝ) < Real.log 7 := by
  have h := log_gt_of_exp_pow_lt (N := 7) (by norm_num) (a := 19) (b := 10) (by norm_num)
    (exp1_pow_lt (by norm_num))
  simpa using h

private lemma log_seven_lt : Real.log 7 < (2 : ℝ) := by
  have h := log_lt_of_pow_lt_exp (N := 7) (by norm_num) (a := 2) (b := 1) (by norm_num)
    (exp1_pow_gt (by norm_num))
  simpa using h

private lemma log_eight_gt : (2 : ℝ) < Real.log 8 := by
  have h := log_gt_of_exp_pow_lt (N := 8) (by norm_num) (a := 2) (b := 1) (by norm_num)
    (exp1_pow_lt (by norm_num))
  simpa using h

private lemma log_eight_lt : Real.log 8 < (21 / 10 : ℝ) := by
  have h := log_lt_of_pow_lt_exp (N := 8) (by norm_num) (a := 21) (b := 10) (by norm_num)
    (exp1_pow_gt (by norm_num))
  simpa using h

private lemma log_nine_gt : (15 / 7 : ℝ) < Real.log 9 := by
  have h := log_gt_of_exp_pow_lt (N := 9) (by norm_num) (a := 15) (b := 7) (by norm_num)
    (exp1_pow_lt (by norm_num))
  simpa using h

private lemma log_nine_lt : Real.log 9 < (11 / 5 : ℝ) := by
  have h := log_lt_of_pow_lt_exp (N := 9) (by norm_num) (a := 11) (b := 5) (by norm_num)
    (exp1_pow_gt (by norm_num))
  simpa using h

private lemma log_ten_gt : (23 / 10 : ℝ) < Real.log 10 := by
  have h := log_gt_of_exp_pow_lt (N := 10) (by norm_num) (a := 23) (b := 10) (by norm_num)
    (exp1_pow_lt (by norm_num))
  simpa using h

private lemma exp_neg_three_halves_ge {N c : ℝ} (hN : 0 < N) (_hc : 0 ≤ c)
    (h : c ^ 2 * N ^ 3 ≤ 1) : c ≤ Real.exp (-(3 / 2 : ℝ) * Real.log N) := by
  have hr : Real.exp (-(3 / 2 : ℝ) * Real.log N) ^ 2 = (N ^ 3)⁻¹ := by
    rw [← Real.exp_nat_mul]
    have he : (2 : ℕ) * (-(3 / 2 : ℝ) * Real.log N) = -(Real.log N * 3) := by push_cast; ring
    rw [he, Real.exp_neg, Real.exp_mul, Real.exp_log hN]
    have h3 : N ^ (3 : ℝ) = N ^ 3 := Real.rpow_natCast N 3
    rw [h3]
  have hsq : c ^ 2 ≤ Real.exp (-(3 / 2 : ℝ) * Real.log N) ^ 2 := by
    rw [hr, ← one_div]
    have hN3 : 0 < N ^ 3 := pow_pos hN 3
    exact (le_div_iff₀ hN3).mpr h
  nlinarith [Real.exp_pos (-(3 / 2 : ℝ) * Real.log N)]

private lemma exp_ge_taylor4 {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-! ### Part 4: Algebraic positivity lemmas (Bernstein certificates) -/

private lemma m1_nonneg {L s q : ℝ} (hL : 8 / 5 ≤ L) (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (hq : q = Real.exp (-s * L)) :
    0 ≤ 1 - q * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) := by
  have hP1 : 1 + s * L - (5 - s) * s ^ 2 / 8 * L ≤ 1 + 2 * L := by
    have h5s : 0 ≤ 5 - s := by linarith
    have hL0 : 0 ≤ L := by linarith
    have h1 : 0 ≤ (5 - s) * s ^ 2 / 8 * L := by positivity
    nlinarith
  have hq_le : q ≤ Real.exp (-L) := by
    rw [hq]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have heL : 1 + 2 * L ≤ Real.exp L := by
    have ht := exp_ge_taylor4 (show 0 ≤ L by linarith)
    nlinarith [sq_nonneg (L - 8 / 5)]
  have hqp : q * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) ≤ 1 := by
    calc q * (1 + s * L - (5 - s) * s ^ 2 / 8 * L)
        ≤ q * (1 + 2 * L) := mul_le_mul_of_nonneg_left hP1 (by rw [hq]; positivity)
      _ ≤ Real.exp (-L) * Real.exp L :=
          mul_le_mul hq_le heL (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

private lemma P1_lower {L s : ℝ} (hL : 0 ≤ L) (hs1 : 1 ≤ s) :
    1 + L / 2 ≤ 1 + s * L - (5 - s) * s ^ 2 / 8 * L := by
  have hpoly : 0 ≤ (s - 1) * (s - 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hid : (1 + s * L - (5 - s) * s ^ 2 / 8 * L) - (1 + L / 2) =
      (s - 1) * (s - 2) ^ 2 * L / 8 := by ring
  linarith [mul_nonneg hpoly hL]

private lemma m2_low_nonneg {L s q : ℝ} (hL : 8 / 5 ≤ L) (hs1 : 1 ≤ s) (hs32 : s ≤ 3 / 2)
    (hq : q = Real.exp (-s * L)) :
    0 ≤ 1 - q * (1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 8 * L) := by
  have hs2 : s ^ 2 * (2 - s) ≤ 32 / 27 := by
    have : 32 / 27 - s ^ 2 * (2 - s) = (s - 4 / 3) ^ 2 * (s + 2 / 3) := by ring
    nlinarith [sq_nonneg (s - 4 / 3)]
  have hP2 : 1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 8 * L ≤
      1 + 3 / 2 * L + 1 / 3 * L ^ 2 := by
    have h3 : 0 ≤ s ^ 3 / 8 * L := by positivity
    nlinarith [sq_nonneg L]
  have hq_le : q ≤ Real.exp (-L) := by
    rw [hq]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have heL : 1 + 3 / 2 * L + 1 / 3 * L ^ 2 ≤ Real.exp L := by
    have ht := exp_ge_taylor4 (show 0 ≤ L by linarith)
    nlinarith [sq_nonneg (L - 8 / 5), pow_nonneg (show 0 ≤ L by linarith) 4]
  have hqp : q * (1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 8 * L) ≤ 1 := by
    calc q * (1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 8 * L)
        ≤ q * (1 + 3 / 2 * L + 1 / 3 * L ^ 2) :=
          mul_le_mul_of_nonneg_left hP2 (by rw [hq]; positivity)
      _ ≤ Real.exp (-L) * Real.exp L :=
          mul_le_mul hq_le heL (by positivity) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

private lemma m2_high_ge_half {N L s q : ℝ} (hN : 0 < N) (hL : 8 / 5 ≤ L)
    (hLN : L = Real.log N) (hs32 : 3 / 2 ≤ s) (hs2 : s ≤ 2)
    (hq : q = Real.exp (-s * L)) :
    1 / 2 ≤ 1 - q * (1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 4) -
      s ^ 3 / (8 * N ^ 2) := by
  have hq_ge : 1 / N ^ 2 ≤ q := by
    rw [hq, hLN]
    have hN2 : 1 / N ^ 2 = Real.exp (-2 * Real.log N) := by
      rw [show (-2 : ℝ) * Real.log N = -(Real.log N * 2) by ring, Real.exp_neg,
        Real.exp_mul, Real.exp_log hN]
      have : N ^ (2 : ℝ) = N ^ 2 := Real.rpow_natCast N 2
      rw [this, one_div]
    rw [hN2]
    exact Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ Real.log N by linarith])
  have hcomb :
      q * (1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 4) + s ^ 3 / (8 * N ^ 2) ≤
        q * (1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 8) := by
    have hs3 : 0 ≤ s ^ 3 / 8 := by positivity
    have hmul : s ^ 3 / 8 * (1 / N ^ 2) ≤ s ^ 3 / 8 * q :=
      mul_le_mul_of_nonneg_left hq_ge hs3
    have heq : s ^ 3 / 8 * (1 / N ^ 2) = s ^ 3 / (8 * N ^ 2) := by ring
    linarith
  have hs3_lo : 27 / 64 ≤ s ^ 3 / 8 := by
    have : s ^ 3 / 8 - 27 / 64 = (s - 3 / 2) * (s ^ 2 + 3 / 2 * s + 9 / 4) / 8 := by ring
    nlinarith [mul_nonneg (show 0 ≤ s - 3 / 2 by linarith) (show 0 ≤ s ^ 2 + 3 / 2 * s + 9 / 4 by positivity)]
  have hquad : s ^ 2 * (2 - s) / 4 ≤ 9 / 32 := by
    have : 9 / 32 - s ^ 2 * (2 - s) / 4 = (s - 3 / 2) * (s ^ 2 - s / 2 - 3 / 4) / 4 := by ring
    have hpos : 0 ≤ s ^ 2 - s / 2 - 3 / 4 := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ s - 3 / 2 by linarith) hpos]
  have hP_le : 1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 8 ≤
      3 / 5 + 2 * L + 3 / 10 * L ^ 2 := by
    nlinarith [sq_nonneg L]
  have hq_le : q ≤ Real.exp (-(3 / 2 * L)) := by
    rw [hq]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have he : 2 * (3 / 5 + 2 * L + 3 / 10 * L ^ 2) ≤ Real.exp (3 / 2 * L) := by
    have ht := exp_ge_taylor4 (show 0 ≤ 3 / 2 * L by linarith)
    set t : ℝ := L - 8 / 5
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have hL_eq : L = t + 8 / 5 := by dsimp only [t]; ring
    rw [hL_eq] at ht ⊢
    have hpoly : 0 ≤ (1 + 3 / 2 * (t + 8 / 5) + (3 / 2 * (t + 8 / 5)) ^ 2 / 2 +
        (3 / 2 * (t + 8 / 5)) ^ 3 / 6 + (3 / 2 * (t + 8 / 5)) ^ 4 / 24) -
        2 * (3 / 5 + 2 * (t + 8 / 5) + 3 / 10 * (t + 8 / 5) ^ 2) := by
      have hid : (1 + 3 / 2 * (t + 8 / 5) + (3 / 2 * (t + 8 / 5)) ^ 2 / 2 +
          (3 / 2 * (t + 8 / 5)) ^ 3 / 6 + (3 / 2 * (t + 8 / 5)) ^ 4 / 24) -
          2 * (3 / 5 + 2 * (t + 8 / 5) + 3 / 10 * (t + 8 / 5) ^ 2) =
          519 / 625 + 1739 / 250 * t + 1293 / 200 * t ^ 2 +
            153 / 80 * t ^ 3 + 27 / 128 * t ^ 4 := by ring
      rw [hid]
      positivity
    linarith
  have hbound : q * (1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 8) ≤ 1 / 2 := by
    have hmul : q * (1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 8) ≤
        Real.exp (-(3 / 2 * L)) * (Real.exp (3 / 2 * L) / 2) := by
      calc q * (1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 8)
          ≤ q * (3 / 5 + 2 * L + 3 / 10 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hP_le (by rw [hq]; positivity)
        _ ≤ Real.exp (-(3 / 2 * L)) * (Real.exp (3 / 2 * L) / 2) :=
            mul_le_mul hq_le (by linarith) (by positivity) (Real.exp_pos _).le
    have hprod : Real.exp (-(3 / 2 * L)) * (Real.exp (3 / 2 * L) / 2) = 1 / 2 := by
      rw [mul_div_assoc', ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  linarith

private lemma case1_poly_mono {s L L0 : ℝ} (hs1 : 1 ≤ s) (hs32 : s ≤ 3 / 2)
    (hL0 : 8 / 5 ≤ L0) (hL : L0 ≤ L) :
    -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * L0 + s ^ 2 * (2 - s) / 4 * L0 ^ 2 ≤
      -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * L + s ^ 2 * (2 - s) / 4 * L ^ 2 := by
  have hc1 : -1 ≤ -3 * s ^ 3 + 10 * s ^ 2 - 8 * s := by
    have h1 : (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) + 1 =
        (s - 1) * (3 * (s - 1) * (3 / 2 - s) + 1 / 2 * (3 / 2 - s) + 11 / 4) := by ring
    have hpos : 0 ≤ 3 * (s - 1) * (3 / 2 - s) + 1 / 2 * (3 / 2 - s) + 11 / 4 := by
      nlinarith
    linarith [mul_nonneg (show 0 ≤ s - 1 by linarith) hpos]
  have hc2 : 1 ≤ s ^ 2 * (2 - s) := by
    have h1 : s ^ 2 * (2 - s) - 1 = (s - 1) * ((s - 1) * (3 / 2 - s) + 3 / 2 * (3 / 2 - s) + 1 / 4) := by
      ring
    have hpos : 0 ≤ (s - 1) * (3 / 2 - s) + 3 / 2 * (3 / 2 - s) + 1 / 4 := by nlinarith
    linarith [mul_nonneg (show 0 ≤ s - 1 by linarith) hpos]
  have hdiff : (-1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * L + s ^ 2 * (2 - s) / 4 * L ^ 2) -
      (-1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * L0 + s ^ 2 * (2 - s) / 4 * L0 ^ 2) =
      (L - L0) * ((-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 + s ^ 2 * (2 - s) / 4 * (L + L0)) := by
    ring
  have hbr : 0 ≤ (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 + s ^ 2 * (2 - s) / 4 * (L + L0) := by
    nlinarith
  linarith [mul_nonneg (show 0 ≤ L - L0 by linarith) hbr]

private lemma case1_large_L {s L : ℝ} (hs1 : 1 ≤ s) (hs32 : s ≤ 3 / 2) (hL : 23 / 10 ≤ L) :
    0 ≤ -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * L + s ^ 2 * (2 - s) / 4 * L ^ 2 := by
  have hc1 : -1 ≤ -3 * s ^ 3 + 10 * s ^ 2 - 8 * s := by
    have h1 : (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) + 1 =
        (s - 1) * (3 * (s - 1) * (3 / 2 - s) + 1 / 2 * (3 / 2 - s) + 11 / 4) := by ring
    have hpos : 0 ≤ 3 * (s - 1) * (3 / 2 - s) + 1 / 2 * (3 / 2 - s) + 11 / 4 := by
      nlinarith
    linarith [mul_nonneg (show 0 ≤ s - 1 by linarith) hpos]
  have hc2 : 1 ≤ s ^ 2 * (2 - s) := by
    have h1 : s ^ 2 * (2 - s) - 1 = (s - 1) * ((s - 1) * (3 / 2 - s) + 3 / 2 * (3 / 2 - s) + 1 / 4) := by
      ring
    have hpos : 0 ≤ (s - 1) * (3 / 2 - s) + 3 / 2 * (3 / 2 - s) + 1 / 4 := by nlinarith
    linarith [mul_nonneg (show 0 ≤ s - 1 by linarith) hpos]
  nlinarith

private lemma case1_small_core {N L L0 L1 q32 s q : ℝ}
    (hN : 0 < N) (hL0 : 8 / 5 ≤ L0) (hL_lo : L0 ≤ L) (hL_hi : L ≤ L1)
    (hLN : L = Real.log N) (hs1 : 1 ≤ s) (hs32 : s ≤ 3 / 2)
    (hq : q = Real.exp (-s * L))
    (hq32 : q32 ≤ Real.exp (-(3 / 2 : ℝ) * L))
    (hleft : ∀ s', 1 ≤ s' → s' ≤ 4 / 3 →
      0 ≤ -1 + (-3 * s' ^ 3 + 10 * s' ^ 2 - 8 * s') / 8 * L0 + s' ^ 2 * (2 - s') / 4 * L0 ^ 2 +
        (1 / N) * (1 - (s' - 1) * L1) * (1 + L0 / 2) ^ 2)
    (hright : ∀ s', 4 / 3 ≤ s' → s' ≤ 3 / 2 →
      0 ≤ -1 + (-3 * s' ^ 3 + 10 * s' ^ 2 - 8 * s') / 8 * L0 + s' ^ 2 * (2 - s') / 4 * L0 ^ 2 +
        q32 * (1 + L0 / 2) ^ 2) :
    0 ≤ (1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 8 * L) -
        2 * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) +
        q * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) ^ 2 := by
  have hP1 : 1 + L0 / 2 ≤ 1 + s * L - (5 - s) * s ^ 2 / 8 * L :=
    le_trans (by linarith) (P1_lower (by linarith) hs1)
  have hP1sq : (1 + L0 / 2) ^ 2 ≤ (1 + s * L - (5 - s) * s ^ 2 / 8 * L) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hP1 2
  have hmono := case1_poly_mono hs1 hs32 hL0 hL_lo
  have hsimp : (1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 8 * L) -
      2 * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) =
      -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * L + s ^ 2 * (2 - s) / 4 * L ^ 2 := by ring
  rw [hsimp]
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  by_cases hmid : s ≤ 4 / 3
  · have hq_lin : (1 / N) * (1 - (s - 1) * L1) ≤ q := by
      have h1 : 1 - (s - 1) * L1 ≤ 1 - (s - 1) * L := by nlinarith
      have h2 : 1 - (s - 1) * L ≤ Real.exp (-(s - 1) * L) := by
        linarith [Real.add_one_le_exp (-(s - 1) * L)]
      have h3 : (1 / N) * Real.exp (-(s - 1) * L) = q := by
        rw [hq, hLN]
        have hinv : 1 / N = Real.exp (-Real.log N) := by
          rw [Real.exp_neg, Real.exp_log hN, one_div]
        rw [hinv, ← Real.exp_add]
        congr 1
        ring
      calc (1 / N) * (1 - (s - 1) * L1)
          ≤ (1 / N) * Real.exp (-(s - 1) * L) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = q := h3
    have hmul : (1 / N) * (1 - (s - 1) * L1) * (1 + L0 / 2) ^ 2 ≤
        q * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) ^ 2 := by
      calc (1 / N) * (1 - (s - 1) * L1) * (1 + L0 / 2) ^ 2
          ≤ q * (1 + L0 / 2) ^ 2 := mul_le_mul_of_nonneg_right hq_lin (sq_nonneg _)
        _ ≤ q * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) ^ 2 := mul_le_mul_of_nonneg_left hP1sq hq0
    linarith [hleft s hs1 hmid]
  · have hq_lo : q32 ≤ q := by
      refine hq32.trans ?_
      rw [hq]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hmul : q32 * (1 + L0 / 2) ^ 2 ≤ q * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) ^ 2 := by
      calc q32 * (1 + L0 / 2) ^ 2
          ≤ q * (1 + L0 / 2) ^ 2 := mul_le_mul_of_nonneg_right hq_lo (sq_nonneg _)
        _ ≤ q * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) ^ 2 := mul_le_mul_of_nonneg_left hP1sq hq0
    linarith [hright s (by linarith) hs32]

private lemma case2_F_mono {s L L0 : ℝ} (hs32 : 3 / 2 ≤ s) (hs2 : s ≤ 2)
    (hL0 : 8 / 5 ≤ L0) (hL : L0 ≤ L) :
    (-1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * L0 + s ^ 2 * (2 - s) / 4 * L0 ^ 2 +
        (1 - (2 - s) * L0) * (s ^ 3 / 8 + s ^ 2 / 8)) ≤
      (-1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * L + s ^ 2 * (2 - s) / 4 * L ^ 2 +
        (1 - (2 - s) * L) * (s ^ 3 / 8 + s ^ 2 / 8)) := by
  have hdiff :
      (-1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * L + s ^ 2 * (2 - s) / 4 * L ^ 2 +
          (1 - (2 - s) * L) * (s ^ 3 / 8 + s ^ 2 / 8)) -
        (-1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * L0 + s ^ 2 * (2 - s) / 4 * L0 ^ 2 +
          (1 - (2 - s) * L0) * (s ^ 3 / 8 + s ^ 2 / 8)) =
      (L - L0) * (s * (s - 1) * (4 - s) / 4 +
        (2 - s) * s ^ 2 / 8 * (2 * (L + L0) - (s + 1))) := by ring
  have h1 : 0 ≤ s * (s - 1) * (4 - s) / 4 := by
    have : 0 ≤ s * (s - 1) := by nlinarith
    nlinarith
  have h2 : 0 ≤ (2 - s) * s ^ 2 / 8 * (2 * (L + L0) - (s + 1)) := by
    have ha : 0 ≤ (2 - s) * s ^ 2 / 8 := by nlinarith [sq_nonneg s]
    have hb : 0 ≤ 2 * (L + L0) - (s + 1) := by linarith
    exact mul_nonneg ha hb
  linarith [mul_nonneg (show 0 ≤ L - L0 by linarith) (add_nonneg h1 h2)]

private lemma case2_F_ge_19_10 {s : ℝ} (hs32 : 3 / 2 ≤ s) (hs2 : s ≤ 2) :
    0 ≤ -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * (19 / 10) +
      s ^ 2 * (2 - s) / 4 * (19 / 10) ^ 2 +
      (1 - (2 - s) * (19 / 10)) * (s ^ 3 / 8 + s ^ 2 / 8) := by
  set u : ℝ := 2 * (s - 3 / 2)
  set v : ℝ := 2 * (2 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * (19 / 10) +
      s ^ 2 * (2 - s) / 4 * (19 / 10) ^ 2 +
      (1 - (2 - s) * (19 / 10)) * (s ^ 3 / 8 + s ^ 2 / 8) =
      623 / 6400 * v ^ 4 + 4 * (183 / 800) * u * v ^ 3 +
      6 * (157 / 480) * u ^ 2 * v ^ 2 + 4 * (153 / 400) * u ^ 3 * v +
      2 / 5 * u ^ 4 := by
    dsimp only [u, v]
    ring
  rw [hid]
  positivity

private lemma case2_sub2b {s L : ℝ} (hs32 : 3 / 2 ≤ s) (hs2 : s ≤ 2)
    (hu : 1 ≤ (2 - s) * L) :
    0 ≤ -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * L + s ^ 2 * (2 - s) / 4 * L ^ 2 := by
  have hL0 : 0 < L := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 - s by linarith) h]
  have hL2 : 2 ≤ L := by nlinarith
  have h1 : s ^ 2 / 4 * L ≤ s ^ 2 * (2 - s) / 4 * L ^ 2 := by
    have : s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 2 / 4 * L =
        s ^ 2 / 4 * L * ((2 - s) * L - 1) := by ring
    nlinarith [mul_nonneg (show 0 ≤ s ^ 2 / 4 * L by positivity) (show 0 ≤ (2 - s) * L - 1 by linarith)]
  have hc : 0 ≤ s * (s - 1) * (4 - s) / 4 + s ^ 2 / 4 := by
    have : 0 ≤ s * (s - 1) := by nlinarith
    nlinarith [sq_nonneg s]
  have h2 : (s * (s - 1) * (4 - s) / 4 + s ^ 2 / 4) * 2 ≤
      (s * (s - 1) * (4 - s) / 4 + s ^ 2 / 4) * L :=
    mul_le_mul_of_nonneg_left hL2 hc
  set u : ℝ := 2 * (s - 3 / 2)
  set v : ℝ := 2 * (2 - s)
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have hbern : 0 ≤ -1 - s ^ 3 / 4 + (s * (s - 1) * (4 - s) / 4 + s ^ 2 / 4) * 2 := by
    have hid : -1 - s ^ 3 / 4 + (s * (s - 1) * (4 - s) / 4 + s ^ 2 / 4) * 2 =
        7 / 32 * v ^ 3 + 3 * (13 / 24) * u * v ^ 2 + 3 * (5 / 6) * u ^ 2 * v + u ^ 3 := by
      dsimp only [u, v]
      ring
    rw [hid]
    positivity
  linarith

private lemma case2_small_core {N L L0 L1 q32 s q : ℝ}
    (hN : 0 < N) (hL0 : 8 / 5 ≤ L0) (hL_lo : L0 ≤ L) (hL_hi : L ≤ L1) (hL1 : L1 ≤ 2)
    (hLN : L = Real.log N) (hs32 : 3 / 2 ≤ s) (hs2 : s ≤ 2)
    (hq : q = Real.exp (-s * L))
    (_hq32_0 : 0 ≤ q32) (hq32 : q32 ≤ Real.exp (-(3 / 2 : ℝ) * L))
    (hleft : ∀ s', 3 / 2 ≤ s' → s' ≤ 7 / 4 →
      0 ≤ -1 - s' ^ 3 / 4 + s' * (s' - 1) * (4 - s') / 4 * L0 + s' ^ 2 * (2 - s') / 4 * L0 ^ 2 +
        (1 - (2 - s') * L0) * (s' ^ 3 / 8 + s' ^ 2 / 8) +
        q32 * (1 - (s' - 3 / 2) * L1) * (1 + L0 / 2) ^ 2)
    (hright : ∀ s', 7 / 4 ≤ s' → s' ≤ 2 →
      0 ≤ -1 - s' ^ 3 / 4 + s' * (s' - 1) * (4 - s') / 4 * L0 + s' ^ 2 * (2 - s') / 4 * L0 ^ 2 +
        (1 - (2 - s') * L0) * (s' ^ 3 / 8 + s' ^ 2 / 8) +
        (1 / N ^ 2) * (1 + L0 / 2) ^ 2) :
    0 ≤ -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * L + s ^ 2 * (2 - s) / 4 * L ^ 2 +
      (1 - (2 - s) * L) * (s ^ 3 / 8 + s ^ 2 / 8) +
      q * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) ^ 2 := by
  have hP1 : 1 + L0 / 2 ≤ 1 + s * L - (5 - s) * s ^ 2 / 8 * L :=
    le_trans (by linarith) (P1_lower (by linarith) (by linarith))
  have hP1sq : (1 + L0 / 2) ^ 2 ≤ (1 + s * L - (5 - s) * s ^ 2 / 8 * L) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hP1 2
  have hmono := case2_F_mono hs32 hs2 hL0 hL_lo
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  by_cases hmid : s ≤ 7 / 4
  · have hlin_nn : 0 ≤ 1 - (s - 3 / 2) * L1 := by nlinarith
    have hq_lin : q32 * (1 - (s - 3 / 2) * L1) ≤ q := by
      have h1 : 1 - (s - 3 / 2) * L1 ≤ 1 - (s - 3 / 2) * L := by nlinarith
      have h2 : 1 - (s - 3 / 2) * L ≤ Real.exp (-(s - 3 / 2) * L) := by
        linarith [Real.add_one_le_exp (-(s - 3 / 2) * L)]
      have h3 : Real.exp (-(3 / 2 : ℝ) * L) * Real.exp (-(s - 3 / 2) * L) = q := by
        rw [hq, ← Real.exp_add]
        congr 1
        ring
      calc q32 * (1 - (s - 3 / 2) * L1)
          ≤ Real.exp (-(3 / 2 : ℝ) * L) * Real.exp (-(s - 3 / 2) * L) :=
            mul_le_mul hq32 (h1.trans h2) hlin_nn (Real.exp_pos _).le
        _ = q := h3
    have hmul : q32 * (1 - (s - 3 / 2) * L1) * (1 + L0 / 2) ^ 2 ≤
        q * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) ^ 2 := by
      calc q32 * (1 - (s - 3 / 2) * L1) * (1 + L0 / 2) ^ 2
          ≤ q * (1 + L0 / 2) ^ 2 := mul_le_mul_of_nonneg_right hq_lin (sq_nonneg _)
        _ ≤ q * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) ^ 2 := mul_le_mul_of_nonneg_left hP1sq hq0
    linarith [hleft s hs32 hmid]
  · have hq_lo : 1 / N ^ 2 ≤ q := by
      rw [hq, hLN]
      have hN2 : 1 / N ^ 2 = Real.exp (-2 * Real.log N) := by
        rw [show (-2 : ℝ) * Real.log N = -(Real.log N * 2) by ring, Real.exp_neg,
          Real.exp_mul, Real.exp_log hN]
        have : N ^ (2 : ℝ) = N ^ 2 := Real.rpow_natCast N 2
        rw [this, one_div]
      rw [hN2]
      exact Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ Real.log N by linarith])
    have hmul : (1 / N ^ 2) * (1 + L0 / 2) ^ 2 ≤
        q * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) ^ 2 := by
      calc (1 / N ^ 2) * (1 + L0 / 2) ^ 2
          ≤ q * (1 + L0 / 2) ^ 2 := mul_le_mul_of_nonneg_right hq_lo (sq_nonneg _)
        _ ≤ q * (1 + s * L - (5 - s) * s ^ 2 / 8 * L) ^ 2 := mul_le_mul_of_nonneg_left hP1sq hq0
    linarith [hright s (by linarith) hs2]

/-! ### Part 5: Explicit Bernstein positivity checks for N = 5, 6, 7, 8, 9 -/

private lemma bern_c1_5_left (s : ℝ) (h1 : 1 ≤ s) (h2 : s ≤ 4 / 3) :
    0 ≤ -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (8 / 5) +
      s ^ 2 * (2 - s) / 4 * (8 / 5) ^ 2 +
      (1 / 5) * (1 - (s - 1) * (13 / 8)) * (1 + (8 / 5) / 2) ^ 2 := by
  set u : ℝ := 3 * (s - 1)
  set v : ℝ := 3 * (4 / 3 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (8 / 5) +
      s ^ 2 * (2 - s) / 4 * (8 / 5) ^ 2 +
      (1 / 5) * (1 - (s - 1) * (13 / 8)) * (1 + (8 / 5) / 2) ^ 2 =
      11 / 125 * v ^ 3 + 3 * (979 / 9000) * u * v ^ 2 +
      3 * (1529 / 13500) * u ^ 2 * v + 1499 / 27000 * u ^ 3 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

private lemma bern_c1_5_right (s : ℝ) (h1 : 4 / 3 ≤ s) (h2 : s ≤ 3 / 2) :
    0 ≤ -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (8 / 5) +
      s ^ 2 * (2 - s) / 4 * (8 / 5) ^ 2 +
      (2 / 23) * (1 + (8 / 5) / 2) ^ 2 := by
  set u : ℝ := 6 * (s - 4 / 3)
  set v : ℝ := 6 * (3 / 2 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (8 / 5) +
      s ^ 2 * (2 - s) / 4 * (8 / 5) ^ 2 +
      (2 / 23) * (1 + (8 / 5) / 2) ^ 2 =
      25 / 621 * v ^ 3 + 3 * (217 / 3105) * u * v ^ 2 +
      3 * (869 / 10350) * u ^ 2 * v + 353 / 4600 * u ^ 3 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

private lemma bern_c1_6_left (s : ℝ) (h1 : 1 ≤ s) (h2 : s ≤ 4 / 3) :
    0 ≤ -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (16 / 9) +
      s ^ 2 * (2 - s) / 4 * (16 / 9) ^ 2 +
      (1 / 6) * (1 - (s - 1) * (9 / 5)) * (1 + (16 / 9) / 2) ^ 2 := by
  set u : ℝ := 3 * (s - 1)
  set v : ℝ := 3 * (4 / 3 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (16 / 9) +
      s ^ 2 * (2 - s) / 4 * (16 / 9) ^ 2 +
      (1 / 6) * (1 - (s - 1) * (9 / 5)) * (1 + (16 / 9) / 2) ^ 2 =
      79 / 486 * v ^ 3 + 3 * (749 / 3645) * u * v ^ 2 +
      3 * (4973 / 21870) * u ^ 2 * v + 1906 / 10935 * u ^ 3 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

private lemma bern_c1_6_right (s : ℝ) (h1 : 4 / 3 ≤ s) (h2 : s ≤ 3 / 2) :
    0 ≤ -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (16 / 9) +
      s ^ 2 * (2 - s) / 4 * (16 / 9) ^ 2 +
      (1 / 15) * (1 + (16 / 9) / 2) ^ 2 := by
  set u : ℝ := 6 * (s - 4 / 3)
  set v : ℝ := 6 * (3 / 2 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (16 / 9) +
      s ^ 2 * (2 - s) / 4 * (16 / 9) ^ 2 +
      (1 / 15) * (1 + (16 / 9) / 2) ^ 2 =
      1906 / 10935 * v ^ 3 + 3 * (2266 / 10935) * u * v ^ 2 +
      3 * (269 / 1215) * u ^ 2 * v + 1021 / 4860 * u ^ 3 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

private lemma bern_c1_7_left (s : ℝ) (h1 : 1 ≤ s) (h2 : s ≤ 4 / 3) :
    0 ≤ -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (19 / 10) +
      s ^ 2 * (2 - s) / 4 * (19 / 10) ^ 2 +
      (1 / 7) * (1 - (s - 1) * 2) * (1 + (19 / 10) / 2) ^ 2 := by
  set u : ℝ := 3 * (s - 1)
  set v : ℝ := 3 * (4 / 3 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (19 / 10) +
      s ^ 2 * (2 - s) / 4 * (19 / 10) ^ 2 +
      (1 / 7) * (1 - (s - 1) * 2) * (1 + (19 / 10) / 2) ^ 2 =
      583 / 2800 * v ^ 3 + 3 * (961 / 3600) * u * v ^ 2 +
      3 * (22759 / 75600) * u ^ 2 * v + 18953 / 75600 * u ^ 3 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

private lemma bern_c1_7_right (s : ℝ) (h1 : 4 / 3 ≤ s) (h2 : s ≤ 3 / 2) :
    0 ≤ -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (19 / 10) +
      s ^ 2 * (2 - s) / 4 * (19 / 10) ^ 2 +
      (1 / 19) * (1 + (19 / 10) / 2) ^ 2 := by
  set u : ℝ := 6 * (s - 4 / 3)
  set v : ℝ := 6 * (3 / 2 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (19 / 10) +
      s ^ 2 * (2 - s) / 4 * (19 / 10) ^ 2 +
      (1 / 19) * (1 + (19 / 10) / 2) ^ 2 =
      11071 / 41040 * v ^ 3 + 3 * (2503 / 8208) * u * v ^ 2 +
      3 * (21821 / 68400) * u ^ 2 * v + 9257 / 30400 * u ^ 3 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

private lemma bern_c1_8_left (s : ℝ) (h1 : 1 ≤ s) (h2 : s ≤ 4 / 3) :
    0 ≤ -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * 2 +
      s ^ 2 * (2 - s) / 4 * 2 ^ 2 +
      (1 / 8) * (1 - (s - 1) * (21 / 10)) * (1 + 2 / 2) ^ 2 := by
  set u : ℝ := 3 * (s - 1)
  set v : ℝ := 3 * (4 / 3 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * 2 +
      s ^ 2 * (2 - s) / 4 * 2 ^ 2 +
      (1 / 8) * (1 - (s - 1) * (21 / 10)) * (1 + 2 / 2) ^ 2 =
      1 / 4 * v ^ 3 + 3 * (59 / 180) * u * v ^ 2 +
      3 * (17 / 45) * u ^ 2 * v + 181 / 540 * u ^ 3 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

private lemma bern_c1_8_right (s : ℝ) (h1 : 4 / 3 ≤ s) (h2 : s ≤ 3 / 2) :
    0 ≤ -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * 2 +
      s ^ 2 * (2 - s) / 4 * 2 ^ 2 +
      (1 / 23) * (1 + 2 / 2) ^ 2 := by
  set u : ℝ := 6 * (s - 4 / 3)
  set v : ℝ := 6 * (3 / 2 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * 2 +
      s ^ 2 * (2 - s) / 4 * 2 ^ 2 +
      (1 / 23) * (1 + 2 / 2) ^ 2 =
      223 / 621 * v ^ 3 + 3 * (82 / 207) * u * v ^ 2 +
      3 * (679 / 1656) * u ^ 2 * v + 289 / 736 * u ^ 3 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

private lemma bern_c1_9_left (s : ℝ) (h1 : 1 ≤ s) (h2 : s ≤ 4 / 3) :
    0 ≤ -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (15 / 7) +
      s ^ 2 * (2 - s) / 4 * (15 / 7) ^ 2 +
      (1 / 9) * (1 - (s - 1) * (11 / 5)) * (1 + (15 / 7) / 2) ^ 2 := by
  set u : ℝ := 3 * (s - 1)
  set v : ℝ := 3 * (4 / 3 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (15 / 7) +
      s ^ 2 * (2 - s) / 4 * (15 / 7) ^ 2 +
      (1 / 9) * (1 - (s - 1) * (11 / 5)) * (1 + (15 / 7) / 2) ^ 2 =
      1259 / 3528 * v ^ 3 + 3 * (36289 / 79380) * u * v ^ 2 +
      3 * (41663 / 79380) * u ^ 2 * v + 3226 / 6615 * u ^ 3 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

private lemma bern_c1_9_right (s : ℝ) (h1 : 4 / 3 ≤ s) (h2 : s ≤ 3 / 2) :
    0 ≤ -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (15 / 7) +
      s ^ 2 * (2 - s) / 4 * (15 / 7) ^ 2 +
      (1 / 27) * (1 + (15 / 7) / 2) ^ 2 := by
  set u : ℝ := 6 * (s - 4 / 3)
  set v : ℝ := 6 * (3 / 2 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * (15 / 7) +
      s ^ 2 * (2 - s) / 4 * (15 / 7) ^ 2 +
      (1 / 27) * (1 + (15 / 7) / 2) ^ 2 =
      2749 / 5292 * v ^ 3 + 3 * (2959 / 5292) * u * v ^ 2 +
      3 * (12121 / 21168) * u ^ 2 * v + 46639 / 84672 * u ^ 3 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

private lemma bern_c2_5_left (s : ℝ) (h1 : 3 / 2 ≤ s) (h2 : s ≤ 7 / 4) :
    0 ≤ -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * (8 / 5) +
      s ^ 2 * (2 - s) / 4 * (8 / 5) ^ 2 +
      (1 - (2 - s) * (8 / 5)) * (s ^ 3 / 8 + s ^ 2 / 8) +
      (2 / 23) * (1 - (s - 3 / 2) * (13 / 8)) * (1 + (8 / 5) / 2) ^ 2 := by
  set u : ℝ := 4 * (s - 3 / 2)
  set v : ℝ := 4 * (7 / 4 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * (8 / 5) +
      s ^ 2 * (2 - s) / 4 * (8 / 5) ^ 2 +
      (1 - (2 - s) * (8 / 5)) * (s ^ 3 / 8 + s ^ 2 / 8) +
      (2 / 23) * (1 - (s - 3 / 2) * (13 / 8)) * (1 + (8 / 5) / 2) ^ 2 =
      1789 / 36800 * v ^ 4 + 4 * (977 / 12800) * u * v ^ 3 +
      6 * (17573 / 176640) * u ^ 2 * v ^ 2 + 4 * (138297 / 1177600) * u ^ 3 * v +
      38369 / 294400 * u ^ 4 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

private lemma bern_c2_5_right (s : ℝ) (h1 : 7 / 4 ≤ s) (h2 : s ≤ 2) :
    0 ≤ -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * (8 / 5) +
      s ^ 2 * (2 - s) / 4 * (8 / 5) ^ 2 +
      (1 - (2 - s) * (8 / 5)) * (s ^ 3 / 8 + s ^ 2 / 8) +
      (1 / 5 ^ 2) * (1 + (8 / 5) / 2) ^ 2 := by
  set u : ℝ := 4 * (s - 7 / 4)
  set v : ℝ := 4 * (2 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * (8 / 5) +
      s ^ 2 * (2 - s) / 4 * (8 / 5) ^ 2 +
      (1 - (2 - s) * (8 / 5)) * (s ^ 3 / 8 + s ^ 2 / 8) +
      (1 / 5 ^ 2) * (1 + (8 / 5) / 2) ^ 2 =
      29647 / 320000 * v ^ 4 + 4 * (171713 / 1280000) * u * v ^ 3 +
      6 * (81883 / 480000) * u ^ 2 * v ^ 2 + 4 * (2021 / 10000) * u ^ 3 * v +
      287 / 1250 * u ^ 4 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

private lemma bern_c2_6_left (s : ℝ) (h1 : 3 / 2 ≤ s) (h2 : s ≤ 7 / 4) :
    0 ≤ -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * (16 / 9) +
      s ^ 2 * (2 - s) / 4 * (16 / 9) ^ 2 +
      (1 - (2 - s) * (16 / 9)) * (s ^ 3 / 8 + s ^ 2 / 8) +
      (1 / 15) * (1 - (s - 3 / 2) * (9 / 5)) * (1 + (16 / 9) / 2) ^ 2 := by
  set u : ℝ := 4 * (s - 3 / 2)
  set v : ℝ := 4 * (7 / 4 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * (16 / 9) +
      s ^ 2 * (2 - s) / 4 * (16 / 9) ^ 2 +
      (1 - (2 - s) * (16 / 9)) * (s ^ 3 / 8 + s ^ 2 / 8) +
      (1 / 15) * (1 - (s - 3 / 2) * (9 / 5)) * (1 + (16 / 9) / 2) ^ 2 =
      15121 / 77760 * v ^ 4 + 4 * (714883 / 3110400) * u * v ^ 3 +
      6 * (268117 / 1036800) * u ^ 2 * v ^ 2 + 4 * (3480901 / 12441600) * u ^ 3 * v +
      912187 / 3110400 * u ^ 4 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

private lemma bern_c2_6_right (s : ℝ) (h1 : 7 / 4 ≤ s) (h2 : s ≤ 2) :
    0 ≤ -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * (16 / 9) +
      s ^ 2 * (2 - s) / 4 * (16 / 9) ^ 2 +
      (1 - (2 - s) * (16 / 9)) * (s ^ 3 / 8 + s ^ 2 / 8) +
      (1 / 6 ^ 2) * (1 + (16 / 9) / 2) ^ 2 := by
  set u : ℝ := 4 * (s - 7 / 4)
  set v : ℝ := 4 * (2 - s)
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hid : -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * (16 / 9) +
      s ^ 2 * (2 - s) / 4 * (16 / 9) ^ 2 +
      (1 - (2 - s) * (16 / 9)) * (s ^ 3 / 8 + s ^ 2 / 8) +
      (1 / 6 ^ 2) * (1 + (16 / 9) / 2) ^ 2 =
      97625 / 373248 * v ^ 4 + 4 * (450593 / 1492992) * u * v ^ 3 +
      6 * (62401 / 186624) * u ^ 2 * v ^ 2 + 4 * (4189 / 11664) * u ^ 3 * v +
      1099 / 2916 * u ^ 4 := by
    dsimp only [u, v]; ring
  rw [hid]; positivity

/-! ### Part 6: Master reduction and final assembly -/

private lemma curvature_of_normalized (S M1 M2 N s m1 m2 : ℝ)
    (hS : 0 < S) (hM2 : 0 ≤ M2) (hN : 5 ≤ N) (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (hSB : S + 1 / 2 ≤ N / s)
    (hm1_nn : 0 ≤ m1) (hM1_lo : N / s ^ 2 * m1 ≤ M1)
    (hM2_hi : M2 ≤ 2 * N / s ^ 3 * m2)
    (hmain : (1 - s ^ 2 / (4 * N ^ 2)) * m2 ≤ m1 ^ 2) :
    0 ≤ (1 + 2 * S) * M1 ^ 2 - S * (1 + S) * M2 := by
  set B : ℝ := S + 1 / 2
  set A : ℝ := N / s
  have hB : 0 < B := by dsimp only [B]; linarith
  have hA : 0 < A := by dsimp only [A]; positivity
  have hs0 : 0 < s := by linarith
  have hN0 : 0 < N := by linarith
  have hBA : B - 1 / (4 * B) ≤ A - 1 / (4 * A) := by
    have hdiff : (A - 1 / (4 * A)) - (B - 1 / (4 * B)) =
        (A - B) * (1 + 1 / (4 * A * B)) := by
      field_simp [hA.ne', hB.ne']
      ring
    have hpos : 0 ≤ (A - B) * (1 + 1 / (4 * A * B)) :=
      mul_nonneg (sub_nonneg.mpr hSB) (by positivity)
    linarith
  have hA_sub_pos : 0 ≤ A - 1 / (4 * A) := by
    have h1 : A - 1 / (4 * A) = N / s * (1 - s ^ 2 / (4 * N ^ 2)) := by
      dsimp only [A]; field_simp [hs0.ne', hN0.ne']
    rw [h1]
    apply mul_nonneg (by positivity)
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hM1sq : (N / s ^ 2) ^ 2 * m1 ^ 2 ≤ M1 ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (by positivity) hm1_nn) hM1_lo 2
    linarith [show (N / s ^ 2 * m1) ^ 2 = (N / s ^ 2) ^ 2 * m1 ^ 2 by ring]
  have hstep1 : (B - 1 / (4 * B)) * M2 ≤ (A - 1 / (4 * A)) * (2 * N / s ^ 3 * m2) := by
    calc (B - 1 / (4 * B)) * M2
        ≤ (A - 1 / (4 * A)) * M2 := mul_le_mul_of_nonneg_right hBA hM2
      _ ≤ (A - 1 / (4 * A)) * (2 * N / s ^ 3 * m2) := mul_le_mul_of_nonneg_left hM2_hi hA_sub_pos
  have hstep2 : (A - 1 / (4 * A)) * (2 * N / s ^ 3 * m2) =
      2 * (N / s ^ 2) ^ 2 * ((1 - s ^ 2 / (4 * N ^ 2)) * m2) := by
    dsimp only [A]
    field_simp [hs0.ne', hN0.ne']
  have hstep3 : 2 * (N / s ^ 2) ^ 2 * ((1 - s ^ 2 / (4 * N ^ 2)) * m2) ≤ 2 * M1 ^ 2 := by
    calc 2 * (N / s ^ 2) ^ 2 * ((1 - s ^ 2 / (4 * N ^ 2)) * m2)
        ≤ 2 * (N / s ^ 2) ^ 2 * m1 ^ 2 := mul_le_mul_of_nonneg_left hmain (by positivity)
      _ ≤ 2 * M1 ^ 2 := by linarith
  have hfinal := mul_le_mul_of_nonneg_left (hstep1.trans (hstep2.symm ▸ hstep3)) hB.le
  have hL : B * ((B - 1 / (4 * B)) * M2) = S * (1 + S) * M2 := by
    dsimp only [B]
    field_simp [hB.ne']
    ring
  have hR : B * (2 * M1 ^ 2) = (1 + 2 * S) * M1 ^ 2 := by
    dsimp only [B]
    ring
  linarith

theorem main_proof : OMA.R_mo_107534_R2.H1 := by
  dsimp only [OMA.R_mo_107534_R2.H1]
  intro n hn x hx0 hx1
  set N : ℝ := (n : ℝ) + 1
  set L : ℝ := Real.log N
  set s : ℝ := x + 1
  set q : ℝ := Real.exp (-s * L)
  set w : ℕ → ℝ := fun k => Real.exp (x * (Real.log k - Real.log N))
  set g : ℕ → ℝ := fun k => Real.log N - Real.log k
  set S : ℝ := ∑ k ∈ Icc 1 n, w k
  set M1 : ℝ := ∑ k ∈ Icc 1 n, w k * g k
  set M2 : ℝ := ∑ k ∈ Icc 1 n, w k * g k ^ 2
  have hn1 : 1 ≤ n := by omega
  have hN5 : 5 ≤ N := by dsimp only [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith
  have hs1 : 1 ≤ s := by dsimp only [s]; linarith
  have hs2 : s ≤ 2 := by dsimp only [s]; linarith
  have hL5 : 8 / 5 ≤ L := by
    have h1 : Real.log 5 ≤ L := Real.log_le_log (by norm_num) hN5
    linarith [log_five_gt]
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
  have hM2_nn : 0 ≤ M2 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hSB : S + 1 / 2 ≤ N / s := S_upper_bound n hn1 x hx0 hx1
  set P1 : ℝ := 1 + s * L - (5 - s) * s ^ 2 / 8 * L
  set m1 : ℝ := 1 - q * P1
  have hm1_nn : 0 ≤ m1 := m1_nonneg hL5 hs1 hs2 rfl
  have hM1_lo : N / s ^ 2 * m1 ≤ M1 := M1_lower_bound n hn1 x hx0 hx1
  by_cases hx_half : x ≤ 1 / 2
  · have hs32 : s ≤ 3 / 2 := by dsimp only [s]; linarith
    set P2a : ℝ := 1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 8 * L
    set m2 : ℝ := 1 - q * P2a
    have hM2_hi : M2 ≤ 2 * N / s ^ 3 * m2 := M2_upper_bound_low n hn1 x hx0 hx1
    have hm2_nn : 0 ≤ m2 := m2_low_nonneg hL5 hs1 hs32 rfl
    refine curvature_of_normalized S M1 M2 N s m1 m2 hS_pos hM2_nn hN5 hs1 hs2 hSB
      hm1_nn hM1_lo hM2_hi ?_
    have hexp : m1 ^ 2 - (1 - s ^ 2 / (4 * N ^ 2)) * m2 =
        q * (P2a - 2 * P1 + q * P1 ^ 2) + s ^ 2 / (4 * N ^ 2) * m2 := by
      dsimp only [m1, m2]; ring
    have hq0 : 0 ≤ q := by dsimp only [q]; positivity
    suffices hcore : 0 ≤ P2a - 2 * P1 + q * P1 ^ 2 by
      have h1 : 0 ≤ q * (P2a - 2 * P1 + q * P1 ^ 2) := mul_nonneg hq0 hcore
      have h2 : 0 ≤ s ^ 2 / (4 * N ^ 2) * m2 := mul_nonneg (by positivity) hm2_nn
      linarith
    by_cases hn9 : 9 ≤ n
    · have hN10 : (10 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (show 10 ≤ n + 1 by omega)
      have hL10 : 23 / 10 ≤ L := by
        have := Real.log_le_log (by norm_num) hN10
        linarith [log_ten_gt]
      have hsimp : P2a - 2 * P1 =
          -1 + (-3 * s ^ 3 + 10 * s ^ 2 - 8 * s) / 8 * L + s ^ 2 * (2 - s) / 4 * L ^ 2 := by
        dsimp only [P1, P2a]; ring
      have hpos := case1_large_L hs1 hs32 hL10
      have hqP1 : 0 ≤ q * P1 ^ 2 := mul_nonneg hq0 (sq_nonneg _)
      linarith
    · interval_cases hn_eq : n
      · have hNeq : N = 5 := by dsimp only [N]; rw [hn_eq]; norm_num
        have hL_eq : L = Real.log 5 := by dsimp only [L]; rw [hNeq]
        have hq32 : (2 / 23 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ) * L) := by
          rw [hL_eq]
          exact exp_neg_three_halves_ge (by norm_num) (by norm_num) (by norm_num)
        exact case1_small_core (L0 := 8 / 5) (L1 := 13 / 8) hN0 (by norm_num)
          (by linarith [log_five_gt, hL_eq]) (by linarith [log_five_lt, hL_eq]) rfl hs1 hs32 rfl hq32
          (by rw [hNeq]; exact bern_c1_5_left) bern_c1_5_right
      · have hNeq : N = 6 := by dsimp only [N]; rw [hn_eq]; norm_num
        have hL_eq : L = Real.log 6 := by dsimp only [L]; rw [hNeq]
        have hq32 : (1 / 15 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ) * L) := by
          rw [hL_eq]
          exact exp_neg_three_halves_ge (by norm_num) (by norm_num) (by norm_num)
        exact case1_small_core (L0 := 16 / 9) (L1 := 9 / 5) hN0 (by norm_num)
          (by linarith [log_six_gt, hL_eq]) (by linarith [log_six_lt, hL_eq]) rfl hs1 hs32 rfl hq32
          (by rw [hNeq]; exact bern_c1_6_left) bern_c1_6_right
      · have hNeq : N = 7 := by dsimp only [N]; rw [hn_eq]; norm_num
        have hL_eq : L = Real.log 7 := by dsimp only [L]; rw [hNeq]
        have hq32 : (1 / 19 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ) * L) := by
          rw [hL_eq]
          exact exp_neg_three_halves_ge (by norm_num) (by norm_num) (by norm_num)
        exact case1_small_core (L0 := 19 / 10) (L1 := 2) hN0 (by norm_num)
          (by linarith [log_seven_gt, hL_eq]) (by linarith [log_seven_lt, hL_eq]) rfl hs1 hs32 rfl hq32
          (by rw [hNeq]; exact bern_c1_7_left) bern_c1_7_right
      · have hNeq : N = 8 := by dsimp only [N]; rw [hn_eq]; norm_num
        have hL_eq : L = Real.log 8 := by dsimp only [L]; rw [hNeq]
        have hq32 : (1 / 23 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ) * L) := by
          rw [hL_eq]
          exact exp_neg_three_halves_ge (by norm_num) (by norm_num) (by norm_num)
        exact case1_small_core (L0 := 2) (L1 := 21 / 10) hN0 (by norm_num)
          (by linarith [log_eight_gt, hL_eq]) (by linarith [log_eight_lt, hL_eq]) rfl hs1 hs32 rfl hq32
          (by rw [hNeq]; exact bern_c1_8_left) bern_c1_8_right
      · have hNeq : N = 9 := by dsimp only [N]; rw [hn_eq]; norm_num
        have hL_eq : L = Real.log 9 := by dsimp only [L]; rw [hNeq]
        have hq32 : (1 / 27 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ) * L) := by
          rw [hL_eq]
          exact exp_neg_three_halves_ge (by norm_num) (by norm_num) (by norm_num)
        exact case1_small_core (L0 := 15 / 7) (L1 := 11 / 5) hN0 (by norm_num)
          (by linarith [log_nine_gt, hL_eq]) (by linarith [log_nine_lt, hL_eq]) rfl hs1 hs32 rfl hq32
          (by rw [hNeq]; exact bern_c1_9_left) bern_c1_9_right
  · have hx_lo : 1 / 2 ≤ x := by linarith
    have hs32 : 3 / 2 ≤ s := by dsimp only [s]; linarith
    set P2b : ℝ := 1 + s * L + s ^ 2 * (2 - s) / 4 * L ^ 2 - s ^ 3 / 4
    set m2 : ℝ := 1 - q * P2b - s ^ 3 / (8 * N ^ 2)
    have hM2_hi : M2 ≤ 2 * N / s ^ 3 * m2 := M2_upper_bound_high n hn1 x hx_lo hx1
    have hm2_half : 1 / 2 ≤ m2 := m2_high_ge_half hN0 hL5 rfl hs32 hs2 rfl
    refine curvature_of_normalized S M1 M2 N s m1 m2 hS_pos hM2_nn hN5 hs1 hs2 hSB
      hm1_nn hM1_lo hM2_hi ?_
    set r : ℝ := Real.exp (-(2 - s) * L)
    have hqr : q * r = 1 / N ^ 2 := by
      dsimp only [q, r, L]
      rw [← Real.exp_add]
      have he : -s * Real.log N + -(2 - s) * Real.log N = -(Real.log N * 2) := by ring
      rw [he, Real.exp_neg, Real.exp_mul, Real.exp_log hN0]
      have : N ^ (2 : ℝ) = N ^ 2 := Real.rpow_natCast N 2
      rw [this, one_div]
    have hq_pos : 0 < q := by dsimp only [q]; positivity
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hexp : m1 ^ 2 - (1 - s ^ 2 / (4 * N ^ 2)) * m2 =
        q * (P2b - 2 * P1 + q * P1 ^ 2 + r * (s ^ 3 / 8 + s ^ 2 / 4 * m2)) := by
      have hN2 : 1 / N ^ 2 = q * r := hqr.symm
      have hid1 : s ^ 3 / (8 * N ^ 2) = q * r * (s ^ 3 / 8) := by
        rw [← hN2]; ring
      have hid2 : s ^ 2 / (4 * N ^ 2) = q * r * (s ^ 2 / 4) := by
        rw [← hN2]; ring
      dsimp only [m1, m2]
      rw [hid1, hid2]
      ring
    suffices hcore : 0 ≤ P2b - 2 * P1 + q * P1 ^ 2 + r * (s ^ 3 / 8 + s ^ 2 / 4 * m2) by
      linarith [mul_nonneg hq_pos.le hcore]
    have hm2_step : r * (s ^ 3 / 8 + s ^ 2 / 8) ≤ r * (s ^ 3 / 8 + s ^ 2 / 4 * m2) := by
      apply mul_le_mul_of_nonneg_left _ hr_pos.le
      nlinarith [sq_nonneg s]
    have hsimp : P2b - 2 * P1 =
        -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * L + s ^ 2 * (2 - s) / 4 * L ^ 2 := by
      dsimp only [P1, P2b]; ring
    by_cases hn6 : 6 ≤ n
    · have hN7 : (7 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (show 7 ≤ n + 1 by omega)
      have hL7 : 19 / 10 ≤ L := by
        have := Real.log_le_log (by norm_num) hN7
        linarith [log_seven_gt]
      have hqP1 : 0 ≤ q * P1 ^ 2 := mul_nonneg hq_pos.le (sq_nonneg _)
      by_cases hu : 1 ≤ (2 - s) * L
      · have hr_nn : 0 ≤ r * (s ^ 3 / 8 + s ^ 2 / 8) := mul_nonneg hr_pos.le (by positivity)
        have h2b := case2_sub2b hs32 hs2 hu
        linarith
      · have hr_lin : 1 - (2 - s) * L ≤ r := by
          dsimp only [r]
          linarith [Real.add_one_le_exp (-(2 - s) * L)]
        have hmul : (1 - (2 - s) * L) * (s ^ 3 / 8 + s ^ 2 / 8) ≤
            r * (s ^ 3 / 8 + s ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right hr_lin (by positivity)
        have hmono := case2_F_mono hs32 hs2 (by norm_num) hL7
        have hbase := case2_F_ge_19_10 hs32 hs2
        linarith
    · have hr_lin : 1 - (2 - s) * L ≤ r := by
        dsimp only [r]
        linarith [Real.add_one_le_exp (-(2 - s) * L)]
      have hmul : (1 - (2 - s) * L) * (s ^ 3 / 8 + s ^ 2 / 8) ≤
          r * (s ^ 3 / 8 + s ^ 2 / 8) :=
        mul_le_mul_of_nonneg_right hr_lin (by positivity)
      suffices hsmall : 0 ≤ -1 - s ^ 3 / 4 + s * (s - 1) * (4 - s) / 4 * L +
          s ^ 2 * (2 - s) / 4 * L ^ 2 +
          (1 - (2 - s) * L) * (s ^ 3 / 8 + s ^ 2 / 8) + q * P1 ^ 2 by
        linarith
      interval_cases hn_eq : n
      · have hNeq : N = 5 := by dsimp only [N]; rw [hn_eq]; norm_num
        have hL_eq : L = Real.log 5 := by dsimp only [L]; rw [hNeq]
        have hq32 : (2 / 23 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ) * L) := by
          rw [hL_eq]
          exact exp_neg_three_halves_ge (by norm_num) (by norm_num) (by norm_num)
        exact case2_small_core (L0 := 8 / 5) (L1 := 13 / 8) hN0 (by norm_num)
          (by linarith [log_five_gt, hL_eq]) (by linarith [log_five_lt, hL_eq])
          (by norm_num) rfl hs32 hs2 rfl (by norm_num) hq32
          bern_c2_5_left (by rw [hNeq]; exact bern_c2_5_right)
      · have hNeq : N = 6 := by dsimp only [N]; rw [hn_eq]; norm_num
        have hL_eq : L = Real.log 6 := by dsimp only [L]; rw [hNeq]
        have hq32 : (1 / 15 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ) * L) := by
          rw [hL_eq]
          exact exp_neg_three_halves_ge (by norm_num) (by norm_num) (by norm_num)
        exact case2_small_core (L0 := 16 / 9) (L1 := 9 / 5) hN0 (by norm_num)
          (by linarith [log_six_gt, hL_eq]) (by linarith [log_six_lt, hL_eq])
          (by norm_num) rfl hs32 hs2 rfl (by norm_num) hq32
          bern_c2_6_left (by rw [hNeq]; exact bern_c2_6_right)

end MO107534H1

theorem OMA.solution : OMA.R_mo_107534_R2.H1 := by
  exact MO107534H1.main_proof

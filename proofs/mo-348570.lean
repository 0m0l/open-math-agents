import OMAStatements.S_mo_348570

namespace OMA.P_mo_348570

open MeasureTheory Filter Polynomial Finset Set
open scoped Topology BigOperators

open OMA.S_mo_348570

/-! ### Part 1: Properties of `jacobiWeight` and `jacobiValue` -/

lemma intervalIntegrable_jacobiWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IntervalIntegrable (jacobiWeight α β) volume (-1) 1 := by
  have h1 : IntervalIntegrable (jacobiWeight α β) volume (-1) 0 := by
    have hpow : IntervalIntegrable (fun z : ℝ => (1 + z) ^ β) volume (-1) 0 := by
      have h0 : IntervalIntegrable (fun u : ℝ => u ^ β) volume (1 + -1) (1 + 0) :=
        intervalIntegral.intervalIntegrable_rpow' hβ
      simpa using h0.comp_add_left 1
    have hcont : ContinuousOn (fun z : ℝ => (1 - z) ^ α) (Set.uIcc (-1) 0) := by
      intro z hz
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hz
      have hpos : 0 < 1 - z := by linarith [hz.2]
      exact ((continuous_const.sub continuous_id).continuousAt.rpow_const
        (Or.inl hpos.ne')).continuousWithinAt
    exact hpow.continuousOn_mul hcont
  have h2 : IntervalIntegrable (jacobiWeight α β) volume 0 1 := by
    have hpow : IntervalIntegrable (fun z : ℝ => (1 - z) ^ α) volume 0 1 := by
      have h0 : IntervalIntegrable (fun u : ℝ => u ^ α) volume (1 - 1) (1 - 0) :=
        intervalIntegral.intervalIntegrable_rpow' hα
      simpa using (h0.comp_sub_left 1).symm
    have hcont : ContinuousOn (fun z : ℝ => (1 + z) ^ β) (Set.uIcc 0 1) := by
      intro z hz
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
      have hpos : 0 < 1 + z := by linarith [hz.1]
      exact ((continuous_const.add continuous_id).continuousAt.rpow_const
        (Or.inl hpos.ne')).continuousWithinAt
    exact hpow.mul_continuousOn hcont
  exact h1.trans h2

lemma jacobiWeight_pos {α β z : ℝ} (hz1 : -1 < z) (hz2 : z < 1) :
    0 < jacobiWeight α β z := by
  unfold jacobiWeight
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) α) (Real.rpow_pos_of_pos (by linarith) β)

lemma jacobiWeight_nonneg {α β z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    0 ≤ jacobiWeight α β z := by
  unfold jacobiWeight
  exact mul_nonneg (Real.rpow_nonneg (by linarith) α) (Real.rpow_nonneg (by linarith) β)

noncomputable def jacobiPoly (n : ℕ) (α β : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C (Ring.choose ((n : ℝ) + α) k * Ring.choose ((n : ℝ) + β) (n - k)) *
      (C ((1 : ℝ) / 2) * (X - 1)) ^ (n - k) * (C ((1 : ℝ) / 2) * (X + 1)) ^ k

lemma jacobiPoly_eval (n : ℕ) (α β z : ℝ) :
    (jacobiPoly n α β).eval z = jacobiValue n α β z := by
  unfold jacobiPoly jacobiValue
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma ring_choose_pos (n : ℕ) {γ : ℝ} (hγ : -1 < γ) :
    0 < Ring.choose ((n : ℝ) + γ) n := by
  have hsmul := Ring.descPochhammer_eq_factorial_smul_choose ((n : ℝ) + γ) n
  rw [nsmul_eq_mul] at hsmul
  have hprod : ∀ (k : ℕ) (r : ℝ), (descPochhammer ℤ k).smeval r = ∏ i ∈ Finset.range k, (r - (i : ℝ)) := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
      congr 1
      rw [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]; simp
  have hpos_prod : 0 < (descPochhammer ℤ n).smeval ((n : ℝ) + γ) := by
    rw [hprod]
    refine Finset.prod_pos fun i hi => ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi'
    linarith
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  nlinarith

lemma jacobiValue_one_pos (n : ℕ) {α β : ℝ} (hα : -1 < α) :
    0 < jacobiValue n α β 1 := by
  unfold jacobiValue
  rw [Finset.sum_eq_single n]
  · simp
    exact ring_choose_pos n hα
  · intro k hk hne
    have hklt : k < n := by
      have := Finset.mem_range.mp hk
      omega
    have hpos : n - k ≠ 0 := by omega
    simp [zero_pow hpos]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

lemma jacobiValue_neg_one_ne_zero (n : ℕ) {α β : ℝ} (hβ : -1 < β) :
    jacobiValue n α β (-1) ≠ 0 := by
  unfold jacobiValue
  rw [Finset.sum_eq_single 0]
  · simp only [Ring.choose_zero_right, Nat.sub_zero, one_mul, pow_zero, mul_one]
    have hpos : 0 < Ring.choose ((n : ℝ) + β) n := ring_choose_pos n hβ
    have hneg : ((-1 - 1 : ℝ) / 2) ^ n = (-1 : ℝ) ^ n := by norm_num
    rw [hneg]
    exact mul_ne_zero hpos.ne' (pow_ne_zero n (by norm_num))
  · intro k _ hne
    simp [zero_pow hne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot

lemma jacobiDenom_pos (n : ℕ) {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    0 < ∫ z in (-1 : ℝ)..1, jacobiWeight α β z * (jacobiValue n α β z) ^ 2 := by
  have hcontP : Continuous (jacobiValue n α β) := by
    have : jacobiValue n α β = fun z => (jacobiPoly n α β).eval z :=
      funext fun z => (jacobiPoly_eval n α β z).symm
    rw [this]
    exact (jacobiPoly n α β).continuous
  have hint : IntervalIntegrable (fun z => jacobiWeight α β z * (jacobiValue n α β z) ^ 2)
      volume (-1) 1 :=
    (intervalIntegrable_jacobiWeight hα hβ).mul_continuousOn (hcontP.pow 2).continuousOn
  have h1pos : 0 < jacobiValue n α β 1 := jacobiValue_one_pos n hα
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcontP.continuousAt (jacobiValue n α β 1 / 2) (by linarith)
  set c : ℝ := max 0 (1 - δ / 2)
  have hc_lt1 : c < 1 := by
    dsimp [c]; exact max_lt (by norm_num) (by linarith)
  have hc_ge0 : 0 ≤ c := le_max_left _ _
  have hsub_ge : ∀ z ∈ Set.Icc c 1, jacobiValue n α β 1 / 2 ≤ jacobiValue n α β z := by
    intro z hz
    have hdist : dist z 1 < δ := by
      rw [Real.dist_eq, abs_lt]
      have : 1 - δ / 2 ≤ z := le_trans (le_max_right _ _) hz.1
      constructor <;> linarith [hz.2]
    have hval := hδ hdist
    rw [Real.dist_eq, abs_lt] at hval
    linarith
  have hnonneg : ∀ z ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ jacobiWeight α β z * (jacobiValue n α β z) ^ 2 :=
    fun z hz => mul_nonneg (jacobiWeight_nonneg hz.1 hz.2) (sq_nonneg _)
  have hint1 : IntervalIntegrable (fun z => jacobiWeight α β z * (jacobiValue n α β z) ^ 2)
      volume (-1) c := hint.mono_set (Set.uIcc_subset_uIcc (by simp) (by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact ⟨by linarith, hc_lt1.le⟩))
  have hint2 : IntervalIntegrable (fun z => jacobiWeight α β z * (jacobiValue n α β z) ^ 2)
      volume c 1 := hint.mono_set (Set.uIcc_subset_uIcc (by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact ⟨by linarith, hc_lt1.le⟩) (by simp))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hge0 : 0 ≤ ∫ z in (-1 : ℝ)..c, jacobiWeight α β z * (jacobiValue n α β z) ^ 2 := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro z hz
    exact hnonneg z ⟨hz.1, hz.2.trans hc_lt1.le⟩
  -- On [c, (c+1)/2], the integrand is bounded below by a positive constant
  set m : ℝ := (c + 1) / 2
  have hcm : c < m := by dsimp [m]; linarith
  have hm1 : m < 1 := by dsimp [m]; linarith
  have hint2a : IntervalIntegrable (fun z => jacobiWeight α β z * (jacobiValue n α β z) ^ 2)
      volume c m := hint2.mono_set (Set.uIcc_subset_uIcc (by simp) (by
    rw [Set.uIcc_of_le hc_lt1.le]; exact ⟨hcm.le, hm1.le⟩))
  have hint2b : IntervalIntegrable (fun z => jacobiWeight α β z * (jacobiValue n α β z) ^ 2)
      volume m 1 := hint2.mono_set (Set.uIcc_subset_uIcc (by
    rw [Set.uIcc_of_le hc_lt1.le]; exact ⟨hcm.le, hm1.le⟩) (by simp))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint2a hint2b]
  have hge0b : 0 ≤ ∫ z in m..1, jacobiWeight α β z * (jacobiValue n α β z) ^ 2 := by
    apply intervalIntegral.integral_nonneg hm1.le
    intro z hz
    exact hnonneg z ⟨by linarith [hz.1], hz.2⟩
  have hpos_mid : 0 < ∫ z in c..m, jacobiWeight α β z * (jacobiValue n α β z) ^ 2 := by
    have hcont_mid : ContinuousOn (fun z => jacobiWeight α β z * (jacobiValue n α β z) ^ 2) (Set.Icc c m) := by
      intro z hz
      have h1 : 0 < 1 - z := by linarith [hz.2]
      have h2 : 0 < 1 + z := by linarith [hz.1]
      have hw : ContinuousAt (jacobiWeight α β) z :=
        ((continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inl h1.ne')).mul
          ((continuous_const.add continuous_id).continuousAt.rpow_const (Or.inl h2.ne'))
      exact (hw.mul (hcontP.continuousAt.pow 2)).continuousWithinAt
    have hpos_on : ∀ z ∈ Set.Icc c m, 0 < jacobiWeight α β z * (jacobiValue n α β z) ^ 2 := by
      intro z hz
      have hw := jacobiWeight_pos (α := α) (β := β) (z := z) (by linarith [hz.1]) (by linarith [hz.2])
      have hp : 0 < jacobiValue n α β z := by linarith [hsub_ge z ⟨hz.1, hz.2.trans hm1.le⟩]
      exact mul_pos hw (sq_pos_of_pos hp)
    obtain ⟨z0, hz0_mem, hz0_min⟩ := isCompact_Icc.exists_isMinOn ⟨c, left_mem_Icc.mpr hcm.le⟩ hcont_mid
    set eps := jacobiWeight α β z0 * (jacobiValue n α β z0) ^ 2
    have heps_pos : 0 < eps := hpos_on z0 hz0_mem
    have hle : (∫ _ in c..m, eps) ≤ ∫ z in c..m, jacobiWeight α β z * (jacobiValue n α β z) ^ 2 :=
      intervalIntegral.integral_mono_on hcm.le intervalIntegrable_const hint2a
        (fun z hz => hz0_min hz)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have : 0 < (m - c) * eps := mul_pos (by linarith) heps_pos
    linarith
  linarith

/-! ### Part 2: Smooth kernel `S(r) = sinc(√r)` and its ODE `4 r S'' + 6 S' + S = 0` -/

noncomputable def S (r : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) * r ^ k

noncomputable def S1 (r : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ) * r ^ k

noncomputable def S2 (r : ℝ) : ℝ :=
  ∑' k : ℕ,
    (-1 : ℝ) ^ k * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 5).factorial : ℝ) * r ^ k

lemma summable_S_bound (R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ => R ^ k / ((2 * k + 1).factorial : ℝ) := by
  have hexp : Summable fun k : ℕ => R ^ k / (k.factorial : ℝ) := Real.summable_pow_div_factorial R
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hexp
  gcongr
  omega

lemma summable_S1_bound (R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) * R ^ k / ((2 * k + 3).factorial : ℝ) := by
  have hexp : Summable fun k : ℕ => R ^ k / (k.factorial : ℝ) := Real.summable_pow_div_factorial R
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hexp
  have hfac : (k + 1) * k.factorial ≤ (2 * k + 3).factorial := by
    rw [← Nat.factorial_succ]
    exact Nat.factorial_le (by omega)
  have hfacR : ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) ≤ ((2 * k + 3).factorial : ℝ) := by
    exact_mod_cast hfac
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  nlinarith [pow_nonneg hR k]

lemma summable_S2_bound (R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ =>
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * R ^ k / ((2 * k + 5).factorial : ℝ) := by
  have hexp : Summable fun k : ℕ => R ^ k / (k.factorial : ℝ) := Real.summable_pow_div_factorial R
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hexp
  have hfac : (k + 2) * (k + 1) * k.factorial ≤ (2 * k + 5).factorial := by
    have h1 : (k + 2) * (k + 1) * k.factorial = (k + 2).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    rw [h1]
    exact Nat.factorial_le (by omega)
  have hfacR : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) ≤
      ((2 * k + 5).factorial : ℝ) := by
    exact_mod_cast hfac
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  nlinarith [pow_nonneg hR k]

lemma summable_S (r : ℝ) :
    Summable fun k : ℕ => (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) * r ^ k := by
  refine Summable.of_norm_bounded (summable_S_bound |r| (abs_nonneg r)) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  ring_nf; rfl

lemma summable_S1 (r : ℝ) :
    Summable fun k : ℕ =>
      (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ) * r ^ k := by
  refine Summable.of_norm_bounded (summable_S1_bound |r| (abs_nonneg r)) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow, abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)),
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  ring_nf; rfl

lemma summable_S2 (r : ℝ) :
    Summable fun k : ℕ =>
      (-1 : ℝ) ^ k * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 5).factorial : ℝ) * r ^ k := by
  refine Summable.of_norm_bounded (summable_S2_bound |r| (abs_nonneg r)) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_pow, abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)),
    abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)),
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  ring_nf; rfl

lemma S_eq_sinc_sqrt {r : ℝ} (hr : 0 ≤ r) : S r = Real.sinc (Real.sqrt r) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Real.sqrt_zero, Real.sinc_zero]
    unfold S
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [zero_pow hk]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    set t := Real.sqrt r
    have htpos : 0 < t := Real.sqrt_pos.mpr hrpos
    have htsq : t ^ 2 = r := Real.sq_sqrt hr
    rw [Real.sinc_of_ne_zero htpos.ne']
    have hsin : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) (Real.sin t) :=
      Real.hasSum_sin t
    have hdiv := hsin.div_const t
    rw [← hdiv.tsum_eq]
    unfold S
    congr 1; funext k
    have hpow : t ^ (2 * k + 1) = r ^ k * t := by
      rw [pow_succ, pow_mul, htsq]
    rw [hpow]
    field_simp [htpos.ne']

lemma hasDerivAt_S (r : ℝ) : HasDerivAt S (S1 r) r := by
  set R : ℝ := |r| + 1
  have hRpos : 0 < R := by dsimp [R]; positivity
  have ht_open : IsOpen (Set.Ioo (-R) R) := isOpen_Ioo
  have ht_conn : IsPreconnected (Set.Ioo (-R) R) := isPreconnected_Ioo
  have hr_mem : r ∈ Set.Ioo (-R) R := by
    dsimp [R]
    constructor <;> linarith [neg_abs_le r, le_abs_self r]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hRpos⟩
  let g : ℕ → ℝ → ℝ := fun k x => (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) * x ^ k
  let g' : ℕ → ℝ → ℝ := fun k x =>
    if k = 0 then 0 else (-1 : ℝ) ^ k * (k : ℝ) / ((2 * k + 1).factorial : ℝ) * x ^ (k - 1)
  let u : ℕ → ℝ := fun k =>
    if k = 0 then 0 else (k : ℝ) * R ^ (k - 1) / ((2 * k + 1).factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    refine (summable_S1_bound R hRpos.le).congr fun k => ?_
    have : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    simp [u, this]
  have hg : ∀ k y, y ∈ Set.Ioo (-R) R → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero =>
      simp only [g, g', pow_zero, ↓reduceIte]
      exact hasDerivAt_const y _
    | succ k =>
      simp only [g, g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h := (hasDerivAt_pow (k + 1) y).const_mul ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ))
      have heq : ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ)) * (((k + 1 : ℕ) : ℝ) * y ^ k) =
          (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / ((2 * (k + 1) + 1).factorial : ℝ) * y ^ k := by ring
      simpa only [Nat.add_sub_cancel, heq] using h
  have hg' : ∀ k y, y ∈ Set.Ioo (-R) R → ‖g' k y‖ ≤ u k := by
    intro k y hy
    cases k with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)),
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have hpow : |y| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg y) hyR k
      have h1 : ((k + 1 : ℕ) : ℝ) / ((2 * (k + 1) + 1).factorial : ℝ) * |y| ^ k ≤
          ((k + 1 : ℕ) : ℝ) / ((2 * (k + 1) + 1).factorial : ℝ) * R ^ k :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      linarith [show ((k + 1 : ℕ) : ℝ) / ((2 * (k + 1) + 1).factorial : ℝ) * R ^ k =
        ((k + 1 : ℕ) : ℝ) * R ^ k / ((2 * (k + 1) + 1).factorial : ℝ) by ring]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu ht_open ht_conn hg hg' h0_mem (summable_S 0) hr_mem
  have hsum_eq : (∑' k : ℕ, g' k r) = S1 r := by
    have hsum_g' : Summable (fun k => g' k r) :=
      Summable.of_norm_bounded hu (fun k => hg' k r hr_mem)
    rw [hsum_g'.tsum_eq_zero_add]
    simp only [g', ↓reduceIte, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel]
    unfold S1
    refine tsum_congr fun k => ?_
    have : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [this]
  rwa [hsum_eq] at hderiv

lemma hasDerivAt_S1 (r : ℝ) : HasDerivAt S1 (S2 r) r := by
  set R : ℝ := |r| + 1
  have hRpos : 0 < R := by dsimp [R]; positivity
  have ht_open : IsOpen (Set.Ioo (-R) R) := isOpen_Ioo
  have ht_conn : IsPreconnected (Set.Ioo (-R) R) := isPreconnected_Ioo
  have hr_mem : r ∈ Set.Ioo (-R) R := by
    dsimp [R]; constructor <;> linarith [neg_abs_le r, le_abs_self r]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hRpos⟩
  let g : ℕ → ℝ → ℝ := fun k x =>
    (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ) * x ^ k
  let g' : ℕ → ℝ → ℝ := fun k x =>
    if k = 0 then 0 else
      (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) * (k : ℝ) / ((2 * k + 3).factorial : ℝ) * x ^ (k - 1)
  let u : ℕ → ℝ := fun k =>
    if k = 0 then 0 else ((k + 1 : ℕ) : ℝ) * (k : ℝ) * R ^ (k - 1) / ((2 * k + 3).factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    refine (summable_S2_bound R hRpos.le).congr fun k => ?_
    have : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
    simp [u, this]; ring
  have hg : ∀ k y, y ∈ Set.Ioo (-R) R → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero =>
      simp only [g, g', pow_zero, ↓reduceIte]
      exact hasDerivAt_const y _
    | succ k =>
      simp only [g, g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h := (hasDerivAt_pow (k + 1) y).const_mul
        ((-1 : ℝ) ^ (k + 2) * ((k + 2 : ℕ) : ℝ) / ((2 * (k + 1) + 3).factorial : ℝ))
      have heq : ((-1 : ℝ) ^ (k + 2) * ((k + 2 : ℕ) : ℝ) / ((2 * (k + 1) + 3).factorial : ℝ)) *
            (((k + 1 : ℕ) : ℝ) * y ^ k) =
          (-1 : ℝ) ^ (k + 1 + 1) * ((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) /
            ((2 * (k + 1) + 3).factorial : ℝ) * y ^ k := by push_cast; ring
      simpa only [Nat.add_sub_cancel, heq] using h
  have hg' : ∀ k y, y ∈ Set.Ioo (-R) R → ‖g' k y‖ ≤ u k := by
    intro k y hy
    cases k with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_pow, abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)),
        abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)),
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have hpow : |y| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg y) hyR k
      have h1 :
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * (k + 1) + 3).factorial : ℝ) * |y| ^ k ≤
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * (k + 1) + 3).factorial : ℝ) * R ^ k :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      linarith [show ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * (k + 1) + 3).factorial : ℝ) * R ^ k =
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * R ^ k / ((2 * (k + 1) + 3).factorial : ℝ) by ring]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu ht_open ht_conn hg hg' h0_mem (summable_S1 0) hr_mem
  have hsum_eq : (∑' k : ℕ, g' k r) = S2 r := by
    have hsum_g' : Summable (fun k => g' k r) :=
      Summable.of_norm_bounded hu (fun k => hg' k r hr_mem)
    rw [hsum_g'.tsum_eq_zero_add]
    simp only [g', ↓reduceIte, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel]
    unfold S2
    congr 1; funext k
    have h1 : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
    have h2 : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by
      rw [pow_succ, pow_succ]; ring
    rw [h1, h2]
  rwa [hsum_eq] at hderiv

lemma S_ode (r : ℝ) : 4 * r * S2 r + 6 * S1 r + S r = 0 := by
  have hsumS : Summable fun k : ℕ => (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) * r ^ k := summable_S r
  have hsumS1 : Summable fun k : ℕ =>
      6 * ((-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ) * r ^ k) :=
    (summable_S1 r).mul_left 6
  have hsumS2_shift : Summable fun k : ℕ =>
      if k = 0 then (0 : ℝ) else
        4 * ((-1 : ℝ) ^ (k - 1) * ((k + 1 : ℕ) : ℝ) * (k : ℝ) / ((2 * k + 3).factorial : ℝ) * r ^ k) := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_S2 r).mul_left (4 * r)).congr fun k => ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
    rw [this, pow_succ]
    ring
  have h4rS2 : 4 * r * S2 r =
      ∑' k : ℕ, if k = 0 then (0 : ℝ) else
        4 * ((-1 : ℝ) ^ (k - 1) * ((k + 1 : ℕ) : ℝ) * (k : ℝ) / ((2 * k + 3).factorial : ℝ) * r ^ k) := by
    rw [hsumS2_shift.tsum_eq_zero_add]
    simp only [↓reduceIte, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel]
    unfold S2
    rw [← tsum_mul_left]
    congr 1; funext k
    have : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
    rw [this, pow_succ]
    ring
  have h6S1 : 6 * S1 r =
      ∑' k : ℕ, 6 * ((-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 3).factorial : ℝ) * r ^ k) := by
    unfold S1; rw [← tsum_mul_left]
  have hS_split : S r = 1 + ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) / ((2 * k + 3).factorial : ℝ) * r ^ (k + 1) := by
    unfold S
    rw [hsumS.tsum_eq_zero_add]
    simp only [pow_zero, Nat.mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, mul_one]
    congr 1
  -- Combine 4*r*S2 + 6*S1 termwise!
  have hcomb :
      4 * r * S2 r + 6 * S1 r =
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) / ((2 * k + 1).factorial : ℝ) * r ^ k := by
    rw [h4rS2, h6S1, ← hsumS2_shift.tsum_add hsumS1]
    congr 1; funext k
    cases k with
    | zero =>
      simp only [↓reduceIte, zero_add, Nat.cast_one, mul_one, pow_one, Nat.mul_zero,
        Nat.factorial_one, pow_zero]
      have : (3 : ℕ).factorial = 6 := by decide
      rw [this]; norm_num
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hpow : (-1 : ℝ) ^ (m + 1 + 1) = (-1 : ℝ) ^ m := by rw [pow_succ, pow_succ]; ring
      have hfac : ((2 * (m + 1) + 3).factorial : ℝ) =
          ((2 * m + 5 : ℕ) : ℝ) * ((2 * m + 4 : ℕ) : ℝ) * ((2 * m + 3).factorial : ℝ) := by
        have : (2 * (m + 1) + 3).factorial = (2 * m + 5) * (2 * m + 4) * (2 * m + 3).factorial := by
          have h5 : 2 * (m + 1) + 3 = (2 * m + 4) + 1 := by omega
          have h4 : 2 * m + 4 = (2 * m + 3) + 1 := by omega
          rw [h5, Nat.factorial_succ, h4, Nat.factorial_succ, mul_assoc]
        exact_mod_cast this
      have hne1 : ((2 * m + 3).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((2 * (m + 1) + 3).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2m : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      rw [hpow, h2m, hfac]
      push_cast
      field_simp [hne1]
      ring
  have hnegS : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) / ((2 * k + 1).factorial : ℝ) * r ^ k) = -S r := by
    unfold S
    rw [← tsum_neg]
    congr 1; funext k
    rw [pow_succ]; ring
  rw [hcomb, hnegS, neg_add_cancel]

/-! ### Part 3: Differentiation under the integral sign and the PDE for `I(x, y)` -/

noncomputable def Iker (n : ℕ) (α β x y : ℝ) : ℝ :=
  ∫ z in (-1 : ℝ)..1, S (x ^ 2 + y ^ 2 - 2 * x * y * z) * (jacobiWeight α β z * jacobiValue n α β z)

lemma Iker_eq_num (n : ℕ) (α β x y : ℝ) :
    Iker n α β x y =
      ∫ z in (-1 : ℝ)..1,
        Real.sinc (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * z)) *
          jacobiWeight α β z * jacobiValue n α β z := by
  unfold Iker
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
  have hr : 0 ≤ x ^ 2 + y ^ 2 - 2 * x * y * z := by
    have h1 : x ^ 2 + y ^ 2 - 2 * x * y * z = (x - y) ^ 2 + 2 * x * y * (1 - z) := by ring
    have h2 : x ^ 2 + y ^ 2 - 2 * x * y * z = (x + y) ^ 2 - 2 * x * y * (1 + z) := by ring
    by_cases hxy : 0 ≤ x * y
    · nlinarith [hz.2, sq_nonneg (x - y)]
    · nlinarith [hz.1, sq_nonneg (x + y)]
  rw [S_eq_sinc_sqrt hr]; ring

lemma Iker_symm (n : ℕ) (α β x y : ℝ) : Iker n α β x y = Iker n α β y x := by
  unfold Iker
  refine intervalIntegral.integral_congr fun z _ => ?_
  have : x ^ 2 + y ^ 2 - 2 * x * y * z = y ^ 2 + x ^ 2 - 2 * y * x * z := by ring
  rw [this]

lemma hasDerivAt_Iker_x (n : ℕ) {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (x y : ℝ) :
    HasDerivAt (fun t => Iker n α β t y)
      (∫ z in (-1 : ℝ)..1,
        S1 (x ^ 2 + y ^ 2 - 2 * x * y * z) * (2 * (x - y * z)) *
          (jacobiWeight α β z * jacobiValue n α β z)) x := by
  let w : ℝ → ℝ := fun z => jacobiWeight α β z * jacobiValue n α β z
  have hcontP : Continuous (jacobiValue n α β) := by
    have : jacobiValue n α β = fun z => (jacobiPoly n α β).eval z :=
      funext fun z => (jacobiPoly_eval n α β z).symm
    rw [this]; exact (jacobiPoly n α β).continuous
  have hw_int : IntervalIntegrable w volume (-1) 1 :=
    (intervalIntegrable_jacobiWeight hα hβ).mul_continuousOn hcontP.continuousOn
  have hw_abs : IntervalIntegrable (fun z => |w z|) volume (-1) 1 := hw_int.abs
  have hS_cont : Continuous S := continuous_iff_continuousAt.mpr fun r => (hasDerivAt_S r).continuousAt
  have hS1_cont : Continuous S1 := continuous_iff_continuousAt.mpr fun r => (hasDerivAt_S1 r).continuousAt
  let F : ℝ → ℝ → ℝ := fun t z => S (t ^ 2 + y ^ 2 - 2 * t * y * z) * w z
  let F' : ℝ → ℝ → ℝ := fun t z => S1 (t ^ 2 + y ^ 2 - 2 * t * y * z) * (2 * (t - y * z)) * w z
  let s : Set ℝ := Set.Ioo (x - 1) (x + 1)
  have hs : s ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  -- Uniform bound on |S1(t^2 + y^2 - 2tyz) * 2(t - yz)| on [x-1, x+1] × [-1, 1]
  have hcont_g : Continuous (fun p : ℝ × ℝ =>
      |S1 (p.1 ^ 2 + y ^ 2 - 2 * p.1 * y * p.2) * (2 * (p.1 - y * p.2))|) := by
    fun_prop
  have hcomp : IsCompact (Set.Icc (x - 1) (x + 1) ×ˢ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont_g.continuousOn
  have hM0 : 0 ≤ M := by
    have h0 := hM (x, 0) ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
    exact le_trans (norm_nonneg _) h0
  have hF_meas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (F t) (volume.restrict (Set.uIoc (-1) 1)) := by
    refine Filter.Eventually.of_forall fun t => ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcont_t : Continuous (fun z => S (t ^ 2 + y ^ 2 - 2 * t * y * z)) := by fun_prop
    exact (hw_int.continuousOn_mul hcont_t.continuousOn).1.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F x) volume (-1) 1 := by
    have hcont_x : Continuous (fun z => S (x ^ 2 + y ^ 2 - 2 * x * y * z)) := by fun_prop
    exact hw_int.continuousOn_mul hcont_x.continuousOn
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Set.uIoc (-1) 1)) := by
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcont_x : Continuous (fun z => S1 (x ^ 2 + y ^ 2 - 2 * x * y * z) * (2 * (x - y * z))) := by
      fun_prop
    exact (hw_int.continuousOn_mul hcont_x.continuousOn).1.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, z ∈ Set.uIoc (-1) 1 → ∀ t ∈ s, ‖F' t z‖ ≤ M * |w z| := by
    refine Filter.Eventually.of_forall fun z hz t ht => ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    have hmem : (t, z) ∈ Set.Icc (x - 1) (x + 1) ×ˢ Set.Icc (-1 : ℝ) 1 :=
      ⟨⟨ht.1.le, ht.2.le⟩, ⟨hz.1.le, hz.2⟩⟩
    have hb := hM (t, z) hmem
    rw [Real.norm_eq_abs, abs_abs] at hb
    dsimp [F']
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have hdiff : ∀ᵐ z ∂volume, z ∈ Set.uIoc (-1) 1 → ∀ t ∈ s, HasDerivAt (fun t => F t z) (F' t z) t := by
    refine Filter.Eventually.of_forall fun z _ t _ => ?_
    have hr : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2 - 2 * t * y * z) (2 * (t - y * z)) t := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1) + 0) t :=
        (hasDerivAt_pow 2 t).add (hasDerivAt_const t (y ^ 2))
      have h2 : HasDerivAt (fun t : ℝ => 2 * t * y * z) (2 * 1 * y * z) t :=
        (((hasDerivAt_id t).const_mul 2).mul_const y).mul_const z
      have h3 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2 - 2 * t * y * z)
          (((2 : ℕ) : ℝ) * t ^ (2 - 1) + 0 - 2 * 1 * y * z) t := h1.sub h2
      rwa [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) + 0 - 2 * 1 * y * z = 2 * (t - y * z) by norm_num; ring] at h3
    exact ((hasDerivAt_S _).comp t hr).mul_const (w z)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas hbound (hw_abs.const_mul M) hdiff).2

lemma hasDerivAt_Iker_xx (n : ℕ) {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (x y : ℝ) :
    HasDerivAt (fun t =>
      ∫ z in (-1 : ℝ)..1,
        S1 (t ^ 2 + y ^ 2 - 2 * t * y * z) * (2 * (t - y * z)) *
          (jacobiWeight α β z * jacobiValue n α β z))
      (∫ z in (-1 : ℝ)..1,
        (S2 (x ^ 2 + y ^ 2 - 2 * x * y * z) * (4 * (x - y * z) ^ 2) +
          2 * S1 (x ^ 2 + y ^ 2 - 2 * x * y * z)) *
          (jacobiWeight α β z * jacobiValue n α β z)) x := by
  let w : ℝ → ℝ := fun z => jacobiWeight α β z * jacobiValue n α β z
  have hcontP : Continuous (jacobiValue n α β) := by
    have : jacobiValue n α β = fun z => (jacobiPoly n α β).eval z :=
      funext fun z => (jacobiPoly_eval n α β z).symm
    rw [this]; exact (jacobiPoly n α β).continuous
  have hw_int : IntervalIntegrable w volume (-1) 1 :=
    (intervalIntegrable_jacobiWeight hα hβ).mul_continuousOn hcontP.continuousOn
  have hw_abs : IntervalIntegrable (fun z => |w z|) volume (-1) 1 := hw_int.abs
  have hS1_cont : Continuous S1 := continuous_iff_continuousAt.mpr fun r => (hasDerivAt_S1 r).continuousAt
  have hS2_cont : Continuous S2 := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    set R : ℝ := |r| + 1
    have hRpos : 0 < R := by dsimp [R]; positivity
    have hcont : ContinuousOn S2 (Set.Ioo (-R) R) := by
      refine continuousOn_tsum (fun k => by fun_prop) (summable_S2_bound R hRpos.le) fun k x hx => ?_
      have hxR : |x| ≤ R := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_pow, abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)),
        abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)),
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      have hpow : |x| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg x) hxR k
      have h1 :
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 5).factorial : ℝ) * |x| ^ k ≤
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 5).factorial : ℝ) * R ^ k :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      linarith [show ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 5).factorial : ℝ) * R ^ k =
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * R ^ k / ((2 * k + 5).factorial : ℝ) by ring]
    exact hcont.continuousAt (Ioo_mem_nhds (by dsimp [R]; linarith [neg_abs_le r]) (by dsimp [R]; linarith [le_abs_self r]))
  let F : ℝ → ℝ → ℝ := fun t z => S1 (t ^ 2 + y ^ 2 - 2 * t * y * z) * (2 * (t - y * z)) * w z
  let F' : ℝ → ℝ → ℝ := fun t z =>
    (S2 (t ^ 2 + y ^ 2 - 2 * t * y * z) * (4 * (t - y * z) ^ 2) +
      2 * S1 (t ^ 2 + y ^ 2 - 2 * t * y * z)) * w z
  let s : Set ℝ := Set.Ioo (x - 1) (x + 1)
  have hs : s ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hcont_g : Continuous (fun p : ℝ × ℝ =>
      |S2 (p.1 ^ 2 + y ^ 2 - 2 * p.1 * y * p.2) * (4 * (p.1 - y * p.2) ^ 2) +
        2 * S1 (p.1 ^ 2 + y ^ 2 - 2 * p.1 * y * p.2)|) := by
    fun_prop
  have hcomp : IsCompact (Set.Icc (x - 1) (x + 1) ×ˢ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont_g.continuousOn
  have hF_meas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (F t) (volume.restrict (Set.uIoc (-1) 1)) := by
    refine Filter.Eventually.of_forall fun t => ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcont_t : Continuous (fun z => S1 (t ^ 2 + y ^ 2 - 2 * t * y * z) * (2 * (t - y * z))) := by
      fun_prop
    exact (hw_int.continuousOn_mul hcont_t.continuousOn).1.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F x) volume (-1) 1 := by
    have hcont_x : Continuous (fun z => S1 (x ^ 2 + y ^ 2 - 2 * x * y * z) * (2 * (x - y * z))) := by
      fun_prop
    exact hw_int.continuousOn_mul hcont_x.continuousOn
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Set.uIoc (-1) 1)) := by
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcont_x : Continuous (fun z =>
        S2 (x ^ 2 + y ^ 2 - 2 * x * y * z) * (4 * (x - y * z) ^ 2) +
          2 * S1 (x ^ 2 + y ^ 2 - 2 * x * y * z)) := by fun_prop
    exact (hw_int.continuousOn_mul hcont_x.continuousOn).1.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, z ∈ Set.uIoc (-1) 1 → ∀ t ∈ s, ‖F' t z‖ ≤ M * |w z| := by
    refine Filter.Eventually.of_forall fun z hz t ht => ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    have hb := hM (t, z) ⟨⟨ht.1.le, ht.2.le⟩, ⟨hz.1.le, hz.2⟩⟩
    rw [Real.norm_eq_abs, abs_abs] at hb
    dsimp [F']
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have hdiff : ∀ᵐ z ∂volume, z ∈ Set.uIoc (-1) 1 → ∀ t ∈ s, HasDerivAt (fun t => F t z) (F' t z) t := by
    refine Filter.Eventually.of_forall fun z _ t _ => ?_
    have hr : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2 - 2 * t * y * z) (2 * (t - y * z)) t := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1) + 0) t :=
        (hasDerivAt_pow 2 t).add (hasDerivAt_const t (y ^ 2))
      have h2 : HasDerivAt (fun t : ℝ => 2 * t * y * z) (2 * 1 * y * z) t :=
        (((hasDerivAt_id t).const_mul 2).mul_const y).mul_const z
      have h3 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2 - 2 * t * y * z)
          (((2 : ℕ) : ℝ) * t ^ (2 - 1) + 0 - 2 * 1 * y * z) t := h1.sub h2
      rwa [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) + 0 - 2 * 1 * y * z = 2 * (t - y * z) by norm_num; ring] at h3
    have hlin : HasDerivAt (fun t : ℝ => 2 * (t - y * z)) 2 t := by
      have h := ((hasDerivAt_id t).sub (hasDerivAt_const t (y * z))).const_mul 2
      simpa using h
    have hprod := (((hasDerivAt_S1 _).comp t hr).mul hlin).mul_const (w z)
    have hprod' : HasDerivAt (fun t => F t z)
        ((S2 (t ^ 2 + y ^ 2 - 2 * t * y * z) * (2 * (t - y * z)) * (2 * (t - y * z)) +
          S1 (t ^ 2 + y ^ 2 - 2 * t * y * z) * 2) * w z) t := hprod
    have hEq : (S2 (t ^ 2 + y ^ 2 - 2 * t * y * z) * (2 * (t - y * z)) * (2 * (t - y * z)) +
        S1 (t ^ 2 + y ^ 2 - 2 * t * y * z) * 2) * w z = F' t z := by
      dsimp [F']; ring
    rwa [hEq] at hprod'
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas hbound (hw_abs.const_mul M) hdiff).2

/-- The spherical Bessel radial operator `L h x = x^2 h'' x + 2 x h' x + x^2 h x`. -/
noncomputable def Lrad (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ 2 * deriv (deriv h) x + 2 * x * deriv h x + x ^ 2 * h x

lemma Lrad_Iker_eq (n : ℕ) {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (x y : ℝ) :
    Lrad (fun t => Iker n α β t y) x =
      ∫ z in (-1 : ℝ)..1,
        (-4 * x ^ 2 * y ^ 2 * (1 - z ^ 2) * S2 (x ^ 2 + y ^ 2 - 2 * x * y * z) -
          4 * x * y * z * S1 (x ^ 2 + y ^ 2 - 2 * x * y * z)) *
          (jacobiWeight α β z * jacobiValue n α β z) := by
  let w : ℝ → ℝ := fun z => jacobiWeight α β z * jacobiValue n α β z
  have hcontP : Continuous (jacobiValue n α β) := by
    have : jacobiValue n α β = fun z => (jacobiPoly n α β).eval z :=
      funext fun z => (jacobiPoly_eval n α β z).symm
    rw [this]; exact (jacobiPoly n α β).continuous
  have hw_int : IntervalIntegrable w volume (-1) 1 :=
    (intervalIntegrable_jacobiWeight hα hβ).mul_continuousOn hcontP.continuousOn
  have hS_cont : Continuous S := continuous_iff_continuousAt.mpr fun r => (hasDerivAt_S r).continuousAt
  have hS1_cont : Continuous S1 := continuous_iff_continuousAt.mpr fun r => (hasDerivAt_S1 r).continuousAt
  have hS2_cont : Continuous S2 := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    set R : ℝ := |r| + 1
    have hRpos : 0 < R := by dsimp [R]; positivity
    have hcont : ContinuousOn S2 (Set.Ioo (-R) R) := by
      refine continuousOn_tsum (fun k => by fun_prop) (summable_S2_bound R hRpos.le) fun k u hu => ?_
      have huR : |u| ≤ R := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_pow, abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)),
        abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)),
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      have hpow : |u| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg u) huR k
      have h1 :
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 5).factorial : ℝ) * |u| ^ k ≤
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 5).factorial : ℝ) * R ^ k :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      linarith [show ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 5).factorial : ℝ) * R ^ k =
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * R ^ k / ((2 * k + 5).factorial : ℝ) by ring]
    exact hcont.continuousAt (Ioo_mem_nhds (by dsimp [R]; linarith [neg_abs_le r]) (by dsimp [R]; linarith [le_abs_self r]))
  have hd1_fn : deriv (fun t => Iker n α β t y) = fun t =>
      ∫ z in (-1 : ℝ)..1, S1 (t ^ 2 + y ^ 2 - 2 * t * y * z) * (2 * (t - y * z)) * w z := by
    funext t
    exact (hasDerivAt_Iker_x n hα hβ t y).deriv
  have hd1 : deriv (fun t => Iker n α β t y) x =
      ∫ z in (-1 : ℝ)..1, S1 (x ^ 2 + y ^ 2 - 2 * x * y * z) * (2 * (x - y * z)) * w z :=
    congrFun hd1_fn x
  have hd2 : deriv (deriv (fun t => Iker n α β t y)) x =
      ∫ z in (-1 : ℝ)..1,
        (S2 (x ^ 2 + y ^ 2 - 2 * x * y * z) * (4 * (x - y * z) ^ 2) +
          2 * S1 (x ^ 2 + y ^ 2 - 2 * x * y * z)) * w z := by
    rw [hd1_fn]
    exact (hasDerivAt_Iker_xx n hα hβ x y).deriv
  unfold Lrad
  rw [hd1, hd2]
  unfold Iker
  have hi2 : IntervalIntegrable (fun z =>
      (S2 (x ^ 2 + y ^ 2 - 2 * x * y * z) * (4 * (x - y * z) ^ 2) +
        2 * S1 (x ^ 2 + y ^ 2 - 2 * x * y * z)) * w z) volume (-1) 1 :=
    hw_int.continuousOn_mul (by fun_prop : Continuous fun z => _).continuousOn
  have hi1 : IntervalIntegrable (fun z =>
      S1 (x ^ 2 + y ^ 2 - 2 * x * y * z) * (2 * (x - y * z)) * w z) volume (-1) 1 :=
    hw_int.continuousOn_mul (by fun_prop : Continuous fun z => _).continuousOn
  have hi0 : IntervalIntegrable (fun z =>
      S (x ^ 2 + y ^ 2 - 2 * x * y * z) * w z) volume (-1) 1 :=
    hw_int.continuousOn_mul (by fun_prop : Continuous fun z => _).continuousOn
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi2.const_mul _) (hi1.const_mul _),
    ← intervalIntegral.integral_add ((hi2.const_mul _).add (hi1.const_mul _)) (hi0.const_mul _)]
  refine intervalIntegral.integral_congr fun z _ => ?_
  have hode := S_ode (x ^ 2 + y ^ 2 - 2 * x * y * z)
  have hcomb :
      x ^ 2 * ((S2 (x ^ 2 + y ^ 2 - 2 * x * y * z) * (4 * (x - y * z) ^ 2) +
        2 * S1 (x ^ 2 + y ^ 2 - 2 * x * y * z)) * w z) +
      2 * x * (S1 (x ^ 2 + y ^ 2 - 2 * x * y * z) * (2 * (x - y * z)) * w z) +
      x ^ 2 * (S (x ^ 2 + y ^ 2 - 2 * x * y * z) * w z) -
      (-4 * x ^ 2 * y ^ 2 * (1 - z ^ 2) * S2 (x ^ 2 + y ^ 2 - 2 * x * y * z) -
        4 * x * y * z * S1 (x ^ 2 + y ^ 2 - 2 * x * y * z)) * w z =
      x ^ 2 * w z *
        (4 * (x ^ 2 + y ^ 2 - 2 * x * y * z) * S2 (x ^ 2 + y ^ 2 - 2 * x * y * z) +
          6 * S1 (x ^ 2 + y ^ 2 - 2 * x * y * z) + S (x ^ 2 + y ^ 2 - 2 * x * y * z)) := by
    ring
  rw [hode, mul_zero] at hcomb
  linarith

lemma Lrad_Iker_symm (n : ℕ) {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (x y : ℝ) :
    Lrad (fun t => Iker n α β t y) x = Lrad (fun s => Iker n α β x s) y := by
  have h1 : (fun s => Iker n α β x s) = (fun s => Iker n α β s x) :=
    funext fun s => Iker_symm n α β x s
  rw [h1, Lrad_Iker_eq n hα hβ x y, Lrad_Iker_eq n hα hβ y x]
  refine intervalIntegral.integral_congr fun z _ => ?_
  have harg : x ^ 2 + y ^ 2 - 2 * x * y * z = y ^ 2 + x ^ 2 - 2 * y * x * z := by ring
  rw [harg]
  ring

/-! ### Part 4: Power series at `y = x` and moment recurrences -/

lemma power_series_zero_coeff {c : ℕ → ℝ} (hsum : ∀ t : ℝ, 0 ≤ t → Summable fun k => c k * t ^ k)
    (hzero : ∀ t : ℝ, 0 < t → (∑' k : ℕ, c k * t ^ k) = 0) :
    ∀ k : ℕ, c k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hshift : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c (k + m) * t ^ m) = 0 := by
      intro t ht
      have h1 : (∑' j : ℕ, c j * t ^ j) = ∑' m : ℕ, c (k + m) * t ^ (k + m) := by
        rw [← (hsum t ht.le).sum_add_tsum_nat_add k]
        have hfin : ∑ j ∈ Finset.range k, c j * t ^ j = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [ih j (Finset.mem_range.mp hj), zero_mul]
        rw [hfin, zero_add]
        refine tsum_congr fun m => by rw [add_comm]
      have h2 : (∑' m : ℕ, c (k + m) * t ^ (k + m)) = t ^ k * ∑' m : ℕ, c (k + m) * t ^ m := by
        rw [← tsum_mul_left]
        congr 1; funext m; rw [pow_add]; ring
      have h0 := hzero t ht
      rw [h1, h2] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k ht.ne')
    -- Take t → 0⁺! Compare with bound on [0, 1]
    have hsum1 : Summable fun m : ℕ => |c (k + m)| := by
      have h2 : Summable fun j : ℕ => c j * (2 : ℝ) ^ j := hsum 2 (by norm_num)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h2.tendsto_atTop_zero 1 zero_lt_one
      have htail : Summable fun m : ℕ => |c (k + (m + N))| := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
          (summable_geometric_two.comp_injective (add_right_injective (k + N)))
        have h1 : |c (k + (m + N)) * (2 : ℝ) ^ (k + (m + N))| ≤ 1 := by
          have := (hN (k + (m + N)) (by omega)).le
          simpa [Real.dist_eq] using this
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + (m + N)))] at h1
        have hpos : (0 : ℝ) < 2 ^ (k + (m + N)) := by positivity
        have hdiv : |c (k + (m + N))| ≤ (1 / 2 : ℝ) ^ (k + (m + N)) := by
          rw [one_div_pow, le_div_iff₀ hpos]
          linarith
        have hidx : k + (m + N) = k + N + m := by omega
        simpa [Function.comp_apply, hidx, add_comm m (k + N)] using hdiv
      rwa [← summable_nat_add_iff N]
    have hcont : ContinuousOn (fun t : ℝ => ∑' m : ℕ, c (k + m) * t ^ m) (Set.Icc 0 1) := by
      refine continuousOn_tsum (fun m => by fun_prop) hsum1 fun m t ht => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)
    have hseq_tend : Tendsto (fun r : ℕ => (1 : ℝ) / ((r + 2 : ℕ) : ℝ)) atTop (𝓝[Set.Icc 0 1] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun r => ⟨by positivity, by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ r + 2)⟩⟩
      have heq : (fun r : ℕ => (1 : ℝ) / ((r + 2 : ℕ) : ℝ)) =
          (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun r => r + 1) := by
        funext r; simp only [Function.comp_apply]; push_cast; ring
      rw [heq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hval1 : Tendsto (fun r : ℕ => ∑' m : ℕ, c (k + m) * ((1 : ℝ) / ((r + 2 : ℕ) : ℝ)) ^ m)
        atTop (𝓝 (∑' m : ℕ, c (k + m) * (0 : ℝ) ^ m)) :=
      (hcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hseq_tend
    have hval2 : Tendsto (fun r : ℕ => ∑' m : ℕ, c (k + m) * ((1 : ℝ) / ((r + 2 : ℕ) : ℝ)) ^ m)
        atTop (𝓝 0) := by
      have heq : (fun r : ℕ => ∑' m : ℕ, c (k + m) * ((1 : ℝ) / ((r + 2 : ℕ) : ℝ)) ^ m) = fun _ => 0 :=
        funext fun r => hshift _ (by positivity)
      rw [heq]; exact tendsto_const_nhds
    have h0eq : (∑' m : ℕ, c (k + m) * (0 : ℝ) ^ m) = 0 := tendsto_nhds_unique hval1 hval2
    rw [tsum_eq_single 0 (fun m hm => by simp [zero_pow hm])] at h0eq
    simpa using h0eq

lemma integral_tsum_pow_one_sub {w : ℝ → ℝ} (hw : IntervalIntegrable w volume (-1) 1)
    (c : ℕ → ℝ) (hcb : Summable fun k : ℕ => |c k| * (2 : ℝ) ^ k) :
    (∫ z in (-1 : ℝ)..1, (∑' k : ℕ, c k * (1 - z) ^ k) * w z) =
      ∑' k : ℕ, c k * ∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z := by
  have h1 :
      (∫ z in (-1 : ℝ)..1, (∑' k : ℕ, c k * (1 - z) ^ k) * w z) =
        ∫ z in (-1 : ℝ)..1, ∑' k : ℕ, c k * (1 - z) ^ k * w z := by
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [← tsum_mul_right]
  rw [h1]
  have hint_k : ∀ k : ℕ, IntervalIntegrable (fun z => c k * (1 - z) ^ k * w z) volume (-1) 1 := by
    intro k
    have hcont : Continuous fun z : ℝ => c k * (1 - z) ^ k := by fun_prop
    exact hw.continuousOn_mul hcont.continuousOn
  have hsum_int : Summable fun k : ℕ => ∫ z in (-1 : ℝ)..1, ‖c k * (1 - z) ^ k * w z‖ := by
    set W := ∫ z in (-1 : ℝ)..1, |w z|
    have hW0 : 0 ≤ W := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _
    refine Summable.of_nonneg_of_le (fun k => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => norm_nonneg _)
      (fun k => ?_) (hcb.mul_right W)
    have hle : (∫ z in (-1 : ℝ)..1, ‖c k * (1 - z) ^ k * w z‖) ≤
        ∫ z in (-1 : ℝ)..1, |c k| * (2 : ℝ) ^ k * |w z| := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hint_k k).norm (hw.abs.const_mul _)
      intro z hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      have h1z : |1 - z| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
      have hpow : |1 - z| ^ k ≤ 2 ^ k := pow_le_pow_left₀ (abs_nonneg _) h1z k
      have : |c k| * |1 - z| ^ k ≤ |c k| * 2 ^ k := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    rwa [intervalIntegral.integral_const_mul] at hle
  -- Use integral_tsum on volume.restrict (Set.Ioc (-1) 1)
  have heq_int : ∀ f : ℝ → ℝ, (∫ z in (-1 : ℝ)..1, f z) = ∫ z in Set.Ioc (-1 : ℝ) 1, f z :=
    fun f => intervalIntegral.integral_of_le (by norm_num)
  simp_rw [heq_int]
  rw [MeasureTheory.integral_tsum]
  · congr 1; funext k
    simp_rw [mul_assoc]
    rw [MeasureTheory.integral_const_mul]
  · intro k
    exact (hint_k k).1.aestronglyMeasurable
  · rw [← lt_top_iff_ne_top]
    have hlt : ∑' k : ℕ, ∫⁻ z in Set.Ioc (-1 : ℝ) 1, ‖c k * (1 - z) ^ k * w z‖ₑ < ⊤ := by
      have hconv : ∀ k : ℕ,
          (∫⁻ z in Set.Ioc (-1 : ℝ) 1, ‖c k * (1 - z) ^ k * w z‖ₑ) =
            ENNReal.ofReal (∫ z in (-1 : ℝ)..1, ‖c k * (1 - z) ^ k * w z‖) := by
        intro k
        rw [heq_int, ← ofReal_integral_norm_eq_lintegral_enorm (hint_k k).1]
      simp_rw [hconv]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => norm_nonneg _) hsum_int]
      exact ENNReal.ofReal_lt_top
    exact hlt

/-! ### Part 5: Beta-type integration by parts for `a_k` and `b_k` -/

lemma ibp_moment_one_sub {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (Q : ℝ[X]) (k : ℕ) (hk : 2 ≤ k) :
    -2 * ((k : ℝ) + α) * (∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * jacobiWeight α β z * Q.eval z) +
      ((k : ℝ) + α + β + 1) * (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * jacobiWeight α β z * Q.eval z) +
      (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * (1 + z) * jacobiWeight α β z * Q.derivative.eval z) = 0 := by
  let h : ℝ → ℝ := fun z => (1 - z) ^ ((k : ℝ) + α) * (1 + z) ^ (β + 1) * Q.eval z
  let h' : ℝ → ℝ := fun z =>
    (-2 * ((k : ℝ) + α) * ((1 - z) ^ (k - 1) * jacobiWeight α β z * Q.eval z)) +
      (((k : ℝ) + α + β + 1) * ((1 - z) ^ k * jacobiWeight α β z * Q.eval z)) +
      ((1 - z) ^ k * (1 + z) * jacobiWeight α β z * Q.derivative.eval z)
  have hka_pos : 0 < (k : ℝ) + α := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hb1_pos : 0 < β + 1 := by linarith
  have hcont : ContinuousOn h (Set.Icc (-1) 1) := by
    intro z hz
    have h1 : ContinuousAt (fun z : ℝ => (1 - z) ^ ((k : ℝ) + α)) z :=
      (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inr hka_pos.le)
    have h2 : ContinuousAt (fun z : ℝ => (1 + z) ^ (β + 1)) z :=
      (continuous_const.add continuous_id).continuousAt.rpow_const (Or.inr hb1_pos.le)
    exact ((h1.mul h2).mul Q.continuous.continuousAt).continuousWithinAt
  have hderiv : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt h (h' z) z := by
    intro z hz
    have h1z : 0 < 1 - z := by linarith [hz.2]
    have h2z : 0 < 1 + z := by linarith [hz.1]
    have hd1 : HasDerivAt (fun t : ℝ => (1 - t) ^ ((k : ℝ) + α))
        (-((k : ℝ) + α) * (1 - z) ^ ((k : ℝ) + α - 1)) z := by
      have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := (hasDerivAt_id z).const_sub 1
      have hr := (Real.hasDerivAt_rpow_const (p := (k : ℝ) + α) (Or.inl h1z.ne')).comp z hlin
      rwa [show ((k : ℝ) + α) * (1 - z) ^ ((k : ℝ) + α - 1) * (-1) =
        -((k : ℝ) + α) * (1 - z) ^ ((k : ℝ) + α - 1) by ring] at hr
    have hd2 : HasDerivAt (fun t : ℝ => (1 + t) ^ (β + 1))
        ((β + 1) * (1 + z) ^ β) z := by
      have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 z := (hasDerivAt_id z).const_add 1
      have hr := (Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl h2z.ne')).comp z hlin
      rwa [show (β + 1) * (1 + z) ^ (β + 1 - 1) * 1 = (β + 1) * (1 + z) ^ β by
        rw [add_sub_cancel_right, mul_one]] at hr
    have hdQ : HasDerivAt (fun t : ℝ => Q.eval t) (Q.derivative.eval z) z := Q.hasDerivAt z
    have hd := (hd1.mul hd2).mul hdQ
    have hpow_k : (1 - z) ^ ((k : ℝ) + α) = (1 - z) ^ k * (1 - z) ^ α := by
      rw [Real.rpow_add h1z, Real.rpow_natCast]
    have hpow_km1 : (1 - z) ^ ((k : ℝ) + α - 1) = (1 - z) ^ (k - 1) * (1 - z) ^ α := by
      have heq : (k : ℝ) + α - 1 = ((k - 1 : ℕ) : ℝ) + α := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
      rw [heq, Real.rpow_add h1z, Real.rpow_natCast]
    have hpow_b1 : (1 + z) ^ (β + 1) = (1 + z) * (1 + z) ^ β := by
      rw [Real.rpow_add h2z, Real.rpow_one, mul_comm]
    have hpow_succ : (1 - z) ^ k = (1 - z) ^ (k - 1) * (1 - z) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    have hd_eq :
        (-((k : ℝ) + α) * (1 - z) ^ ((k : ℝ) + α - 1) * (1 + z) ^ (β + 1) +
          (1 - z) ^ ((k : ℝ) + α) * ((β + 1) * (1 + z) ^ β)) * Q.eval z +
        (1 - z) ^ ((k : ℝ) + α) * (1 + z) ^ (β + 1) * Q.derivative.eval z = h' z := by
      dsimp only [h', jacobiWeight]
      simp only [show ∀ a b : ℝ, Real.rpow a b = a ^ b from fun _ _ => rfl]
      rw [hpow_k, hpow_km1, hpow_b1, hpow_succ]
      ring
    have hd' : HasDerivAt h
        ((-((k : ℝ) + α) * (1 - z) ^ ((k : ℝ) + α - 1) * (1 + z) ^ (β + 1) +
          (1 - z) ^ ((k : ℝ) + α) * ((β + 1) * (1 + z) ^ β)) * Q.eval z +
        (1 - z) ^ ((k : ℝ) + α) * (1 + z) ^ (β + 1) * Q.derivative.eval z) z := hd
    rwa [hd_eq] at hd'
  have hw := intervalIntegrable_jacobiWeight hα hβ
  have hi1 : IntervalIntegrable (fun z => (1 - z) ^ (k - 1) * jacobiWeight α β z * Q.eval z) volume (-1) 1 := by
    have : (fun z => (1 - z) ^ (k - 1) * jacobiWeight α β z * Q.eval z) =
        fun z => jacobiWeight α β z * ((1 - z) ^ (k - 1) * Q.eval z) := by funext z; ring
    rw [this]; exact hw.mul_continuousOn (by fun_prop : Continuous fun z => _).continuousOn
  have hi2 : IntervalIntegrable (fun z => (1 - z) ^ k * jacobiWeight α β z * Q.eval z) volume (-1) 1 := by
    have : (fun z => (1 - z) ^ k * jacobiWeight α β z * Q.eval z) =
        fun z => jacobiWeight α β z * ((1 - z) ^ k * Q.eval z) := by funext z; ring
    rw [this]; exact hw.mul_continuousOn (by fun_prop : Continuous fun z => _).continuousOn
  have hi3 : IntervalIntegrable (fun z => (1 - z) ^ k * (1 + z) * jacobiWeight α β z * Q.derivative.eval z) volume (-1) 1 := by
    have : (fun z => (1 - z) ^ k * (1 + z) * jacobiWeight α β z * Q.derivative.eval z) =
        fun z => jacobiWeight α β z * ((1 - z) ^ k * (1 + z) * Q.derivative.eval z) := by funext z; ring
    rw [this]; exact hw.mul_continuousOn (by fun_prop : Continuous fun z => _).continuousOn
  have hint_h' : IntervalIntegrable h' volume (-1) 1 :=
    ((hi1.const_mul _).add (hi2.const_mul _)).add hi3
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hcont hderiv hint_h'
  have hh1 : h 1 = 0 := by
    dsimp [h]; rw [sub_self, Real.zero_rpow hka_pos.ne']; ring
  have hhm1 : h (-1) = 0 := by
    dsimp [h]; rw [show (1 : ℝ) + -1 = 0 by ring, Real.zero_rpow hb1_pos.ne']; ring
  rw [hh1, hhm1, sub_zero] at hftc
  dsimp only [h'] at hftc
  rw [intervalIntegral.integral_add ((hi1.const_mul _).add (hi2.const_mul _)) hi3,
    intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  exact hftc

lemma beta_from_recurrence {α β lam : ℝ} (hα : -1 < α) (hβ : -1 < β) (Q : ℝ[X])
    (hQneg1 : Q.eval (-1) ≠ 0)
    (hrec : ∀ k : ℕ, 1 ≤ k →
      2 * (k : ℝ) ^ 2 * (∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * jacobiWeight α β z * Q.eval z) =
        ((k : ℝ) * ((k : ℝ) + 1) - lam) *
          (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * jacobiWeight α β z * Q.eval z)) :
    β = 0 := by
  let J : ℕ → ℝ := fun k => ∫ z in (-1 : ℝ)..1, (1 - z) ^ k * jacobiWeight α β z
  let J1 : ℕ → ℝ := fun k => ∫ z in (-1 : ℝ)..1, (1 - z) ^ k * (1 + z) * jacobiWeight α β z
  let a : ℕ → ℝ := fun k => ∫ z in (-1 : ℝ)..1, (1 - z) ^ k * jacobiWeight α β z * Q.eval z
  have hw := intervalIntegrable_jacobiWeight hα hβ
  have hJ_pos : ∀ k : ℕ, 0 < J k := by
    intro k
    have hi : IntervalIntegrable (fun z => (1 - z) ^ k * jacobiWeight α β z) volume (-1) 1 :=
      hw.continuousOn_mul (by fun_prop : Continuous fun z : ℝ => (1 - z) ^ k).continuousOn
    have hi1 : IntervalIntegrable (fun z => (1 - z) ^ k * jacobiWeight α β z) volume (-1) 0 :=
      hi.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; norm_num))
    have hi2 : IntervalIntegrable (fun z => (1 - z) ^ k * jacobiWeight α β z) volume 0 1 :=
      hi.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; norm_num) (by simp))
    dsimp [J]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hge2 : 0 ≤ ∫ z in (0 : ℝ)..1, (1 - z) ^ k * jacobiWeight α β z :=
      intervalIntegral.integral_nonneg (by norm_num) fun z hz =>
        mul_nonneg (pow_nonneg (by linarith [hz.2]) k) (jacobiWeight_nonneg (by linarith [hz.1]) hz.2)
    have hge1 : 0 < ∫ z in (-1 : ℝ)..0, (1 - z) ^ k * jacobiWeight α β z := by
      have hi1a : IntervalIntegrable (fun z => (1 - z) ^ k * jacobiWeight α β z) volume (-1) (-1 / 2) :=
        hi1.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; norm_num))
      have hi1b : IntervalIntegrable (fun z => (1 - z) ^ k * jacobiWeight α β z) volume (-1 / 2) 0 :=
        hi1.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; norm_num) (by simp))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1a hi1b]
      have ha0 : 0 ≤ ∫ z in (-1 : ℝ)..(-1 / 2), (1 - z) ^ k * jacobiWeight α β z :=
        intervalIntegral.integral_nonneg (by norm_num) fun z hz =>
          mul_nonneg (pow_nonneg (by linarith [hz.2]) k) (jacobiWeight_nonneg hz.1 (by linarith [hz.2]))
      have hcont_b : ContinuousOn (fun z : ℝ => (1 - z) ^ k * jacobiWeight α β z) (Set.Icc (-1 / 2) 0) := by
        intro z hz
        have h1 : 0 < 1 - z := by linarith [hz.2]
        have h2 : 0 < 1 + z := by linarith [hz.1]
        have hw' : ContinuousAt (jacobiWeight α β) z :=
          ((continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inl h1.ne')).mul
            ((continuous_const.add continuous_id).continuousAt.rpow_const (Or.inl h2.ne'))
        exact ((((continuous_const.sub continuous_id).pow k).continuousAt).mul hw').continuousWithinAt
      obtain ⟨z0, hz0_mem, hz0_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ hcont_b
      have heps : 0 < (1 - z0) ^ k * jacobiWeight α β z0 :=
        mul_pos (pow_pos (by linarith [hz0_mem.2]) k) (jacobiWeight_pos (by linarith [hz0_mem.1]) (by linarith [hz0_mem.2]))
      have hle := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        intervalIntegrable_const hi1b (fun z hz => hz0_min hz)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    linarith
  -- IBP for Q = 1 gives 2(k+α) J(k-1) = (k+α+β+1) J(k) for k ≥ 2
  have hJ_rec : ∀ k : ℕ, 2 ≤ k → 2 * ((k : ℝ) + α) * J (k - 1) = ((k : ℝ) + α + β + 1) * J k := by
    intro k hk
    have h := ibp_moment_one_sub hα hβ 1 k hk
    simp only [Polynomial.eval_one, mul_one, Polynomial.derivative_one, Polynomial.eval_zero,
      mul_zero, intervalIntegral.integral_zero, add_zero] at h
    linarith
  -- J1 k = 2 * J k - J (k + 1) = 2 * (β + 1) / (k + 1 + α + β + 1) * J k for k ≥ 1
  have hJ1_eq : ∀ k : ℕ, 1 ≤ k →
      J1 k = 2 * (β + 1) / ((k : ℝ) + α + β + 2) * J k := by
    intro k hk
    have h1 : J1 k = 2 * J k - J (k + 1) := by
      dsimp [J1, J]
      have hi0 : IntervalIntegrable (fun z => (1 - z) ^ k * jacobiWeight α β z) volume (-1) 1 :=
        hw.continuousOn_mul (by fun_prop : Continuous fun z : ℝ => (1 - z) ^ k).continuousOn
      have hi1 : IntervalIntegrable (fun z => (1 - z) ^ (k + 1) * jacobiWeight α β z) volume (-1) 1 :=
        hw.continuousOn_mul (by fun_prop : Continuous fun z : ℝ => (1 - z) ^ (k + 1)).continuousOn
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi0.const_mul 2) hi1]
      refine intervalIntegral.integral_congr fun z _ => ?_
      rw [pow_succ]; ring
    have hr := hJ_rec (k + 1) (by omega)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hr
    have hden : (k : ℝ) + α + β + 2 ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hJsucc : J (k + 1) = 2 * ((k : ℝ) + 1 + α) / ((k : ℝ) + α + β + 2) * J k := by
      field_simp [hden]; linarith
    rw [h1, hJsucc]
    field_simp [hden]; ring
  -- Write Q = C (Q.eval (-1)) + (X + 1) * R
  obtain ⟨R, hR⟩ : ∃ R : ℝ[X], Q - C (Q.eval (-1)) = (X + 1) * R := by
    have hroot : (Q - C (Q.eval (-1))).IsRoot (-1) := by simp [Polynomial.IsRoot]
    rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨R, hR⟩
    exact ⟨R, by simpa [sub_neg_eq_add] using hR⟩
  have hQ_decomp : ∀ z : ℝ, Q.eval z = Q.eval (-1) + (1 + z) * R.eval z := by
    intro z
    have := congrArg (Polynomial.eval z) hR
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] at this
    linarith
  obtain ⟨MR, hMR⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun z => |R.eval z|) (by fun_prop : Continuous fun z => |R.eval z|).continuousOn
  have hMR0 : 0 ≤ MR := le_trans (norm_nonneg _) (hMR 0 ⟨by norm_num, by norm_num⟩)
  obtain ⟨MQ', hMQ'⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun z => |Q.derivative.eval z|) (by fun_prop : Continuous fun z => |Q.derivative.eval z|).continuousOn
  have hMQ'0 : 0 ≤ MQ' := le_trans (norm_nonneg _) (hMQ' 0 ⟨by norm_num, by norm_num⟩)
  have ha_approx : ∀ k : ℕ, 1 ≤ k →
      |a k - Q.eval (-1) * J k| ≤ MR * J1 k := by
    intro k _
    have hi_a : IntervalIntegrable (fun z => (1 - z) ^ k * jacobiWeight α β z * Q.eval z) volume (-1) 1 := by
      have : (fun z => (1 - z) ^ k * jacobiWeight α β z * Q.eval z) =
          fun z => jacobiWeight α β z * ((1 - z) ^ k * Q.eval z) := by funext z; ring
      rw [this]; exact hw.mul_continuousOn (by fun_prop : Continuous fun z => _).continuousOn
    have hi_J : IntervalIntegrable (fun z => (1 - z) ^ k * jacobiWeight α β z) volume (-1) 1 :=
      hw.continuousOn_mul (by fun_prop : Continuous fun z : ℝ => (1 - z) ^ k).continuousOn
    have hi_J1 : IntervalIntegrable (fun z => (1 - z) ^ k * (1 + z) * jacobiWeight α β z) volume (-1) 1 :=
      hw.continuousOn_mul (by fun_prop : Continuous fun z : ℝ => (1 - z) ^ k * (1 + z)).continuousOn
    have hdiff_eq : a k - Q.eval (-1) * J k =
        ∫ z in (-1 : ℝ)..1, (1 - z) ^ k * (1 + z) * jacobiWeight α β z * R.eval z := by
      dsimp [a, J]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_a (hi_J.const_mul _)]
      refine intervalIntegral.integral_congr fun z _ => ?_
      rw [hQ_decomp z]; ring
    rw [hdiff_eq]
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := (-1 : ℝ)) (b := 1) (by norm_num)
      (f := fun z => (1 - z) ^ k * (1 + z) * jacobiWeight α β z * R.eval z)
    refine hle.trans ?_
    dsimp [J1]
    rw [← intervalIntegral.integral_const_mul]
    have hi_abs : IntervalIntegrable (fun z => |(1 - z) ^ k * (1 + z) * jacobiWeight α β z * R.eval z|) volume (-1) 1 := by
      have hi_raw : IntervalIntegrable (fun z => (1 - z) ^ k * (1 + z) * jacobiWeight α β z * R.eval z) volume (-1) 1 := by
        have : (fun z => (1 - z) ^ k * (1 + z) * jacobiWeight α β z * R.eval z) =
            fun z => jacobiWeight α β z * ((1 - z) ^ k * (1 + z) * R.eval z) := by funext z; ring
        rw [this]; exact hw.mul_continuousOn (by fun_prop : Continuous fun z => _).continuousOn
      exact hi_raw.abs
    apply intervalIntegral.integral_mono_on (by norm_num) hi_abs (hi_J1.const_mul MR)
    intro z hz
    have hnn : 0 ≤ (1 - z) ^ k * (1 + z) * jacobiWeight α β z :=
      mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hz.2]) k) (by linarith [hz.1]))
        (jacobiWeight_nonneg hz.1 hz.2)
    rw [abs_mul, abs_of_nonneg hnn]
    have hb := hMR z hz
    rw [Real.norm_eq_abs, abs_abs] at hb
    nlinarith
  -- Similarly bound the derivative term in IBP by MQ' * J1 k
  have hrem_bound : ∀ k : ℕ,
      |∫ z in (-1 : ℝ)..1, (1 - z) ^ k * (1 + z) * jacobiWeight α β z * Q.derivative.eval z| ≤
        MQ' * J1 k := by
    intro k
    have hi_J1 : IntervalIntegrable (fun z => (1 - z) ^ k * (1 + z) * jacobiWeight α β z) volume (-1) 1 :=
      hw.continuousOn_mul (by fun_prop : Continuous fun z : ℝ => (1 - z) ^ k * (1 + z)).continuousOn
    have hi_rem : IntervalIntegrable (fun z =>
        (1 - z) ^ k * (1 + z) * jacobiWeight α β z * Q.derivative.eval z) volume (-1) 1 := by
      have : (fun z => (1 - z) ^ k * (1 + z) * jacobiWeight α β z * Q.derivative.eval z) =
          fun z => jacobiWeight α β z * ((1 - z) ^ k * (1 + z) * Q.derivative.eval z) := by funext z; ring
      rw [this]; exact hw.mul_continuousOn (by fun_prop : Continuous fun z => _).continuousOn
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    dsimp [J1]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num) hi_rem.abs (hi_J1.const_mul MQ')
    intro z hz
    have hnn : 0 ≤ (1 - z) ^ k * (1 + z) * jacobiWeight α β z :=
      mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hz.2]) k) (by linarith [hz.1]))
        (jacobiWeight_nonneg hz.1 hz.2)
    rw [abs_mul, abs_of_nonneg hnn]
    have hb := hMQ' z hz
    rw [Real.norm_eq_abs, abs_abs] at hb
    nlinarith
  -- Now combine IBP + recurrence for large k and send k → ∞!
  have hlim_a_div_J : Tendsto (fun k : ℕ => a k / J k) atTop (𝓝 (Q.eval (-1))) := by
    have hbound : ∀ᶠ k : ℕ in atTop,
        |a k / J k - Q.eval (-1)| ≤ MR * (2 * (β + 1) / ((k : ℝ) + α + β + 2)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hJp : 0 < J k := hJ_pos k
      have h1 : a k / J k - Q.eval (-1) = (a k - Q.eval (-1) * J k) / J k := by
        field_simp [hJp.ne']
      rw [h1, abs_div, abs_of_pos hJp, div_le_iff₀ hJp]
      have ha := ha_approx k hk
      rw [hJ1_eq k hk] at ha
      linarith
    have hzero : Tendsto (fun k : ℕ => MR * (2 * (β + 1) / ((k : ℝ) + α + β + 2))) atTop (𝓝 0) := by
      have hden : Tendsto (fun k : ℕ => (k : ℝ) + (α + β + 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun k : ℕ => (2 * (β + 1)) / ((k : ℝ) + (α + β + 2))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa [add_assoc] using hinv.const_mul MR
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbound hzero)
  have hlim_rem : Tendsto (fun k : ℕ =>
      (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * (1 + z) * jacobiWeight α β z * Q.derivative.eval z) / J k)
      atTop (𝓝 0) := by
    have hbound : ∀ᶠ k : ℕ in atTop,
        |(∫ z in (-1 : ℝ)..1, (1 - z) ^ k * (1 + z) * jacobiWeight α β z * Q.derivative.eval z) / J k| ≤
          MQ' * (2 * (β + 1) / ((k : ℝ) + α + β + 2)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hJp : 0 < J k := hJ_pos k
      rw [abs_div, abs_of_pos hJp, div_le_iff₀ hJp]
      have hr := hrem_bound k
      rw [hJ1_eq k hk] at hr
      linarith
    have hzero : Tendsto (fun k : ℕ => MQ' * (2 * (β + 1) / ((k : ℝ) + α + β + 2))) atTop (𝓝 0) := by
      have hden : Tendsto (fun k : ℕ => (k : ℝ) + (α + β + 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [add_assoc] using (tendsto_const_nhds.div_atTop hden).const_mul MQ'
    exact squeeze_zero_norm' hbound hzero
  -- For k ≥ 2: ibp says -2(k+α) a(k-1) + (k+α+β+1) a(k) + rem(k) = 0,
  -- and hrec says 2 k^2 a(k-1) = (k(k+1) - lam) a(k), so:
  -- [ (k+α+β+1) - (k+α)(k(k+1) - lam)/k^2 ] * (a k / J k) + rem(k) / J k = 0!
  have hcomb_eq : ∀ᶠ k : ℕ in atTop,
      (((k : ℝ) + α + β + 1) - ((k : ℝ) + α) * ((k : ℝ) * ((k : ℝ) + 1) - lam) / (k : ℝ) ^ 2) *
        (a k / J k) +
      (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * (1 + z) * jacobiWeight α β z * Q.derivative.eval z) / J k = 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hJp : J k ≠ 0 := (hJ_pos k).ne'
    have hibp := ibp_moment_one_sub hα hβ Q k hk
    have hr := hrec k (by omega)
    have ham1 : a (k - 1) = ((k : ℝ) * ((k : ℝ) + 1) - lam) / (2 * (k : ℝ) ^ 2) * a k := by
      dsimp [a]; field_simp [hk0]; linarith
    dsimp [a] at ham1 ⊢
    rw [ham1] at hibp
    have hdiv := congrArg (· / J k) hibp
    rw [zero_div] at hdiv
    rw [← hdiv]
    field_simp [hk0, hJp]
    ring
  have hcoeff_tend : Tendsto (fun k : ℕ =>
      ((k : ℝ) + α + β + 1) - ((k : ℝ) + α) * ((k : ℝ) * ((k : ℝ) + 1) - lam) / (k : ℝ) ^ 2)
      atTop (𝓝 β) := by
    have heq : ∀ᶠ k : ℕ in atTop,
        ((k : ℝ) + α + β + 1) - ((k : ℝ) + α) * ((k : ℝ) * ((k : ℝ) + 1) - lam) / (k : ℝ) ^ 2 =
          β + (lam - α) / (k : ℝ) + (α * lam) / (k : ℝ) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk0]; ring
    refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
    have h1 : Tendsto (fun k : ℕ => (lam - α) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ => (α * lam) / (k : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop |>
        fun h => by simpa [sq] using h)
    simpa using (tendsto_const_nhds.add h1).add h2
  have hlim_lhs : Tendsto (fun k : ℕ =>
      (((k : ℝ) + α + β + 1) - ((k : ℝ) + α) * ((k : ℝ) * ((k : ℝ) + 1) - lam) / (k : ℝ) ^ 2) *
        (a k / J k) +
      (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * (1 + z) * jacobiWeight α β z * Q.derivative.eval z) / J k)
      atTop (𝓝 (β * Q.eval (-1) + 0)) :=
    (hcoeff_tend.mul hlim_a_div_J).add hlim_rem
  have hlim_zero : Tendsto (fun k : ℕ =>
      (((k : ℝ) + α + β + 1) - ((k : ℝ) + α) * ((k : ℝ) * ((k : ℝ) + 1) - lam) / (k : ℝ) ^ 2) *
        (a k / J k) +
      (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * (1 + z) * jacobiWeight α β z * Q.derivative.eval z) / J k)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hcomb_eq.mono fun _ h => h.symm)
  have hprod0 : β * Q.eval (-1) = 0 := by
    have := tendsto_nhds_unique hlim_lhs hlim_zero
    linarith
  exact (mul_eq_zero.mp hprod0).resolve_right hQneg1

end OMA.P_mo_348570

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348570.main) := by
  open MeasureTheory Filter Polynomial Finset Set OMA.S_mo_348570 OMA.P_mo_348570 in
  open scoped Topology BigOperators in
  rintro ⟨α, β, n, hα, hβ, hne, f, g, hfg⟩
  set D : ℝ := ∫ z in (-1 : ℝ)..1, jacobiWeight α β z * (jacobiValue n α β z) ^ 2
  have hDpos : 0 < D := jacobiDenom_pos n hα hβ
  have hIker_fg : ∀ x y : ℝ, 0 < x → 0 < y → Iker n α β x y = (D * f x) * g y := by
    intro x y hx hy
    have h := hfg x y hx hy
    unfold jacobiCoefficient at h
    rw [← Iker_eq_num] at h
    change Iker n α β x y / D = f x * g y at h
    have h1 := congrArg (· * D) h
    rw [div_mul_cancel₀ _ hDpos.ne'] at h1
    linarith
  let w : ℝ → ℝ := fun z => jacobiWeight α β z * jacobiValue n α β z
  have hcontP : Continuous (jacobiValue n α β) := by
    have : jacobiValue n α β = fun z => (jacobiPoly n α β).eval z :=
      funext fun z => (jacobiPoly_eval n α β z).symm
    rw [this]; exact (jacobiPoly n α β).continuous
  have hw_int : IntervalIntegrable w volume (-1) 1 :=
    (intervalIntegrable_jacobiWeight hα hβ).mul_continuousOn hcontP.continuousOn
  -- Step 1: Iker is not identically zero on (0, ∞) × (0, ∞)!
  have hnotzero : ∃ x0 y0 : ℝ, 0 < x0 ∧ 0 < y0 ∧ Iker n α β x0 y0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdiag : ∀ t : ℝ, 0 < t →
        (∑' k : ℕ, ((-1 : ℝ) ^ k * (2 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) *
          (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z)) * t ^ k) = 0 := by
      intro t ht
      have h0 := hall (Real.sqrt t) (Real.sqrt t) (Real.sqrt_pos.mpr ht) (Real.sqrt_pos.mpr ht)
      unfold Iker at h0
      have harg : ∀ z : ℝ, Real.sqrt t ^ 2 + Real.sqrt t ^ 2 - 2 * Real.sqrt t * Real.sqrt t * z =
          2 * t * (1 - z) := fun z => by
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        have hmul : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
        rw [hsq, show 2 * Real.sqrt t * Real.sqrt t * z = 2 * (Real.sqrt t * Real.sqrt t) * z by ring, hmul]
        ring
      simp_rw [harg] at h0
      have hS_eq : ∀ z : ℝ, S (2 * t * (1 - z)) =
          ∑' k : ℕ, ((-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ)) * (1 - z) ^ k := by
        intro z; unfold S; congr 1; funext k; rw [mul_pow, mul_pow]; ring
      simp_rw [hS_eq] at h0
      have hcb : Summable fun k : ℕ =>
          |(-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ)| * (2 : ℝ) ^ k := by
        have h := summable_S_bound (4 * t) (by positivity)
        convert h using 1
        funext k
        rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
          abs_of_pos (by positivity : (0 : ℝ) < t ^ k),
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        have h4 : (4 * t) ^ k = (2 : ℝ) ^ k * t ^ k * (2 : ℝ) ^ k := by
          rw [show (4 * t : ℝ) = 2 * t * 2 by ring, mul_pow, mul_pow]
        rw [h4]; ring
      rw [integral_tsum_pow_one_sub hw_int _ hcb] at h0
      rw [← h0]
      congr 1; funext k; ring
    have hsum_c : ∀ t : ℝ, 0 ≤ t → Summable fun k : ℕ =>
        ((-1 : ℝ) ^ k * (2 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) *
          (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z)) * t ^ k := by
      intro t ht
      set W := ∫ z in (-1 : ℝ)..1, |w z|
      have hW0 : 0 ≤ W := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _
      refine Summable.of_norm_bounded ((summable_S_bound (4 * t) (by positivity)).mul_right W) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), abs_of_nonneg (pow_nonneg ht k)]
      have hint_k : IntervalIntegrable (fun z => (1 - z) ^ k * w z) volume (-1) 1 :=
        hw_int.continuousOn_mul (by fun_prop : Continuous fun z : ℝ => (1 - z) ^ k).continuousOn
      have hbd : |∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z| ≤ (2 : ℝ) ^ k * W := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
        dsimp [W]; rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on (by norm_num) hint_k.abs (hw_int.abs.const_mul _)
        intro z hz
        rw [abs_mul, abs_pow]
        have h1z : |1 - z| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h1z k) (abs_nonneg _)
      have h4 : (4 * t) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k := by
        rw [show (4 * t : ℝ) = 2 * 2 * t by ring, mul_pow, mul_pow]
      rw [h4]
      have hpos_coef : 0 ≤ (2 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) := by positivity
      have hstep := mul_le_mul_of_nonneg_left hbd hpos_coef
      have hstep2 := mul_le_mul_of_nonneg_right hstep (pow_nonneg ht k)
      linarith [show (2 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) * ((2 : ℝ) ^ k * W) * t ^ k =
        (2 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ) * W by ring]
    have hall_a0 : ∀ k : ℕ, ∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z = 0 := by
      intro k
      have hc := power_series_zero_coeff hsum_c hdiag k
      have hne0 : (-1 : ℝ) ^ k * (2 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) ≠ 0 := by
        refine div_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) (by positivity))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      exact (mul_eq_zero.mp hc).resolve_left hne0
    -- Write jacobiPoly n α β in powers of (1 - X), so D = 0, contradiction!
    have hpoly_zero : ∀ P : ℝ[X], ∫ z in (-1 : ℝ)..1, P.eval z * w z = 0 := by
      intro P
      let Q : ℝ[X] := P.comp (1 - X)
      have hPQ : ∀ z : ℝ, P.eval z = ∑ k ∈ Q.support, Q.coeff k * (1 - z) ^ k := by
        intro z
        have h1 : Q.eval (1 - z) = P.eval z := by
          simp [Q, Polynomial.eval_comp]
        rw [← h1, Polynomial.eval_eq_sum]
        rfl
      simp_rw [hPQ, Finset.sum_mul]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_eq_zero fun k _ => ?_
        simp_rw [mul_assoc]
        rw [intervalIntegral.integral_const_mul, hall_a0 k, mul_zero]
      · intro k _
        have hcont : Continuous fun z : ℝ => Q.coeff k * (1 - z) ^ k := by fun_prop
        exact hw_int.continuousOn_mul hcont.continuousOn
    have hD0 : D = 0 := by
      have h := hpoly_zero (jacobiPoly n α β)
      have heq : (∫ z in (-1 : ℝ)..1, (jacobiPoly n α β).eval z * w z) = D := by
        dsimp [D, w]
        refine intervalIntegral.integral_congr fun z _ => ?_
        rw [jacobiPoly_eval]; ring
      linarith
    linarith
  -- Step 2: Separation of variables gives Lrad (t ↦ Iker t y) x = lam * Iker x y!
  obtain ⟨x0, y0, hx0, hy0, hI0⟩ := hnotzero
  have hI0_eq := hIker_fg x0 y0 hx0 hy0
  have hgx0 : g y0 ≠ 0 := fun h => hI0 (by rw [hI0_eq, h, mul_zero])
  have hFx0 : D * f x0 ≠ 0 := fun h => hI0 (by rw [hI0_eq, h, zero_mul])
  set lam : ℝ := Lrad (fun s => Iker n α β x0 s) y0 / Iker n α β x0 y0
  have hL_eq_lam : ∀ x y : ℝ, 0 < x → 0 < y → Lrad (fun t => Iker n α β t y) x = lam * Iker n α β x y := by
    intro x y hx hy
    have h1 : (fun t => Iker n α β t y) =ᶠ[𝓝 x] fun t => (g y / g y0) * Iker n α β t y0 := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [hIker_fg t y ht hy, hIker_fg t y0 ht hy0]
      field_simp [hgx0]
    have h2 : (fun s => Iker n α β x s) =ᶠ[𝓝 y0] fun s => ((D * f x) / (D * f x0)) * Iker n α β x0 s := by
      have hfx0 : f x0 ≠ 0 := right_ne_zero_of_mul hFx0
      filter_upwards [Ioi_mem_nhds hy0] with s hs
      rw [hIker_fg x s hx hs, hIker_fg x0 s hx0 hs]
      field_simp [hDpos.ne', hfx0]
    have hL_scale : ∀ (h1 h2 : ℝ → ℝ) (c t : ℝ), (h1 =ᶠ[𝓝 t] fun u => c * h2 u) →
        Lrad h1 t = c * Lrad h2 t := by
      intro h1 h2 c t heq
      have hd1 : deriv h1 =ᶠ[𝓝 t] fun u => c * deriv h2 u := by
        filter_upwards [heq.deriv] with u hu
        rw [hu, deriv_const_mul_field]
      have hd2 : deriv (deriv h1) t = c * deriv (deriv h2) t := by
        rw [hd1.deriv_eq, deriv_const_mul_field]
      unfold Lrad
      rw [hd2, hd1.eq_of_nhds, heq.eq_of_nhds]
      ring
    have hLy := hL_scale _ _ (g y / g y0) x h1
    have hLx := hL_scale _ _ ((D * f x) / (D * f x0)) y0 h2
    dsimp [lam]
    rw [hLy, Lrad_Iker_symm n hα hβ x y0, hLx, hIker_fg x y hx hy, hI0_eq]
    field_simp [hgx0, hFx0]
  -- Step 3: Evaluate Lrad (t ↦ Iker t x) x = lam * Iker x x at y = x > 0!
  have hdiag_pde : ∀ t : ℝ, 0 < t →
      (∑' k : ℕ, ((-1 : ℝ) ^ k * (2 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) *
        ((if k = 0 then (0 : ℝ) else 2 * (k : ℝ) ^ 2 * (∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * w z)) +
          (lam - (k : ℝ) * ((k : ℝ) + 1)) * (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z))) * t ^ k) = 0 := by
    intro t ht
    set x := Real.sqrt t
    have hx : 0 < x := Real.sqrt_pos.mpr ht
    have hx2 : x ^ 2 = t := Real.sq_sqrt ht.le
    have hxx : x * x = t := Real.mul_self_sqrt ht.le
    have hpde := hL_eq_lam x x hx hx
    rw [Lrad_Iker_eq n hα hβ x x] at hpde
    unfold Iker at hpde
    have hS_cont : Continuous S := continuous_iff_continuousAt.mpr fun r => (hasDerivAt_S r).continuousAt
    have hS1_cont : Continuous S1 := continuous_iff_continuousAt.mpr fun r => (hasDerivAt_S1 r).continuousAt
    have hS2_cont : Continuous S2 := by
      refine continuous_iff_continuousAt.mpr fun r => ?_
      set R : ℝ := |r| + 1
      have hRpos : 0 < R := by dsimp [R]; positivity
      have hcont : ContinuousOn S2 (Set.Ioo (-R) R) := by
        refine continuousOn_tsum (fun k => by fun_prop) (summable_S2_bound R hRpos.le) fun k u hu => ?_
        have huR : |u| ≤ R := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_pow, abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)),
          abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)),
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        have hpow : |u| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg u) huR k
        have h1 :
            ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 5).factorial : ℝ) * |u| ^ k ≤
            ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 5).factorial : ℝ) * R ^ k :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        linarith [show ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((2 * k + 5).factorial : ℝ) * R ^ k =
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * R ^ k / ((2 * k + 5).factorial : ℝ) by ring]
      exact hcont.continuousAt (Ioo_mem_nhds (by dsimp [R]; linarith [neg_abs_le r]) (by dsimp [R]; linarith [le_abs_self r]))
    have hiL : IntervalIntegrable (fun z =>
        (-4 * x ^ 2 * x ^ 2 * (1 - z ^ 2) * S2 (x ^ 2 + x ^ 2 - 2 * x * x * z) -
          4 * x * x * z * S1 (x ^ 2 + x ^ 2 - 2 * x * x * z)) * w z) volume (-1) 1 :=
      hw_int.continuousOn_mul (by fun_prop : Continuous fun z => _).continuousOn
    have hiR : IntervalIntegrable (fun z => S (x ^ 2 + x ^ 2 - 2 * x * x * z) * w z) volume (-1) 1 :=
      hw_int.continuousOn_mul (by fun_prop : Continuous fun z => _).continuousOn
    have hdiff0 : (∫ z in (-1 : ℝ)..1,
        (lam * S (2 * t * (1 - z)) +
          4 * t ^ 2 * (1 - z ^ 2) * S2 (2 * t * (1 - z)) +
          4 * t * z * S1 (2 * t * (1 - z))) * w z) = 0 := by
      have hsub :
          (∫ z in (-1 : ℝ)..1, lam * (S (x ^ 2 + x ^ 2 - 2 * x * x * z) * w z)) -
          (∫ z in (-1 : ℝ)..1,
            (-4 * x ^ 2 * x ^ 2 * (1 - z ^ 2) * S2 (x ^ 2 + x ^ 2 - 2 * x * x * z) -
              4 * x * x * z * S1 (x ^ 2 + x ^ 2 - 2 * x * x * z)) * w z) = 0 := by
        rw [intervalIntegral.integral_const_mul]
        linarith
      rw [← intervalIntegral.integral_sub (hiR.const_mul lam) hiL] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun z _ => ?_
      have harg : x ^ 2 + x ^ 2 - 2 * x * x * z = 2 * t * (1 - z) := by
        rw [hx2, show 2 * x * x * z = 2 * (x * x) * z by ring, hxx]; ring
      rw [harg, show -4 * x ^ 2 * x ^ 2 * (1 - z ^ 2) * S2 (2 * t * (1 - z)) -
          4 * x * x * z * S1 (2 * t * (1 - z)) =
        -4 * (x ^ 2) * (x ^ 2) * (1 - z ^ 2) * S2 (2 * t * (1 - z)) -
          4 * (x * x) * z * S1 (2 * t * (1 - z)) by ring, hx2, hxx]; ring
    -- Expand the three series in powers of (1 - z)
    have hseries_eq : ∀ z : ℝ,
        lam * S (2 * t * (1 - z)) +
          4 * t ^ 2 * (1 - z ^ 2) * S2 (2 * t * (1 - z)) +
          4 * t * z * S1 (2 * t * (1 - z)) =
        (∑' k : ℕ, (lam * (-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ)) * (1 - z) ^ k) +
        (∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) * (1 - z) ^ k) -
        (∑' k : ℕ, ((-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ) *
          ((k : ℝ) * ((k : ℝ) + 1))) * (1 - z) ^ k) := by
      intro z
      set q := 1 - z
      have h1z2 : 1 - z ^ 2 = 2 * q - q ^ 2 := by dsimp [q]; ring
      have hz_eq : z = 1 - q := by dsimp [q]; ring
      have htermS : lam * S (2 * t * q) =
          ∑' k : ℕ, (lam * (-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ)) * q ^ k := by
        unfold S; rw [← tsum_mul_left]; congr 1; funext k; rw [mul_pow, mul_pow]; ring
      have htermS1 : 4 * t * z * S1 (2 * t * q) =
          (∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * k + 3).factorial : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ))) * q ^ k) -
          (∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * k + 3).factorial : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ))) * q ^ (k + 1)) := by
        rw [hz_eq]
        have hs1 := summable_S1 (2 * t * q)
        have ha : 4 * t * (1 - q) * S1 (2 * t * q) = 4 * t * S1 (2 * t * q) - 4 * t * q * S1 (2 * t * q) := by ring
        rw [ha]; unfold S1; rw [← tsum_mul_left, ← tsum_mul_left]
        congr 1
        · congr 1; funext k; rw [mul_pow, mul_pow, pow_succ (2 : ℝ), pow_succ t]; ring
        · congr 1; funext k; rw [mul_pow, mul_pow, pow_succ (2 : ℝ), pow_succ t, pow_succ q]; ring
      have htermS2 : 4 * t ^ 2 * (1 - z ^ 2) * S2 (2 * t * q) =
          (∑' k : ℕ, ((-1 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) * t ^ (k + 2) / ((2 * k + 5).factorial : ℝ) *
            (2 * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) * q ^ (k + 1)) -
          (∑' k : ℕ, ((-1 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) * t ^ (k + 2) / ((2 * k + 5).factorial : ℝ) *
            (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) * q ^ (k + 2)) := by
        rw [h1z2]
        have ha : 4 * t ^ 2 * (2 * q - q ^ 2) * S2 (2 * t * q) =
            8 * t ^ 2 * q * S2 (2 * t * q) - 4 * t ^ 2 * q ^ 2 * S2 (2 * t * q) := by ring
        rw [ha]; unfold S2; rw [← tsum_mul_left, ← tsum_mul_left]
        congr 1
        · congr 1; funext k
          have hpow1 : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by rw [pow_add]; norm_num
          rw [hpow1, mul_pow, mul_pow, pow_add (2 : ℝ), pow_add t, pow_succ q]; ring
        · congr 1; funext k
          have hpow1 : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by rw [pow_add]; norm_num
          rw [hpow1, mul_pow, mul_pow, pow_add (2 : ℝ), pow_add t, pow_add q]; ring
      -- Shift indices to combine!
      have hsum_A1 : Summable fun k : ℕ =>
          ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * k + 3).factorial : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ))) * q ^ k := by
        refine ((summable_S1 (2 * t * q)).mul_left (4 * t)).congr fun k => ?_
        rw [mul_pow, mul_pow, pow_succ (2 : ℝ), pow_succ t]; ring
      have hsum_A2 : Summable fun k : ℕ =>
          ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * k + 3).factorial : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ))) * q ^ (k + 1) := by
        refine ((summable_S1 (2 * t * q)).mul_left (4 * t * q)).congr fun k => ?_
        rw [mul_pow, mul_pow, pow_succ (2 : ℝ), pow_succ t, pow_succ q]; ring
      have hsum_B1 : Summable fun k : ℕ =>
          ((-1 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) * t ^ (k + 2) / ((2 * k + 5).factorial : ℝ) *
            (2 * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) * q ^ (k + 1) := by
        refine ((summable_S2 (2 * t * q)).mul_left (8 * t ^ 2 * q)).congr fun k => ?_
        have hpow1 : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by rw [pow_add]; norm_num
        rw [hpow1, mul_pow, mul_pow, pow_add (2 : ℝ), pow_add t, pow_succ q]; ring
      have hsum_B2 : Summable fun k : ℕ =>
          ((-1 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) * t ^ (k + 2) / ((2 * k + 5).factorial : ℝ) *
            (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) * q ^ (k + 2) := by
        refine ((summable_S2 (2 * t * q)).mul_left (4 * t ^ 2 * q ^ 2)).congr fun k => ?_
        have hpow1 : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by rw [pow_add]; norm_num
        rw [hpow1, mul_pow, mul_pow, pow_add (2 : ℝ), pow_add t, pow_add q]; ring
      have hsum_A1_succ := (summable_nat_add_iff 1).mpr hsum_A1
      have hsum_A2_succ := (summable_nat_add_iff 1).mpr hsum_A2
      have hsum_P1 : Summable fun k : ℕ =>
          ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) * q ^ k := by
        rw [← summable_nat_add_iff 1]
        refine (hsum_A1_succ.add hsum_B1).congr fun k => ?_
        have h23 : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
        have h21 : 2 * (k + 1 + 1) + 1 = 2 * k + 5 := by omega
        simp only [h23, h21]
        push_cast; ring
      have hsum_P2 : Summable fun k : ℕ =>
          ((-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ) *
            ((k : ℝ) * ((k : ℝ) + 1))) * q ^ k := by
        rw [← summable_nat_add_iff 2]
        refine (hsum_A2_succ.add hsum_B2).congr fun k => ?_
        have h23 : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
        have h21 : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
        simp only [h23, h21]
        push_cast; ring
      have hsum_P2_succ := (summable_nat_add_iff 1).mpr hsum_P2
      have hcomb1 :
          (∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * k + 3).factorial : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ))) * q ^ k) +
          (∑' k : ℕ, ((-1 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) * t ^ (k + 2) / ((2 * k + 5).factorial : ℝ) *
            (2 * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) * q ^ (k + 1)) =
          ∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) * q ^ k := by
        rw [hsum_A1.tsum_eq_zero_add, hsum_P1.tsum_eq_zero_add, add_assoc]
        congr 1
        · norm_num
        · rw [← hsum_A1_succ.tsum_add hsum_B1]
          refine tsum_congr fun k => ?_
          have h23 : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
          have h21 : 2 * (k + 1 + 1) + 1 = 2 * k + 5 := by omega
          simp only [h23, h21]; push_cast; ring
      have hcomb2 :
          (∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * k + 3).factorial : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ))) * q ^ (k + 1)) +
          (∑' k : ℕ, ((-1 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) * t ^ (k + 2) / ((2 * k + 5).factorial : ℝ) *
            (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) * q ^ (k + 2)) =
          ∑' k : ℕ, ((-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ) *
            ((k : ℝ) * ((k : ℝ) + 1))) * q ^ k := by
        rw [hsum_P2.tsum_eq_zero_add, hsum_P2_succ.tsum_eq_zero_add, hsum_A2.tsum_eq_zero_add]
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
        rw [add_assoc]
        congr 1
        · norm_num
        · rw [← hsum_A2_succ.tsum_add hsum_B2]
          refine tsum_congr fun k => ?_
          have h23 : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
          have h21 : 2 * (k + 1 + 1) + 1 = 2 * k + 5 := by omega
          simp only [h23, h21]; push_cast; ring
      rw [htermS, htermS2, htermS1]
      linarith
    -- Integrate the 3 series term by term using integral_tsum_pow_one_sub!
    have hcb1 : Summable fun k : ℕ =>
        |lam * (-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ)| * (2 : ℝ) ^ k := by
      refine ((summable_S_bound (4 * t) (by positivity)).mul_left |lam|).congr fun k => ?_
      symm
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
        abs_of_pos (by positivity : (0 : ℝ) < t ^ k),
        abs_of_pos (show (0 : ℝ) < ((2 * k + 1).factorial : ℝ) from Nat.cast_pos.mpr (Nat.factorial_pos (2 * k + 1))),
        show (4 * t : ℝ) ^ k = (2 : ℝ) ^ k * t ^ k * (2 : ℝ) ^ k by
          rw [show (4 * t : ℝ) = 2 * t * 2 by ring, mul_pow, mul_pow]]
      ring
    have hcb2 : Summable fun k : ℕ =>
        |(-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) ^ 2)| * (2 : ℝ) ^ k := by
      have hexp : Summable fun k : ℕ => (4 * t) ^ k / (k.factorial : ℝ) :=
        Real.summable_pow_div_factorial (4 * t)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hexp.mul_left (4 * t))
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1)),
        abs_of_pos (by positivity : (0 : ℝ) < t ^ (k + 1)),
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) ^ 2)]
      have hfac : (k + 1) ^ 2 * k.factorial ≤ (2 * (k + 1) + 1).factorial := by
        have h1 : (k + 1) * (k + 1) * k.factorial ≤ (k + 2) * (k + 1) * k.factorial := by
          gcongr; omega
        have h2 : (k + 2) * (k + 1) * k.factorial = (k + 2).factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
        have h3 : (k + 2).factorial ≤ (2 * (k + 1) + 1).factorial := Nat.factorial_le (by omega)
        calc (k + 1) ^ 2 * k.factorial = (k + 1) * (k + 1) * k.factorial := by ring
          _ ≤ (k + 2).factorial := by linarith
          _ ≤ _ := h3
      have hfacR : ((k + 1 : ℕ) : ℝ) ^ 2 * (k.factorial : ℝ) ≤ ((2 * (k + 1) + 1).factorial : ℝ) := by
        exact_mod_cast hfac
      have h4 : (4 * t) * ((4 * t) ^ k / (k.factorial : ℝ)) =
          (2 : ℝ) ^ (k + 1) * t ^ (k + 1) * 2 * (2 : ℝ) ^ k / (k.factorial : ℝ) := by
        rw [show (4 * t : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k by
          rw [show (4 * t : ℝ) = 2 * 2 * t by ring, mul_pow, mul_pow], pow_succ, pow_succ]
        ring
      rw [h4]
      have hpos1 : (0 : ℝ) < ((2 * (k + 1) + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hpos2 : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hlhs : (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) ^ 2) * (2 : ℝ) ^ k =
          ((2 : ℝ) ^ (k + 1) * t ^ (k + 1) * 2 * (2 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) ^ 2) /
            ((2 * (k + 1) + 1).factorial : ℝ) := by ring
      rw [hlhs, div_le_div_iff₀ hpos1 hpos2]
      have hnn : 0 ≤ (2 : ℝ) ^ (k + 1) * t ^ (k + 1) * 2 * (2 : ℝ) ^ k := by positivity
      nlinarith
    have hcb3 : Summable fun k : ℕ =>
        |(-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ) *
          ((k : ℝ) * ((k : ℝ) + 1))| * (2 : ℝ) ^ k := by
      have hexp : Summable fun k : ℕ => (4 * t) ^ k / (k.factorial : ℝ) :=
        Real.summable_pow_div_factorial (4 * t)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hexp.mul_left 2)
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
        abs_of_pos (by positivity : (0 : ℝ) < t ^ k),
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1))]
      have hfac : k * (k + 1) * k.factorial ≤ 2 * (2 * k + 1).factorial := by
        cases k with
        | zero => simp
        | succ m =>
          have h1 : (m + 1) * (m + 2) * (m + 1).factorial ≤ (2 * (m + 1) + 1).factorial := by
            have hle1 : (m + 1) ≤ (m + 3) := by omega
            have hprod : (m + 1) * (m + 2) * (m + 1).factorial ≤ (m + 3) * (m + 2) * (m + 1).factorial := by
              gcongr
            have heq : (m + 3) * (m + 2) * (m + 1).factorial = (m + 3).factorial := by
              symm; rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), mul_assoc]
            have hle2 : (m + 3).factorial ≤ (2 * (m + 1) + 1).factorial := Nat.factorial_le (by omega)
            linarith
          linarith
      have hfacR : (k : ℝ) * ((k : ℝ) + 1) * (k.factorial : ℝ) ≤ 2 * ((2 * k + 1).factorial : ℝ) := by
        exact_mod_cast hfac
      have h4 : (4 * t) ^ k = (2 : ℝ) ^ k * t ^ k * (2 : ℝ) ^ k := by
        rw [show (4 * t : ℝ) = 2 * t * 2 by ring, mul_pow, mul_pow]
      have hpos1 : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hpos2 : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hlhs : (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ) *
          ((k : ℝ) * ((k : ℝ) + 1)) * (2 : ℝ) ^ k =
          ((2 : ℝ) ^ k * t ^ k * (2 : ℝ) ^ k * ((k : ℝ) * ((k : ℝ) + 1))) /
            ((2 * k + 1).factorial : ℝ) := by ring
      have hrhs : 2 * ((4 * t) ^ k / (k.factorial : ℝ)) =
          (2 * ((2 : ℝ) ^ k * t ^ k * (2 : ℝ) ^ k)) / (k.factorial : ℝ) := by rw [h4]; ring
      rw [hlhs, hrhs, div_le_div_iff₀ hpos1 hpos2]
      have hnn : 0 ≤ (2 : ℝ) ^ k * t ^ k * (2 : ℝ) ^ k := by positivity
      nlinarith
    have hi1_tsum : IntervalIntegrable (fun z =>
        (∑' k : ℕ, (lam * (-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ)) * (1 - z) ^ k) * w z)
        volume (-1) 1 := by
      have hcont : ContinuousOn (fun z =>
          ∑' k : ℕ, (lam * (-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ)) * (1 - z) ^ k)
          (Set.uIcc (-1) 1) := by
        rw [Set.uIcc_of_le (by norm_num)]
        refine continuousOn_tsum (fun k => by fun_prop) hcb1 fun k z hz => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩) k) (abs_nonneg _)
      exact hw_int.continuousOn_mul hcont
    have hi2_tsum : IntervalIntegrable (fun z =>
        (∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) * (1 - z) ^ k) * w z)
        volume (-1) 1 := by
      have hcont : ContinuousOn (fun z =>
          ∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) * (1 - z) ^ k)
          (Set.uIcc (-1) 1) := by
        rw [Set.uIcc_of_le (by norm_num)]
        refine continuousOn_tsum (fun k => by fun_prop) hcb2 fun k z hz => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩) k) (abs_nonneg _)
      exact hw_int.continuousOn_mul hcont
    have hi3_tsum : IntervalIntegrable (fun z =>
        (∑' k : ℕ, ((-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ) *
          ((k : ℝ) * ((k : ℝ) + 1))) * (1 - z) ^ k) * w z)
        volume (-1) 1 := by
      have hcont : ContinuousOn (fun z =>
          ∑' k : ℕ, ((-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ) *
            ((k : ℝ) * ((k : ℝ) + 1))) * (1 - z) ^ k)
          (Set.uIcc (-1) 1) := by
        rw [Set.uIcc_of_le (by norm_num)]
        refine continuousOn_tsum (fun k => by fun_prop) hcb3 fun k z hz => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩) k) (abs_nonneg _)
      exact hw_int.continuousOn_mul hcont
    simp_rw [hseries_eq, sub_mul, add_mul] at hdiff0
    rw [intervalIntegral.integral_sub (hi1_tsum.add hi2_tsum) hi3_tsum,
      intervalIntegral.integral_add hi1_tsum hi2_tsum,
      integral_tsum_pow_one_sub hw_int _ hcb1,
      integral_tsum_pow_one_sub hw_int _ hcb2,
      integral_tsum_pow_one_sub hw_int _ hcb3] at hdiff0
    -- Combine the three tsums into our target tsum!
    set W := ∫ z in (-1 : ℝ)..1, |w z|
    have ha_bd : ∀ k : ℕ, |∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z| ≤ (2 : ℝ) ^ k * W := by
      intro k
      have hint_k : IntervalIntegrable (fun z => (1 - z) ^ k * w z) volume (-1) 1 :=
        hw_int.continuousOn_mul (by fun_prop : Continuous fun z : ℝ => (1 - z) ^ k).continuousOn
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      dsimp [W]; rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by norm_num) hint_k.abs (hw_int.abs.const_mul _)
      intro z hz
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩) k) (abs_nonneg _)
    have hs1 : Summable fun k : ℕ =>
        (lam * (-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ)) *
          ∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z := by
      refine Summable.of_norm_bounded (hcb1.mul_right W) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (ha_bd k) (abs_nonneg _)).trans (le_of_eq (by ring))
    have hs2 : Summable fun k : ℕ =>
        ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) * ∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z := by
      refine Summable.of_norm_bounded (hcb2.mul_right W) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (ha_bd k) (abs_nonneg _)).trans (le_of_eq (by ring))
    have hs3 : Summable fun k : ℕ =>
        ((-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ) *
          ((k : ℝ) * ((k : ℝ) + 1))) * ∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z := by
      refine Summable.of_norm_bounded (hcb3.mul_right W) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (ha_bd k) (abs_nonneg _)).trans (le_of_eq (by ring))
    have hs2_shift : Summable fun k : ℕ =>
        if k = 0 then (0 : ℝ) else
          ((-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ) *
            (2 * (k : ℝ) ^ 2)) * ∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * w z := by
      rw [← summable_nat_add_iff 1]
      simpa using hs2
    have hshift_eq :
        (∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) * ∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z) =
        ∑' k : ℕ, if k = 0 then (0 : ℝ) else
          ((-1 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k / ((2 * k + 1).factorial : ℝ) *
            (2 * (k : ℝ) ^ 2)) * ∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * w z := by
      rw [hs2_shift.tsum_eq_zero_add]
      simp
    rw [hshift_eq, ← hs1.tsum_add hs2_shift, ← (hs1.add hs2_shift).tsum_sub hs3] at hdiff0
    refine Eq.trans ?_ hdiff0
    refine tsum_congr fun k => ?_
    split_ifs <;> ring
  -- Summability for power_series_zero_coeff
  have hsum_pde : ∀ t : ℝ, 0 ≤ t → Summable fun k : ℕ =>
      ((-1 : ℝ) ^ k * (2 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) *
        ((if k = 0 then (0 : ℝ) else 2 * (k : ℝ) ^ 2 * (∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * w z)) +
          (lam - (k : ℝ) * ((k : ℝ) + 1)) * (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z))) * t ^ k := by
    intro t ht
    set W := ∫ z in (-1 : ℝ)..1, |w z|
    have hW0 : 0 ≤ W := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _
    have ha_bd : ∀ k : ℕ, |∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z| ≤ (2 : ℝ) ^ k * W := by
      intro k
      have hint_k : IntervalIntegrable (fun z => (1 - z) ^ k * w z) volume (-1) 1 :=
        hw_int.continuousOn_mul (by fun_prop : Continuous fun z : ℝ => (1 - z) ^ k).continuousOn
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      dsimp [W]; rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by norm_num) hint_k.abs (hw_int.abs.const_mul _)
      intro z hz
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩) k) (abs_nonneg _)
    have hexp : Summable fun k : ℕ => (4 * t) ^ k / (k.factorial : ℝ) :=
      Real.summable_pow_div_factorial (4 * t)
    refine Summable.of_norm_bounded (hexp.mul_left ((|lam| + 4) * W)) fun k => ?_
    have h4 : (4 * t) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k := by
      rw [show (4 * t : ℝ) = 2 * 2 * t by ring, mul_pow, mul_pow]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), abs_of_nonneg (pow_nonneg ht k)]
    have hterm_bd :
        |(if k = 0 then (0 : ℝ) else 2 * (k : ℝ) ^ 2 * (∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * w z)) +
          (lam - (k : ℝ) * ((k : ℝ) + 1)) * (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z)| ≤
        (|lam| + 2 * (k : ℝ) ^ 2 + (k : ℝ) * ((k : ℝ) + 1)) * ((2 : ℝ) ^ k * W) := by
      have htri := abs_add_le
        (if k = 0 then (0 : ℝ) else 2 * (k : ℝ) ^ 2 * (∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * w z))
        ((lam - (k : ℝ) * ((k : ℝ) + 1)) * (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z))
      have h1 : |if k = 0 then (0 : ℝ) else 2 * (k : ℝ) ^ 2 * (∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * w z)| ≤
          2 * (k : ℝ) ^ 2 * ((2 : ℝ) ^ k * W) := by
        split_ifs with hk0
        · rw [abs_zero]; positivity
        · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2)]
          have hpow : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k :=
            pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
          have h1' : |∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * w z| ≤ (2 : ℝ) ^ k * W :=
            (ha_bd (k - 1)).trans (mul_le_mul_of_nonneg_right hpow hW0)
          exact mul_le_mul_of_nonneg_left h1' (by positivity)
      have h2 : |(lam - (k : ℝ) * ((k : ℝ) + 1)) * (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z)| ≤
          (|lam| + (k : ℝ) * ((k : ℝ) + 1)) * ((2 : ℝ) ^ k * W) := by
        rw [abs_mul]
        have hlam : |lam - (k : ℝ) * ((k : ℝ) + 1)| ≤ |lam| + (k : ℝ) * ((k : ℝ) + 1) := by
          have := abs_sub lam ((k : ℝ) * ((k : ℝ) + 1))
          rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1))] at this
        exact mul_le_mul hlam (ha_bd k) (abs_nonneg _) (by positivity)
      linarith
    have hfac_bd :
        (|lam| + 2 * (k : ℝ) ^ 2 + (k : ℝ) * ((k : ℝ) + 1)) * (k.factorial : ℝ) ≤
          (|lam| + 4) * ((2 * k + 1).factorial : ℝ) := by
      have h1 : (k.factorial : ℝ) ≤ ((2 * k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have h2 : (2 * k ^ 2 + k * (k + 1)) * k.factorial ≤ 4 * (2 * k + 1).factorial := by
        cases k with
        | zero => simp
        | succ m =>
          have ha : 2 * (m + 1) ^ 2 + (m + 1) * (m + 2) ≤ 4 * ((m + 3) * (m + 2)) := by nlinarith
          have hb : (m + 3) * (m + 2) * (m + 1).factorial = (m + 3).factorial := by
            symm; rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), mul_assoc]
          have hc : (m + 3).factorial ≤ (2 * (m + 1) + 1).factorial := Nat.factorial_le (by omega)
          calc (2 * (m + 1) ^ 2 + (m + 1) * (m + 2)) * (m + 1).factorial
              ≤ 4 * ((m + 3) * (m + 2)) * (m + 1).factorial := Nat.mul_le_mul_right _ ha
            _ = 4 * (m + 3).factorial := by rw [mul_assoc, hb]
            _ ≤ 4 * (2 * (m + 1) + 1).factorial := Nat.mul_le_mul_left 4 hc
      have h2R : (2 * (k : ℝ) ^ 2 + (k : ℝ) * ((k : ℝ) + 1)) * (k.factorial : ℝ) ≤
          4 * ((2 * k + 1).factorial : ℝ) := by exact_mod_cast h2
      nlinarith [abs_nonneg lam]
    have hpos1 : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpos2 : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hstep : (2 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) *
        ((|lam| + 2 * (k : ℝ) ^ 2 + (k : ℝ) * ((k : ℝ) + 1)) * ((2 : ℝ) ^ k * W)) * t ^ k ≤
        (|lam| + 4) * W * ((4 * t) ^ k / (k.factorial : ℝ)) := by
      have hlhs : (2 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) *
          ((|lam| + 2 * (k : ℝ) ^ 2 + (k : ℝ) * ((k : ℝ) + 1)) * ((2 : ℝ) ^ k * W)) * t ^ k =
          ((2 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k * W *
            (|lam| + 2 * (k : ℝ) ^ 2 + (k : ℝ) * ((k : ℝ) + 1))) /
            ((2 * k + 1).factorial : ℝ) := by ring
      have hrhs : (|lam| + 4) * W * ((4 * t) ^ k / (k.factorial : ℝ)) =
          ((2 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k * W * (|lam| + 4)) / (k.factorial : ℝ) := by
        rw [h4]; ring
      rw [hlhs, hrhs, div_le_div_iff₀ hpos1 hpos2]
      have hnn : 0 ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k * t ^ k * W := by positivity
      nlinarith
    have hmono := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hterm_bd (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)))
      (pow_nonneg ht k)
    linarith
  -- Step 4: Every coefficient vanishes → polynomial Legendre operator identity!
  have hrec_all : ∀ k : ℕ,
      (if k = 0 then (0 : ℝ) else 2 * (k : ℝ) ^ 2 * (∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * w z)) +
        (lam - (k : ℝ) * ((k : ℝ) + 1)) * (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * w z) = 0 := by
    intro k
    have hc := power_series_zero_coeff hsum_pde hdiag_pde k
    have hne0 : (-1 : ℝ) ^ k * (2 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) ≠ 0 := by
      refine div_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) (by positivity))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    exact (mul_eq_zero.mp hc).resolve_left hne0
  have hrec_a : ∀ k : ℕ, 1 ≤ k →
      2 * (k : ℝ) ^ 2 * (∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * jacobiWeight α β z * (jacobiPoly n α β).eval z) =
        ((k : ℝ) * ((k : ℝ) + 1) - lam) *
          (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * jacobiWeight α β z * (jacobiPoly n α β).eval z) := by
    intro k hk
    have h := hrec_all k
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte] at h
    have heq1 : ∀ j : ℕ, (∫ z in (-1 : ℝ)..1, (1 - z) ^ j * w z) =
        ∫ z in (-1 : ℝ)..1, (1 - z) ^ j * jacobiWeight α β z * (jacobiPoly n α β).eval z := by
      intro j; refine intervalIntegral.integral_congr fun z _ => ?_
      dsimp [w]; rw [jacobiPoly_eval]; ring
    rw [heq1 (k - 1), heq1 k] at h
    linarith
  have hQneg1 : (jacobiPoly n α β).eval (-1) ≠ 0 := by
    rw [jacobiPoly_eval]; exact jacobiValue_neg_one_ne_zero n hβ
  have hβ0 : β = 0 := beta_from_recurrence hα hβ (jacobiPoly n α β) hQneg1 hrec_a
  -- Step 5: Deduce the polynomial identity ∫ (L_z P + lam * P) w = 0 for all P : ℝ[X],
  -- apply to (1 + X)^k, substitute z ↦ -z, and deduce α = 0!
  let Lz : ℝ[X] → ℝ[X] := fun P => ((1 - X ^ 2) * P.derivative).derivative
  have hLz_add : ∀ P Q : ℝ[X], Lz (P + Q) = Lz P + Lz Q := fun P Q => by
    dsimp [Lz]; simp [mul_add]
  have hLz_smul : ∀ (c : ℝ) (P : ℝ[X]), Lz (C c * P) = C c * Lz P := fun c P => by
    dsimp [Lz]
    rw [Polynomial.derivative_C_mul, show (1 - X ^ 2) * (C c * P.derivative) = C c * ((1 - X ^ 2) * P.derivative) by ring,
      Polynomial.derivative_C_mul]
  have hLz_one_sub : ∀ k : ℕ,
      Lz ((1 - X) ^ k) =
        (if k = 0 then (0 : ℝ[X]) else C (2 * (k : ℝ) ^ 2) * (1 - X) ^ (k - 1)) -
          C ((k : ℝ) * ((k : ℝ) + 1)) * (1 - X) ^ k := by
    intro k
    dsimp [Lz]
    cases k with
    | zero => simp
    | succ m =>
      have hd1 : ((1 - X : ℝ[X]) ^ (m + 1)).derivative = -C ((m + 1 : ℕ) : ℝ) * (1 - X) ^ m := by
        rw [Polynomial.derivative_pow, show m + 1 - 1 = m by omega]
        simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
          zero_sub, map_natCast]
        ring
      have hmul : (1 - X ^ 2 : ℝ[X]) * (-C ((m + 1 : ℕ) : ℝ) * (1 - X) ^ m) =
          C ((m + 1 : ℕ) : ℝ) * ((1 - X) ^ (m + 2) - C (2 : ℝ) * (1 - X) ^ (m + 1)) := by
        have h1x2 : (1 - X ^ 2 : ℝ[X]) = (1 - X) * (C (2 : ℝ) - (1 - X)) := by
          simp only [map_ofNat]; ring
        rw [h1x2, pow_succ, pow_succ]
        ring
      rw [hd1, hmul, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
        Polynomial.derivative_C_mul]
      have hd2 : ((1 - X : ℝ[X]) ^ (m + 2)).derivative = -C ((m + 2 : ℕ) : ℝ) * (1 - X) ^ (m + 1) := by
        rw [Polynomial.derivative_pow, show m + 2 - 1 = m + 1 by omega]
        simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
          zero_sub, map_natCast]; ring
      rw [hd2, hd1]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat, map_mul, map_add, map_one, map_ofNat, map_pow]
      ring
  have hLz_poly_zero : ∀ P : ℝ[X],
      ∫ z in (-1 : ℝ)..1, ((Lz P).eval z + lam * P.eval z) * w z = 0 := by
    intro P
    let Q : ℝ[X] := P.comp (1 - X)
    have hP_eq : P = ∑ k ∈ Q.support, C (Q.coeff k) * (1 - X) ^ k := by
      have h1 : Q.comp (1 - X) = P := by
        dsimp [Q]; rw [Polynomial.comp_assoc]
        have : (1 - X : ℝ[X]).comp (1 - X) = X := by simp
        rw [this, Polynomial.comp_X]
      rw [← h1]
      conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
      simp [Polynomial.sum_comp]
    rw [hP_eq]
    have hLz_sum : Lz (∑ k ∈ Q.support, C (Q.coeff k) * (1 - X) ^ k) =
        ∑ k ∈ Q.support, C (Q.coeff k) * Lz ((1 - X) ^ k) := by
      induction Q.support using Finset.induction_on with
      | empty => simp [Lz]
      | @insert k s hk ih =>
        rw [Finset.sum_insert hk, hLz_add, hLz_smul, ih, Finset.sum_insert hk]
    rw [hLz_sum]
    have hexpand : ∀ z : ℝ,
        ((∑ k ∈ Q.support, C (Q.coeff k) * Lz ((1 - X) ^ k)).eval z +
          lam * (∑ k ∈ Q.support, C (Q.coeff k) * (1 - X) ^ k).eval z) * w z =
        ∑ k ∈ Q.support, Q.coeff k *
          (((Lz ((1 - X) ^ k)).eval z + lam * (1 - z) ^ k) * w z) := by
      intro z
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]
      suffices h0 : (∫ z in (-1 : ℝ)..1, ((Lz ((1 - X) ^ k)).eval z + lam * (1 - z) ^ k) * w z) = 0 by
        rw [h0, mul_zero]
      rw [hLz_one_sub k]
      have hterm : ∀ z : ℝ,
          (((if k = 0 then (0 : ℝ[X]) else C (2 * (k : ℝ) ^ 2) * (1 - X) ^ (k - 1)) -
            C ((k : ℝ) * ((k : ℝ) + 1)) * (1 - X) ^ k).eval z + lam * (1 - z) ^ k) * w z =
          (if k = 0 then (0 : ℝ) else 2 * (k : ℝ) ^ 2 * ((1 - z) ^ (k - 1) * w z)) +
            (lam - (k : ℝ) * ((k : ℝ) + 1)) * ((1 - z) ^ k * w z) := by
        intro z
        split_ifs <;> simp <;> ring
      simp_rw [hterm]
      have hi_k : IntervalIntegrable (fun z => (1 - z) ^ k * w z) volume (-1) 1 :=
        hw_int.continuousOn_mul (by fun_prop : Continuous fun z : ℝ => (1 - z) ^ k).continuousOn
      have hi_km1 : IntervalIntegrable (fun z => if k = 0 then (0 : ℝ) else 2 * (k : ℝ) ^ 2 * ((1 - z) ^ (k - 1) * w z)) volume (-1) 1 := by
        split_ifs
        · exact intervalIntegrable_const
        · exact (hw_int.continuousOn_mul (by fun_prop : Continuous fun z : ℝ => (1 - z) ^ (k - 1)).continuousOn).const_mul _
      rw [intervalIntegral.integral_add hi_km1 (hi_k.const_mul _), intervalIntegral.integral_const_mul]
      have h1 : (∫ z in (-1 : ℝ)..1, if k = 0 then (0 : ℝ) else 2 * (k : ℝ) ^ 2 * ((1 - z) ^ (k - 1) * w z)) =
          if k = 0 then 0 else 2 * (k : ℝ) ^ 2 * ∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * w z := by
        split_ifs
        · simp
        · rw [intervalIntegral.integral_const_mul]
      rw [h1]
      exact hrec_all k
    · intro k _
      have hcont : Continuous fun z : ℝ => Q.coeff k * ((Lz ((1 - X) ^ k)).eval z + lam * (1 - z) ^ k) := by
        fun_prop
      have heq : (fun z => Q.coeff k * (((Lz ((1 - X) ^ k)).eval z + lam * (1 - z) ^ k) * w z)) =
          fun z => (Q.coeff k * ((Lz ((1 - X) ^ k)).eval z + lam * (1 - z) ^ k)) * w z := by
        funext z; ring
      rw [heq]
      exact hw_int.continuousOn_mul hcont.continuousOn
  -- Apply hLz_poly_zero to (1 + X)^k!
  have hLz_one_add : ∀ k : ℕ, 1 ≤ k →
      Lz ((1 + X) ^ k) =
        C (2 * (k : ℝ) ^ 2) * (1 + X) ^ (k - 1) - C ((k : ℝ) * ((k : ℝ) + 1)) * (1 + X) ^ k := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    dsimp [Lz]
    have hd1 : ((1 + X : ℝ[X]) ^ (m + 1)).derivative = C ((m + 1 : ℕ) : ℝ) * (1 + X) ^ m := by
      rw [Polynomial.derivative_pow, show m + 1 - 1 = m by omega]
      simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X,
        zero_add, mul_one, map_natCast]
    have hmul : (1 - X ^ 2 : ℝ[X]) * (C ((m + 1 : ℕ) : ℝ) * (1 + X) ^ m) =
        C ((m + 1 : ℕ) : ℝ) * (C (2 : ℝ) * (1 + X) ^ (m + 1) - (1 + X) ^ (m + 2)) := by
      have h1x2 : (1 - X ^ 2 : ℝ[X]) = (1 + X) * (C (2 : ℝ) - (1 + X)) := by
        simp only [map_ofNat]; ring
      rw [h1x2, pow_succ, pow_succ]
      ring
    rw [hd1, hmul, Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_C_mul]
    have hd2 : ((1 + X : ℝ[X]) ^ (m + 2)).derivative = C ((m + 2 : ℕ) : ℝ) * (1 + X) ^ (m + 1) := by
      rw [Polynomial.derivative_pow, show m + 2 - 1 = m + 1 by omega]
      simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X,
        zero_add, mul_one, map_natCast]
    rw [hd2, hd1]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_mul, map_add, map_one,
      map_ofNat, map_pow]
    ring
  let Qneg : ℝ[X] := (jacobiPoly n α β).comp (-X)
  have hrec_b : ∀ k : ℕ, 1 ≤ k →
      2 * (k : ℝ) ^ 2 * (∫ z in (-1 : ℝ)..1, (1 - z) ^ (k - 1) * jacobiWeight β α z * Qneg.eval z) =
        ((k : ℝ) * ((k : ℝ) + 1) - lam) *
          (∫ z in (-1 : ℝ)..1, (1 - z) ^ k * jacobiWeight β α z * Qneg.eval z) := by
    intro k hk
    have h := hLz_poly_zero ((1 + X) ^ k)
    rw [hLz_one_add k hk] at h
    have hexp : ∀ z : ℝ,
        ((C (2 * (k : ℝ) ^ 2) * (1 + X) ^ (k - 1) - C ((k : ℝ) * ((k : ℝ) + 1)) * (1 + X) ^ k).eval z +
          lam * ((1 + X) ^ k).eval z) * w z =
        2 * (k : ℝ) ^ 2 * ((1 + z) ^ (k - 1) * w z) -
          ((k : ℝ) * ((k : ℝ) + 1) - lam) * ((1 + z) ^ k * w z) := by
      intro z; simp; ring
    simp_rw [hexp] at h
    have hi1 : IntervalIntegrable (fun z => (1 + z) ^ (k - 1) * w z) volume (-1) 1 :=
      hw_int.continuousOn_mul (by fun_prop : Continuous fun z : ℝ => (1 + z) ^ (k - 1)).continuousOn
    have hi2 : IntervalIntegrable (fun z => (1 + z) ^ k * w z) volume (-1) 1 :=
      hw_int.continuousOn_mul (by fun_prop : Continuous fun z : ℝ => (1 + z) ^ k).continuousOn
    rw [intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    have hneg_subst : ∀ j : ℕ,
        (∫ z in (-1 : ℝ)..1, (1 + z) ^ j * w z) =
          ∫ z in (-1 : ℝ)..1, (1 - z) ^ j * jacobiWeight β α z * Qneg.eval z := by
      intro j
      have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
        (f := fun z => (1 + z) ^ j * w z)
      simp only [neg_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun z _ => ?_
      dsimp [w, Qneg, jacobiWeight]
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, jacobiPoly_eval]
      have h1 : 1 + -z = 1 - z := by ring
      have h2 : 1 - -z = 1 + z := by ring
      rw [h1, h2]; ring
    rw [hneg_subst (k - 1), hneg_subst k] at h
    linarith
  have hQneg_m1 : Qneg.eval (-1) ≠ 0 := by
    dsimp [Qneg]
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_neg, jacobiPoly_eval]
    exact (jacobiValue_one_pos n hα).ne'
  have hα0 : α = 0 := beta_from_recurrence hβ hα Qneg hQneg_m1 hrec_b
  rcases hne with h1 | h2
  · exact h1 hα0
  · exact h2 hβ0


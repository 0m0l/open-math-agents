import OMAReductions.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1
import Mathlib

-- Reduction ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias.R1.H4.R1
-- Credit: @Falcury

open Filter Finset MeasureTheory
open scoped Topology Classical
namespace OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1_H4_R1

/-- Uniform integrability of the positive tail. The parent's second-moment
hypothesis suffices, without the numerical restriction on its constant. -/
def H1 : Prop :=
  let P4 : ℕ → ℝ := fun n =>
    ∑ j ∈ Finset.range (Nat.log 2 n),
      ∑ p ∈ (Nat.primesLE n).filter (fun p => p ^ (j + 1) ≤ n),
        (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
  let X : ℕ → ℝ := fun n => -(Real.log n / Real.sqrt n) * P4 n
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
    ∑ n ∈ Icc 2 N, (n : ℝ)⁻¹ * max (X n - K) 0 ≤ ε * Real.log N

/-- Each sufficiently late log-time block admits a translate of one fixed
tent detecting a positive signed excess of the ordinary prime race over 10. -/
def H2 : Prop :=
  let V : ℝ → ℝ := fun y =>
    if 2 ≤ Real.exp y then (y / Real.exp (y / 2)) *
      (((Nat.floor (Real.exp y)).primeCountingMod 4 3 : ℝ) -
        (Nat.floor (Real.exp y)).primeCountingMod 4 1) else 0
  ∃ Y L w c : ℝ, 0 ≤ Y ∧ 0 < L ∧ 0 < w ∧ 0 < c ∧ ∀ j : ℕ, ∃ z : ℝ,
    c ≤ ∫ y in (Y + j * L)..(Y + ((j+1 : ℕ) : ℝ) * L),
      max (1 - |y-z| / w) 0 * (V y - 10)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb60830636bff4d58d38f957dcdb42b1bfad8d4b/proofs/ChebyshevBias.knapowski_turan_natural_density_false.lean (via LTS Wiki)
-- Adapted from the logarithmic cells in the merged proof, based on tkaiman's
-- Apache-2.0 PR 22748. Here the sign is reversed and the excess is shifted.

lemma measurable_raceE :
    Measurable (fun y : ℝ =>
      if 2 ≤ Real.exp y then
        (y / Real.exp (y / 2)) *
          (((Nat.floor (Real.exp y)).primeCountingMod 4 3 : ℝ) -
           (Nat.floor (Real.exp y)).primeCountingMod 4 1)
      else 0) := by
  have hexp : Measurable Real.exp := Real.continuous_exp.measurable
  have hfloor : Measurable (fun y : ℝ => Nat.floor (Real.exp y)) :=
    Nat.floor_mono.measurable.comp hexp
  have hdiff : Measurable (fun n : ℕ =>
      (n.primeCountingMod 4 3 : ℝ) - n.primeCountingMod 4 1) :=
    measurable_of_countable _
  have hscale : Measurable (fun y : ℝ => y / Real.exp (y / 2)) :=
    measurable_id.div (hexp.comp (measurable_id.div_const 2))
  exact Measurable.ite (measurableSet_Ici.preimage hexp)
    (hscale.mul (hdiff.comp hfloor)) measurable_const

lemma raceE_bounded_on_Icc (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Set.Icc a b,
      |(if 2 ≤ Real.exp y then
          (y / Real.exp (y / 2)) *
            (((Nat.floor (Real.exp y)).primeCountingMod 4 3 : ℝ) -
             (Nat.floor (Real.exp y)).primeCountingMod 4 1)
        else 0)| ≤ C := by
  let K : ℕ := Nat.floor (Real.exp b)
  let D : ℝ := ∑ k ∈ Finset.range (K + 1),
    |(k.primeCountingMod 4 3 : ℝ) - k.primeCountingMod 4 1|
  refine ⟨(max |a| |b| / Real.exp (a / 2)) * D, ?_, fun y hy => ?_⟩
  · exact mul_nonneg (div_nonneg (le_trans (abs_nonneg a) (le_max_left _ _))
      (Real.exp_pos _).le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · split_ifs with h2
    · rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _)]
      have hy_abs : |y| ≤ max |a| |b| := by
        rw [abs_le]
        constructor
        · linarith [hy.1, neg_abs_le a, le_max_left |a| |b|]
        · linarith [hy.2, le_abs_self b, le_max_right |a| |b|]
      have hexp_le : Real.exp (a / 2) ≤ Real.exp (y / 2) :=
        Real.exp_le_exp.mpr (by linarith [hy.1])
      have hscale : |y| / Real.exp (y / 2) ≤ max |a| |b| / Real.exp (a / 2) :=
        div_le_div₀ (le_trans (abs_nonneg a) (le_max_left _ _)) hy_abs
          (Real.exp_pos _) hexp_le
      have hn_le : Nat.floor (Real.exp y) ≤ K :=
        Nat.floor_mono (Real.exp_le_exp.mpr hy.2)
      have hmem : Nat.floor (Real.exp y) ∈ Finset.range (K + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le)
      have hdiff_le : |((Nat.floor (Real.exp y)).primeCountingMod 4 3 : ℝ) -
          (Nat.floor (Real.exp y)).primeCountingMod 4 1| ≤ D :=
        Finset.single_le_sum
          (f := fun k : ℕ => |(k.primeCountingMod 4 3 : ℝ) - k.primeCountingMod 4 1|)
          (fun k _ => abs_nonneg _) hmem
      exact mul_le_mul hscale hdiff_le (abs_nonneg _)
        (div_nonneg (le_trans (abs_nonneg a) (le_max_left _ _)) (Real.exp_pos _).le)
    · rw [abs_zero]
      exact mul_nonneg (div_nonneg (le_trans (abs_nonneg a) (le_max_left _ _))
        (Real.exp_pos _).le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma raceE_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ =>
      if 2 ≤ Real.exp y then
        (y / Real.exp (y / 2)) *
          (((Nat.floor (Real.exp y)).primeCountingMod 4 3 : ℝ) -
           (Nat.floor (Real.exp y)).primeCountingMod 4 1)
      else 0) volume a b := by
  obtain ⟨C, _, hC⟩ := raceE_bounded_on_Icc (min a b) (max a b)
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    measurable_raceE.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs]
  exact hC y (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc] using hy))

lemma raceE_pos_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ =>
      max ((if 2 ≤ Real.exp y then
        (y / Real.exp (y / 2)) *
          (((Nat.floor (Real.exp y)).primeCountingMod 4 3 : ℝ) -
           (Nat.floor (Real.exp y)).primeCountingMod 4 1)
      else 0) - 10) 0) volume a b := by
  have hf := (raceE_intervalIntegrable a b).sub (intervalIntegrable_const (c := (10:ℝ)))
  have eq (x : ℝ) : max x 0 = (x + ‖x‖) / 2 := by
    rw [Real.norm_eq_abs]
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h]; ring
    · rw [max_eq_left h,abs_of_nonneg h]; ring
  simp_rw [eq]
  exact (hf.add hf.norm).div_const 2

lemma continuous_pos_integral_le_discrete (Y : ℝ) (N : ℕ)
    (_hY0 : 0 ≤ Y) (hN2 : 2 ≤ N) (hYN : Y ≤ Real.log (N + 1 : ℕ)) :
    let E : ℝ → ℝ := fun y =>
      if 2 ≤ Real.exp y then
        (y / Real.exp (y / 2)) *
          (((Nat.floor (Real.exp y)).primeCountingMod 4 3 : ℝ) -
           (Nat.floor (Real.exp y)).primeCountingMod 4 1)
      else 0
    ∫ y in (0 : ℝ)..Y, max (E y - 10) 0 ≤
      2 * ∑ j ∈ Finset.Icc 2 N, (1 / (j : ℝ)) *
        max ((Real.log j / Real.sqrt j) *
          ((j.primeCountingMod 4 3 : ℝ) - j.primeCountingMod 4 1) - 5) 0 := by
  intro E
  have hlog2_pos : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog_mono : Real.log 2 ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ N + 1 by omega))
  have hstep1 : ∫ y in (0 : ℝ)..Y, max (E y - 10) 0 ≤
      ∫ y in (0 : ℝ)..Real.log ((N + 1 : ℕ) : ℝ), max (E y - 10) 0 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (raceE_pos_intervalIntegrable 0 Y)
      (raceE_pos_intervalIntegrable Y (Real.log ((N + 1 : ℕ) : ℝ)))
    have htail_nn : 0 ≤ ∫ y in Y..Real.log ((N + 1 : ℕ) : ℝ), max (E y - 10) 0 :=
      intervalIntegral.integral_nonneg hYN fun _ _ => le_max_right _ _
    linarith
  have hzero : ∫ y in (0 : ℝ)..Real.log 2, max (E y - 10) 0 = 0 := by
    rw [intervalIntegral.integral_of_le hlog2_pos, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hexp_lt : Real.exp y < 2 := by
      have := Real.exp_lt_exp.mpr hy.2
      rwa [Real.exp_log (by norm_num)] at this
    have hE0 : E y = 0 := if_neg (not_le.mpr hexp_lt)
    norm_num [hE0]
  have hstep2 : ∫ y in (0 : ℝ)..Real.log ((N + 1 : ℕ) : ℝ), max (E y - 10) 0 =
      ∫ y in Real.log 2..Real.log ((N + 1 : ℕ) : ℝ), max (E y - 10) 0 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (raceE_pos_intervalIntegrable 0 (Real.log 2))
      (raceE_pos_intervalIntegrable (Real.log 2) (Real.log ((N + 1 : ℕ) : ℝ)))
    linarith
  have hsum_eq_all : ∀ n : ℕ, 2 ≤ n →
      ∫ y in Real.log 2..Real.log ((n + 1 : ℕ) : ℝ), max (E y - 10) 0 =
        ∑ j ∈ Finset.Icc 2 n, ∫ y in Real.log (j : ℝ)..Real.log ((j + 1 : ℕ) : ℝ), max (E y - 10) 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp; norm_num
    | succ m hm ih =>
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih]
      have hadj : (∫ y in Real.log 2..Real.log ((m + 1 : ℕ) : ℝ), max (E y - 10) 0) +
          (∫ y in Real.log ((m + 1 : ℕ) : ℝ)..Real.log ((m + 1 + 1 : ℕ) : ℝ), max (E y - 10) 0) =
          ∫ y in Real.log 2..Real.log ((m + 1 + 1 : ℕ) : ℝ), max (E y - 10) 0 :=
        intervalIntegral.integral_add_adjacent_intervals
          (raceE_pos_intervalIntegrable (Real.log 2) (Real.log ((m + 1 : ℕ) : ℝ)))
          (raceE_pos_intervalIntegrable (Real.log ((m + 1 : ℕ) : ℝ))
            (Real.log ((m + 1 + 1 : ℕ) : ℝ)))
      linarith
  have hsum_eq := hsum_eq_all N hN2
  have hpiece : ∀ j ∈ Finset.Icc 2 N,
      ∫ y in Real.log (j : ℝ)..Real.log ((j + 1 : ℕ) : ℝ), max (E y - 10) 0 ≤
        2 * ((1 / (j : ℝ)) *
          max ((Real.log j / Real.sqrt j) *
            ((j.primeCountingMod 4 3 : ℝ) - j.primeCountingMod 4 1) - 5) 0) := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hj1pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hle : Real.log (j : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
      Real.log_le_log hjpos (by exact_mod_cast (show j ≤ j + 1 by omega))
    let Mj : ℝ := 2 * max ((Real.log j / Real.sqrt j) *
      ((j.primeCountingMod 4 3 : ℝ) - j.primeCountingMod 4 1) - 5) 0
    have hMj_nn : 0 ≤ Mj := mul_nonneg (by norm_num) (le_max_right _ _)
    have hle_int : ∫ y in Real.log (j : ℝ)..Real.log ((j + 1 : ℕ) : ℝ), max (E y - 10) 0 ≤
        ∫ _ in Real.log (j : ℝ)..Real.log ((j + 1 : ℕ) : ℝ), Mj := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_mono_on
        ((raceE_pos_intervalIntegrable (Real.log (j : ℝ)) (Real.log ((j + 1 : ℕ) : ℝ))).1.mono_set
          Set.Ioo_subset_Ioc_self)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun y hy => ?_
      have hexp_gt : (j : ℝ) < Real.exp y := by
        have := Real.exp_lt_exp.mpr hy.1
        rwa [Real.exp_log hjpos] at this
      have hexp_lt : Real.exp y < ((j + 1 : ℕ) : ℝ) := by
        have := Real.exp_lt_exp.mpr hy.2
        rwa [Real.exp_log hj1pos] at this
      have h2le : 2 ≤ Real.exp y :=
        le_trans (by exact_mod_cast hj2) hexp_gt.le
      have hfl : Nat.floor (Real.exp y) = j := by
        rw [Nat.floor_eq_iff (Real.exp_pos y).le]
        exact ⟨hexp_gt.le, by simpa using hexp_lt⟩
      have hEy : E y = (y / Real.exp (y / 2)) *
          ((j.primeCountingMod 4 3 : ℝ) - j.primeCountingMod 4 1) := by
        simp [E, h2le, hfl]
      rw [hEy]
      have hy_pos : 0 < y := lt_of_le_of_lt (Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by omega))) hy.1
      have hy_le : y ≤ 2 * Real.log (j : ℝ) := by
        have hsq : ((j + 1 : ℕ) : ℝ) ≤ (j : ℝ) ^ 2 := by
          have : j + 1 ≤ j * j := by nlinarith
          have hcast : ((j + 1 : ℕ) : ℝ) ≤ ((j * j : ℕ) : ℝ) := by exact_mod_cast this
          simpa [sq] using hcast
        calc
          y ≤ Real.log ((j + 1 : ℕ) : ℝ) := hy.2.le
          _ ≤ Real.log ((j : ℝ) ^ 2) := Real.log_le_log hj1pos hsq
          _ = 2 * Real.log (j : ℝ) := by rw [Real.log_pow]; ring
      have hsqrt_le : Real.sqrt (j : ℝ) ≤ Real.exp (y / 2) := by
        have h1 : Real.sqrt (j : ℝ) = Real.exp (Real.log (j : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hjpos]; ring_nf
        rw [h1]
        exact Real.exp_le_exp.mpr (by linarith [hy.1])
      have hratio : y / Real.exp (y / 2) ≤ 2 * (Real.log (j : ℝ) / Real.sqrt (j : ℝ)) := by
        calc
          y / Real.exp (y / 2) ≤ (2 * Real.log (j : ℝ)) / Real.sqrt (j : ℝ) :=
            div_le_div₀ (by positivity) hy_le (Real.sqrt_pos.mpr hjpos) hsqrt_le
          _ = 2 * (Real.log (j : ℝ) / Real.sqrt (j : ℝ)) := by ring
      set d : ℝ := (j.primeCountingMod 4 3 : ℝ) - j.primeCountingMod 4 1
      dsimp [Mj]
      apply max_le _ (by positivity)
      rcases le_total d 0 with hd | hd
      · have hn := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hy_pos.le (Real.exp_pos (y/2)).le) hd
        linarith [le_max_right ((Real.log j / Real.sqrt j) * d - 5) (0:ℝ)]
      · linarith [mul_le_mul_of_nonneg_right hratio hd,
          le_max_left ((Real.log j / Real.sqrt j) * d - 5) (0:ℝ)]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
    have hlen : Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ 1 / (j : ℝ) := by
      rw [← Real.log_div hj1pos.ne' hjpos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hj1pos hjpos)
      have h2 : ((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1 = 1 / (j : ℝ) := by
        push_cast; field_simp; ring
      linarith
    have hmul : (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) * Mj ≤ (1 / (j : ℝ)) * Mj :=
      mul_le_mul_of_nonneg_right hlen hMj_nn
    have hfinal : (1 / (j : ℝ)) * Mj =
        2 * ((1 / (j : ℝ)) * max ((Real.log (j : ℝ) / Real.sqrt (j : ℝ)) *
          ((j.primeCountingMod 4 3 : ℝ) - j.primeCountingMod 4 1) - 5) 0) := by
      dsimp [Mj]; ring
    linarith
  calc
    ∫ y in (0 : ℝ)..Y, max (E y - 10) 0
        ≤ ∫ y in Real.log 2..Real.log ((N + 1 : ℕ) : ℝ), max (E y - 10) 0 := by linarith
    _ = ∑ j ∈ Finset.Icc 2 N, ∫ y in Real.log (j : ℝ)..Real.log ((j + 1 : ℕ) : ℝ), max (E y - 10) 0 :=
          hsum_eq
    _ ≤ ∑ j ∈ Finset.Icc 2 N,
          2 * ((1 / (j : ℝ)) * max ((Real.log j / Real.sqrt j) *
            ((j.primeCountingMod 4 3 : ℝ) - j.primeCountingMod 4 1) - 5) 0) :=
          Finset.sum_le_sum hpiece
    _ = 2 * ∑ j ∈ Finset.Icc 2 N, (1 / (j : ℝ)) *
          max ((Real.log j / Real.sqrt j) *
            ((j.primeCountingMod 4 3 : ℝ) - j.primeCountingMod 4 1) - 5) 0 := by
          rw [← Finset.mul_sum]


lemma blocks (V : ℝ → ℝ) (iv : ∀ a b, IntervalIntegrable V volume a b)
    (ip : ∀ a b, IntervalIntegrable (fun y => max (V y - 10) 0) volume a b)
    {Y L w c : ℝ} (hy : 0 ≤ Y) (hl : 0 < L) (hw : 0 < w)
    (peaks : ∀ j : ℕ, ∃ z : ℝ,
      c ≤ ∫ y in (Y + j * L)..(Y + ((j+1 : ℕ) : ℝ) * L),
        max (1 - |y-z| / w) 0 * (V y - 10)) (j : ℕ) :
    (j : ℝ) * c ≤ ∫ y in (0 : ℝ)..(Y + j * L), max (V y - 10) 0 := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact intervalIntegral.integral_nonneg hy fun _ _ => le_max_right _ _
  | succ j ih =>
    obtain ⟨z,hz⟩ := peaks j
    let a := Y + (j:ℝ)*L
    let b := Y + ((j+1:ℕ):ℝ)*L
    have hab : a ≤ b := by unfold a b; push_cast; linarith
    have cont : Continuous (fun y : ℝ => max (1 - |y-z| / w) 0) := by fun_prop
    have hint := ((iv a b).sub (intervalIntegrable_const (c := (10:ℝ)))).continuousOn_mul
      cont.continuousOn
    have step : c ≤ ∫ y in a..b, max (V y - 10) 0 := by
      apply hz.trans
      apply intervalIntegral.integral_mono_on hab hint (ip a b)
      intro y _
      have ht : max (1 - |y-z| / w) 0 ≤ 1 :=
        max_le (sub_le_self _ (div_nonneg (abs_nonneg _) hw.le)) zero_le_one
      exact (mul_le_mul_of_nonneg_left (le_max_left (V y - 10) 0) (le_max_right _ _)).trans
        (mul_le_of_le_one_left (le_max_right _ _) ht)
    rw [← intervalIntegral.integral_add_adjacent_intervals (ip 0 a) (ip a b)]
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih step

lemma price (X E : ℕ → ℝ) (hc : ∀ᶠ n in atTop, E n - X n ≤ 4) :
    ∃ C : ℝ, ∀ N : ℕ, ∀ K : ℝ, 1 ≤ K →
      ∑ n ∈ Icc 2 N, (1 / (n:ℝ)) * max (E n - 5) 0 ≤
        C + K * (∑ n ∈ (Icc 2 N).filter (fun n => 1 < X n), (n:ℝ)⁻¹) +
        ∑ n ∈ Icc 2 N, (n:ℝ)⁻¹ * max (X n - K) 0 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp hc
  let f (n : ℕ) := (n:ℝ)⁻¹ * max (E n - 5) 0
  have hf (n : ℕ) : 0 ≤ f n := mul_nonneg (by positivity) (le_max_right _ _)
  refine ⟨∑ n ∈ range T, f n, fun N K hK => ?_⟩
  have bound : ∑ n ∈ Icc 2 N, (if n < T then f n else 0) ≤ ∑ n ∈ range T, f n := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun n hn => mem_range.mpr (mem_filter.mp hn).2) (fun n _ _ => hf n)
  rw [sum_filter, mul_sum]
  apply le_trans _ (add_le_add_left (add_le_add_left bound _) _)
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  rw [one_div]
  by_cases hn : n < T
  · rw [if_pos hn]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
      (mul_nonneg (by linarith) (by split <;> positivity)))
      (mul_nonneg (by positivity) (le_max_right _ _))
  rw [if_neg hn, zero_add]
  have h := hT n (by omega)
  by_cases hx : 1 < X n
  · rw [if_pos hx, mul_comm K, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply max_le <;> linarith [le_max_left (X n-K) 0, le_max_right (X n-K) 0]
  · rw [if_neg hx,mul_zero,zero_add,max_eq_right (by linarith : E n - 5 ≤ 0),mul_zero]
    exact mul_nonneg (by positivity) (le_max_right _ _)

lemma uniform_of_moment (X : ℕ → ℝ) {B : ℝ} (hb : 0 < B)
    (hm : ∀ᶠ N : ℕ in atTop, ∑ n ∈ Icc 2 N, (n:ℝ)⁻¹ * X n ^ 2 ≤ B * Real.log N)
    (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∑ n ∈ Icc 2 N, (n:ℝ)⁻¹ * max (X n - K) 0 ≤ ε * Real.log N := by
  let K := 1 + B / ε
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have kp : 0 < K := by linarith
  refine ⟨K,hk,?_⟩
  filter_upwards [hm,eventually_ge_atTop 1] with N hN hn
  apply le_of_mul_le_mul_left _ kp
  rw [mul_sum, ← mul_assoc]
  refine le_trans ?_ (hN.trans (mul_le_mul_of_nonneg_right ?_
    (Real.log_nonneg (by exact_mod_cast hn))))
  · apply sum_le_sum
    intro n _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total (X n - K) 0 with h|h
    · rw [max_eq_right h,mul_zero]; exact sq_nonneg _
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (X n - K),sq_nonneg (X n)]
  · exact (div_le_iff₀ he).mp (le_add_of_nonneg_left zero_le_one)

lemma tail_of_second_moment : OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1.H3 → H1 := by
  rintro ⟨B,hb,_,hm⟩
  exact uniform_of_moment _ hb hm

theorem main : H1 → H2 → OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1.H4 := by
  intro ui peaks
  unfold OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1.H4
  intro P4 X
  let E := fun n : ℕ => Real.log n / Real.sqrt n *
    ((n.primeCountingMod 4 3 : ℝ) - n.primeCountingMod 4 1)
  let V := fun y : ℝ =>
    if 2 ≤ Real.exp y then (y / Real.exp (y / 2)) *
      (((Nat.floor (Real.exp y)).primeCountingMod 4 3 : ℝ) -
        (Nat.floor (Real.exp y)).primeCountingMod 4 1) else 0
  obtain ⟨Y,L,w,c,hy,hl,hw,hc,hp⟩ := peaks
  have hshift : ∀ᶠ n in atTop, E n - X n ≤ 4 :=
    OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1.unconditional_shift_bounds.mono (fun _ h => h.2)
  obtain ⟨C,hC⟩ := price X E hshift
  let ε := c / (8 * (Y+L))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK,hu⟩ := ui ε he
  have hk : 0 < K := by linarith
  refine ⟨ε/K,by positivity,fun M => ?_⟩
  let t (j : ℕ) := Y + (j:ℝ)*L
  let N (j : ℕ) := ⌊Real.exp (t j)⌋₊
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hl)
  have hn : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp ht)
  obtain ⟨j,hj,hM,hN,hU,hbig⟩ := ((eventually_ge_atTop 1).and
    ((hn.eventually (eventually_ge_atTop M)).and ((hn.eventually (eventually_ge_atTop 2)).and
    ((hn.eventually hu).and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*C/c))))))).exists
  have hjr : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hlarge := (div_le_iff₀ hc).mp hbig
  have htop : t j ≤ Real.log ((N j + 1 : ℕ) : ℝ) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hlo : Real.log (N j) ≤ (j:ℝ)*(Y+L) := by
    have pos : (0:ℝ) < N j := by exact_mod_cast (show 0 < N j by omega)
    apply le_trans (Real.log_le_log pos (Nat.floor_le (Real.exp_pos (t j)).le))
    rw [Real.log_exp]
    dsimp [t]
    nlinarith
  have hcost : ε * Real.log (N j) ≤ (j:ℝ)*c/8 := by
    apply (mul_le_mul_of_nonneg_left hlo he.le).trans
    unfold ε
    have : 0 < Y + L := by positivity
    field_simp
    exact le_rfl
  have hs := blocks V raceE_intervalIntegrable raceE_pos_intervalIntegrable hy hl hw hp j
  have hcell := continuous_pos_integral_le_discrete (t j) (N j) (by unfold t; positivity) hN htop
  have htotal := hs.trans (hcell.trans (mul_le_mul_of_nonneg_left (hC (N j) K hK) (by norm_num)))
  refine ⟨N j,hM,?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hk]
  change ∑ n ∈ Icc 2 (N j), (n:ℝ)⁻¹ * max (X n - K) 0 ≤ ε * Real.log (N j) at hU
  linarith only [htotal,hU,hcost,hlarge,hjr,hc]

end OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1_H4_R1

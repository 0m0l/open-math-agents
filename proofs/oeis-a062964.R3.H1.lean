import OMAReductions.R_oeis_a062964_R3
import Mathlib

open OMA.S_oeis_a062964

namespace OMA.P_oeis_a062964_R3_H1

open Filter Topology Finset intervalIntegral

/-- The `k`-th term of the Bailey–Borwein–Plouffe series for `π`. -/
private noncomputable def q0 (k : ℕ) : ℝ :=
  (4 / (8 * (k : ℝ) + 1) - 2 / (8 * (k : ℝ) + 4) - 1 / (8 * (k : ℝ) + 5) -
    1 / (8 * (k : ℝ) + 6)) / (16 : ℝ) ^ k

/-- The rational integrand obtained by summing the BBP geometric series. -/
private noncomputable def q1 (u : ℝ) : ℝ :=
  16 * (4 - 2 * u ^ 3 - u ^ 4 - u ^ 5) / (16 - u ^ 8)

/-- Explicit antiderivative of `q1` on `[0, 1]`. -/
private noncomputable def q2 (u : ℝ) : ℝ :=
  2 * Real.log (2 - u ^ 2) - 2 * Real.log ((u - 1) ^ 2 + 1) + 4 * Real.arctan (u - 1)

/-- Partial-fraction identity for the rational correction in `OMA.S_oeis_a062964.x`. -/
private lemma q3 (k : ℕ) :
    (120 * ((k : ℝ) + 1) ^ 2 - 89 * ((k : ℝ) + 1) + 16) /
        (512 * ((k : ℝ) + 1) ^ 4 - 1024 * ((k : ℝ) + 1) ^ 3 +
          712 * ((k : ℝ) + 1) ^ 2 - 206 * ((k : ℝ) + 1) + 21) =
      4 / (8 * (k : ℝ) + 1) - 2 / (8 * (k : ℝ) + 4) - 1 / (8 * (k : ℝ) + 5) -
        1 / (8 * (k : ℝ) + 6) := by
  have h1 : (8 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (8 * (k : ℝ) + 4) ≠ 0 := by positivity
  have h5 : (8 * (k : ℝ) + 5) ≠ 0 := by positivity
  have h6 : (8 * (k : ℝ) + 6) ≠ 0 := by positivity
  have hfac : 512 * ((k : ℝ) + 1) ^ 4 - 1024 * ((k : ℝ) + 1) ^ 3 +
      712 * ((k : ℝ) + 1) ^ 2 - 206 * ((k : ℝ) + 1) + 21 =
      (8 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (8 * (k : ℝ) + 5) * (4 * (k : ℝ) + 3) := by
    ring
  rw [hfac]
  have h2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
  field_simp [h1, h2, h3, h4, h5, h6]
  ring

/-- Step 1: `16 * (x n : ℝ) / 16 ^ n` equals the `n`-th partial sum of the BBP series. -/
private lemma q4 :
    ∀ n : ℕ, 16 * (OMA.S_oeis_a062964.x n : ℝ) / (16 : ℝ) ^ n =
      ∑ k ∈ Finset.range n, q0 k
  | 0 => by simp [OMA.S_oeis_a062964.x]
  | n + 1 => by
    rw [Finset.sum_range_succ, ← q4 n]
    simp only [OMA.S_oeis_a062964.x, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sub,
      Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
    rw [q3 n, q0, pow_succ]
    have h16 : (16 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h16]

/-- Step 2: Each BBP term is an elementary polynomial integral on `[0, 1]`. -/
private lemma q5 (k : ℕ) :
    q0 k = ∫ u in (0 : ℝ)..1, (u ^ 8 / 16) ^ k * (4 - 2 * u ^ 3 - u ^ 4 - u ^ 5) := by
  have heq : ∀ u : ℝ,
      (u ^ 8 / 16) ^ k * (4 - 2 * u ^ 3 - u ^ 4 - u ^ 5) =
        (4 / (16 : ℝ) ^ k) * u ^ (8 * k) - (2 / (16 : ℝ) ^ k) * u ^ (8 * k + 3) -
          (1 / (16 : ℝ) ^ k) * u ^ (8 * k + 4) - (1 / (16 : ℝ) ^ k) * u ^ (8 * k + 5) := by
    intro u
    rw [div_pow, ← pow_mul]
    simp only [pow_add]
    ring
  simp_rw [heq]
  have hint : ∀ (c : ℝ) (j : ℕ),
      IntervalIntegrable (fun u : ℝ => c * u ^ j) MeasureTheory.volume 0 1 := fun c j =>
    (continuous_const.mul (continuous_pow j)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub
        (((hint _ _).sub (hint _ _)).sub (hint _ _)) (hint _ _),
      intervalIntegral.integral_sub ((hint _ _).sub (hint _ _)) (hint _ _),
      intervalIntegral.integral_sub (hint _ _) (hint _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]
  unfold q0
  push_cast
  ring

/-- Continuity of `q1` on `[0, 1]`. -/
private lemma q6 : ContinuousOn q1 (Set.uIcc 0 1) := by
  unfold q1
  refine ContinuousOn.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hu8 : u ^ 8 ≤ 1 := pow_le_one₀ hu.1 hu.2
    linarith

/-- Step 3: Splitting the `n`-th BBP partial sum into the main integral minus the remainder. -/
private lemma q7 (n : ℕ) :
    ∑ k ∈ Finset.range n, q0 k =
      (∫ u in (0 : ℝ)..1, q1 u) -
        (∫ u in (0 : ℝ)..1, q1 u * (u ^ 8 / 16) ^ n) := by
  simp_rw [q5]
  rw [← intervalIntegral.integral_finsetSum]
  swap
  · intro k _
    exact (by fun_prop : Continuous fun u : ℝ =>
      (u ^ 8 / 16) ^ k * (4 - 2 * u ^ 3 - u ^ 4 - u ^ 5)).intervalIntegrable 0 1
  have hint_main : IntervalIntegrable q1 MeasureTheory.volume 0 1 :=
    q6.intervalIntegrable
  have hint_rem : IntervalIntegrable
      (fun u : ℝ => q1 u * (u ^ 8 / 16) ^ n) MeasureTheory.volume 0 1 :=
    (q6.mul (by fun_prop)).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint_main hint_rem]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
  have hu8 : u ^ 8 ≤ 1 := pow_le_one₀ hu.1 hu.2
  have hr_ne : u ^ 8 / 16 ≠ 1 := by linarith
  have hden : (16 : ℝ) - u ^ 8 ≠ 0 := by linarith
  have hden3 : u ^ 8 - 16 ≠ 0 := by linarith
  rw [← Finset.sum_mul, geom_sum_eq hr_ne]
  unfold q1
  have hden2 : u ^ 8 / 16 - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
  field_simp [hden, hden2, hden3]
  ring

/-- Step 4a: Derivative of `q2` equals `q1` on `[0, 1]`. -/
private lemma q8 {u : ℝ} (hu : u ∈ Set.uIcc (0 : ℝ) 1) :
    HasDerivAt q2 (q1 u) u := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
  have h1_pos : (0 : ℝ) < 2 - u ^ 2 := by
    have : u ^ 2 ≤ 1 := pow_le_one₀ hu.1 hu.2
    linarith
  have h2_pos : (0 : ℝ) < (u - 1) ^ 2 + 1 := by positivity
  have hden : (16 : ℝ) - u ^ 8 ≠ 0 := by
    have : u ^ 8 ≤ 1 := pow_le_one₀ hu.1 hu.2
    linarith
  have hd1 : HasDerivAt (fun t : ℝ => 2 * Real.log (2 - t ^ 2))
      (2 * ((-2 * u) / (2 - u ^ 2))) u := by
    have hinner : HasDerivAt (fun t : ℝ => 2 - t ^ 2) (-2 * u) u :=
      ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_pow 2 u)).congr_deriv (by norm_num)
    simpa using (hinner.log h1_pos.ne').const_mul 2
  have hd2 : HasDerivAt (fun t : ℝ => 2 * Real.log ((t - 1) ^ 2 + 1))
      (2 * ((2 * (u - 1)) / ((u - 1) ^ 2 + 1))) u := by
    have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 u := (hasDerivAt_id u).sub_const 1
    have hsq : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (u - 1)) u :=
      (hsub.pow 2).congr_deriv (by norm_num)
    have hinner : HasDerivAt (fun t : ℝ => (t - 1) ^ 2 + 1) (2 * (u - 1)) u :=
      hsq.add_const 1
    simpa using (hinner.log h2_pos.ne').const_mul 2
  have hd3 : HasDerivAt (fun t : ℝ => 4 * Real.arctan (t - 1))
      (4 * (1 / (1 + (u - 1) ^ 2))) u := by
    have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 u := (hasDerivAt_id u).sub_const 1
    have harctan : HasDerivAt (fun t : ℝ => Real.arctan (t - 1)) (1 / (1 + (u - 1) ^ 2)) u := by
      have h := (Real.hasDerivAt_arctan (u - 1)).comp u hsub
      exact h.congr_deriv (mul_one _)
    exact harctan.const_mul 4
  have hd_all := (hd1.sub hd2).add hd3
  have halg :
      2 * ((-2 * u) / (2 - u ^ 2)) - 2 * ((2 * (u - 1)) / ((u - 1) ^ 2 + 1)) +
        4 * (1 / (1 + (u - 1) ^ 2)) = q1 u := by
    unfold q1
    have h1_ne : 2 - u ^ 2 ≠ 0 := h1_pos.ne'
    have h2_ne : (u - 1) ^ 2 + 1 ≠ 0 := h2_pos.ne'
    have h3_ne : 1 + (u - 1) ^ 2 ≠ 0 := by linarith
    field_simp [h1_ne, h2_ne, h3_ne, hden]
    ring
  rw [halg] at hd_all
  exact hd_all

/-- Step 4b: Exact evaluation `∫ u in 0..1, q1 u = Real.pi`. -/
private lemma q9 :
    ∫ u in (0 : ℝ)..1, q1 u = Real.pi := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => q8 hu) q6.intervalIntegrable]
  unfold q2
  norm_num [Real.log_one, Real.arctan_zero, Real.arctan_neg, Real.arctan_one]
  ring

/-- Step 5: The remainder integral converges to `0` at geometric rate `(1 / 16)^n`. -/
private lemma q10 :
    Tendsto (fun n : ℕ => ∫ u in (0 : ℝ)..1, q1 u * (u ^ 8 / 16) ^ n) atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ,
      ‖∫ u in (0 : ℝ)..1, q1 u * (u ^ 8 / 16) ^ n‖ ≤ 5 * (1 / 16 : ℝ) ^ n := by
    intro n
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖q1 u * (u ^ 8 / 16) ^ n‖ ≤ 5 * (1 / 16 : ℝ) ^ n := by
      intro u hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u ≤ 1 := hu.2
      have hg_bound : |q1 u| ≤ 5 := by
        unfold q1
        have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
        have hu4 : u ^ 4 ≤ 1 := pow_le_one₀ hu0 hu1
        have hu5 : u ^ 5 ≤ 1 := pow_le_one₀ hu0 hu1
        have hu8 : u ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
        have hnum_nonneg : 0 ≤ 16 * (4 - 2 * u ^ 3 - u ^ 4 - u ^ 5) := by nlinarith
        have hden_pos : 0 < 16 - u ^ 8 := by linarith
        rw [abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le), div_le_iff₀ hden_pos]
        have hu3_nn : 0 ≤ u ^ 3 := by positivity
        have hu4_nn : 0 ≤ u ^ 4 := by positivity
        have hu5_nn : 0 ≤ u ^ 5 := by positivity
        linarith
      have hpow_bound : |(u ^ 8 / 16) ^ n| ≤ (1 / 16 : ℝ) ^ n := by
        have hnn : 0 ≤ u ^ 8 / 16 := by positivity
        rw [abs_of_nonneg (pow_nonneg hnn n)]
        refine pow_le_pow_left₀ hnn ?_ n
        have hu8 : u ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
        linarith
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hg_bound hpow_bound (abs_nonneg _) (by norm_num)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simpa using hle
  have hlim : Tendsto (fun n : ℕ => 5 * (1 / 16 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
        (by norm_num : (1 / 16 : ℝ) < 1)).const_mul 5
  exact squeeze_zero_norm hbound hlim


/-- `q1` is nonnegative and at most `5` on `[0, 1]`. -/
private lemma q11 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ q1 u ∧ q1 u ≤ 5 := by
  unfold q1
  have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
  have hu4 : u ^ 4 ≤ 1 := pow_le_one₀ hu0 hu1
  have hu5 : u ^ 5 ≤ 1 := pow_le_one₀ hu0 hu1
  have hu8 : u ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
  have hu3_nn : 0 ≤ u ^ 3 := by positivity
  have hu4_nn : 0 ≤ u ^ 4 := by positivity
  have hu5_nn : 0 ≤ u ^ 5 := by positivity
  have hnum_nonneg : 0 ≤ 16 * (4 - 2 * u ^ 3 - u ^ 4 - u ^ 5) := by nlinarith
  have hden_pos : 0 < 16 - u ^ 8 := by linarith
  refine ⟨div_nonneg hnum_nonneg hden_pos.le, ?_⟩
  rw [div_le_iff₀ hden_pos]
  linarith

/-- The truncation error is the scaled remainder integral. -/
private lemma q12 (n : ℕ) :
    Real.pi * 16 ^ n - 16 * (OMA.S_oeis_a062964.x n : ℝ) =
      16 ^ n * ∫ u in (0 : ℝ)..1, q1 u * (u ^ 8 / 16) ^ n := by
  have h := q4 n
  rw [q7, q9] at h
  have h16 : (16 : ℝ) ^ n ≠ 0 := by positivity
  rw [div_eq_iff h16] at h
  rw [h]
  ring

/-- The remainder integral lies in `[0, 5 / ((8n+1) 16^n)]`. -/
private lemma q13 (n : ℕ) :
    0 ≤ ∫ u in (0 : ℝ)..1, q1 u * (u ^ 8 / 16) ^ n ∧
      (∫ u in (0 : ℝ)..1, q1 u * (u ^ 8 / 16) ^ n) ≤
        5 / (16 : ℝ) ^ n * (1 / (8 * (n : ℝ) + 1)) := by
  constructor
  · refine intervalIntegral.integral_nonneg (by norm_num) fun u hu => ?_
    exact mul_nonneg (q11 hu.1 hu.2).1 (pow_nonneg (by have := hu.1; positivity) n)
  · have hint1 : IntervalIntegrable (fun u : ℝ => q1 u * (u ^ 8 / 16) ^ n)
        MeasureTheory.volume 0 1 := (q6.mul (by fun_prop)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun u : ℝ => 5 / (16 : ℝ) ^ n * u ^ (8 * n))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2
      (fun u hu => by
        have hb := q11 hu.1 hu.2
        have hp : (u ^ 8 / 16) ^ n = u ^ (8 * n) / (16 : ℝ) ^ n := by
          rw [div_pow, ← pow_mul]
        have hnn : 0 ≤ u ^ (8 * n) / (16 : ℝ) ^ n := by have := hu.1; positivity
        calc q1 u * (u ^ 8 / 16) ^ n = q1 u * (u ^ (8 * n) / (16 : ℝ) ^ n) := by rw [hp]
          _ ≤ 5 * (u ^ (8 * n) / (16 : ℝ) ^ n) := mul_le_mul_of_nonneg_right hb.2 hnn
          _ = 5 / (16 : ℝ) ^ n * u ^ (8 * n) := by ring)
    refine hmono.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    simp

end OMA.P_oeis_a062964_R3_H1

theorem OMA.solution : OMA.R_oeis_a062964_R3.H1 := by
  intro n hn
  rw [OMA.P_oeis_a062964_R3_H1.q12]
  obtain ⟨h0, h1⟩ := OMA.P_oeis_a062964_R3_H1.q13 n
  have h16 : (0 : ℝ) < 16 ^ n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hprod0 : 0 ≤ (16 : ℝ) ^ n * ∫ u in (0 : ℝ)..1,
      OMA.P_oeis_a062964_R3_H1.q1 u * (u ^ 8 / 16) ^ n := mul_nonneg h16.le h0
  rw [abs_of_nonneg hprod0]
  have hle : (16 : ℝ) ^ n * ∫ u in (0 : ℝ)..1,
      OMA.P_oeis_a062964_R3_H1.q1 u * (u ^ 8 / 16) ^ n ≤ 5 * (1 / (8 * (n : ℝ) + 1)) := by
    calc _ ≤ (16 : ℝ) ^ n * (5 / (16 : ℝ) ^ n * (1 / (8 * (n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h1 h16.le
      _ = 5 * (1 / (8 * (n : ℝ) + 1)) := by field_simp
  have hfrac : 1 / (8 * (n : ℝ) + 1) ≤ 1 / 9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

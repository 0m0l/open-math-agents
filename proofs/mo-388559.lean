import OMAStatements.S_mo_388559
import Mathlib

namespace OMA.Disproof_mo_388559

open OMA.S_mo_388559
open scoped ContDiff Topology

private noncomputable def bumpV : ContDiffBump (5 * Real.pi / 16 : ℝ) where
  rIn := Real.pi / 32
  rOut := Real.pi / 16
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith [Real.pi_pos]

private noncomputable def bumpW : ContDiffBump (3 * Real.pi / 16 : ℝ) where
  rIn := Real.pi / 64
  rOut := Real.pi / 32
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith [Real.pi_pos]

private lemma bumpV_support_Ioo :
    ∀ x : ℝ, x ∉ Set.Ioo (Real.pi / 4) (3 * Real.pi / 8) → bumpV x = 0 := by
  intro x hx
  by_contra hne
  have hmem : x ∈ Function.support (bumpV : ℝ → ℝ) := hne
  rw [bumpV.support_eq, Metric.mem_ball, Real.dist_eq] at hmem
  have h1 : |x - 5 * Real.pi / 16| < Real.pi / 16 := hmem
  rw [abs_sub_lt_iff] at h1
  apply hx
  constructor <;> linarith

private lemma bumpW_support_Ioo :
    ∀ x : ℝ, x ∉ Set.Ioo (5 * Real.pi / 32) (7 * Real.pi / 32) → bumpW x = 0 := by
  intro x hx
  by_contra hne
  have hmem : x ∈ Function.support (bumpW : ℝ → ℝ) := hne
  rw [bumpW.support_eq, Metric.mem_ball, Real.dist_eq] at hmem
  have h1 : |x - 3 * Real.pi / 16| < Real.pi / 32 := hmem
  rw [abs_sub_lt_iff] at h1
  apply hx
  constructor <;> linarith

private lemma bumpV_smooth : IsSmoothCompactlySupportedInIoo (bumpV : ℝ → ℝ) := by
  refine ⟨bumpV.contDiff, Real.pi / 4, 3 * Real.pi / 8, by positivity, by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], ?_⟩
  intro x hx
  exact bumpV_support_Ioo x (fun h => hx ⟨h.1.le, h.2.le⟩)

private lemma bumpW_smooth : IsSmoothCompactlySupportedInIoo (bumpW : ℝ → ℝ) := by
  refine ⟨bumpW.contDiff, 5 * Real.pi / 32, 7 * Real.pi / 32, by positivity, by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], ?_⟩
  intro x hx
  exact bumpW_support_Ioo x (fun h => hx ⟨h.1.le, h.2.le⟩)

private lemma dirEig_continuous (n : ℕ) : Continuous (dirEig n) := by
  unfold dirEig
  fun_prop

private lemma neuEig_continuous (n : ℕ) : Continuous (neuEig n) := by
  unfold neuEig
  fun_prop

private lemma dirEig_bound (n : ℕ) (x : ℝ) : |dirEig n x| ≤ Real.sqrt (2 / Real.pi) := by
  unfold dirEig
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (2 / Real.pi) * |Real.sin ((n : ℝ) * x)|
      ≤ Real.sqrt (2 / Real.pi) * 1 := by
        gcongr
        exact Real.abs_sin_le_one _
    _ = Real.sqrt (2 / Real.pi) := mul_one _

private lemma neuEig_bound (n : ℕ) (x : ℝ) : |neuEig n x| ≤ Real.sqrt (2 / Real.pi) := by
  unfold neuEig
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (2 / Real.pi) * |Real.cos ((n : ℝ) * x)|
      ≤ Real.sqrt (2 / Real.pi) * 1 := by
        gcongr
        exact Real.abs_cos_le_one _
    _ = Real.sqrt (2 / Real.pi) := mul_one _

private lemma dirEig_pos : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < dirEig 1 x := by
  intro x hx
  unfold dirEig
  apply mul_pos
  · exact Real.sqrt_pos.mpr (by positivity)
  · simp only [Nat.cast_one, one_mul]
    exact Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])

private lemma neuEig_pos : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < neuEig 1 x := by
  intro x hx
  unfold neuEig
  apply mul_pos
  · exact Real.sqrt_pos.mpr (by positivity)
  · simp only [Nat.cast_one, one_mul]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩

private lemma hasDerivAt_neg_neuEig_div (n : ℕ) (hn : n ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => -neuEig n y / (n : ℝ)) (dirEig n x) x := by
  unfold neuEig dirEig
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : HasDerivAt (fun y => (n : ℝ) * y) (n : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (n : ℝ)
  have h2 : HasDerivAt (fun y => Real.cos ((n : ℝ) * y)) (-Real.sin ((n : ℝ) * x) * (n : ℝ)) x :=
    (Real.hasDerivAt_cos ((n : ℝ) * x)).comp x h1
  have h3 : HasDerivAt (fun y => -(Real.sqrt (2 / Real.pi) * Real.cos ((n : ℝ) * y)) / (n : ℝ))
      (-(Real.sqrt (2 / Real.pi) * (-Real.sin ((n : ℝ) * x) * (n : ℝ))) / (n : ℝ)) x :=
    ((h2.const_mul (Real.sqrt (2 / Real.pi))).neg).div_const (n : ℝ)
  convert h3 using 1
  field_simp [hn0]

private lemma hasDerivAt_dirEig_div (n : ℕ) (hn : n ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => dirEig n y / (n : ℝ)) (neuEig n x) x := by
  unfold dirEig neuEig
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : HasDerivAt (fun y => (n : ℝ) * y) (n : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (n : ℝ)
  have h2 : HasDerivAt (fun y => Real.sin ((n : ℝ) * y)) (Real.cos ((n : ℝ) * x) * (n : ℝ)) x :=
    (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x h1
  have h3 : HasDerivAt (fun y => Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * y) / (n : ℝ))
      (Real.sqrt (2 / Real.pi) * (Real.cos ((n : ℝ) * x) * (n : ℝ)) / (n : ℝ)) x :=
    (h2.const_mul (Real.sqrt (2 / Real.pi))).div_const (n : ℝ)
  convert h3 using 1
  field_simp [hn0]

private lemma ibp_zero_endpoints {f f' g g' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hf'_cont : Continuous f') (hg'_cont : Continuous g')
    (h0 : f 0 = 0) (hpi : f Real.pi = 0) :
    ∫ x in (0 : ℝ)..Real.pi, f x * g' x = - ∫ x in (0 : ℝ)..Real.pi, f' x * g x := by
  have h_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun y => f y * g y) (f' x * g x + f x * g' x) x :=
    fun x _ => (hf x).mul (hg x)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have h_int1 : IntervalIntegrable (fun x => f' x * g x) MeasureTheory.volume 0 Real.pi :=
    (hf'_cont.mul hg_cont).intervalIntegrable 0 Real.pi
  have h_int2 : IntervalIntegrable (fun x => f x * g' x) MeasureTheory.volume 0 Real.pi :=
    (hf_cont.mul hg'_cont).intervalIntegrable 0 Real.pi
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (h_int1.add h_int2)
  rw [intervalIntegral.integral_add h_int1 h_int2, h0, hpi, zero_mul, zero_mul, sub_self] at h_ftc
  linarith

private lemma smooth_compact_vanish_endpoints {u : ℝ → ℝ} (hu : IsSmoothCompactlySupportedInIoo u) :
    u 0 = 0 ∧ u Real.pi = 0 ∧ deriv u 0 = 0 ∧ deriv u Real.pi = 0 := by
  rcases hu with ⟨_, c, d, hc, _, hd, hzero⟩
  have hu0 : u 0 = 0 := hzero 0 (fun h => by linarith [h.1])
  have hupi : u Real.pi = 0 := hzero Real.pi (fun h => by linarith [h.2])
  have h_ev0 : u =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds hc] with x hx
    exact hzero x (fun h => by linarith [Set.mem_Iio.mp hx, h.1])
  have h_evpi : u =ᶠ[𝓝 Real.pi] 0 := by
    filter_upwards [Ioi_mem_nhds hd] with x hx
    exact hzero x (fun h => by linarith [Set.mem_Ioi.mp hx, h.2])
  refine ⟨hu0, hupi, ?_, ?_⟩
  · simpa using h_ev0.deriv_eq
  · simpa using h_evpi.deriv_eq

private lemma smooth_compact_derivs {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    (∀ x, HasDerivAt u (deriv u x) x) ∧
    (∀ x, HasDerivAt (deriv u) (deriv (deriv u) x) x) ∧
    Continuous (deriv u) ∧ Continuous (deriv (deriv u)) := by
  have h1 := contDiff_infty_iff_deriv.mp hu
  have h2 := contDiff_infty_iff_deriv.mp h1.2
  refine ⟨fun x => h1.1.differentiableAt.hasDerivAt,
    fun x => h2.1.differentiableAt.hasDerivAt,
    h1.2.continuous, h2.2.continuous⟩

private lemma dirCoeff_decay (u : ℝ → ℝ) (hu : IsSmoothCompactlySupportedInIoo u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |∫ y in (0 : ℝ)..Real.pi, u y * dirEig (k + 1) y| ≤ C / ((k + 1 : ℝ) ^ 2) := by
  have hu_sm : ContDiff ℝ ∞ u := hu.1
  obtain ⟨h0, hpi, hd0, hdpi⟩ := smooth_compact_vanish_endpoints hu
  obtain ⟨hdu, hd2u, hdu_cont, hd2u_cont⟩ := smooth_compact_derivs hu_sm
  refine ⟨(∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y|) * Real.sqrt (2 / Real.pi), ?_, ?_⟩
  · apply mul_nonneg
    · exact intervalIntegral.integral_nonneg Real.pi_pos.le (fun _ _ => abs_nonneg _)
    · exact Real.sqrt_nonneg _
  · intro k
    have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hibp1 := ibp_zero_endpoints hdu (fun x => hasDerivAt_neg_neuEig_div (k + 1) hk x)
      hdu_cont (dirEig_continuous (k + 1)) h0 hpi
    have hibp2 := ibp_zero_endpoints hd2u (fun x => hasDerivAt_dirEig_div (k + 1) hk x)
      hd2u_cont (neuEig_continuous (k + 1)) hd0 hdpi
    have h_rew1 : (fun y => deriv u y * (-neuEig (k + 1) y / ((k + 1 : ℕ) : ℝ))) =
        (fun y => -(1 / ((k + 1 : ℝ))) * (deriv u y * neuEig (k + 1) y)) := by
      ext y; push_cast; ring
    have h_rew2 : (fun y => deriv (deriv u) y * (dirEig (k + 1) y / ((k + 1 : ℕ) : ℝ))) =
        (fun y => (1 / ((k + 1 : ℝ))) * (deriv (deriv u) y * dirEig (k + 1) y)) := by
      ext y; push_cast; ring
    rw [h_rew1, intervalIntegral.integral_const_mul] at hibp1
    rw [h_rew2, intervalIntegral.integral_const_mul] at hibp2
    have heq : ∫ y in (0 : ℝ)..Real.pi, u y * dirEig (k + 1) y =
        -(1 / ((k + 1 : ℝ) ^ 2)) * ∫ y in (0 : ℝ)..Real.pi, deriv (deriv u) y * dirEig (k + 1) y := by
      rw [hibp1, hibp2]; field_simp
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have h_int_bound : |∫ y in (0 : ℝ)..Real.pi, deriv (deriv u) y * dirEig (k + 1) y| ≤
        (∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y|) * Real.sqrt (2 / Real.pi) := by
      calc |∫ y in (0 : ℝ)..Real.pi, deriv (deriv u) y * dirEig (k + 1) y|
          ≤ ∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y * dirEig (k + 1) y| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y| * Real.sqrt (2 / Real.pi) := by
            apply intervalIntegral.integral_mono_on Real.pi_pos.le
            · exact (hd2u_cont.mul (dirEig_continuous (k + 1))).abs.intervalIntegrable 0 Real.pi
            · exact (hd2u_cont.abs.mul_const _).intervalIntegrable 0 Real.pi
            · intro y _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (dirEig_bound (k + 1) y) (abs_nonneg _)
        _ = (∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y|) * Real.sqrt (2 / Real.pi) :=
            intervalIntegral.integral_mul_const _ _
    calc (1 / (k + 1 : ℝ) ^ 2) * |∫ y in (0 : ℝ)..Real.pi, deriv (deriv u) y * dirEig (k + 1) y|
        ≤ (1 / (k + 1 : ℝ) ^ 2) * ((∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y|) * Real.sqrt (2 / Real.pi)) := by
          gcongr
      _ = ((∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y|) * Real.sqrt (2 / Real.pi)) / (k + 1 : ℝ) ^ 2 := by
          ring

private lemma neuCoeff_decay (u : ℝ → ℝ) (hu : IsSmoothCompactlySupportedInIoo u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |∫ y in (0 : ℝ)..Real.pi, u y * neuEig (k + 1) y| ≤ C / ((k + 1 : ℝ) ^ 2) := by
  have hu_sm : ContDiff ℝ ∞ u := hu.1
  obtain ⟨h0, hpi, hd0, hdpi⟩ := smooth_compact_vanish_endpoints hu
  obtain ⟨hdu, hd2u, hdu_cont, hd2u_cont⟩ := smooth_compact_derivs hu_sm
  refine ⟨(∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y|) * Real.sqrt (2 / Real.pi), ?_, ?_⟩
  · apply mul_nonneg
    · exact intervalIntegral.integral_nonneg Real.pi_pos.le (fun _ _ => abs_nonneg _)
    · exact Real.sqrt_nonneg _
  · intro k
    have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hibp1 := ibp_zero_endpoints hdu (fun x => hasDerivAt_dirEig_div (k + 1) hk x)
      hdu_cont (neuEig_continuous (k + 1)) h0 hpi
    have hibp2 := ibp_zero_endpoints hd2u (fun x => hasDerivAt_neg_neuEig_div (k + 1) hk x)
      hd2u_cont (dirEig_continuous (k + 1)) hd0 hdpi
    have h_rew1 : (fun y => deriv u y * (dirEig (k + 1) y / ((k + 1 : ℕ) : ℝ))) =
        (fun y => (1 / ((k + 1 : ℝ))) * (deriv u y * dirEig (k + 1) y)) := by
      ext y; push_cast; ring
    have h_rew2 : (fun y => deriv (deriv u) y * (-neuEig (k + 1) y / ((k + 1 : ℕ) : ℝ))) =
        (fun y => -(1 / ((k + 1 : ℝ))) * (deriv (deriv u) y * neuEig (k + 1) y)) := by
      ext y; push_cast; ring
    rw [h_rew1, intervalIntegral.integral_const_mul] at hibp1
    rw [h_rew2, intervalIntegral.integral_const_mul] at hibp2
    have heq : ∫ y in (0 : ℝ)..Real.pi, u y * neuEig (k + 1) y =
        -(1 / ((k + 1 : ℝ) ^ 2)) * ∫ y in (0 : ℝ)..Real.pi, deriv (deriv u) y * neuEig (k + 1) y := by
      rw [hibp1, hibp2]; field_simp
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have h_int_bound : |∫ y in (0 : ℝ)..Real.pi, deriv (deriv u) y * neuEig (k + 1) y| ≤
        (∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y|) * Real.sqrt (2 / Real.pi) := by
      calc |∫ y in (0 : ℝ)..Real.pi, deriv (deriv u) y * neuEig (k + 1) y|
          ≤ ∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y * neuEig (k + 1) y| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y| * Real.sqrt (2 / Real.pi) := by
            apply intervalIntegral.integral_mono_on Real.pi_pos.le
            · exact (hd2u_cont.mul (neuEig_continuous (k + 1))).abs.intervalIntegrable 0 Real.pi
            · exact (hd2u_cont.abs.mul_const _).intervalIntegrable 0 Real.pi
            · intro y _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (neuEig_bound (k + 1) y) (abs_nonneg _)
        _ = (∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y|) * Real.sqrt (2 / Real.pi) :=
            intervalIntegral.integral_mul_const _ _
    calc (1 / (k + 1 : ℝ) ^ 2) * |∫ y in (0 : ℝ)..Real.pi, deriv (deriv u) y * neuEig (k + 1) y|
        ≤ (1 / (k + 1 : ℝ) ^ 2) * ((∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y|) * Real.sqrt (2 / Real.pi)) := by
          gcongr
      _ = ((∫ y in (0 : ℝ)..Real.pi, |deriv (deriv u) y|) * Real.sqrt (2 / Real.pi)) / (k + 1 : ℝ) ^ 2 := by
          ring

private lemma rpow_two_mul_half (k : ℕ) (s : ℝ) :
    (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) = ((k + 1 : ℕ) : ℝ) ^ s := by
  have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 2, ← Real.rpow_mul hpos,
    show ((2 : ℕ) : ℝ) * (s / 2) = s from by norm_cast; ring]

private lemma summable_nat_add_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ p) := by
  have hp' : 1 < -p := by linarith
  have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (-p))⁻¹) := Real.summable_nat_rpow_inv.mpr hp'
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ p) := by
    refine h0.congr fun n => ?_
    rw [← Real.rpow_neg (Nat.cast_nonneg n), neg_neg]
  simpa using (summable_nat_add_iff 1).2 h1

private lemma dirichlet_series_contradiction (ak : ℕ → ℝ) (C : ℝ)
    (hak0_pos : 0 < ak 0)
    (hak_bound : ∀ k : ℕ, |ak k| ≤ C / ((k + 1 : ℝ) ^ 4))
    (h_dirichlet_zero : ∀ s : ℝ, 0 < s → s < 1 →
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ s * ak k = 0) :
    False := by
  let Ω : Set ℂ := {z : ℂ | z.re < 3 / 2}
  let F : ℂ → ℂ := fun z => ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ z * (ak k : ℂ)
  have hΩ_open : IsOpen Ω := isOpen_lt Complex.continuous_re continuous_const
  have hΩ_conv : Convex ℝ Ω := by
    intro z hz w hw t₁ t₂ ht₁ ht₂ hsum
    change (t₁ • z + t₂ • w).re < 3 / 2
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    change z.re < 3 / 2 at hz
    change w.re < 3 / 2 at hw
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
    · have ht₂1 : t₂ = 1 := by linarith
      rw [ht₂1]
      linarith
    · have h1 : t₁ * z.re < t₁ * (3 / 2) := mul_lt_mul_of_pos_left hz ht₁_pos
      have h2 : t₂ * w.re ≤ t₂ * (3 / 2) := mul_le_mul_of_nonneg_left hw.le ht₂
      linarith
  have hΩ_pre : IsPreconnected Ω := hΩ_conv.isPreconnected
  let u : ℕ → ℝ := fun k => C * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))
  have hu_sum : Summable u := (summable_nat_add_rpow (by norm_num : -(5 / 2 : ℝ) < -1)).mul_left _
  have h_term_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun z : ℂ => ((k + 1 : ℕ) : ℂ) ^ z * (ak k : ℂ)) Ω := by
    intro k
    have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    exact ((Differentiable.const_cpow differentiable_id (Or.inl hk0)).mul_const _).differentiableOn
  have h_term_bound : ∀ k : ℕ, ∀ z ∈ Ω, ‖((k + 1 : ℕ) : ℂ) ^ z * (ak k : ℂ)‖ ≤ u k := by
    intro k z hz
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h_norm_cpow : ‖((k + 1 : ℕ) : ℂ) ^ z‖ = ((k + 1 : ℕ) : ℝ) ^ z.re := by
      rw [← Complex.ofReal_natCast]
      exact Complex.norm_cpow_eq_rpow_re_of_pos hk_pos z
    rw [norm_mul, h_norm_cpow, Complex.norm_real, Real.norm_eq_abs]
    have hr1 : ((k + 1 : ℕ) : ℝ) ^ z.re ≤ ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (le_of_lt hz)
    have hr2 : ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (C / ((k + 1 : ℝ) ^ 4)) = u k := by
      dsimp [u]
      have h4 : (k + 1 : ℝ) ^ 4 = ((k + 1 : ℕ) : ℝ) ^ (4 : ℝ) := by
        rw [← Real.rpow_natCast]; push_cast; rfl
      rw [h4, show ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (C / ((k + 1 : ℕ) : ℝ) ^ (4 : ℝ)) =
          C * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (4 : ℝ)) from by ring,
        ← Real.rpow_sub hk_pos]
      norm_num
    calc ((k + 1 : ℕ) : ℝ) ^ z.re * |ak k|
        ≤ ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (C / ((k + 1 : ℝ) ^ 4)) := by
          gcongr
          exact hak_bound k
      _ = u k := hr2
  have hF_diff : DifferentiableOn ℂ F Ω :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum h_term_diff hΩ_open h_term_bound
  have hF_ana : AnalyticOnNhd ℂ F Ω := hF_diff.analyticOnNhd hΩ_open
  have hF_real_zero : ∀ s : ℝ, 0 < s → s < 1 → F (s : ℂ) = 0 := by
    intro s hs0 hs1
    have h_ofReal : F (s : ℂ) = ((∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ s * ak k : ℝ) : ℂ) := by
      have h_eq : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (s : ℂ) * (ak k : ℂ) =
          ((((k + 1 : ℕ) : ℝ) ^ s * ak k : ℝ) : ℂ) := by
        intro k
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity)]
        push_cast
        rfl
      simp_rw [F, h_eq, Complex.ofReal_tsum]
    rw [h_ofReal, h_dirichlet_zero s hs0 hs1, Complex.ofReal_zero]
  have h_freq : ∃ᶠ z in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), F z = 0 := by
    let seq : ℕ → ℂ := fun n => (((1 / 2 : ℝ) + 1 / (((n + 2 : ℕ) : ℝ) + 1) : ℝ) : ℂ)
    have h_tend : Filter.Tendsto seq Filter.atTop (𝓝[≠] ((1 / 2 : ℝ) : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h_real_tend : Filter.Tendsto
            (fun n : ℕ => (1 / 2 : ℝ) + 1 / (((n + 2 : ℕ) : ℝ) + 1))
            Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
          have h0 : Filter.Tendsto (fun m : ℕ => (1 / 2 : ℝ) + 1 / ((m : ℝ) + 1))
              Filter.atTop (𝓝 ((1 / 2 : ℝ) + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          convert h0.comp (Filter.tendsto_add_atTop_nat 2) using 1
          · ext n; simp
          · norm_num
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp h_real_tend
      · filter_upwards with n
        intro h_eq
        have h_re := congr_arg Complex.re h_eq
        simp only [seq, Complex.ofReal_re] at h_re
        have : (0 : ℝ) < 1 / (((n + 2 : ℕ) : ℝ) + 1) := by positivity
        linarith
    refine h_tend.frequently ((Filter.Eventually.of_forall fun n => ?_).frequently)
    apply hF_real_zero ((1 / 2 : ℝ) + 1 / (((n + 2 : ℕ) : ℝ) + 1)) (by positivity)
    have hle : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : 3 ≤ n + 2 + 1)
    have h1 : 1 / (((n + 2 : ℕ) : ℝ) + 1) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hle
    linarith
  have hF_zero_Omega : Set.EqOn F 0 Ω :=
    hF_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hΩ_pre
      (by change (1 / 2 : ℝ) < 3 / 2; norm_num) h_freq
  have hak_sum_abs : Summable (fun k : ℕ => |ak (k + 1)|) := by
    have h_ak_sum : Summable (fun k : ℕ => |ak k|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hak_bound ?_
      have h4 : (fun k : ℕ => C / ((k + 1 : ℝ) ^ 4)) =
          fun k : ℕ => C * ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) := by
        ext k
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) from by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
        push_cast
        ring
      rw [h4]
      exact (summable_nat_add_rpow (by norm_num : (-4 : ℝ) < -1)).mul_left _
    exact h_ak_sum.comp_injective Nat.succ_injective
  let S : ℝ := ∑' k : ℕ, |ak (k + 1)|
  have h_tend_tail : Filter.Tendsto (fun N : ℕ => (2 : ℝ) ^ (-(N : ℝ)) * S) Filter.atTop (𝓝 0) := by
    have h_eq : (fun N : ℕ => (2 : ℝ) ^ (-(N : ℝ)) * S) = fun N : ℕ => (1 / 2 : ℝ) ^ N * S := by
      ext N
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [h_eq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const S
  obtain ⟨N, hN⟩ := (h_tend_tail.eventually (gt_mem_nhds hak0_pos)).exists
  have h_mem_Omega : (-(N : ℝ) : ℂ) ∈ Ω := by
    change (-(N : ℝ) : ℂ).re < 3 / 2
    simp only [Complex.neg_re, Complex.ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hFN : F (-(N : ℝ) : ℂ) = 0 := hF_zero_Omega h_mem_Omega
  have h_real_N : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(N : ℝ)) * ak k = 0 := by
    have h_eq : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-(N : ℝ) : ℂ) * (ak k : ℂ) =
        ((((k + 1 : ℕ) : ℝ) ^ (-(N : ℝ)) * ak k : ℝ) : ℂ) := by
      intro k
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    have h_ofReal : F (-(N : ℝ) : ℂ) =
        ((∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(N : ℝ)) * ak k : ℝ) : ℂ) := by
      simp_rw [F, h_eq, Complex.ofReal_tsum]
    rw [h_ofReal] at hFN
    exact Complex.ofReal_eq_zero.mp hFN
  have h_summable_N : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(N : ℝ)) * ak k) := by
    refine Summable.of_norm_bounded (g := fun k => |ak k|) ?_ ?_
    · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hak_bound ?_
      have h4 : (fun k : ℕ => C / ((k + 1 : ℝ) ^ 4)) =
          fun k : ℕ => C * ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) := by
        ext k
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) from by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
        push_cast
        ring
      rw [h4]
      exact (summable_nat_add_rpow (by norm_num : (-4 : ℝ) < -1)).mul_left _
    · intro k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hr : ((k + 1 : ℕ) : ℝ) ^ (-(N : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos k)
          (by linarith [Nat.cast_nonneg (α := ℝ) N])
      exact mul_le_of_le_one_left (abs_nonneg _) hr
  have h_split := h_summable_N.tsum_eq_zero_add
  rw [h_real_N] at h_split
  simp only [zero_add, Nat.cast_one, Real.one_rpow, one_mul] at h_split
  have h_ak0_eq : ak 0 = - ∑' k : ℕ, ((k + 1 + 1 : ℕ) : ℝ) ^ (-(N : ℝ)) * ak (k + 1) := by
    linarith
  have h_tail_summable : Summable (fun k : ℕ => ‖((k + 1 + 1 : ℕ) : ℝ) ^ (-(N : ℝ)) * ak (k + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hak_sum_abs.mul_left ((2 : ℝ) ^ (-(N : ℝ))))
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h2le : (2 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1 + 1)
    have hr := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) h2le
      (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) N))
    exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  have h_bound_ak0 : ak 0 ≤ (2 : ℝ) ^ (-(N : ℝ)) * S := by
    calc ak 0
        ≤ |ak 0| := le_abs_self _
      _ = |∑' k : ℕ, ((k + 1 + 1 : ℕ) : ℝ) ^ (-(N : ℝ)) * ak (k + 1)| := by rw [h_ak0_eq, abs_neg]
      _ ≤ ∑' k : ℕ, ‖((k + 1 + 1 : ℕ) : ℝ) ^ (-(N : ℝ)) * ak (k + 1)‖ :=
          norm_tsum_le_tsum_norm h_tail_summable
      _ ≤ ∑' k : ℕ, (2 : ℝ) ^ (-(N : ℝ)) * |ak (k + 1)| := by
          apply h_tail_summable.tsum_le_tsum _ (hak_sum_abs.mul_left ((2 : ℝ) ^ (-(N : ℝ))))
          intro k
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          have h2le : (2 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1 + 1)
          have hr := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) h2le
            (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) N))
          exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      _ = (2 : ℝ) ^ (-(N : ℝ)) * S := tsum_mul_left
  linarith

private lemma contradiction_of_branch
    (E : ℕ → ℝ → ℝ)
    (hE_cont : ∀ k, Continuous (E (k + 1)))
    (hE_bound : ∀ k x, |E (k + 1) x| ≤ Real.sqrt (2 / Real.pi))
    (hE_pos : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < E 1 x)
    (hE_decay : ∀ u : ℝ → ℝ, IsSmoothCompactlySupportedInIoo u →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |∫ y in (0 : ℝ)..Real.pi, u y * E (k + 1) y| ≤ C / ((k + 1 : ℝ) ^ 2))
    (hBranch : ∀ s : ℝ, 0 < s → s < 1 →
      ∀ (a b : ℝ), 0 < a → a < b → b < Real.pi →
      ∀ (u v : ℝ → ℝ),
        IsSmoothCompactlySupportedInIoo u →
        IsSmoothCompactlySupportedInIoo v →
        (∀ x, x ∉ Set.Icc a b → v x = 0) →
        (∫ x in (0 : ℝ)..Real.pi, v x * (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ s * (∫ y in (0 : ℝ)..Real.pi, u y * E (k + 1) y) * E (k + 1) x) =
          ∫ x in (0 : ℝ)..Real.pi, (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * (∫ y in (0 : ℝ)..Real.pi, v y * E (k + 1) y) * E (k + 1) x) *
            (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * (∫ y in (0 : ℝ)..Real.pi, u y * E (k + 1) y) * E (k + 1) x)) ∧
        (∫ x in a..b, v x * (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ s * (∫ y in (0 : ℝ)..Real.pi, u y * E (k + 1) y) * E (k + 1) x) =
          ∫ x in a..b, (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * (∫ y in (0 : ℝ)..Real.pi, v y * E (k + 1) y) * E (k + 1) x) *
            (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * (∫ y in (0 : ℝ)..Real.pi, u y * E (k + 1) y) * E (k + 1) x))) :
    False := by
  let a : ℝ := Real.pi / 4
  let b : ℝ := 3 * Real.pi / 8
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a, b]; linarith [Real.pi_pos]
  have hb_lt : b < Real.pi := by dsimp [b]; linarith [Real.pi_pos]
  let cv : ℕ → ℝ := fun k => ∫ y in (0 : ℝ)..Real.pi, bumpV y * E (k + 1) y
  let cw : ℕ → ℝ := fun k => ∫ y in (0 : ℝ)..Real.pi, bumpW y * E (k + 1) y
  let ak : ℕ → ℝ := fun k => cv k * cw k
  obtain ⟨Cv, hCv_nn, hCv⟩ := hE_decay bumpV bumpV_smooth
  obtain ⟨Cw, hCw_nn, hCw⟩ := hE_decay bumpW bumpW_smooth
  have hcv_pos : 0 < cv 0 := by
    apply intervalIntegral.integral_pos Real.pi_pos
    · exact ((bumpV.continuous).mul (hE_cont 0)).continuousOn
    · intro y _
      by_cases hy : y ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 8)
      · exact mul_nonneg (bumpV.nonneg' y) (hE_pos y ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩).le
      · rw [bumpV_support_Ioo y hy, zero_mul]
    · refine ⟨5 * Real.pi / 16, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
      have hv1 : bumpV (5 * Real.pi / 16) = 1 :=
        bumpV.one_of_mem_closedBall (Metric.mem_closedBall_self bumpV.rIn_pos.le)
      rw [hv1, one_mul]
      exact hE_pos (5 * Real.pi / 16) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcw_pos : 0 < cw 0 := by
    apply intervalIntegral.integral_pos Real.pi_pos
    · exact ((bumpW.continuous).mul (hE_cont 0)).continuousOn
    · intro y _
      by_cases hy : y ∈ Set.Ioo (5 * Real.pi / 32) (7 * Real.pi / 32)
      · exact mul_nonneg (bumpW.nonneg' y) (hE_pos y ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩).le
      · rw [bumpW_support_Ioo y hy, zero_mul]
    · refine ⟨3 * Real.pi / 16, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
      have hw1 : bumpW (3 * Real.pi / 16) = 1 :=
        bumpW.one_of_mem_closedBall (Metric.mem_closedBall_self bumpW.rIn_pos.le)
      rw [hw1, one_mul]
      exact hE_pos (3 * Real.pi / 16) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hak0_pos : 0 < ak 0 := mul_pos hcv_pos hcw_pos
  have hak_bound : ∀ k : ℕ, |ak k| ≤ (Cv * Cw) / ((k + 1 : ℝ) ^ 4) := by
    intro k
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    rw [show ak k = cv k * cw k from rfl, abs_mul]
    calc |cv k| * |cw k|
        ≤ (Cv / (k + 1 : ℝ) ^ 2) * (Cw / (k + 1 : ℝ) ^ 2) :=
          mul_le_mul (hCv k) (hCw k) (abs_nonneg _) (by positivity)
      _ = (Cv * Cw) / (k + 1 : ℝ) ^ 4 := by field_simp
  have h_dirichlet_zero : ∀ s : ℝ, 0 < s → s < 1 →
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ s * ak k = 0 := by
    intro s hs0 hs1
    let g : ℝ → ℝ := fun x => ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * cv k * E (k + 1) x
    let M : ℕ → ℝ := fun k => (Cv * Real.sqrt (2 / Real.pi)) * ((k + 1 : ℕ) : ℝ) ^ (s - 2)
    have hM_nn : ∀ k, 0 ≤ M k := fun k => mul_nonneg (mul_nonneg hCv_nn (Real.sqrt_nonneg _)) (Real.rpow_nonneg (by positivity) _)
    have hM_sum : Summable M := (summable_nat_add_rpow (by linarith : s - 2 < -1)).mul_left _
    have hg_term_bound : ∀ k x, ‖(((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * cv k * E (k + 1) x‖ ≤ M k := by
      intro k x
      rw [Real.norm_eq_abs, rpow_two_mul_half, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by positivity) s)]
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      calc ((k + 1 : ℕ) : ℝ) ^ s * |cv k| * |E (k + 1) x|
          ≤ ((k + 1 : ℕ) : ℝ) ^ s * (Cv / (k + 1 : ℝ) ^ 2) * Real.sqrt (2 / Real.pi) := by
            gcongr
            · exact hCv k
            · exact hE_bound k x
        _ = (Cv * Real.sqrt (2 / Real.pi)) * ((k + 1 : ℕ) : ℝ) ^ (s - 2) := by
            have hr2 : ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (2 : ℕ) :=
              Real.rpow_natCast _ 2
            rw [Real.rpow_sub hk1, hr2]
            push_cast
            ring
    have hg_cont : Continuous g := by
      apply continuous_tsum
      · intro k
        exact continuous_const.mul (hE_cont k)
      · exact hM_sum
      · exact hg_term_bound
    have hBr := hBranch s hs0 hs1 a b ha_pos hab hb_lt bumpV bumpV bumpV_smooth bumpV_smooth
      (fun x hx => bumpV_support_Ioo x (fun h => hx ⟨h.1.le, h.2.le⟩))
    have h_lhs_eq : ∫ x in (0 : ℝ)..Real.pi,
        bumpV x * (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ s * cv k * E (k + 1) x) =
        ∫ x in a..b,
        bumpV x * (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ s * cv k * E (k + 1) x) := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le hab.le,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1
      ext x
      by_cases hx : x ∈ Set.Ioc a b
      · have hx0 : x ∈ Set.Ioc 0 Real.pi := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx0]
      · have hvx : bumpV x = 0 := by
          by_cases hx_oo : x ∈ Set.Ioo a b
          · exact False.elim (hx ⟨hx_oo.1, hx_oo.2.le⟩)
          · exact bumpV_support_Ioo x hx_oo
        by_cases hx0 : x ∈ Set.Ioc 0 Real.pi <;> simp [Set.indicator, hx, hx0, hvx]
    have h_rhs_eq : ∫ x in (0 : ℝ)..Real.pi, g x * g x = ∫ x in a..b, g x * g x := by
      rw [← hBr.1, h_lhs_eq, hBr.2]
    have hg2_cont : Continuous (fun x => g x * g x) := hg_cont.mul hg_cont
    have hg2_int : ∀ x y : ℝ, IntervalIntegrable (fun t => g t * g t) MeasureTheory.volume x y :=
      fun x y => hg2_cont.intervalIntegrable x y
    have h_split1 := intervalIntegral.integral_add_adjacent_intervals
      (hg2_int 0 a) (hg2_int a b)
    have h_split2 := intervalIntegral.integral_add_adjacent_intervals
      ((hg2_int 0 a).trans (hg2_int a b)) (hg2_int b Real.pi)
    have h_sum_zero : (∫ x in (0 : ℝ)..a, g x * g x) + (∫ x in b..Real.pi, g x * g x) = 0 := by
      linarith
    have h_nn1 : 0 ≤ ∫ x in (0 : ℝ)..a, g x * g x :=
      intervalIntegral.integral_nonneg ha_pos.le (fun x _ => mul_self_nonneg (g x))
    have h_nn2 : 0 ≤ ∫ x in b..Real.pi, g x * g x :=
      intervalIntegral.integral_nonneg hb_lt.le (fun x _ => mul_self_nonneg (g x))
    have h_int_0a : ∫ x in (0 : ℝ)..a, g x * g x = 0 := by linarith
    have h_g_zero : ∀ x ∈ Set.Icc (0 : ℝ) a, g x = 0 := by
      intro x hx
      by_contra hgx
      have hpos : 0 < ∫ y in (0 : ℝ)..a, g y * g y := by
        apply intervalIntegral.integral_pos ha_pos hg2_cont.continuousOn
        · intro y _
          exact mul_self_nonneg (g y)
        · exact ⟨x, hx, mul_self_pos.mpr hgx⟩
      linarith
    have h_wg_zero : ∫ x in (0 : ℝ)..Real.pi, bumpW x * g x = 0 := by
      trans ∫ _ in (0 : ℝ)..Real.pi, (0 : ℝ)
      · apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le Real.pi_pos.le] at hx
        by_cases hxa : x ≤ a
        · dsimp only
          rw [h_g_zero x ⟨hx.1, hxa⟩, mul_zero]
        · have hwx : bumpW x = 0 := bumpW_support_Ioo x (fun h => hxa (by dsimp [a]; linarith [h.2]))
          dsimp only
          rw [hwx, zero_mul]
      · exact intervalIntegral.integral_zero
    let term : ℕ → ℝ → ℝ := fun k x => bumpW x * ((((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * cv k * E (k + 1) x)
    have h_term_sum : ∀ x, Summable (fun k => term k x) := by
      intro x
      exact (Summable.of_norm_bounded hM_sum (hg_term_bound · x)).mul_left (bumpW x)
    have h_wg_eq : ∀ x, bumpW x * g x = ∑' k, term k x := by
      intro x
      have hsum_g : Summable (fun k => (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * cv k * E (k + 1) x) :=
        Summable.of_norm_bounded hM_sum (hg_term_bound · x)
      exact (hsum_g.hasSum.mul_left (bumpW x)).tsum_eq.symm
    have h_term_bound : ∀ k x, ‖term k x‖ ≤ M k := by
      intro k x
      have hbw : |bumpW x| ≤ 1 := by
        rw [abs_of_nonneg (bumpW.nonneg' x)]
        exact bumpW.le_one
      calc ‖term k x‖
          = |bumpW x| * ‖(((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * cv k * E (k + 1) x‖ := by
            simp [term, Real.norm_eq_abs]
        _ ≤ 1 * M k := mul_le_mul hbw (hg_term_bound k x) (norm_nonneg _) zero_le_one
        _ = M k := one_mul _
    have h_int_term_sum : Summable (fun k => ∫ x in (0 : ℝ)..Real.pi, term k x) := by
      apply Summable.of_norm_bounded (hM_sum.mul_right Real.pi)
      intro k
      rw [Real.norm_eq_abs]
      calc |∫ x in (0 : ℝ)..Real.pi, term k x|
          ≤ ∫ x in (0 : ℝ)..Real.pi, |term k x| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ _ in (0 : ℝ)..Real.pi, M k := by
            apply intervalIntegral.integral_mono_on Real.pi_pos.le
            · exact ((bumpW.continuous.mul (continuous_const.mul (hE_cont k))).abs).intervalIntegrable 0 Real.pi
            · exact intervalIntegrable_const
            · intro x _
              simpa [Real.norm_eq_abs] using h_term_bound k x
        _ = M k * Real.pi := by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have h_tendsto1 : Filter.Tendsto
        (fun n : ℕ => ∫ x in Set.Ioc (0 : ℝ) Real.pi, ∑ k ∈ Finset.range n, term k x)
        Filter.atTop
        (𝓝 (∫ x in Set.Ioc (0 : ℝ) Real.pi, ∑' k, term k x)) := by
      apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => ∑' k, M k)
      · intro n
        exact (continuous_finsetSum _ fun k _ =>
          bumpW.continuous.mul (continuous_const.mul (hE_cont k))).aestronglyMeasurable
      · exact MeasureTheory.integrableOn_const (hs := by simp)
      · intro n
        filter_upwards with x
        calc ‖∑ k ∈ Finset.range n, term k x‖
            ≤ ∑ k ∈ Finset.range n, ‖term k x‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range n, M k := Finset.sum_le_sum fun k _ => h_term_bound k x
          _ ≤ ∑' k, M k := hM_sum.sum_le_tsum (Finset.range n) (fun k _ => hM_nn k)
      · filter_upwards with x
        exact (h_term_sum x).hasSum.tendsto_sum_nat
    have h_tendsto2 : Filter.Tendsto
        (fun n : ℕ => ∫ x in Set.Ioc (0 : ℝ) Real.pi, ∑ k ∈ Finset.range n, term k x)
        Filter.atTop
        (𝓝 (∑' k, ∫ x in (0 : ℝ)..Real.pi, term k x)) := by
      have h_eq : ∀ n : ℕ, (∫ x in Set.Ioc (0 : ℝ) Real.pi, ∑ k ∈ Finset.range n, term k x) =
          ∑ k ∈ Finset.range n, ∫ x in (0 : ℝ)..Real.pi, term k x := by
        intro n
        rw [MeasureTheory.integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_of_le Real.pi_pos.le]
        · intro k _
          exact ((bumpW.continuous.mul (continuous_const.mul (hE_cont k))).integrableOn_Ioc)
      simp_rw [h_eq]
      exact h_int_term_sum.hasSum.tendsto_sum_nat
    have h_swap : ∫ x in (0 : ℝ)..Real.pi, bumpW x * g x =
        ∑' k, ∫ x in (0 : ℝ)..Real.pi, term k x := by
      simp_rw [h_wg_eq]
      rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      exact tendsto_nhds_unique h_tendsto1 h_tendsto2
    have h_term_int : ∀ k, ∫ x in (0 : ℝ)..Real.pi, term k x = ((k + 1 : ℕ) : ℝ) ^ s * ak k := by
      intro k
      have hrew : (fun x => term k x) =
          (fun x => ((((k + 1 : ℕ) : ℝ) ^ 2) ^ (s / 2) * cv k) * (bumpW x * E (k + 1) x)) := by
        ext x; dsimp [term]; ring
      rw [hrew, intervalIntegral.integral_const_mul, rpow_two_mul_half]
      dsimp [ak, cw]
      ring
    simp_rw [h_term_int] at h_swap
    rw [h_wg_zero] at h_swap
    exact h_swap.symm
  exact dirichlet_series_contradiction ak (Cv * Cw) hak0_pos hak_bound h_dirichlet_zero

end OMA.Disproof_mo_388559

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388559.main) := by
  intro hmain
  rcases hmain with hDir | hNeu
  · exact OMA.Disproof_mo_388559.contradiction_of_branch
      OMA.S_mo_388559.dirEig
      (fun k => OMA.Disproof_mo_388559.dirEig_continuous (k + 1))
      (fun k x => OMA.Disproof_mo_388559.dirEig_bound (k + 1) x)
      OMA.Disproof_mo_388559.dirEig_pos
      OMA.Disproof_mo_388559.dirCoeff_decay
      hDir
  · exact OMA.Disproof_mo_388559.contradiction_of_branch
      OMA.S_mo_388559.neuEig
      (fun k => OMA.Disproof_mo_388559.neuEig_continuous (k + 1))
      (fun k x => OMA.Disproof_mo_388559.neuEig_bound (k + 1) x)
      OMA.Disproof_mo_388559.neuEig_pos
      OMA.Disproof_mo_388559.neuCoeff_decay
      hNeu
